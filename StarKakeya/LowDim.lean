import StarKakeya.Motion
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.IntermediateValue

/-!
# 보조정리 5: 낮은 차원에서 불가능한 것

* `volume_pos_of_finrank_le_two`: 2차원 이하에서 모든 방향의 바늘을 담는 별 모양 집합은 부피가 양수이다.
* `volume_pos_of_motion`: 3차원에서 끊김 없는 움직임 하나가 모든 방향을 지나는 별 모양 집합은 부피가
  양수이다.
-/

open MeasureTheory Set Filter Topology
open scoped Pointwise

namespace StarKakeya

/-! ## Dimension at most two -/

section Plane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- In dimension at most two, needles in all directions need positive volume. -/
theorem volume_pos_of_finrank_le_two (h2 : Module.finrank ℝ V ≤ 2) {E : Set V} (h0 : (0 : V) ∈ E)
    (hs : StarConvex ℝ 0 E) (hn : ∀ e : V, ‖e‖ = 1 → ∃ a, segment ℝ a (a + e) ⊆ E) :
    0 < volume E := by
  rw [starConvex_zero_iff] at hs
  by_contra hcon
  have hvol : volume E = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hcon)
  have hmem : ∀ {a e : V}, segment ℝ a (a + e) ⊆ E → ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      a + s • e ∈ E := by
    intro a e h s hs0 hs1
    refine h ?_
    rw [segment_eq_image']
    exact ⟨s, ⟨hs0, hs1⟩, by simp⟩
  -- a needle whose line misses the origin spans a triangle with interior
  have hline : ∀ {a e : V}, ‖e‖ = 1 → segment ℝ a (a + e) ⊆ E → ∃ c : ℝ, c • e = a := by
    intro a e he hE
    by_contra hc
    have hli : LinearIndependent ℝ ![a, e] := by
      rw [linearIndependent_fin2]
      refine ⟨fun h => ?_, fun c h => hc ⟨c, h⟩⟩
      have h' : e = 0 := h
      rw [h', norm_zero] at he
      exact zero_ne_one he
    have hcard : Fintype.card (Fin 2) = Module.finrank ℝ V := by
      have := hli.fintype_card_le_finrank
      rw [Fintype.card_fin] at this ⊢
      omega
    let L : ℝ × ℝ →ₗ[ℝ] V :=
      (LinearMap.toSpanSingleton ℝ V a).coprod (LinearMap.toSpanSingleton ℝ V e)
    have hL : ∀ q : ℝ × ℝ, L q = q.1 • a + q.2 • e := fun q => by simp [L]
    have hsurj : Function.Surjective L := by
      intro x
      have hx : x ∈ Submodule.span ℝ (range ![a, e]) := by
        rw [hli.span_eq_top_of_card_eq_finrank' hcard]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
      rw [Fin.sum_univ_two] at hc
      exact ⟨(c 0, c 1), by rw [hL]; exact hc⟩
    let W : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 < 1}
    have hW : IsOpen W := by
      have o1 : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
      have o2 : IsOpen {q : ℝ × ℝ | q.2 < q.1} := isOpen_lt continuous_snd continuous_fst
      have o3 : IsOpen {q : ℝ × ℝ | q.1 < 1} := isOpen_lt continuous_fst continuous_const
      exact o1.inter (o2.inter o3)
    have hWo : IsOpen (L '' W) := L.isOpenMap_of_finiteDimensional hsurj _ hW
    have hWn : (L '' W).Nonempty :=
      ⟨_, (1 / 2, 1 / 4), ⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩
    have hWE : L '' W ⊆ E := by
      rintro _ ⟨⟨x, y⟩, ⟨hy, hyx, hx⟩, rfl⟩
      simp only at hy hyx hx
      have hx0 : 0 < x := hy.trans hyx
      have := hs (hmem hE (div_nonneg hy.le hx0.le) ((div_le_one hx0).2 hyx.le)) hx0.le hx.le
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hx0.ne'] at this
      rw [hL]; exact this
    exact (hWo.measure_pos volume hWn).ne' (measure_mono_null hWE hvol)
  -- so all needles lie on lines through the origin
  have hcover : Metric.ball (0 : V) (1 / 2) ⊆ E ∪ -E := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Or.inl h0
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    obtain ⟨e, he⟩ : ∃ e : V, e = ‖x‖⁻¹ • x := ⟨_, rfl⟩
    have he1 : ‖e‖ = 1 := by rw [he]; exact norm_smul_inv_norm hx0
    have hxe : x = ‖x‖ • e := by rw [he, smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
    obtain ⟨a, ha⟩ := hn e he1
    obtain ⟨c, rfl⟩ := hline he1 ha
    rcases le_or_gt (-(1 / 2)) c with h | h
    · left
      have h1 := hmem ha zero_le_one le_rfl
      rw [← add_smul] at h1
      have hc : 0 < c + 1 := by linarith
      have := hs h1 (div_nonneg hxn.le hc.le) ((div_le_one hc).2 (by linarith))
      rwa [smul_smul, div_mul_cancel₀ _ hc.ne', ← hxe] at this
    · right
      have h1 := hmem ha le_rfl zero_le_one
      rw [zero_smul, add_zero] at h1
      have hc : 0 < -c := by linarith
      have := hs h1 (div_nonneg hxn.le hc.le) ((div_le_one hc).2 (by linarith))
      have e3 : ‖x‖ / -c * c = -‖x‖ := by
        rw [div_neg, neg_mul, div_mul_cancel₀ _ (by linarith)]
      rwa [smul_smul, e3, neg_smul, ← hxe] at this
  have hnull : volume (Metric.ball (0 : V) (1 / 2)) = 0 :=
    measure_mono_null hcover (measure_union_null hvol (by rw [Measure.measure_neg]; exact hvol))
  exact (Metric.measure_ball_pos volume (0 : V) (by norm_num)).ne' hnull

end Plane

/-! ### In space, one continuous motion through all directions needs positive volume -/

section Positive

/-- Ordinary space. -/
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The determinant of three vectors. -/
def triple (a e x : E3) : ℝ :=
  a 0 * (e 1 * x 2 - e 2 * x 1) - a 1 * (e 0 * x 2 - e 2 * x 0) + a 2 * (e 0 * x 1 - e 1 * x 0)

/-- The squared length of the cross product of two vectors. -/
def gram (a e : E3) : ℝ :=
  (a 1 * e 2 - a 2 * e 1) ^ 2 + (a 2 * e 0 - a 0 * e 2) ^ 2 + (a 0 * e 1 - a 1 * e 0) ^ 2

/-- The dot product, written out. -/
def dot (a e : E3) : ℝ := a 0 * e 0 + a 1 * e 1 + a 2 * e 2

/-- The cross product. -/
noncomputable def cross (a e : E3) : E3 :=
  !₂[a 1 * e 2 - a 2 * e 1, a 2 * e 0 - a 0 * e 2, a 0 * e 1 - a 1 * e 0]

/-- First coordinate of `x` in the basis `a, e` of their plane. -/
noncomputable def cA (a e x : E3) : ℝ := (dot x a * dot e e - dot x e * dot a e) / gram a e

/-- Second coordinate of `x` in the basis `a, e` of their plane. -/
noncomputable def cB (a e x : E3) : ℝ := (dot x e * dot a a - dot x a * dot a e) / gram a e

lemma triple_add_smul (a e x y : E3) (s : ℝ) :
    triple a e (x + s • y) = triple a e x + s * triple a e y := by
  simp only [triple, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma triple_smul (a e y : E3) (s : ℝ) : triple a e (s • y) = s * triple a e y := by
  simp only [triple, PiLp.smul_apply, smul_eq_mul]; ring

lemma triple_self_right (a e : E3) : triple a e e = 0 := by simp only [triple]; ring

lemma triple_cross (a e : E3) : triple a e (cross a e) = gram a e := by
  simp only [triple, cross, gram, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

lemma triple_comb (a e : E3) (s r : ℝ) : triple a e (s • a + r • e) = 0 := by
  simp only [triple, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma gram_nonneg (a e : E3) : 0 ≤ gram a e := by unfold gram; positivity

lemma eq_comb_of_triple_eq_zero {a e x : E3} (hg : gram a e ≠ 0) (h : triple a e x = 0) :
    x = cA a e x • a + cB a e x • e := by
  have key : ∀ i, gram a e * x i = (dot x a * dot e e - dot x e * dot a e) * a i
      + (dot x e * dot a a - dot x a * dot a e) * e i := by
    intro i
    have h' := h
    simp only [triple] at h'
    fin_cases i <;> simp only [gram, dot, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · linear_combination (a 1 * e 2 - a 2 * e 1) * h'
    · linear_combination (a 2 * e 0 - a 0 * e 2) * h'
    · linear_combination (a 0 * e 1 - a 1 * e 0) * h'
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cA, cB]
  field_simp
  linarith [key i]

lemma cA_comb {a e : E3} (hg : gram a e ≠ 0) (s r : ℝ) : cA a e (s • a + r • e) = s := by
  unfold cA
  rw [div_eq_iff hg]
  simp only [dot, gram, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma cB_comb {a e : E3} (hg : gram a e ≠ 0) (s r : ℝ) : cB a e (s • a + r • e) = r := by
  unfold cB
  rw [div_eq_iff hg]
  simp only [dot, gram, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

attribute [local irreducible] triple gram dot cross cA cB

/-- If the plane of the moving triangle turns near the time `t₁`, the triangles sweep out an open
set. -/
lemma exists_open_of_turning {E : Set E3} {a e : ℝ → E3} (ha : Continuous a) (he : Continuous e)
    (hE : ∀ t α β : ℝ, 0 ≤ β → β ≤ α → α ≤ 1 → α • a t + β • e t ∈ E) {t₁ : ℝ}
    (hg : gram (a t₁) (e t₁) ≠ 0) (hturn : ¬ ∀ᶠ t in 𝓝 t₁, triple (a t₁) (e t₁) (e t) = 0) :
    ∃ W : Set E3, IsOpen W ∧ W.Nonempty ∧ W ⊆ E := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E3, x₀ = (1 / 2 : ℝ) • a t₁ + (1 / 4 : ℝ) • e t₁ := ⟨_, rfl⟩
  -- near `(t₁, x₀)` the coordinates stay in the triangle
  have cg : Continuous fun q : ℝ × E3 => gram (a q.1) (e q.1) := by unfold gram; fun_prop
  have cnA : Continuous fun q : ℝ × E3 =>
      dot q.2 (a q.1) * dot (e q.1) (e q.1) - dot q.2 (e q.1) * dot (a q.1) (e q.1) := by
    unfold dot; fun_prop
  have cnB : Continuous fun q : ℝ × E3 =>
      dot q.2 (e q.1) * dot (a q.1) (a q.1) - dot q.2 (a q.1) * dot (a q.1) (e q.1) := by
    unfold dot; fun_prop
  have cA' : ContinuousAt (fun q : ℝ × E3 => cA (a q.1) (e q.1) q.2) (t₁, x₀) := by
    unfold cA
    exact cnA.continuousAt.div cg.continuousAt (show gram (a t₁) (e t₁) ≠ 0 from hg)
  have cB' : ContinuousAt (fun q : ℝ × E3 => cB (a q.1) (e q.1) q.2) (t₁, x₀) := by
    unfold cB
    exact cnB.continuousAt.div cg.continuousAt (show gram (a t₁) (e t₁) ≠ 0 from hg)
  have vA : cA (a t₁) (e t₁) x₀ = 1 / 2 := by rw [hx₀]; exact cA_comb hg _ _
  have vB : cB (a t₁) (e t₁) x₀ = 1 / 4 := by rw [hx₀]; exact cB_comb hg _ _
  have tg : Tendsto (fun q : ℝ × E3 => gram (a q.1) (e q.1)) (𝓝 (t₁, x₀))
      (𝓝 (gram (a t₁) (e t₁))) := cg.tendsto (t₁, x₀)
  have tA : Tendsto (fun q : ℝ × E3 => cA (a q.1) (e q.1) q.2) (𝓝 (t₁, x₀)) (𝓝 (1 / 2)) := by
    rw [← vA]; exact cA'.tendsto
  have tB : Tendsto (fun q : ℝ × E3 => cB (a q.1) (e q.1) q.2) (𝓝 (t₁, x₀)) (𝓝 (1 / 4)) := by
    rw [← vB]; exact cB'.tendsto
  have ev : ∀ᶠ q : ℝ × E3 in 𝓝 (t₁, x₀), gram (a q.1) (e q.1) ≠ 0 ∧
      0 < cB (a q.1) (e q.1) q.2 ∧ cB (a q.1) (e q.1) q.2 < cA (a q.1) (e q.1) q.2 ∧
      cA (a q.1) (e q.1) q.2 < 1 := by
    have e1 := tg.eventually_ne hg
    have e2 := tB.eventually_const_lt (show (0 : ℝ) < 1 / 4 by norm_num)
    have e3 := tB.eventually_lt tA (by norm_num)
    have e4 := tA.eventually_lt_const (show (1 / 2 : ℝ) < 1 by norm_num)
    filter_upwards [e1, e2, e3, e4] with q h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at ev
  obtain ⟨pt, hpt, px, hpx, hall⟩ := ev
  obtain ⟨δ, hδ, hδt⟩ := Metric.eventually_nhds_iff_ball.1 hpt
  obtain ⟨W₀, hW₀, hW₀o, hxW₀⟩ := eventually_nhds_iff.1 hpx
  -- a nearby time with a different plane
  obtain ⟨t₂, ht₂, hne⟩ : ∃ t₂ ∈ Metric.ball t₁ δ, triple (a t₁) (e t₁) (e t₂) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hturn (Filter.eventually_of_mem (Metric.ball_mem_nhds t₁ hδ) hcon)
  have hg₂ : gram (a t₂) (e t₂) ≠ 0 := (hall (hδt t₂ ht₂) (hW₀ x₀ hxW₀)).1
  have hg₂' : 0 < gram (a t₂) (e t₂) := lt_of_le_of_ne (gram_nonneg _ _) hg₂.symm
  -- a vector on which the two determinants have opposite signs
  obtain ⟨w, hw⟩ : ∃ w : E3, w = cross (a t₂) (e t₂) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : E3, v = w
      + ((-1 - triple (a t₁) (e t₁) w) / triple (a t₁) (e t₁) (e t₂)) • e t₂ := ⟨_, rfl⟩
  have v1 : triple (a t₁) (e t₁) v = -1 := by
    rw [hv, triple_add_smul, div_mul_cancel₀ _ hne]; ring
  have v2 : triple (a t₂) (e t₂) v = gram (a t₂) (e t₂) := by
    rw [hv, triple_add_smul, triple_self_right, mul_zero, add_zero, hw, triple_cross]
  have x1 : triple (a t₁) (e t₁) x₀ = 0 := by rw [hx₀]; exact triple_comb _ _ _ _
  have c1 : ∀ t, Continuous fun x : E3 => triple (a t) (e t) x := by
    intro t; unfold triple; fun_prop
  refine ⟨W₀ ∩ {x | triple (a t₁) (e t₁) x * triple (a t₂) (e t₂) x < 0},
    hW₀o.inter (isOpen_lt ((c1 t₁).mul (c1 t₂)) continuous_const), ?_, ?_⟩
  · -- the open set is not empty
    have hline : ∀ y : E3, ∀ᶠ s : ℝ in 𝓝[>] 0, x₀ + s • y ∈ W₀ := by
      intro y
      have hc : Continuous fun s : ℝ => x₀ + s • y := by fun_prop
      have h0 : (fun s : ℝ => x₀ + s • y) 0 ∈ W₀ := by simpa using hxW₀
      exact (hc.continuousAt.eventually (hW₀o.mem_nhds h0)).filter_mono nhdsWithin_le_nhds
    rcases le_or_gt 0 (triple (a t₂) (e t₂) x₀) with hs | hs
    · obtain ⟨s, hsW, hs0⟩ := ((hline v).and self_mem_nhdsWithin).exists
      have hs0' : (0 : ℝ) < s := hs0
      refine ⟨x₀ + s • v, hsW, ?_⟩
      simp only [mem_ofPred_eq, triple_add_smul, x1, v1, v2]
      nlinarith [mul_pos hs0' hg₂', mul_nonneg hs0'.le hs, mul_pos hs0' (mul_pos hs0' hg₂')]
    · obtain ⟨s, hsW, hs0⟩ := ((hline (-v)).and self_mem_nhdsWithin).exists
      have hs0' : (0 : ℝ) < s := hs0
      refine ⟨x₀ + s • (-v), hsW, ?_⟩
      have n1 : triple (a t₁) (e t₁) (-v) = 1 := by
        rw [← neg_one_smul ℝ v, triple_smul, v1]; norm_num
      have n2 : triple (a t₂) (e t₂) (-v) = -gram (a t₂) (e t₂) := by
        rw [← neg_one_smul ℝ v, triple_smul, v2]; ring
      simp only [mem_ofPred_eq, triple_add_smul, x1, n1, n2]
      nlinarith [mul_pos hs0' hg₂', mul_pos hs0' (neg_pos.2 hs), mul_pos hs0' (mul_pos hs0' hg₂')]
  · -- every point of it lies in one of the triangles
    rintro x ⟨hxW, hx⟩
    have hcont : ContinuousOn (fun t => triple (a t) (e t) x) (uIcc t₁ t₂) := by
      have : Continuous fun t => triple (a t) (e t) x := by unfold triple; fun_prop
      exact this.continuousOn
    have hzero : (0 : ℝ) ∈ uIcc (triple (a t₁) (e t₁) x) (triple (a t₂) (e t₂) x) := by
      have hx' : triple (a t₁) (e t₁) x * triple (a t₂) (e t₂) x < 0 := hx
      rcases mul_neg_iff.1 hx' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_uIcc.2 (Or.inr ⟨h2.le, h1.le⟩)
      · exact mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩)
    obtain ⟨t, ht, htz⟩ := intermediate_value_uIcc hcont hzero
    have htball : t ∈ Metric.ball t₁ δ := by
      have hsub : (uIcc t₁ t₂) ⊆ Metric.ball t₁ δ := by
        rw [← segment_eq_uIcc]
        exact (convex_ball t₁ δ).segment_subset (Metric.mem_ball_self hδ) ht₂
      exact hsub ht
    obtain ⟨hgt, h1, h2, h3⟩ := hall (hδt t htball) (hW₀ x hxW)
    have := eq_comb_of_triple_eq_zero hgt htz
    rw [this]
    exact hE t _ _ h1.le h2.le h3.le

lemma volume_triple_eq_zero {a e : E3} (hg : gram a e ≠ 0) :
    volume {x : E3 | triple a e x = 0} = 0 := by
  let L : E3 →ₗ[ℝ] ℝ :=
    { toFun := triple a e
      map_add' := fun x y => by simpa using triple_add_smul a e x y 1
      map_smul' := fun s x => triple_smul a e x s }
  have hne : LinearMap.ker L ≠ ⊤ := by
    intro h
    have : cross a e ∈ LinearMap.ker L := by rw [h]; trivial
    exact hg ((triple_cross a e).symm.trans (LinearMap.mem_ker.1 this))
  exact Measure.addHaar_submodule volume (LinearMap.ker L) hne

/-- **One continuous motion through all directions needs positive volume in space.**
If a unit needle moves continuously inside a set `E ⊆ ℝ³` that is star-shaped about the origin, and
if every direction (up to sign) occurs at some time, then `E` does not have measure zero. -/
theorem volume_pos_of_motion {E : Set E3} (hs : StarConvex ℝ 0 E) {Γ : ℝ → E3 × E3}
    (hΓ : Continuous Γ) (hN : ∀ t, Γ t ∈ Needles E)
    (hdir : ∀ u : E3, ‖u‖ = 1 → ∃ t, (Γ t).2 = u ∨ (Γ t).2 = -u) : 0 < volume E := by
  rw [pos_iff_ne_zero]
  intro hvol
  rw [starConvex_zero_iff] at hs
  set a : ℝ → E3 := fun t => (Γ t).1 with ha
  set e : ℝ → E3 := fun t => (Γ t).2 with he
  have ca : Continuous a := hΓ.fst
  have ce : Continuous e := hΓ.snd
  have hE : ∀ t α β : ℝ, 0 ≤ β → β ≤ α → α ≤ 1 → α • a t + β • e t ∈ E := by
    intro t α β h0 h1 h2
    rcases (h0.trans h1).eq_or_lt with h | h
    · have hβ : β = 0 := le_antisymm (h ▸ h1) h0
      have := hs (Needles.add_smul_mem (hN t) le_rfl zero_le_one) le_rfl zero_le_one
      rw [← h, hβ, zero_smul, zero_smul, add_zero]
      rwa [zero_smul] at this
    · have := hs (Needles.add_smul_mem (hN t) (div_nonneg h0 h.le) ((div_le_one h).2 h1)) h.le h2
      rwa [smul_add, smul_smul, mul_div_cancel₀ _ h.ne'] at this
  -- the plane of the triangle cannot turn
  have hflat : ∀ t₁, gram (a t₁) (e t₁) ≠ 0 →
      ∀ᶠ t in 𝓝 t₁, triple (a t₁) (e t₁) (e t) = 0 := by
    intro t₁ hg
    by_contra hturn
    obtain ⟨W, hWo, hWn, hWE⟩ := exists_open_of_turning ca ce hE hg hturn
    exact (hWo.measure_pos volume hWn).ne' (measure_mono_null hWE hvol)
  obtain ⟨T, hTs, hTc, hTcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := {t | gram (a t) (e t) ≠ 0})
    (f := fun t₁ => {t | triple (a t₁) (e t₁) (e t) = 0})
    (fun t₁ ht₁ => mem_nhdsWithin_of_mem_nhds (hflat t₁ ht₁))
  -- so the whole ball of radius `1/2` is negligible
  have hcover : Metric.ball (0 : E3) (1 / 2) ⊆
      ({0} ∪ ⋃ t₁ ∈ T, {x | triple (a t₁) (e t₁) x = 0}) ∪ (E ∪ -E) := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Or.inl (Or.inl rfl)
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    obtain ⟨t, ht⟩ := hdir (‖x‖⁻¹ • x) (norm_smul_inv_norm hx0)
    have hx' : x = ‖x‖ • e t ∨ x = -(‖x‖ • e t) := by
      rcases ht with h | h
      · left; rw [show e t = _ from h, smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
      · right; rw [show e t = _ from h, smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hxn.ne',
          one_smul]
    by_cases hg : gram (a t) (e t) = 0
    · -- the needle lies on a line through the origin
      right
      have hen : dot (e t) (e t) = 1 := by
        have h1 := (hN t).1
        rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h1
        simp only [Real.norm_eq_abs, sq_abs] at h1
        simp only [dot, e]
        linarith
      have hae : a t = dot (a t) (e t) • e t := by
        have hz : (a t 1 * e t 2 - a t 2 * e t 1 = 0 ∧ a t 2 * e t 0 - a t 0 * e t 2 = 0) ∧
            a t 0 * e t 1 - a t 1 * e t 0 = 0 := by
          unfold gram at hg
          have p1 := sq_nonneg (a t 1 * e t 2 - a t 2 * e t 1)
          have p2 := sq_nonneg (a t 2 * e t 0 - a t 0 * e t 2)
          have p3 := sq_nonneg (a t 0 * e t 1 - a t 1 * e t 0)
          exact ⟨⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith),
            pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩,
            pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩
        obtain ⟨⟨z1, z2⟩, z3⟩ := hz
        simp only [dot] at hen
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, dot]
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · linear_combination (-a t 0) * hen + e t 1 * z3 - e t 2 * z2
        · linear_combination (-a t 1) * hen + e t 2 * z1 - e t 0 * z3
        · linear_combination (-a t 2) * hen + e t 0 * z2 - e t 1 * z1
      set l := dot (a t) (e t) with hl
      have hmem : ‖x‖ • e t ∈ E ∨ -(‖x‖ • e t) ∈ E := by
        rcases le_or_gt (-(1 / 2)) l with h | h
        · left
          have h1 : (1 : ℝ) • a t + (1 : ℝ) • e t ∈ E := hE t 1 1 zero_le_one le_rfl le_rfl
          have h2 : (1 : ℝ) • a t + (1 : ℝ) • e t = (l + 1) • e t := by
            rw [one_smul, one_smul, add_smul, one_smul, ← hae]
          have hl1 : 0 < l + 1 := by linarith
          have := hs h1 (div_nonneg hxn.le hl1.le) ((div_le_one hl1).2 (by linarith))
          rwa [h2, smul_smul, div_mul_cancel₀ _ hl1.ne'] at this
        · right
          have h1 : (1 : ℝ) • a t + (0 : ℝ) • e t ∈ E := hE t 1 0 le_rfl zero_le_one le_rfl
          have h2 : (1 : ℝ) • a t + (0 : ℝ) • e t = l • e t := by
            rw [one_smul, zero_smul, add_zero, ← hae]
          have hl1 : 0 < -l := by linarith
          have := hs h1 (div_nonneg hxn.le hl1.le) ((div_le_one hl1).2 (by linarith))
          have e3 : ‖x‖ / -l * l = -‖x‖ := by
            rw [div_neg, neg_mul, div_mul_cancel₀ _ (by linarith)]
          rwa [h2, smul_smul, e3, neg_smul] at this
      rcases hx' with h | h <;> rcases hmem with m | m
      · left; rw [h]; exact m
      · right; rw [Set.mem_neg, h]; exact m
      · right; rw [Set.mem_neg, h, neg_neg]; exact m
      · left; rw [h]; exact m
    · -- the direction lies in one of countably many planes
      left; right
      obtain ⟨t₁, ht₁, ht⟩ := mem_iUnion₂.1 (hTcov hg)
      refine mem_iUnion₂.2 ⟨t₁, ht₁, ?_⟩
      have ht0 : triple (a t₁) (e t₁) (e t) = 0 := ht
      change triple (a t₁) (e t₁) x = 0
      rcases hx' with h | h
      · rw [h, triple_smul, ht0, mul_zero]
      · rw [h, ← neg_smul, triple_smul, ht0, mul_zero]
  have hnull : volume (Metric.ball (0 : E3) (1 / 2)) = 0 := by
    refine measure_mono_null hcover (measure_union_null (measure_union_null ?_ ?_) ?_)
    · exact measure_singleton 0
    · exact (measure_biUnion_null_iff hTc).2 fun t₁ ht₁ => volume_triple_eq_zero (hTs ht₁)
    · exact measure_union_null hvol (by rw [Measure.measure_neg]; exact hvol)
  exact (Metric.measure_ball_pos volume (0 : E3) (by norm_num)).ne' hnull

end Positive

end StarKakeya
