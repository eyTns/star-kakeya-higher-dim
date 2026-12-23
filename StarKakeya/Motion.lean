import StarKakeya.Block
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff

/-!
# 보조정리 3: 바늘의 연속 운동

`Needles E`는 `E` 안에 놓인 바늘의 위치 전체이다. 납작한 원판 안의 기본 운동, 가까운 방향을 모두
지나는 운동, 유한 개의 운동을 하나로 잇는 보조정리, 부피를 원하는 만큼 줄이는 구성을 담는다.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace StarKakeya

/-! ## Continuous motions -/

/-- The positions of a unit needle inside `E`: the needle at `q` is the segment from `q.1` to
`q.1 + q.2`, and its direction `q.2` is a unit vector. -/
def Needles {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (E : Set V) : Set (V × V) :=
  {q | ‖q.2‖ = 1 ∧ segment ℝ q.1 (q.1 + q.2) ⊆ E}

lemma Needles.mono {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {E F : Set V}
    (h : E ⊆ F) : Needles E ⊆ Needles F := fun _ hq => ⟨hq.1, hq.2.trans h⟩

lemma Needles.add_smul_mem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Set V}
    {q : V × V} (hq : q ∈ Needles E) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : q.1 + s • q.2 ∈ E := by
  refine hq.2 ?_
  rw [segment_eq_image']
  exact ⟨s, ⟨h0, h1⟩, by simp⟩

/-! ### Flat discs, which cost no volume, and motions inside them -/

lemma mul_le_one_aux {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

section Discs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The part of the subspace `W` inside the ball of radius `r`. -/
def disc (W : Submodule ℝ V) (r : ℝ) : Set V := {p | p ∈ W ∧ ‖p‖ ≤ r}

lemma convex_disc (W : Submodule ℝ V) (r : ℝ) : Convex ℝ (disc W r) := by
  have h : disc W r = (W : Set V) ∩ Metric.closedBall 0 r := by
    ext p; simp [disc]
  rw [h]
  exact W.convex.inter (convex_closedBall 0 r)

lemma starConvex_disc (W : Submodule ℝ V) {r : ℝ} (hr : 0 ≤ r) : StarConvex ℝ 0 (disc W r) :=
  (convex_disc W r).starConvex ⟨W.zero_mem, by simpa using hr⟩

lemma disc_subset (W : Submodule ℝ V) (r : ℝ) : disc W r ⊆ Metric.closedBall 0 r :=
  fun _ hp => mem_closedBall_zero_iff.2 hp.2

lemma volume_disc [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {W : Submodule ℝ V} (hW : W ≠ ⊤) (r : ℝ) : volume (disc W r) = 0 :=
  measure_mono_null (fun _ hp => hp.1) (Measure.addHaar_submodule volume W hW)

lemma span_pair_ne_top (h3 : 3 ≤ Module.finrank ℝ V) (x y : V) :
    Submodule.span ℝ {x, y} ≠ ⊤ := by
  classical
  intro h
  have h1 := finrank_span_finset_le_card (R := ℝ) ({x, y} : Finset V)
  rw [Finset.coe_pair, Set.finrank, h, finrank_top] at h1
  have h2 : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
  omega

lemma mem_needles_of_convex {C : Set V} (hC : Convex ℝ C) {a e : V} (he : ‖e‖ = 1)
    (h1 : a ∈ C) (h2 : a + e ∈ C) : (a, e) ∈ Needles C :=
  ⟨he, hC.segment_subset h1 h2⟩

/-- Sliding a needle parallel to itself inside a convex set. -/
lemma joinedIn_translate {C : Set V} (hC : Convex ℝ C) {a a' e : V} (he : ‖e‖ = 1)
    (h1 : a ∈ C) (h2 : a + e ∈ C) (h1' : a' ∈ C) (h2' : a' + e ∈ C) :
    JoinedIn (Needles C) (a, e) (a', e) := by
  refine JoinedIn.ofLine (f := fun t : ℝ => (a + t • (a' - a), e)) (by fun_prop) (by simp)
    (by simp) ?_
  rintro _ ⟨t, ht, rfl⟩
  refine mem_needles_of_convex hC he (hC.add_smul_sub_mem h1 h1' ht) ?_
  have h := hC.add_smul_sub_mem h2 h2' ht
  have e1 : a + e + t • (a' + e - (a + e)) = a + t • (a' - a) + e := by
    rw [add_sub_add_right_eq_sub]; abel
  rwa [e1] at h

/-- Turning a needle by a right angle about the origin, inside a plane. The needle at time `t`
is the segment from `c • ν` to `(c + 1) • ν`. -/
lemma joinedIn_rotate {W : Submodule ℝ V} {c r : ℝ} (hc : ∀ s ∈ Icc (0 : ℝ) 1, |c + s| ≤ r)
    {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : inner ℝ x y = 0) (hxW : x ∈ W)
    (hyW : y ∈ W) : JoinedIn (Needles (disc W r)) (c • x, x) (c • y, y) := by
  let ν : ℝ → V := fun t => Real.cos (Real.pi / 2 * t) • x + Real.sin (Real.pi / 2 * t) • y
  have hν : Continuous ν := by fun_prop
  have hν0 : ν 0 = x := by simp [ν]
  have hν1 : ν 1 = y := by simp [ν]
  have hνn : ∀ t, ‖ν t‖ = 1 := by
    intro t
    have h : ‖ν t‖ ^ 2 = 1 := by
      simp only [ν]
      rw [norm_add_sq_real, norm_smul, norm_smul, hx, hy, inner_smul_left, inner_smul_right, hxy]
      simp only [Real.norm_eq_abs, mul_one, sq_abs, mul_zero, add_zero]
      exact Real.cos_sq_add_sin_sq _
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have hνW : ∀ t, ν t ∈ W := fun t => W.add_mem (W.smul_mem _ hxW) (W.smul_mem _ hyW)
  refine JoinedIn.ofLine (f := fun t : ℝ => (c • ν t, ν t)) (by fun_prop) (by simp [hν0])
    (by simp [hν1]) ?_
  rintro _ ⟨t, -, rfl⟩
  refine ⟨hνn t, ?_⟩
  rw [segment_eq_image']
  rintro _ ⟨s, hs, rfl⟩
  have e1 : c • ν t + s • (c • ν t + ν t - c • ν t) = (c + s) • ν t := by
    rw [add_sub_cancel_left, add_smul]
  simp only [e1]
  refine ⟨W.smul_mem _ (hνW t), ?_⟩
  rw [norm_smul, hνn, mul_one, Real.norm_eq_abs]
  exact hc s hs

/-- Moving a joined pair of needles by a linear isometry. -/
lemma joinedIn_symm_image {F : Set V} (ρ : V ≃ₗᵢ[ℝ] V) {p q : V × V}
    (h : JoinedIn (Needles F) p q) :
    JoinedIn (Needles (ρ ⁻¹' F)) (ρ.symm p.1, ρ.symm p.2) (ρ.symm q.1, ρ.symm q.2) := by
  obtain ⟨γ, hγ⟩ := h
  have hc : Continuous fun x : V × V => (ρ.symm x.1, ρ.symm x.2) :=
    (ρ.symm.continuous.comp continuous_fst).prodMk (ρ.symm.continuous.comp continuous_snd)
  refine ⟨γ.map hc, fun s => ?_⟩
  obtain ⟨h1, h2⟩ := hγ s
  change (ρ.symm (γ s).1, ρ.symm (γ s).2) ∈ Needles (ρ ⁻¹' F)
  refine ⟨by rw [← h1]; exact ρ.symm.norm_map _, fun x hx => h2 ?_⟩
  rw [segment_eq_image'] at hx ⊢
  obtain ⟨θ, hθ, rfl⟩ := hx
  exact ⟨θ, hθ, by simp⟩

variable [FiniteDimensional ℝ V]

lemma exists_orth_unit (h3 : 3 ≤ Module.finrank ℝ V) (x y : V) :
    ∃ m : V, ‖m‖ = 1 ∧ inner ℝ x m = 0 ∧ inner ℝ m y = 0 := by
  have h : (Submodule.span ℝ {x, y})ᗮ ≠ ⊥ := by
    rw [Ne, Submodule.orthogonal_eq_bot_iff]
    exact span_pair_ne_top h3 x y
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  rw [Submodule.mem_orthogonal] at hm
  have hx := hm x (Submodule.subset_span (by simp))
  have hy := hm y (Submodule.subset_span (by simp))
  refine ⟨‖m‖⁻¹ • m, norm_smul_inv_norm hm0, ?_, ?_⟩
  · rw [inner_smul_right, hx, mul_zero]
  · rw [inner_smul_left, real_inner_comm, hy, mul_zero]

variable [MeasurableSpace V] [BorelSpace V]

/-- Any two needles in the same position relative to the origin are joined inside two discs. -/
lemma exists_connector (h3 : 3 ≤ Module.finrank ℝ V) {c r : ℝ}
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, |c + s| ≤ r) {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ Z : Set V, volume Z = 0 ∧ StarConvex ℝ 0 Z ∧ Z ⊆ Metric.closedBall 0 r ∧
      JoinedIn (Needles Z) (c • x, x) (c • y, y) := by
  have hr : 0 ≤ r := (abs_nonneg _).trans (hc 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨m, hm, hxm, hmy⟩ := exists_orth_unit h3 x y
  refine ⟨disc (Submodule.span ℝ {x, m}) r ∪ disc (Submodule.span ℝ {m, y}) r,
    measure_union_null (volume_disc (span_pair_ne_top h3 _ _) r)
      (volume_disc (span_pair_ne_top h3 _ _) r),
    (starConvex_disc _ hr).union (starConvex_disc _ hr),
    union_subset (disc_subset _ _) (disc_subset _ _), ?_⟩
  have h1 := joinedIn_rotate (W := Submodule.span ℝ {x, m}) hc hx hm hxm
    (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  have h2 := joinedIn_rotate (W := Submodule.span ℝ {m, y}) hc hm hy hmy
    (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  exact (h1.mono (Needles.mono subset_union_left)).trans
    (h2.mono (Needles.mono subset_union_right))

/-- A centred needle is joined to any other needle at no cost in volume. -/
lemma exists_link (h3 : 3 ≤ Module.finrank ℝ V) {r : ℝ} (hr : 1 / 2 ≤ r) {z e a : V}
    (hz : ‖z‖ = 1) (he : ‖e‖ = 1) (ha : ‖a‖ ≤ r) (hae : ‖a + e‖ ≤ r) :
    ∃ Z : Set V, volume Z = 0 ∧ StarConvex ℝ 0 Z ∧ Z ⊆ Metric.closedBall 0 r ∧
      JoinedIn (Needles Z) ((-(1 / 2) : ℝ) • z, z) (a, e) := by
  have hc : ∀ s ∈ Icc (0 : ℝ) 1, |(-(1 / 2) : ℝ) + s| ≤ r := fun s hs =>
    (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩ : |(-(1 / 2) : ℝ) + s| ≤ 1 / 2).trans hr
  obtain ⟨Z, hZ0, hZs, hZb, hZj⟩ := exists_connector h3 hc hz he
  set W : Submodule ℝ V := Submodule.span ℝ {a, e} with hW
  have haW : a ∈ W := Submodule.subset_span (by simp)
  have heW : e ∈ W := Submodule.subset_span (by simp)
  have h1 : (-(1 / 2) : ℝ) • e ∈ disc W r := ⟨W.smul_mem _ heW, by
    rw [norm_smul, he, mul_one]; norm_num; linarith⟩
  have h2 : (-(1 / 2) : ℝ) • e + e ∈ disc W r := by
    have e1 : (-(1 / 2) : ℝ) • e + e = (1 / 2 : ℝ) • e := by
      nth_rewrite 2 [← one_smul ℝ e]
      rw [← add_smul]; norm_num
    rw [e1]
    exact ⟨W.smul_mem _ heW, by rw [norm_smul, he, mul_one]; norm_num; linarith⟩
  have hj := joinedIn_translate (convex_disc W r) he h1 h2 ⟨haW, ha⟩ ⟨W.add_mem haW heW, hae⟩
  refine ⟨Z ∪ disc W r, measure_union_null hZ0 (volume_disc (span_pair_ne_top h3 _ _) r),
    hZs.union (starConvex_disc _ (by linarith)), union_subset hZb (disc_subset _ _), ?_⟩
  exact (hZj.mono (Needles.mono subset_union_left)).trans
    (hj.mono (Needles.mono subset_union_right))

end Discs

/-! ### Sweeping a whole cap of directions in one continuous motion -/

section Caps

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A space-filling curve in a ball. -/
lemma exists_curve_fills_closedBall (x : V) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ψ : ℝ → V, Continuous ψ ∧ (∀ t, ψ t ∈ Metric.closedBall x ρ) ∧
      ∀ p ∈ Metric.closedBall x ρ, ∃ t ∈ Icc (0 : ℝ) 1, ψ t = p := by
  have : CompactSpace (Metric.closedBall x ρ) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall x ρ)
  have : Nonempty (Metric.closedBall x ρ) := ⟨⟨x, Metric.mem_closedBall_self hρ.le⟩⟩
  obtain ⟨f, hf, hfs⟩ := exists_nat_bool_continuous_surjective_of_compact (Metric.closedBall x ρ)
  have := Metric.instTietzeExtensionClosedBall ℝ x hρ
  let g : C(cantorSet, Metric.closedBall x ρ) :=
    ⟨fun p => f (cantorSetHomeomorphNatToBool p), hf.comp cantorSetHomeomorphNatToBool.continuous⟩
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq isClosed_cantorSet g
  refine ⟨fun t => (G t : V), continuous_subtypeVal.comp G.continuous, fun t => (G t).2, ?_⟩
  intro p hp
  obtain ⟨ω, hω⟩ := hfs ⟨p, hp⟩
  obtain ⟨q, hq⟩ := cantorSetHomeomorphNatToBool.surjective ω
  refine ⟨q, cantorSet_subset_unitInterval q.2, ?_⟩
  have h : G q = g q := congrArg (fun k => k q) hG
  have h' : g q = ⟨p, hp⟩ := by
    change f (cantorSetHomeomorphNatToBool q) = _
    rw [hq, hω]
  change ((G q : Metric.closedBall x ρ) : V) = p
  rw [h, h']

/-- If a needle at `a` may point in every direction close to `e`, then one continuous motion runs
through a whole neighbourhood of `e`. -/
lemma exists_cap_motion {K : Set V} {a e : V} (he : ‖e‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ e', ‖e'‖ = 1 → ‖e' - e‖ ≤ δ → (a, e') ∈ Needles K) :
    ∃ ρ > 0, ∃ Γ : ℝ → V × V, Continuous Γ ∧ (∀ t, Γ t ∈ Needles K) ∧
      ∀ u, ‖u‖ = 1 → ‖u - e‖ ≤ ρ → ∃ t ∈ Icc (0 : ℝ) 1, Γ t = (a, u) := by
  set ρ : ℝ := min (δ / 2) (1 / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hρ1 : ρ ≤ δ / 2 := min_le_left _ _
  have hρ2 : ρ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨ψ, hψ, hψb, hψs⟩ := exists_curve_fills_closedBall e hρ0
  have hd : ∀ t, ‖ψ t - e‖ ≤ ρ := fun t => by
    have := hψb t
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  have hn : ∀ t, |1 - ‖ψ t‖| ≤ ρ := fun t => by
    have h1 := abs_norm_sub_norm_le e (ψ t)
    rw [he, norm_sub_rev] at h1
    exact h1.trans (hd t)
  have hpos : ∀ t, 0 < ‖ψ t‖ := fun t => by linarith [(abs_le.1 (hn t)).2]
  refine ⟨ρ, hρ0, fun t => (a, ‖ψ t‖⁻¹ • ψ t), ?_, fun t => h _ ?_ ?_, fun u hu hue => ?_⟩
  · exact continuous_const.prodMk ((hψ.norm.inv₀ fun t => (hpos t).ne').smul hψ)
  · exact norm_smul_inv_norm (norm_pos_iff.1 (hpos t))
  · have h1 : ‖‖ψ t‖⁻¹ • ψ t - ψ t‖ = |1 - ‖ψ t‖| := by
      have e1 : ‖ψ t‖⁻¹ • ψ t - ψ t = (‖ψ t‖⁻¹ - 1) • ψ t := by rw [sub_smul, one_smul]
      rw [e1, norm_smul, Real.norm_eq_abs, ← abs_of_pos (hpos t), ← abs_mul, abs_of_pos (hpos t),
        sub_mul, one_mul, inv_mul_cancel₀ (hpos t).ne']
    calc ‖‖ψ t‖⁻¹ • ψ t - e‖ = ‖(‖ψ t‖⁻¹ • ψ t - ψ t) + (ψ t - e)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖‖ψ t‖⁻¹ • ψ t - ψ t‖ + ‖ψ t - e‖ := norm_add_le _ _
      _ ≤ ρ + ρ := add_le_add (h1 ▸ hn t) (hd t)
      _ ≤ δ := by linarith
  · obtain ⟨t, ht, hψt⟩ := hψs u (by rwa [Metric.mem_closedBall, dist_eq_norm])
    refine ⟨t, ht, ?_⟩
    simp only [hψt, hu, inv_one, one_smul]

end Caps

/-- Finitely many motions that can be reached from `b` fit into one closed motion from `b`. -/
lemma exists_loop {X : Type*} [TopologicalSpace X] {P : Set X} {b : X} (hb : b ∈ P)
    {ι : Type*} (t : Finset ι) (Γ : ι → ℝ → X) (hc : ∀ i, Continuous (Γ i))
    (hP : ∀ i ∈ t, ∀ s, Γ i s ∈ P) (hj : ∀ i ∈ t, JoinedIn P b (Γ i 0)) :
    ∃ γ : Path b b, (∀ s, γ s ∈ P) ∧ ∀ i ∈ t, ∀ s ∈ Icc (0 : ℝ) 1, Γ i s ∈ range γ := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨Path.refl b, fun _ => hb, by simp⟩
  | insert i t hi ih =>
    obtain ⟨γ, hγ, hγr⟩ := ih (fun j hj' => hP j (Finset.mem_insert_of_mem hj'))
      (fun j hj' => hj j (Finset.mem_insert_of_mem hj'))
    obtain ⟨δ, hδ⟩ := hj i (Finset.mem_insert_self i t)
    let q : Path (Γ i 0) (Γ i 1) := Path.ofLine (hc i).continuousOn rfl rfl
    have hq : ∀ s, q s ∈ P := fun s => hP i (Finset.mem_insert_self i t) s
    let p : Path b (Γ i 1) := δ.trans q
    have hp : range p = range δ ∪ range q := Path.trans_range _ _
    have hr : range (γ.trans (p.trans p.symm)) = range γ ∪ (range δ ∪ range q) := by
      rw [Path.trans_range, Path.trans_range, Path.symm_range, union_self, hp]
    refine ⟨γ.trans (p.trans p.symm), fun s => ?_, fun j hj' s hs => ?_⟩
    · have hs : (γ.trans (p.trans p.symm)) s ∈ range (γ.trans (p.trans p.symm)) := ⟨s, rfl⟩
      rw [hr] at hs
      rcases hs with ⟨s', h⟩ | ⟨s', h⟩ | ⟨s', h⟩
      · rw [← h]; exact hγ s'
      · rw [← h]; exact hδ s'
      · rw [← h]; exact hq s'
    · rw [hr]
      rcases Finset.mem_insert.1 hj' with rfl | hj''
      · exact Or.inr (Or.inr ⟨⟨s, hs⟩, rfl⟩)
      · exact Or.inl (hγr j hj'' s hs)

/-! ### Arbitrarily small volume for one continuous motion through all directions -/

section Small

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **One continuous motion through all directions, in as little volume as we like.**
In dimension at least three, for every `R > 1/2` and every `ε > 0` there is a set `E` inside the
ball of radius `R`, star-shaped about the centre and of volume less than `ε`, in which a unit
needle can move continuously, return to its starting position at time `1`, and point in every
direction at some time in between. -/
theorem exists_motion_small_volume (h3 : 3 ≤ Module.finrank ℝ V) {R : ℝ} (hR : 1 / 2 < R)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ E : Set V, E ⊆ Metric.closedBall 0 R ∧ volume E < ε ∧ StarConvex ℝ 0 E ∧
      ∃ Γ : ℝ → V × V, Continuous Γ ∧ Γ 0 = Γ 1 ∧ (∀ t, Γ t ∈ Needles E) ∧
        ∀ u : V, ‖u‖ = 1 → ∃ t ∈ Icc (0 : ℝ) 1, (Γ t).2 = u := by
  classical
  obtain ⟨r, hr1, hr2⟩ := exists_between hR
  obtain ⟨E₀, hE₀b, hE₀v, hE₀s, hE₀n⟩ := exists_null_starConvex_kakeya h3 hr1
  rw [starConvex_zero_iff] at hE₀s
  -- an open set of small volume around the null set
  obtain ⟨U₁, hEU₁, hU₁o, hU₁v⟩ := E₀.exists_isOpen_lt_of_lt ε (by rw [hE₀v]; exact hε)
  set U : Set V := U₁ ∩ Metric.ball 0 R with hU
  have hUo : IsOpen U := hU₁o.inter Metric.isOpen_ball
  have hEU : E₀ ⊆ U := fun p hp => ⟨hEU₁ hp, by
    have := mem_closedBall_zero_iff.1 (hE₀b hp)
    exact mem_ball_zero_iff.2 (this.trans_lt hr2)⟩
  -- its star-shaped kernel
  set K : Set V := {p | ∀ τ ∈ Icc (0 : ℝ) 1, τ • p ∈ U} with hK
  have hKU : K ⊆ U := fun p hp => by
    have := hp 1 ⟨zero_le_one, le_rfl⟩
    rwa [one_smul] at this
  have hKs : StarConvex ℝ 0 K := by
    rw [starConvex_zero_iff]
    intro p hp s hs0 hs1 τ hτ
    rw [smul_smul]
    exact hp _ ⟨mul_nonneg hτ.1 hs0, mul_le_one_aux hτ.2 hs0 hs1⟩
  -- a unit vector to start from
  obtain ⟨z, hz, -, -⟩ := exists_orth_unit h3 (0 : V) 0
  -- for each direction: a cap motion inside `K` and a link to the starting needle
  have hdata : ∀ e : Metric.sphere (0 : V) 1, ∃ ρ : ℝ, 0 < ρ ∧ ∃ Γ : ℝ → V × V, Continuous Γ ∧
      (∀ t, Γ t ∈ Needles K) ∧
      (∀ u : V, ‖u‖ = 1 → ‖u - (e : V)‖ ≤ ρ → ∃ t ∈ Icc (0 : ℝ) 1, (Γ t).2 = u) ∧
      ∃ Z : Set V, volume Z = 0 ∧ StarConvex ℝ 0 Z ∧ Z ⊆ Metric.closedBall 0 r ∧
        JoinedIn (Needles (K ∪ Z)) ((-(1 / 2) : ℝ) • z, z) (Γ 0) := by
    rintro ⟨e, he⟩
    have he1 : ‖e‖ = 1 := mem_sphere_zero_iff_norm.1 he
    obtain ⟨a, ha⟩ := hE₀n e he1
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, a + s • e ∈ E₀ := fun s hs =>
      Needles.add_smul_mem (q := (a, e)) ⟨he1, ha⟩ hs.1 hs.2
    -- the triangle over this needle is compact in `U`, so there is room around it
    have hcomp : IsCompact ((fun q : ℝ × ℝ => q.1 • (a + q.2 • e)) ''
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
      (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
    have hsub : ((fun q : ℝ × ℝ => q.1 • (a + q.2 • e)) ''
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ⊆ U := by
      rintro _ ⟨⟨τ, s⟩, ⟨hτ, hs⟩, rfl⟩
      exact hEU (hE₀s (hmem s hs) hτ.1 hτ.2)
    obtain ⟨δ, hδ, hδU⟩ := hcomp.exists_thickening_subset_open hUo hsub
    have hroom : ∀ e', ‖e'‖ = 1 → ‖e' - e‖ ≤ δ / 2 → (a, e') ∈ Needles K := by
      intro e' he' hee
      refine ⟨he', ?_⟩
      rw [segment_eq_image']
      rintro _ ⟨s, hs, rfl⟩ τ hτ
      refine hδU (Metric.mem_thickening_iff.2 ⟨τ • (a + s • e), ⟨(τ, s), ⟨hτ, hs⟩, rfl⟩, ?_⟩)
      have e1 : τ • (a + s • (a + e' - a)) - τ • (a + s • e) = (τ * s) • (e' - e) := by
        rw [add_sub_cancel_left, ← smul_sub, add_sub_add_left_eq_sub, ← smul_sub, smul_smul]
      simp only [dist_eq_norm, e1]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hτ.1 hs.1)]
      calc τ * s * ‖e' - e‖ ≤ 1 * (δ / 2) :=
            mul_le_mul (mul_le_one_aux hτ.2 hs.1 hs.2) hee (norm_nonneg _) zero_le_one
        _ < δ := by linarith
    obtain ⟨ρ, hρ, Γ, hΓc, hΓn, hΓs⟩ := exists_cap_motion he1 (half_pos hδ) hroom
    have hna : ‖a‖ ≤ r := by
      have := mem_closedBall_zero_iff.1 (hE₀b (hmem 0 ⟨le_rfl, zero_le_one⟩))
      rwa [zero_smul, add_zero] at this
    have hnae : ‖a + e‖ ≤ r := by
      have := mem_closedBall_zero_iff.1 (hE₀b (hmem 1 ⟨zero_le_one, le_rfl⟩))
      rwa [one_smul] at this
    obtain ⟨Z, hZ0, hZs, hZb, hZj⟩ := exists_link h3 hr1.le hz he1 hna hnae
    refine ⟨ρ, hρ, Γ, hΓc, hΓn, fun u hu hue => ?_, Z, hZ0, hZs, hZb, ?_⟩
    · obtain ⟨t, ht, htu⟩ := hΓs u hu hue
      exact ⟨t, ht, by rw [htu]⟩
    · obtain ⟨t₀, -, ht₀⟩ := hΓs e he1 (by rw [sub_self, norm_zero]; exact hρ.le)
      have hback : JoinedIn (Needles K) (Γ t₀) (Γ 0) := by
        refine JoinedIn.ofLine (f := fun t : ℝ => Γ ((1 - t) * t₀))
          (hΓc.comp (by fun_prop)).continuousOn (by simp) (by simp) ?_
        rintro _ ⟨t, -, rfl⟩
        exact hΓn _
      rw [ht₀] at hback
      exact (hZj.mono (Needles.mono subset_union_right)).trans
        (hback.mono (Needles.mono subset_union_left))
  choose ρ hρ Γ hΓc hΓn hΓs Z hZ0 hZs hZb hZj using hdata
  -- finitely many caps suffice
  obtain ⟨t, ht⟩ := (isCompact_sphere (0 : V) 1).elim_finite_subcover
    (fun e : Metric.sphere (0 : V) 1 => Metric.ball (e : V) (ρ e)) (fun _ => Metric.isOpen_ball)
    (fun e he => mem_iUnion.2 ⟨⟨e, he⟩, Metric.mem_ball_self (hρ _)⟩)
  set E : Set V := K ∪ ⋃ e ∈ t, Z e with hE
  have hKE : K ⊆ E := subset_union_left
  have hZE : ∀ e ∈ t, K ∪ Z e ⊆ E := fun e he =>
    union_subset_union_right _ (subset_biUnion_of_mem (u := fun e => Z e) he)
  obtain ⟨e₀, he₀, -⟩ := mem_iUnion₂.1 (ht (mem_sphere_zero_iff_norm.2 hz))
  have hb : ((-(1 / 2) : ℝ) • z, z) ∈ Needles E :=
    Needles.mono (hZE e₀ he₀) (hZj e₀).source_mem
  obtain ⟨γ, hγE, hγs⟩ := exists_loop hb t Γ hΓc
    (fun e _ s => Needles.mono hKE (hΓn e s))
    (fun e he => (hZj e).mono (Needles.mono (hZE e he)))
  refine ⟨E, ?_, ?_, ?_, γ.extend, γ.continuous_extend, by simp, ?_, ?_⟩
  · refine union_subset (fun p hp => ?_) (iUnion₂_subset fun e _ p hp => ?_)
    · exact Metric.ball_subset_closedBall (hKU hp).2
    · exact Metric.closedBall_subset_closedBall hr2.le (hZb e hp)
  · have hZ : volume (⋃ e ∈ t, Z e) = 0 :=
      (measure_biUnion_null_iff t.countable_toSet).2 fun e _ => hZ0 e
    calc volume E ≤ volume K + volume (⋃ e ∈ t, Z e) := measure_union_le _ _
      _ = volume K := by rw [hZ, add_zero]
      _ ≤ volume U₁ := measure_mono (hKU.trans inter_subset_left)
      _ < ε := hU₁v
  · exact hKs.union (starConvex_iUnion₂ fun e _ => hZs e)
  · intro s
    have hs : γ.extend s ∈ range γ := by rw [← γ.extend_range]; exact ⟨s, rfl⟩
    obtain ⟨s', hs'⟩ := hs
    rw [← hs']
    exact hγE s'
  · intro u hu
    obtain ⟨e, he, hue⟩ := mem_iUnion₂.1 (ht (mem_sphere_zero_iff_norm.2 hu))
    rw [Metric.mem_ball, dist_eq_norm] at hue
    obtain ⟨s, hs, hsu⟩ := hΓs e u hu hue.le
    obtain ⟨s', hs'⟩ := hγs e he s hs
    exact ⟨s', s'.2, by rw [γ.extend_apply s'.2, Subtype.coe_eta, hs', hsu]⟩

end Small

end StarKakeya
