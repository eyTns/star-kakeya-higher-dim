import StarKakeya.Series
import Mathlib.Analysis.Convex.Star
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# 보조정리 2: 기본 블록

기본 블록은 평면 조각을 모아 만든 부피 0의 별 모양 집합이다. 어떤 열린 원뿔에 속하는 방향마다 바늘이
들어 있고, 합동인 복사본을 유한 개 합치면 모든 방향의 바늘이 들어간다.
-/

open MeasureTheory Set Filter Topology

namespace StarKakeya

/-! ### The basic block -/

section Block

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The union of the plane pieces, before cutting to a ball. -/
def slab (κ U : ℝ) (v : Fin 3 → V) : Set V :=
  {p | inner ℝ (v 0) p ≠ 0 ∧ |inner ℝ (v 2) p| ≤ U * |inner ℝ (v 0) p| ∧
    ∃ ω, inner ℝ (v 1) p
      = digitSum (term κ U (inner ℝ (v 0) p) (inner ℝ (v 2) p)) ω}

/-- The basic block: the plane pieces inside the ball of radius `R`, together with the origin. -/
def block (κ U R : ℝ) (v : Fin 3 → V) : Set V := {p | ‖p‖ ≤ R ∧ (p = 0 ∨ p ∈ slab κ U v)}

/-- The open cone of directions that the block serves. -/
def goodCone (κ U : ℝ) (v : Fin 3 → V) : Set V :=
  {e | 0 < inner ℝ (v 2) e ∧ |inner ℝ (v 0) e| < inner ℝ (v 2) e / (2 * U) ∧
    inner ℝ (v 1) e < 0 ∧ -(κ * inner ℝ (v 2) e / 2) < inner ℝ (v 1) e}

lemma measurableSet_slab [MeasurableSpace V] [BorelSpace V] {κ : ℝ} (hκ : 0 ≤ κ) (U : ℝ)
    (v : Fin 3 → V) : MeasurableSet (slab κ U v) := by
  let Q : Set (V × (ℕ → Bool)) := {q | |inner ℝ (v 2) q.1| ≤ U * |inner ℝ (v 0) q.1| ∧
      inner ℝ (v 1) q.1 = digitSum (term κ U 1 0) q.2 * inner ℝ (v 0) q.1
        + digitSum (term κ U 0 1) q.2 * inner ℝ (v 2) q.1}
  have hQ : IsClosed Q := by
    have cA : Continuous fun q : V × (ℕ → Bool) => digitSum (term κ U 1 0) q.2 :=
      (continuous_digitSum (summable_term hκ U 1 0)).comp continuous_snd
    have cB : Continuous fun q : V × (ℕ → Bool) => digitSum (term κ U 0 1) q.2 :=
      (continuous_digitSum (summable_term hκ U 0 1)).comp continuous_snd
    have ci : ∀ i, Continuous fun q : V × (ℕ → Bool) => (inner ℝ (v i) q.1 : ℝ) := fun i =>
      continuous_const.inner continuous_fst
    exact (isClosed_le (ci 2).abs (continuous_const.mul (ci 0).abs)).inter
      (isClosed_eq (ci 1) ((cA.mul (ci 0)).add (cB.mul (ci 2))))
  have hopen : IsOpen {p : V | (inner ℝ (v 0) p : ℝ) ≠ 0} :=
    isOpen_ne_fun (continuous_const.inner continuous_id) continuous_const
  have e : slab κ U v = {p : V | (inner ℝ (v 0) p : ℝ) ≠ 0} ∩ Prod.fst '' Q := by
    ext p
    constructor
    · rintro ⟨h0, h2, ω, hω⟩
      rw [digitSum_term_eq hκ] at hω
      exact ⟨h0, (p, ω), ⟨h2, hω⟩, rfl⟩
    · rintro ⟨h0, ⟨q, ω⟩, ⟨h2, hω⟩, rfl⟩
      exact ⟨h0, h2, ω, by rw [digitSum_term_eq hκ]; exact hω⟩
  rw [e]
  exact hopen.measurableSet.inter (isClosedMap_fst_of_compactSpace _ hQ).measurableSet

lemma volume_slab [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {κ U : ℝ}
    (hκ : 0 ≤ κ) (hU : 0 < U) {v : Fin 3 → V} (hv : Orthonormal ℝ v) :
    volume (slab κ U v) = 0 := by
  have h01 : inner ℝ (v 0) (v 1) = 0 := hv.2 (by decide)
  have h21 : inner ℝ (v 2) (v 1) = 0 := hv.2 (by decide)
  have h11 : inner ℝ (v 1) (v 1) = 1 := by
    rw [real_inner_self_eq_norm_sq, hv.1 1, one_pow]
  have h : ∀ᵐ p ∂(volume : Measure V), p ∈ (slab κ U v)ᶜ := by
    refine ae_mem_of_ae_add_linearMap_mem (LinearMap.toSpanSingleton ℝ V (v 1))
      (volume : Measure ℝ) volume (measurableSet_slab hκ U v).compl (fun y => ?_)
    rw [ae_iff]
    by_cases hx : inner ℝ (v 0) y ≠ 0 ∧ |inner ℝ (v 2) y| ≤ U * |inner ℝ (v 0) y|
    · refine measure_mono_null (t := (fun t => inner ℝ (v 1) y + t) ⁻¹'
        range (digitSum (term κ U (inner ℝ (v 0) y) (inner ℝ (v 2) y)))) ?_ ?_
      · intro t ht
        simp only [mem_ofPred_eq, mem_compl_iff, not_not, LinearMap.toSpanSingleton_apply] at ht
        obtain ⟨-, -, ω, hω⟩ := ht
        simp only [inner_add_right, inner_smul_right, h01, h21, h11, mul_zero, add_zero,
          mul_one] at hω
        exact ⟨ω, hω.symm⟩
      · rw [measure_preimage_add]
        exact volume_range_term hκ hU hx.1 hx.2
    · refine measure_mono_null (t := ∅) ?_ measure_empty
      intro t ht
      simp only [mem_ofPred_eq, mem_compl_iff, not_not, LinearMap.toSpanSingleton_apply] at ht
      obtain ⟨h0, h2, -⟩ := ht
      simp only [inner_add_right, inner_smul_right, h01, h21, mul_zero, add_zero] at h0 h2
      exact hx ⟨h0, h2⟩
  rw [ae_iff] at h
  simpa using h

lemma volume_block [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {κ U : ℝ}
    (hκ : 0 ≤ κ) (hU : 0 < U) (R : ℝ) {v : Fin 3 → V} (hv : Orthonormal ℝ v) :
    volume (block κ U R v) = 0 := by
  have : Nontrivial V := ⟨v 0, 0, hv.ne_zero 0⟩
  refine measure_mono_null (t := {0} ∪ slab κ U v) (fun p hp => hp.2) ?_
  exact measure_union_null (measure_singleton 0) (volume_slab hκ hU hv)

lemma starConvex_block {κ : ℝ} (hκ : 0 ≤ κ) (U R : ℝ) (v : Fin 3 → V) :
    StarConvex ℝ 0 (block κ U R v) := by
  rw [starConvex_zero_iff]
  rintro p ⟨hpR, hp⟩ a ha0 ha1
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0]
    exact (mul_le_of_le_one_left (norm_nonneg p) ha1).trans hpR
  · rcases hp with rfl | ⟨h0, h2, ω, hω⟩
    · exact Or.inl (smul_zero a)
    · rcases ha0.eq_or_lt with rfl | ha
      · exact Or.inl (zero_smul ℝ p)
      · refine Or.inr ⟨?_, ?_, ω, ?_⟩
        · rw [inner_smul_right]
          exact mul_ne_zero ha.ne' h0
        · rw [inner_smul_right, inner_smul_right, abs_mul, abs_mul, abs_of_pos ha]
          nlinarith [mul_le_mul_of_nonneg_left h2 ha.le]
        · rw [digitSum_term_eq hκ] at hω ⊢
          rw [inner_smul_right, inner_smul_right, inner_smul_right, hω]
          ring

/-- Every direction close to the third axis has a unit segment in the block. -/
lemma exists_needle {κ U R : ℝ} (hκ : 0 < κ) (hU : 0 < U) (hR : 1 / 2 + (1 / U + κ * C₀) ≤ R)
    {v : Fin 3 → V} (hv : Orthonormal ℝ v) {e : V} (he : ‖e‖ = 1)
    (h2 : 0 < inner ℝ (v 2) e) (h0 : |inner ℝ (v 0) e| ≤ inner ℝ (v 2) e / (2 * U))
    (h1 : inner ℝ (v 1) e ≤ 0) (h1' : -(κ * inner ℝ (v 2) e / 2) ≤ inner ℝ (v 1) e) :
    ∃ a, segment ℝ a (a + e) ⊆ block κ U R v := by
  obtain ⟨ω, hω⟩ := exists_digitSum_term_eq hκ hU h2 h0 h1 h1'
  set A : ℝ := digitSum (term κ U 1 0) ω with hA
  have h00 : inner ℝ (v 0) (v 0) = 1 := by rw [real_inner_self_eq_norm_sq, hv.1 0, one_pow]
  have h11 : inner ℝ (v 1) (v 1) = 1 := by rw [real_inner_self_eq_norm_sq, hv.1 1, one_pow]
  have h01 : inner ℝ (v 0) (v 1) = 0 := hv.2 (by decide)
  have h10 : inner ℝ (v 1) (v 0) = 0 := hv.2 (by decide)
  have h20 : inner ℝ (v 2) (v 0) = 0 := hv.2 (by decide)
  have h21 : inner ℝ (v 2) (v 1) = 0 := hv.2 (by decide)
  have he2 : inner ℝ (v 2) e ≤ 1 := by
    have := real_inner_le_norm (v 2) e
    rwa [hv.1 2, he, one_mul] at this
  set g : V := (1 / U) • (v 0 + A • v 1) with hg
  have hgn : ‖g‖ ≤ 1 / U + κ * C₀ := by
    have hA' : |A| ≤ U * (κ * C₀) := abs_slope_le hκ.le hU.le ω
    calc ‖g‖ = 1 / U * ‖v 0 + A • v 1‖ := by
          rw [hg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      _ ≤ 1 / U * (‖v 0‖ + ‖A • v 1‖) := by gcongr; exact norm_add_le _ _
      _ = 1 / U * (1 + |A|) := by rw [norm_smul, hv.1 0, hv.1 1, Real.norm_eq_abs, mul_one]
      _ ≤ 1 / U * (1 + U * (κ * C₀)) := by gcongr
      _ = 1 / U + κ * C₀ := by field_simp
  refine ⟨g - (1 / 2 : ℝ) • e, ?_⟩
  rw [segment_eq_image']
  rintro _ ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
  set s : ℝ := θ - 1 / 2 with hs
  have hs' : |s| ≤ 1 / 2 := abs_le.2 ⟨by rw [hs]; linarith, by rw [hs]; linarith⟩
  have hp : g - (1 / 2 : ℝ) • e + θ • (g - (1 / 2 : ℝ) • e + e - (g - (1 / 2 : ℝ) • e))
      = g + s • e := by
    rw [hs, sub_smul, add_sub_cancel_left]
    abel
  simp only [hp]
  have p0 : inner ℝ (v 0) (g + s • e) = 1 / U + s * inner ℝ (v 0) e := by
    simp only [hg, inner_add_right, inner_smul_right, h00, h01]; ring
  have p1 : inner ℝ (v 1) (g + s • e) = A / U + s * inner ℝ (v 1) e := by
    simp only [hg, inner_add_right, inner_smul_right, h10, h11]; ring
  have p2 : inner ℝ (v 2) (g + s • e) = s * inner ℝ (v 2) e := by
    simp only [hg, inner_add_right, inner_smul_right, h20, h21]; ring
  have hsmall : |s * inner ℝ (v 0) e| ≤ 1 / (4 * U) := by
    rw [abs_mul]
    calc |s| * |inner ℝ (v 0) e| ≤ (1 / 2) * (inner ℝ (v 2) e / (2 * U)) := by gcongr
      _ ≤ (1 / 2) * (1 / (2 * U)) := by gcongr
      _ = 1 / (4 * U) := by field_simp; norm_num
  have hpos : 3 / (4 * U) ≤ 1 / U + s * inner ℝ (v 0) e := by
    have h34 : 3 / (4 * U) = 1 / U - 1 / (4 * U) := by field_simp; norm_num
    linarith [(abs_le.1 hsmall).1]
  have hpos' : 0 < 1 / U + s * inner ℝ (v 0) e := lt_of_lt_of_le (by positivity) hpos
  refine ⟨?_, Or.inr ⟨?_, ?_, ω, ?_⟩⟩
  · calc ‖g + s • e‖ ≤ ‖g‖ + ‖s • e‖ := norm_add_le _ _
      _ = ‖g‖ + |s| := by rw [norm_smul s e, he, mul_one, Real.norm_eq_abs]
      _ ≤ R := by linarith
  · rw [p0]; exact hpos'.ne'
  · rw [p0, p2, abs_of_pos hpos', abs_mul, abs_of_pos h2]
    calc |s| * inner ℝ (v 2) e ≤ (1 / 2) * 1 := by gcongr
      _ ≤ U * (3 / (4 * U)) := by
          have : U * (3 / (4 * U)) = 3 / 4 := by field_simp
          rw [this]; norm_num
      _ ≤ U * (1 / U + s * inner ℝ (v 0) e) := by gcongr
  · rw [digitSum_term_eq hκ.le] at hω ⊢
    rw [p0, p1, p2, ← hω]
    ring

end Block

/-! ### Covering all directions by finitely many isometric copies -/

section Isometries

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Finitely many isometries bring every direction into a given nonempty open set of directions. -/
lemma exists_finset_isometries_into {O : Set V} (hO : IsOpen O) {w : V} (hw1 : ‖w‖ = 1)
    (hwO : w ∈ O) :
    ∃ t : Finset (V ≃ₗᵢ[ℝ] V), ∀ e : V, ‖e‖ = 1 → ∃ ρ ∈ t, ρ e ∈ O := by
  classical
  let ρ : V → V ≃ₗᵢ[ℝ] V := fun e => (ℝ ∙ (e - w))ᗮ.reflection
  have hρ : ∀ e, ‖e‖ = 1 → ρ e e = w := fun e he => Submodule.reflection_sub (he.trans hw1.symm)
  obtain ⟨t, ht⟩ := (isCompact_sphere (0 : V) 1).elim_finite_subcover
    (fun e : Metric.sphere (0 : V) 1 => ρ e ⁻¹' O)
    (fun e => hO.preimage (ρ e).continuous) (fun e he => by
      refine mem_iUnion.2 ⟨⟨e, he⟩, ?_⟩
      change ρ e e ∈ O
      rw [hρ e (mem_sphere_zero_iff_norm.1 he)]
      exact hwO)
  refine ⟨t.image fun e : Metric.sphere (0 : V) 1 => ρ (e : V), fun e he => ?_⟩
  obtain ⟨i, hi, hiO⟩ := mem_iUnion₂.1 (ht (mem_sphere_zero_iff_norm.2 he))
  exact ⟨ρ i, Finset.mem_image.2 ⟨i, hi, rfl⟩, hiO⟩

omit [FiniteDimensional ℝ V] in
/-- The open cone of directions served by the block. -/
lemma isOpen_goodCone (κ U : ℝ) (v : Fin 3 → V) : IsOpen (goodCone κ U v) := by
  have ci : ∀ i, Continuous fun e : V => (inner ℝ (v i) e : ℝ) := fun i =>
    continuous_const.inner continuous_id
  have o1 : IsOpen {e : V | 0 < (inner ℝ (v 2) e : ℝ)} := isOpen_lt continuous_const (ci 2)
  have o2 : IsOpen {e : V | |(inner ℝ (v 0) e : ℝ)| < inner ℝ (v 2) e / (2 * U)} :=
    isOpen_lt (ci 0).abs ((ci 2).div_const _)
  have o3 : IsOpen {e : V | (inner ℝ (v 1) e : ℝ) < 0} := isOpen_lt (ci 1) continuous_const
  have o4 : IsOpen {e : V | -(κ * (inner ℝ (v 2) e : ℝ) / 2) < inner ℝ (v 1) e} :=
    isOpen_lt (by fun_prop) (ci 1)
  exact o1.inter (o2.inter (o3.inter o4))

omit [FiniteDimensional ℝ V] in
/-- The cone contains a unit vector of the span of `v`. -/
lemma exists_unit_mem_goodCone {κ U : ℝ} (hκ : 0 < κ) (hU : 0 < U) {v : Fin 3 → V}
    (hv : Orthonormal ℝ v) :
    ∃ w : V, ‖w‖ = 1 ∧ w ∈ goodCone κ U v ∧ w ∈ Submodule.span ℝ (range v) := by
  have h12 : inner ℝ (v 1) (v 2) = 0 := hv.2 (by decide)
  have h02 : inner ℝ (v 0) (v 2) = 0 := hv.2 (by decide)
  have h01 : inner ℝ (v 0) (v 1) = 0 := hv.2 (by decide)
  have h21 : inner ℝ (v 2) (v 1) = 0 := hv.2 (by decide)
  have h11 : inner ℝ (v 1) (v 1) = 1 := by rw [real_inner_self_eq_norm_sq, hv.1 1, one_pow]
  have h22 : inner ℝ (v 2) (v 2) = 1 := by rw [real_inner_self_eq_norm_sq, hv.1 2, one_pow]
  let q : V := v 2 - (κ / 4) • v 1
  have q2 : inner ℝ (v 2) q = 1 := by
    simp only [q, inner_sub_right, inner_smul_right, h22, h21]; ring
  have q1 : inner ℝ (v 1) q = -(κ / 4) := by
    simp only [q, inner_sub_right, inner_smul_right, h12, h11]; ring
  have q0 : inner ℝ (v 0) q = 0 := by
    simp only [q, inner_sub_right, inner_smul_right, h02, h01]; ring
  have hq : q ≠ 0 := by
    intro h
    rw [h, inner_zero_right] at q2
    exact zero_ne_one q2
  have hn : 0 < ‖q‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hq)
  refine ⟨‖q‖⁻¹ • q, norm_smul_inv_norm hq, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [inner_smul_right, q2, mul_one]; exact hn
  · rw [inner_smul_right, inner_smul_right, q2, q0, mul_zero, abs_zero]; positivity
  · rw [inner_smul_right, q1]; nlinarith
  · rw [inner_smul_right, inner_smul_right, q2, q1]; nlinarith
  · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨2, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))

/-- Finitely many isometries bring every direction into the good range of the block. -/
lemma exists_finset_isometries {κ U : ℝ} (hκ : 0 < κ) (hU : 0 < U) {v : Fin 3 → V}
    (hv : Orthonormal ℝ v) :
    ∃ t : Finset (V ≃ₗᵢ[ℝ] V), ∀ e : V, ‖e‖ = 1 → ∃ ρ ∈ t, 0 < inner ℝ (v 2) (ρ e) ∧
      |inner ℝ (v 0) (ρ e)| ≤ inner ℝ (v 2) (ρ e) / (2 * U) ∧ inner ℝ (v 1) (ρ e) ≤ 0 ∧
      -(κ * inner ℝ (v 2) (ρ e) / 2) ≤ inner ℝ (v 1) (ρ e) := by
  obtain ⟨w, hw1, hwO, -⟩ := exists_unit_mem_goodCone hκ hU hv
  obtain ⟨t, ht⟩ := exists_finset_isometries_into (isOpen_goodCone κ U v) hw1 hwO
  refine ⟨t, fun e he => ?_⟩
  obtain ⟨ρ, hρ, h2, h0, h1, h1'⟩ := ht e he
  exact ⟨ρ, hρ, h2, h0.le, h1.le, h1'.le⟩

end Isometries

/-! ### First theorem: a null set that contains a needle in every direction -/

section Main

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Null star-shaped Kakeya sets in dimension at least three.**  For every `R > 1/2` there is a
set of measure zero inside the ball of radius `R`, star-shaped about its centre, that contains a
unit segment in every direction. -/
theorem exists_null_starConvex_kakeya (h3 : 3 ≤ Module.finrank ℝ V) {R : ℝ} (hR : 1 / 2 < R) :
    ∃ E : Set V, E ⊆ Metric.closedBall 0 R ∧ volume E = 0 ∧ StarConvex ℝ 0 E ∧
      ∀ e : V, ‖e‖ = 1 → ∃ a, segment ℝ a (a + e) ⊆ E := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → V, Orthonormal ℝ v :=
    ⟨(stdOrthonormalBasis ℝ V) ∘ Fin.castLE h3,
      (stdOrthonormalBasis ℝ V).orthonormal.comp _ (Fin.castLE_injective h3)⟩
  -- the parameters
  have hC := C₀_nonneg
  have hδ : 0 < R - 1 / 2 := by linarith
  obtain ⟨U, hU, hU2⟩ : ∃ U : ℝ, 0 < U ∧ 1 / U = (R - 1 / 2) / 2 :=
    ⟨2 / (R - 1 / 2), by positivity, by rw [one_div_div]⟩
  obtain ⟨κ, hκ, hκ2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * C₀ ≤ (R - 1 / 2) / 2 := by
    refine ⟨(R - 1 / 2) / 2 / (C₀ + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hpar : 1 / 2 + (1 / U + κ * C₀) ≤ R := by rw [hU2]; linarith
  obtain ⟨t, ht⟩ := exists_finset_isometries hκ hU hv
  refine ⟨⋃ ρ ∈ t, ρ ⁻¹' block κ U R v, ?_, ?_, ?_, ?_⟩
  · refine iUnion₂_subset fun ρ _ p hp => ?_
    rw [mem_closedBall_zero_iff, ← ρ.norm_map p]
    exact hp.1
  · refine (measure_biUnion_null_iff t.countable_toSet).2 fun ρ _ => ?_
    exact ρ.measurePreserving.quasiMeasurePreserving.preimage_null (volume_block hκ.le hU R hv)
  · refine starConvex_iUnion₂ fun ρ _ => ?_
    have hs := starConvex_block hκ.le U R v
    rw [starConvex_zero_iff] at hs ⊢
    intro p hp a ha0 ha1
    change ρ (a • p) ∈ block κ U R v
    rw [map_smul]
    exact hs hp ha0 ha1
  · intro e he
    obtain ⟨ρ, hρt, g2, g0, g1, g1'⟩ := ht e he
    obtain ⟨a, ha⟩ := exists_needle hκ hU hpar hv (e := ρ e) (by rw [ρ.norm_map, he])
      g2 g0 g1 g1'
    refine ⟨ρ.symm a, fun p hp => mem_iUnion₂.2 ⟨ρ, hρt, ha ?_⟩⟩
    rw [segment_eq_image'] at hp ⊢
    obtain ⟨θ, hθ, rfl⟩ := hp
    exact ⟨θ, hθ, by simp⟩

/-- The concrete statement in `ℝⁿ`, `n ≥ 3`. -/
theorem exists_null_starConvex_kakeya_euclidean {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 1 / 2 < R) :
    ∃ E : Set (EuclideanSpace ℝ (Fin n)), E ⊆ Metric.closedBall 0 R ∧ volume E = 0 ∧
      StarConvex ℝ 0 E ∧ ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
        ∃ a, segment ℝ a (a + e) ⊆ E :=
  exists_null_starConvex_kakeya (by rw [finrank_euclideanSpace_fin]; exact hn) hR

end Main

/-- The bound `R > 1/2` is sharp: inside the ball of radius `1/2` only the whole ball works. -/
theorem eq_closedBall_of_radius_half {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Nontrivial V] {E : Set V} (hE : E ⊆ Metric.closedBall 0 (1 / 2)) (hs : StarConvex ℝ 0 E)
    (hn : ∀ e : V, ‖e‖ = 1 → ∃ a, segment ℝ a (a + e) ⊆ E) :
    E = Metric.closedBall 0 (1 / 2) := by
  rw [starConvex_zero_iff] at hs
  have key : ∀ e : V, ‖e‖ = 1 → (1 / 2 : ℝ) • e ∈ E := by
    intro e he
    obtain ⟨a, ha⟩ := hn e he
    have h1 : a ∈ E := ha (left_mem_segment ℝ _ _)
    have h2 : a + e ∈ E := ha (right_mem_segment ℝ _ _)
    have n1 : ‖a‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 (hE h1)
    have n2 : ‖a + e‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 (hE h2)
    have hpl := parallelogram_law_with_norm ℝ (a + (1 / 2 : ℝ) • e) ((1 / 2 : ℝ) • e)
    have e1 : a + (1 / 2 : ℝ) • e + (1 / 2 : ℝ) • e = a + e := by
      rw [add_assoc, ← add_smul]; norm_num
    have e2 : a + (1 / 2 : ℝ) • e - (1 / 2 : ℝ) • e = a := by abel
    have e3 : ‖(1 / 2 : ℝ) • e‖ = 1 / 2 := by rw [norm_smul, he]; norm_num
    rw [e1, e2, e3] at hpl
    have hz : ‖a + (1 / 2 : ℝ) • e‖ = 0 := by
      have := norm_nonneg (a + (1 / 2 : ℝ) • e)
      nlinarith [norm_nonneg a, norm_nonneg (a + e)]
    have hz' : a = -((1 / 2 : ℝ) • e) := eq_neg_of_add_eq_zero_left (norm_eq_zero.1 hz)
    have h4 : a + e = (1 / 2 : ℝ) • e := by
      rw [← e1, norm_eq_zero.1 hz, zero_add]
    rwa [h4] at h2
  refine Subset.antisymm hE fun p hp => ?_
  have hp' : ‖p‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 hp
  rcases eq_or_ne p 0 with rfl | hp0
  · obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have := hs (key (‖x‖⁻¹ • x) (norm_smul_inv_norm hx)) le_rfl zero_le_one
    rwa [zero_smul] at this
  · have h := hs (key (‖p‖⁻¹ • p) (norm_smul_inv_norm hp0)) (a := 2 * ‖p‖) (by positivity)
      (by linarith)
    have hpn : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp0
    have e : (2 * ‖p‖) • (1 / 2 : ℝ) • ‖p‖⁻¹ • p = p := by
      rw [smul_smul, smul_smul]
      have : 2 * ‖p‖ * (1 / 2) * ‖p‖⁻¹ = 1 := by field_simp
      rw [this, one_smul]
    rwa [e] at h

end StarKakeya
