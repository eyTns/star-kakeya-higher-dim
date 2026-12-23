import StarKakeya.Motion

/-!
# 보조정리 4: 부피 0인 집합 안에서 두 방향 잇기
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace StarKakeya

/-! ### Joining any two directions inside a null set -/

section Cones

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The part of `K` inside the ball of radius `R`. -/
def cut (K : Set V) (R : ℝ) : Set V := {p | p ∈ K ∧ ‖p‖ ≤ R}

/-- Closed under addition and under multiplication by nonnegative numbers. -/
def IsCone (K : Set V) : Prop :=
  (∀ p ∈ K, ∀ q ∈ K, p + q ∈ K) ∧ ∀ p ∈ K, ∀ s : ℝ, 0 ≤ s → s • p ∈ K

/-- A needle in a cone that points away from the origin can be drawn in to the origin. -/
lemma joinedIn_draw_in {K : Set V} (hK : IsCone K) {R : ℝ} {a e : V} (he : ‖e‖ = 1) (ha : a ∈ K)
    (hae : a + e ∈ K) (hin : 0 ≤ inner ℝ a e) (hR : ‖a‖ + 1 ≤ R) :
    JoinedIn (Needles (cut K R)) (a, e) (0, ‖e + a‖⁻¹ • (e + a)) := by
  have hN : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ ‖e + t • a‖ := by
    intro t ht
    have h : 1 ≤ ‖e + t • a‖ ^ 2 := by
      rw [norm_add_sq_real, he, inner_smul_right, real_inner_comm]
      nlinarith [mul_nonneg ht.1 hin, sq_nonneg ‖t • a‖]
    nlinarith [norm_nonneg (e + t • a)]
  have hcont' : ContinuousOn (fun t : ℝ => ‖e + t • a‖) (Icc 0 1) := by fun_prop
  have hcont : ContinuousOn (fun t : ℝ => ‖e + t • a‖⁻¹) (Icc 0 1) :=
    hcont'.inv₀ fun t ht => (lt_of_lt_of_le one_pos (hN t ht)).ne'
  refine JoinedIn.ofLine
    (f := fun t : ℝ => ((1 - t) • a, ‖e + t • a‖⁻¹ • (e + t • a))) ?_ (by simp [he]) (by simp) ?_
  · exact ContinuousOn.prodMk (by fun_prop) (hcont.smul (by fun_prop))
  · rintro _ ⟨t, ht, rfl⟩
    have hNt := hN t ht
    have hpos : 0 < ‖e + t • a‖ := by linarith
    have hun : ‖‖e + t • a‖⁻¹ • (e + t • a)‖ = 1 := norm_smul_inv_norm (norm_pos_iff.1 hpos)
    refine ⟨hun, ?_⟩
    rw [segment_eq_image']
    rintro _ ⟨θ, hθ, rfl⟩
    set m : ℝ := θ * ‖e + t • a‖⁻¹ with hm
    have hm0 : 0 ≤ m := mul_nonneg hθ.1 (inv_nonneg.2 hpos.le)
    have hm1 : m ≤ 1 := by
      have := inv_le_one_of_one_le₀ hNt
      nlinarith [hθ.1, hθ.2, inv_nonneg.2 hpos.le]
    simp only [add_sub_cancel_left]
    refine ⟨?_, ?_⟩
    · have e1 : (1 - t) • a + θ • ‖e + t • a‖⁻¹ • (e + t • a)
          = m • (a + e) + ((1 - t) * (1 - m)) • a := by
        rw [smul_smul, ← hm]
        module
      rw [e1]
      exact hK.1 _ (hK.2 _ hae _ hm0) _
        (hK.2 _ ha _ (mul_nonneg (by linarith [ht.2]) (by linarith)))
    · calc ‖(1 - t) • a + θ • ‖e + t • a‖⁻¹ • (e + t • a)‖
          ≤ ‖(1 - t) • a‖ + ‖θ • ‖e + t • a‖⁻¹ • (e + t • a)‖ := norm_add_le _ _
        _ = (1 - t) * ‖a‖ + θ := by
            rw [norm_smul, norm_smul, hun, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t), abs_of_nonneg hθ.1]
        _ ≤ ‖a‖ + 1 := by nlinarith [norm_nonneg a, ht.1, hθ.2]
        _ ≤ R := hR

/-- Turning a needle with one end at the origin inside a cone. -/
lemma joinedIn_turn {K : Set V} (hK : IsCone K) {R : ℝ} (hR : 1 ≤ R) {x y : V} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) (hxK : x ∈ K) (hyK : y ∈ K)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ≠ 0) :
    JoinedIn (Needles (cut K R)) (0, x) (0, y) := by
  have hcont' : ContinuousOn (fun t : ℝ => ‖(1 - t) • x + t • y‖) (Icc 0 1) := by fun_prop
  have hcont : ContinuousOn (fun t : ℝ => ‖(1 - t) • x + t • y‖⁻¹) (Icc 0 1) :=
    hcont'.inv₀ fun t ht => (norm_pos_iff.2 (hne t ht)).ne'
  refine JoinedIn.ofLine (f := fun t : ℝ =>
    ((0 : V), ‖(1 - t) • x + t • y‖⁻¹ • ((1 - t) • x + t • y))) ?_ (by simp [hx]) (by simp [hy]) ?_
  · exact ContinuousOn.prodMk continuousOn_const (hcont.smul (by fun_prop))
  · rintro _ ⟨t, ht, rfl⟩
    have hun : ‖‖(1 - t) • x + t • y‖⁻¹ • ((1 - t) • x + t • y)‖ = 1 :=
      norm_smul_inv_norm (hne t ht)
    refine ⟨hun, ?_⟩
    rw [segment_eq_image']
    rintro _ ⟨θ, hθ, rfl⟩
    simp only [zero_add, sub_zero]
    have hq : (1 - t) • x + t • y ∈ K :=
      hK.1 _ (hK.2 x hxK (1 - t) (sub_nonneg.2 ht.2)) _ (hK.2 y hyK t ht.1)
    refine ⟨hK.2 _ (hK.2 _ hq _ (inv_nonneg.2 (norm_nonneg _))) θ hθ.1, ?_⟩
    rw [norm_smul, hun, mul_one, Real.norm_eq_abs, abs_of_nonneg hθ.1]
    exact hθ.2.trans hR

/-- One convex half of a plane piece of the block. -/
def wedge (κ U : ℝ) (v : Fin 3 → V) (ω : ℕ → Bool) : Set V :=
  {p | p = 0 ∨ (0 < inner ℝ (v 0) p ∧ |inner ℝ (v 2) p| ≤ U * inner ℝ (v 0) p ∧
    inner ℝ (v 1) p = digitSum (term κ U 1 0) ω * inner ℝ (v 0) p
      + digitSum (term κ U 0 1) ω * inner ℝ (v 2) p)}

lemma isCone_wedge (κ U : ℝ) (v : Fin 3 → V) (ω : ℕ → Bool) : IsCone (wedge κ U v ω) := by
  constructor
  · rintro p (rfl | ⟨p0, p2, p1⟩) q (rfl | ⟨q0, q2, q1⟩)
    · exact Or.inl (add_zero 0)
    · rw [zero_add]; exact Or.inr ⟨q0, q2, q1⟩
    · rw [add_zero]; exact Or.inr ⟨p0, p2, p1⟩
    · refine Or.inr ⟨?_, ?_, ?_⟩
      · rw [inner_add_right]; exact add_pos p0 q0
      · rw [inner_add_right, inner_add_right]
        calc |inner ℝ (v 2) p + inner ℝ (v 2) q|
            ≤ |inner ℝ (v 2) p| + |inner ℝ (v 2) q| := abs_add_le _ _
          _ ≤ U * (inner ℝ (v 0) p + inner ℝ (v 0) q) := by rw [mul_add]; exact add_le_add p2 q2
      · rw [inner_add_right, inner_add_right, inner_add_right, p1, q1]; ring
  · rintro p (rfl | ⟨p0, p2, p1⟩) s hs
    · exact Or.inl (smul_zero s)
    · rcases hs.eq_or_lt with rfl | hs'
      · exact Or.inl (zero_smul ℝ p)
      · refine Or.inr ⟨?_, ?_, ?_⟩
        · rw [inner_smul_right]; exact mul_pos hs' p0
        · rw [inner_smul_right, inner_smul_right, abs_mul, abs_of_pos hs']
          nlinarith [mul_le_mul_of_nonneg_left p2 hs]
        · rw [inner_smul_right, inner_smul_right, inner_smul_right, p1]; ring

lemma cut_wedge_subset {κ : ℝ} (hκ : 0 ≤ κ) (U R : ℝ) (v : Fin 3 → V) (ω : ℕ → Bool) :
    cut (wedge κ U v ω) R ⊆ block κ U R v := by
  rintro p ⟨hp, hpR⟩
  refine ⟨hpR, ?_⟩
  rcases hp with rfl | ⟨p0, p2, p1⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨p0.ne', by rwa [abs_of_pos p0], ω, ?_⟩
    rw [digitSum_term_eq hκ]; exact p1

lemma isCone_submodule (W : Submodule ℝ V) : IsCone (W : Set V) :=
  ⟨fun _ hp _ hq => W.add_mem hp hq, fun _ hp s _ => W.smul_mem s hp⟩

/-- In every good direction there is a needle that can be brought, inside the block and one flat
disc, to the position from the origin to `v 0`. -/
lemma exists_joined_needle {κ U R : ℝ} (hκ : 0 < κ) (hU : 0 < U)
    (hs1 : 6 * (1 / U + κ * C₀) ≤ 1) (hsR : 6 * (1 / U + κ * C₀) ≤ R - 1)
    {v : Fin 3 → V} (hv : Orthonormal ℝ v) {e : V} (he : ‖e‖ = 1)
    (h2 : 0 < inner ℝ (v 2) e) (h0 : |inner ℝ (v 0) e| ≤ inner ℝ (v 2) e / (2 * U))
    (h1 : inner ℝ (v 1) e ≤ 0) (h1' : -(κ * inner ℝ (v 2) e / 2) ≤ inner ℝ (v 1) e) :
    ∃ a, JoinedIn (Needles (block κ U R v ∪ disc (Submodule.span ℝ {v 0, v 1}) R))
      (a, e) (0, v 0) := by
  obtain ⟨ω, hω⟩ := exists_digitSum_term_eq hκ hU h2 h0 h1 h1'
  rw [digitSum_term_eq hκ.le] at hω
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = digitSum (term κ U 1 0) ω := ⟨_, rfl⟩
  have hA' : |A| ≤ U * (κ * C₀) := by rw [hA]; exact abs_slope_le hκ.le hU.le ω
  have h00 : inner ℝ (v 0) (v 0) = 1 := by rw [real_inner_self_eq_norm_sq, hv.1 0, one_pow]
  have h11 : inner ℝ (v 1) (v 1) = 1 := by rw [real_inner_self_eq_norm_sq, hv.1 1, one_pow]
  have h01 : inner ℝ (v 0) (v 1) = 0 := hv.2 (by decide)
  have h10 : inner ℝ (v 1) (v 0) = 0 := hv.2 (by decide)
  have h20 : inner ℝ (v 2) (v 0) = 0 := hv.2 (by decide)
  have h21 : inner ℝ (v 2) (v 1) = 0 := hv.2 (by decide)
  have he2 : inner ℝ (v 2) e ≤ 1 := by
    have := real_inner_le_norm (v 2) e
    rwa [hv.1 2, he, one_mul] at this
  have hCκ : 0 ≤ κ * C₀ := mul_nonneg hκ.le C₀_nonneg
  have hUinv : 0 < 1 / U := by positivity
  have hR1 : 1 ≤ R := by linarith
  -- the direction in which the plane meets the plane of `v 0, v 1`
  obtain ⟨g, hg⟩ : ∃ g : V, g = v 0 + A • v 1 := ⟨_, rfl⟩
  have g0 : inner ℝ (v 0) g = 1 := by
    rw [hg, inner_add_right, inner_smul_right, h00, h01]; ring
  have g1 : inner ℝ (v 1) g = A := by
    rw [hg, inner_add_right, inner_smul_right, h10, h11]; ring
  have g2 : inner ℝ (v 2) g = 0 := by
    rw [hg, inner_add_right, inner_smul_right, h20, h21]; ring
  have hgn : ‖g‖ ≤ 1 + U * (κ * C₀) := by
    calc ‖g‖ ≤ ‖v 0‖ + ‖A • v 1‖ := by rw [hg]; exact norm_add_le _ _
      _ = 1 + |A| := by rw [norm_smul, hv.1 0, hv.1 1, Real.norm_eq_abs, mul_one]
      _ ≤ 1 + U * (κ * C₀) := by linarith
  have hhg : 3 / U * ‖g‖ ≤ 3 * (1 / U + κ * C₀) := by
    calc 3 / U * ‖g‖ ≤ 3 / U * (1 + U * (κ * C₀)) := by gcongr
      _ = 3 * (1 / U + κ * C₀) := by field_simp
  have hgw : ∀ m : ℝ, 0 ≤ m → m ≤ 2 → (3 / U) • g + m • e ∈ wedge κ U v ω := by
    intro m hm0 hm2
    have hme : |m * inner ℝ (v 0) e| ≤ m * inner ℝ (v 2) e / (2 * U) := by
      rw [abs_mul, abs_of_nonneg hm0, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h0 hm0
    have hmz : m * inner ℝ (v 2) e ≤ 2 := by nlinarith
    have hmz0 : 0 ≤ m * inner ℝ (v 2) e := mul_nonneg hm0 h2.le
    have hUm : -1 ≤ U * (m * inner ℝ (v 0) e) := by
      have h := (abs_le.1 hme).1
      have h' : U * -(m * inner ℝ (v 2) e / (2 * U)) ≤ U * (m * inner ℝ (v 0) e) :=
        mul_le_mul_of_nonneg_left h hU.le
      have e1 : U * -(m * inner ℝ (v 2) e / (2 * U)) = -(m * inner ℝ (v 2) e) / 2 := by
        field_simp
      linarith
    have p0 : inner ℝ (v 0) ((3 / U) • g + m • e) = 3 / U + m * inner ℝ (v 0) e := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, g0, mul_one]
    have p1 : inner ℝ (v 1) ((3 / U) • g + m • e) = 3 / U * A + m * inner ℝ (v 1) e := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, g1]
    have p2 : inner ℝ (v 2) ((3 / U) • g + m • e) = m * inner ℝ (v 2) e := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, g2, mul_zero, zero_add]
    have hU3 : U * (3 / U + m * inner ℝ (v 0) e) = 3 + U * (m * inner ℝ (v 0) e) := by
      field_simp
    refine Or.inr ⟨?_, ?_, ?_⟩
    · rw [p0]
      have : 0 < U * (3 / U + m * inner ℝ (v 0) e) := by rw [hU3]; linarith
      exact (mul_pos_iff_of_pos_left hU).1 this
    · rw [p0, p2, abs_of_nonneg hmz0, hU3]; linarith
    · rw [p0, p1, p2, ← hω, ← hA]; ring
  have hgw0 : g ∈ wedge κ U v ω := by
    refine Or.inr ⟨by rw [g0]; exact one_pos, by rw [g0, g2, abs_zero, mul_one]; exact hU.le, ?_⟩
    rw [g0, g1, g2, ← hA]; ring
  -- the starting needle
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = 3 / U * |inner ℝ g e| := ⟨_, rfl⟩
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have hge : |inner ℝ g e| ≤ ‖g‖ := by
    have := abs_real_inner_le_norm g e
    rwa [he, mul_one] at this
  have hμg : μ ≤ 3 * (1 / U + κ * C₀) := by
    rw [hμ]
    exact (mul_le_mul_of_nonneg_left hge (by positivity)).trans hhg
  have hμ1 : μ ≤ 1 := by linarith
  obtain ⟨a, ha⟩ : ∃ a : V, a = (3 / U) • g + μ • e := ⟨_, rfl⟩
  have haw : a ∈ wedge κ U v ω := by rw [ha]; exact hgw μ hμ0 (by linarith)
  have haew : a + e ∈ wedge κ U v ω := by
    have : a + e = (3 / U) • g + (μ + 1) • e := by rw [ha, add_smul, one_smul, add_assoc]
    rw [this]; exact hgw (μ + 1) (by linarith) (by linarith)
  have hin : 0 ≤ inner ℝ a e := by
    rw [ha, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, he, hμ]
    simp only [conj_trivial]
    have h3 : 0 < 3 / U := by positivity
    nlinarith [neg_abs_le (inner ℝ g e)]
  have han : ‖a‖ + 1 ≤ R := by
    have : ‖a‖ ≤ 3 / U * ‖g‖ + μ := by
      rw [ha]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, he, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 3 / U), abs_of_nonneg hμ0]
    linarith
  -- step 1: draw the needle in; step 2: turn it to `g`; step 3: turn it to `v 0`
  have j1 := joinedIn_draw_in (isCone_wedge κ U v ω) he haw haew hin han
  have hea : e + a ∈ wedge κ U v ω := by rw [add_comm]; exact haew
  have hea0 : 0 < inner ℝ (v 0) (e + a) := by
    rcases hea with h | h
    · exfalso
      have h3 : inner ℝ (v 2) (e + a) = (1 + μ) * inner ℝ (v 2) e := by
        rw [ha, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, g2]; ring
      rw [h, inner_zero_right] at h3
      nlinarith
    · exact h.1
  have hean : e + a ≠ 0 := fun h => by rw [h, inner_zero_right] at hea0; exact lt_irrefl _ hea0
  have hgne : g ≠ 0 := fun h => by rw [h, inner_zero_right] at g0; exact zero_ne_one g0
  have hx0 : 0 < inner ℝ (v 0) (‖e + a‖⁻¹ • (e + a)) := by
    rw [inner_smul_right]; exact mul_pos (inv_pos.2 (norm_pos_iff.2 hean)) hea0
  have hy0 : 0 < inner ℝ (v 0) (‖g‖⁻¹ • g) := by
    rw [inner_smul_right, g0, mul_one]; exact inv_pos.2 (norm_pos_iff.2 hgne)
  have hcomb : ∀ x y : V, 0 < inner ℝ (v 0) x → 0 < inner ℝ (v 0) y →
      ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ≠ 0 := by
    intro x y hx hy t ht h
    have h3 : inner ℝ (v 0) ((1 - t) • x + t • y) = 0 := by rw [h, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right] at h3
    rcases ht.1.eq_or_lt with h4 | h4
    · rw [← h4] at h3; linarith
    · nlinarith [mul_pos h4 hy, mul_nonneg (by linarith [ht.2] : 0 ≤ 1 - t) hx.le]
  have j2 := joinedIn_turn (isCone_wedge κ U v ω) hR1 (norm_smul_inv_norm hean)
    (norm_smul_inv_norm hgne)
    ((isCone_wedge κ U v ω).2 _ hea ‖e + a‖⁻¹ (inv_nonneg.2 (norm_nonneg (e + a))))
    ((isCone_wedge κ U v ω).2 _ hgw0 ‖g‖⁻¹ (inv_nonneg.2 (norm_nonneg g))) (hcomb _ _ hx0 hy0)
  have hv0W : v 0 ∈ Submodule.span ℝ {v 0, v 1} := Submodule.subset_span (by simp)
  have hv1W : v 1 ∈ Submodule.span ℝ {v 0, v 1} := Submodule.subset_span (by simp)
  have hgW : ‖g‖⁻¹ • g ∈ Submodule.span ℝ {v 0, v 1} := by
    rw [hg]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hv0W (Submodule.smul_mem _ _ hv1W))
  have j3 := joinedIn_turn (isCone_submodule (Submodule.span ℝ {v 0, v 1})) hR1
    (norm_smul_inv_norm hgne) (hv.1 0) hgW hv0W (hcomb _ _ hy0 (by rw [h00]; exact one_pos))
  have s1 := (cut_wedge_subset hκ.le U R v ω).trans
    (subset_union_left (t := disc (Submodule.span ℝ {v 0, v 1}) R))
  have s2 : cut ((Submodule.span ℝ {v 0, v 1} : Submodule ℝ V) : Set V) R
      ⊆ block κ U R v ∪ disc (Submodule.span ℝ {v 0, v 1}) R := fun p hp => Or.inr hp
  exact ⟨a, ((j1.mono (Needles.mono s1)).trans (j2.mono (Needles.mono s1))).trans
    (j3.mono (Needles.mono s2))⟩

end Cones

section Joined

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable [MeasurableSpace V] [BorelSpace V]

/-- **Any two directions can be joined inside a null set.**
In dimension at least three, for every `R > 1` there is a set `E` of measure zero inside the ball of
radius `R`, star-shaped about the centre, such that for any two directions `u` and `w` a unit needle
in direction `u` can be moved continuously inside `E` to a position in direction `w`. -/
theorem exists_null_joined (h3 : 3 ≤ Module.finrank ℝ V) {R : ℝ} (hR : 1 < R) :
    ∃ E : Set V, E ⊆ Metric.closedBall 0 R ∧ volume E = 0 ∧ StarConvex ℝ 0 E ∧
      ∀ u w : V, ‖u‖ = 1 → ‖w‖ = 1 → ∃ a b, JoinedIn (Needles E) (a, u) (b, w) := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → V, Orthonormal ℝ v :=
    ⟨(stdOrthonormalBasis ℝ V) ∘ Fin.castLE h3,
      (stdOrthonormalBasis ℝ V).orthonormal.comp _ (Fin.castLE_injective h3)⟩
  have hC := C₀_nonneg
  -- the parameters
  obtain ⟨η, hη, hη1, hηR⟩ : ∃ η : ℝ, 0 < η ∧ 12 * η ≤ 1 ∧ 12 * η ≤ R - 1 :=
    ⟨min 1 (R - 1) / 12, by have : 0 < min 1 (R - 1) := lt_min one_pos (by linarith)
                            positivity,
      by have := min_le_left 1 (R - 1); linarith, by have := min_le_right 1 (R - 1); linarith⟩
  obtain ⟨U, hU, hU2⟩ : ∃ U : ℝ, 0 < U ∧ 1 / U = η :=
    ⟨1 / η, by positivity, by rw [one_div_one_div]⟩
  obtain ⟨κ, hκ, hκ2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * C₀ ≤ η := by
    refine ⟨η / (C₀ + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hs1 : 6 * (1 / U + κ * C₀) ≤ 1 := by rw [hU2]; linarith
  have hsR : 6 * (1 / U + κ * C₀) ≤ R - 1 := by rw [hU2]; linarith
  obtain ⟨t, ht⟩ := exists_finset_isometries hκ hU hv
  set F : Set V := block κ U R v ∪ disc (Submodule.span ℝ {v 0, v 1}) R with hF
  have hF0 : volume F = 0 := measure_union_null (volume_block hκ.le hU R hv)
    (volume_disc (span_pair_ne_top h3 _ _) R)
  have hFs : StarConvex ℝ 0 F :=
    (starConvex_block hκ.le U R v).union (starConvex_disc _ (by linarith))
  have hFb : F ⊆ Metric.closedBall 0 R :=
    union_subset (fun p hp => mem_closedBall_zero_iff.2 hp.1) (disc_subset _ _)
  -- links from each copy to a common needle
  have hlink : ∀ ρ : V ≃ₗᵢ[ℝ] V, ∃ Z : Set V, volume Z = 0 ∧ StarConvex ℝ 0 Z ∧
      Z ⊆ Metric.closedBall 0 R ∧ JoinedIn (Needles Z) (0, ρ.symm (v 0)) (0, v 0) := by
    intro ρ
    have hc : ∀ s ∈ Icc (0 : ℝ) 1, |(0 : ℝ) + s| ≤ R := fun s hs => by
      rw [zero_add, abs_of_nonneg hs.1]; linarith [hs.2]
    obtain ⟨Z, z1, z2, z3, z4⟩ := exists_connector h3 hc
      (by rw [ρ.symm.norm_map]; exact hv.1 0 : ‖ρ.symm (v 0)‖ = 1) (hv.1 0)
    exact ⟨Z, z1, z2, z3, by simpa only [zero_smul] using z4⟩
  choose Z hZ0 hZs hZb hZj using hlink
  refine ⟨⋃ ρ ∈ t, (ρ ⁻¹' F ∪ Z ρ), ?_, ?_, ?_, ?_⟩
  · refine iUnion₂_subset fun ρ _ => union_subset (fun p hp => ?_) (hZb ρ)
    rw [mem_closedBall_zero_iff, ← ρ.norm_map p]
    exact mem_closedBall_zero_iff.1 (hFb hp)
  · refine (measure_biUnion_null_iff t.countable_toSet).2 fun ρ _ => measure_union_null ?_ (hZ0 ρ)
    exact ρ.measurePreserving.quasiMeasurePreserving.preimage_null hF0
  · refine starConvex_iUnion₂ fun ρ _ => StarConvex.union ?_ (hZs ρ)
    rw [starConvex_zero_iff] at hFs ⊢
    intro p hp s hs0 hs1'
    change ρ (s • p) ∈ F
    rw [map_smul]
    exact hFs hp hs0 hs1'
  · have key : ∀ u : V, ‖u‖ = 1 →
        ∃ a, JoinedIn (Needles (⋃ ρ ∈ t, (ρ ⁻¹' F ∪ Z ρ))) (a, u) (0, v 0) := by
      intro u hu
      obtain ⟨ρ, hρt, g2, g0, g1, g1'⟩ := ht u hu
      obtain ⟨a, ha⟩ := exists_joined_needle hκ hU hs1 hsR hv
        (by rw [ρ.norm_map, hu] : ‖ρ u‖ = 1) g2 g0 g1 g1'
      have hsub : ρ ⁻¹' F ∪ Z ρ ⊆ ⋃ ρ ∈ t, (ρ ⁻¹' F ∪ Z ρ) :=
        subset_biUnion_of_mem (u := fun ρ : V ≃ₗᵢ[ℝ] V => (ρ ⁻¹' F ∪ Z ρ)) hρt
      have h := joinedIn_symm_image ρ ha
      simp only [LinearIsometryEquiv.symm_apply_apply, map_zero] at h
      exact ⟨ρ.symm a, (h.mono (Needles.mono (subset_union_left.trans hsub))).trans
        ((hZj ρ).mono (Needles.mono (subset_union_right.trans hsub)))⟩
    intro u w hu hw
    obtain ⟨a, ha⟩ := key u hu
    obtain ⟨b, hb⟩ := key w hw
    exact ⟨a, b, ha.trans hb.symm⟩

end Joined

end StarKakeya
