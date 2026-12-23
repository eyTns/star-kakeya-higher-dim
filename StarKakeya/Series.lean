import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Positivity

/-!
# 보조정리 1: 급수의 부분합

* `exists_digits`: 어떤 항도 그 뒤 항들의 합보다 크지 않으면 부분합이 구간을 채운다.
* `volume_range_term`: `x ≠ 0`이고 `|z| ≤ U |x|`이면 급수 `term κ U x z`의 부분합 전체는 길이가 0이다.
* `exists_digitSum_term_eq`: `z > 0`이고 `|x| ≤ z / (2U)`이면 부분합이 구간 `[-κz/2, 0]`을 채운다.
-/

open MeasureTheory Set Filter Topology

namespace StarKakeya

/-! ### Subsums of a series -/

/-- The subsum of the series `r` selected by the binary sequence `ω`. -/
noncomputable def digitSum (r : ℕ → ℝ) (ω : ℕ → Bool) : ℝ := ∑' j, if ω j then r j else 0

lemma summable_digits {r : ℕ → ℝ} (hr : Summable fun j => |r j|) (ω : ℕ → Bool) :
    Summable fun j => if ω j then r j else 0 := by
  refine Summable.of_norm_bounded hr (fun j => ?_)
  by_cases h : ω j <;> simp [h]

/-- If no term exceeds the sum of the later terms, the subsums fill a whole interval. -/
lemma exists_digits {r : ℕ → ℝ} (h0 : ∀ j, 0 ≤ r j) (hs : Summable r)
    (hk : ∀ j, r j ≤ ∑' k, r (k + (j + 1))) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ ∑' k, r k) :
    ∃ ω : ℕ → Bool, digitSum r ω = y := by
  classical
  let S : ℕ → ℝ := fun n => Nat.rec 0 (fun j s => if s + r j ≤ y then s + r j else s) n
  have S0 : S 0 = 0 := rfl
  have S1 : ∀ j, S (j + 1) = if S j + r j ≤ y then S j + r j else S j := fun j => rfl
  have tail : ∀ j, ∑' k, r (k + j) = r j + ∑' k, r (k + (j + 1)) := by
    intro j
    have h := ((summable_nat_add_iff j).2 hs).tsum_eq_zero_add
    rw [h, zero_add]
    congr 1
    refine tsum_congr fun k => ?_
    congr 1
    ring
  have inv : ∀ j, S j ≤ y ∧ y - S j ≤ ∑' k, r (k + j) := by
    intro j
    induction j with
    | zero => exact ⟨by rw [S0]; exact hy0, by rw [S0]; simpa using hy⟩
    | succ j ih =>
      rw [S1]
      have ht := tail j
      split_ifs with h
      · exact ⟨h, by linarith [ih.2]⟩
      · exact ⟨ih.1, by linarith [hk j, not_le.1 h]⟩
  let ω : ℕ → Bool := fun j => decide (S j + r j ≤ y)
  have hS : ∀ n, ∑ j ∈ Finset.range n, (if ω j then r j else 0) = S n := by
    intro n
    induction n with
    | zero => simp [S0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, S1]
      by_cases h : S n + r n ≤ y <;> simp [ω, h]
  refine ⟨ω, ?_⟩
  have hlim : Tendsto S atTop (𝓝 y) := by
    have h1 : Tendsto (fun j => y - ∑' k, r (k + j)) atTop (𝓝 (y - 0)) :=
      tendsto_const_nhds.sub (tendsto_sum_nat_add r)
    rw [sub_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
      (fun j => by have := (inv j).2; simp only; linarith) (fun j => (inv j).1)
  have hsum : HasSum (fun j => if ω j then r j else 0) y := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => by split_ifs <;> simp [h0 j]) y]
    simpa only [hS] using hlim
  exact hsum.tsum_eq

/-- The subsums are covered by `2 ^ J` intervals whose length is twice the `J`-th tail. -/
lemma volume_range_digitSum_le {r : ℕ → ℝ} (hr : Summable fun j => |r j|) (J : ℕ) :
    volume (range (digitSum r)) ≤ ENNReal.ofReal (2 ^ J * (2 * ∑' k, |r (k + J)|)) := by
  classical
  set T := ∑' k, |r (k + J)| with hTdef
  have hT : 0 ≤ T := tsum_nonneg fun _ => abs_nonneg _
  have hsub : range (digitSum r) ⊆
      ⋃ F ∈ (Finset.range J).powerset, Metric.closedBall (∑ j ∈ F, r j) T := by
    rintro _ ⟨ω, rfl⟩
    simp only [mem_iUnion]
    refine ⟨(Finset.range J).filter (fun j => ω j = true), by simp, ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq]
    have h1 := (summable_digits hr ω).sum_add_tsum_nat_add J
    have h2 : digitSum r ω - ∑ j ∈ (Finset.range J).filter (fun j => ω j = true), r j
        = ∑' k, (if ω (k + J) then r (k + J) else 0) := by
      rw [digitSum, ← h1, Finset.sum_filter]; ring
    rw [h2, ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded ((summable_nat_add_iff J).2 hr).hasSum (fun k => ?_)
    by_cases h : ω (k + J) <;> simp [h]
  calc volume (range (digitSum r))
      ≤ volume (⋃ F ∈ (Finset.range J).powerset, Metric.closedBall (∑ j ∈ F, r j) T) :=
        measure_mono hsub
    _ ≤ ∑ F ∈ (Finset.range J).powerset, volume (Metric.closedBall (∑ j ∈ F, r j) T) :=
        measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (2 ^ J * (2 * T)) := by
        have e : ENNReal.ofReal (2 ^ J * (2 * T)) = 2 ^ J * ENNReal.ofReal (2 * T) := by
          rw [ENNReal.ofReal_mul (p := 2 ^ J) (by positivity), ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_ofNat]
        simp only [Real.volume_closedBall, Finset.sum_const, Finset.card_powerset,
          Finset.card_range, nsmul_eq_mul]
        rw [e]
        push_cast
        rfl

lemma continuous_digitSum {r : ℕ → ℝ} (hr : Summable fun j => |r j|) :
    Continuous (digitSum r) := by
  refine continuous_tsum (u := fun j => |r j|) (fun j => ?_) hr (fun j ω => ?_)
  · exact (continuous_of_discreteTopology (f := fun b : Bool => if b then r j else 0)).comp
      (continuous_apply j)
  · by_cases h : ω j <;> simp [h]

lemma abs_digitSum_le {r : ℕ → ℝ} (hr : Summable fun j => |r j|) (ω : ℕ → Bool) :
    |digitSum r ω| ≤ ∑' j, |r j| := by
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hr.hasSum (fun k => ?_)
  by_cases h : ω k <;> simp [h]

/-! ### The two explicit sequences -/

/-- The slowly oscillating sequence `sin (log (j+1) / 3)`. -/
noncomputable def c (j : ℕ) : ℝ := Real.sin (Real.log (j + 1) / 3)

/-- The slightly super-geometric weights. -/
noncomputable def lam (κ : ℝ) (j : ℕ) : ℝ := κ * √(j + 1) / 2 ^ j

lemma abs_c_le (j : ℕ) : |c j| ≤ 1 := Real.abs_sin_le_one _

lemma abs_c_succ_sub (j : ℕ) : |c (j + 1) - c j| ≤ 1 / (3 * (j + 1)) := by
  have hj : (0 : ℝ) < j + 1 := by positivity
  have hj' : (0 : ℝ) < j + 1 + 1 := by positivity
  refine (Real.abs_sin_sub_sin_le _ _).trans ?_
  push_cast
  have h1 : Real.log ((j : ℝ) + 1 + 1) - Real.log (j + 1) ≤ 1 / (j + 1) := by
    rw [← Real.log_div hj'.ne' hj.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have h2 : 0 ≤ Real.log ((j : ℝ) + 1 + 1) - Real.log (j + 1) :=
    sub_nonneg.2 (Real.log_le_log hj (by linarith))
  rw [abs_of_nonneg (by linarith)]
  calc Real.log ((j : ℝ) + 1 + 1) / 3 - Real.log (j + 1) / 3
      = (Real.log ((j : ℝ) + 1 + 1) - Real.log (j + 1)) / 3 := by ring
    _ ≤ (1 / (j + 1)) / 3 := by gcongr
    _ = 1 / (3 * (j + 1)) := by field_simp

/-- The sequence `c` returns, arbitrarily late and slowly, to every value in `[-1, 1]`. -/
lemma exists_c_near {τ : ℝ} (h1 : -1 ≤ τ) (h2 : τ ≤ 1) (N : ℕ) :
    ∃ J : ℕ, N ≤ J ∧ 1 ≤ J ∧ ∀ m : ℕ, |c (m + J) - τ| ≤ (m + 1) / J := by
  set θ : ℝ := Real.arcsin τ + ((N + 1 : ℕ) : ℝ) * (2 * Real.pi) with hθ
  have hsin : Real.sin θ = τ := by
    rw [hθ, Real.sin_add_nat_mul_two_pi, Real.sin_arcsin h1 h2]
  have hθN : (N : ℝ) + 1 ≤ θ := by
    have ha := Real.neg_pi_div_two_le_arcsin τ
    have hp := Real.two_le_pi
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [hθ]; push_cast
    nlinarith
  have hNpos : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hexp : (N : ℝ) + 1 ≤ Real.exp (3 * θ) := by
    have := Real.add_one_le_exp (3 * θ)
    linarith
  set J : ℕ := ⌊Real.exp (3 * θ)⌋₊ with hJ
  have hJN : N + 1 ≤ J := Nat.le_floor (by push_cast; exact hexp)
  have hJ1 : 1 ≤ J := le_trans (by omega) hJN
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hJle : (J : ℝ) ≤ Real.exp (3 * θ) := Nat.floor_le (Real.exp_pos _).le
  have hJlt : Real.exp (3 * θ) < J + 1 := Nat.lt_floor_add_one _
  refine ⟨J, by omega, hJ1, fun m => ?_⟩
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [← hsin]
  refine (Real.abs_sin_sub_sin_le _ _).trans ?_
  push_cast
  have hpos : (0 : ℝ) < m + J + 1 := by positivity
  have lower : 3 * θ ≤ Real.log (m + J + 1) := by
    rw [← Real.log_exp (3 * θ)]
    exact Real.log_le_log (Real.exp_pos _) (by linarith)
  have upper : Real.log (m + J + 1) - 3 * θ ≤ (m + 1) / J := by
    have h3 : Real.log J ≤ 3 * θ := by
      rw [← Real.log_exp (3 * θ)]
      exact Real.log_le_log hJpos hJle
    have h4 : Real.log (m + J + 1) - Real.log J ≤ (m + 1) / J := by
      rw [← Real.log_div hpos.ne' hJpos.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
      field_simp
      ring
    linarith
  have hq : (0 : ℝ) ≤ (m + 1) / J := by positivity
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- The constant that controls all the tails. -/
noncomputable def C₀ : ℝ := ∑' m : ℕ, ((m : ℝ) + 2) ^ 2 / 2 ^ m

lemma summable_C₀ : Summable fun m : ℕ => ((m : ℝ) + 2) ^ 2 / 2 ^ m := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := 1 / 2) (by norm_num)
  have h2 := ((summable_nat_add_iff 2).2 h).mul_left 4
  refine h2.congr fun m => ?_
  push_cast
  rw [pow_add, one_div, inv_pow]
  field_simp
  norm_num

lemma C₀_nonneg : 0 ≤ C₀ := tsum_nonneg fun _ => by positivity

lemma sqrt_add_le (m J : ℕ) (hJ : 1 ≤ J) : √((m : ℝ) + J + 1) ≤ √J * (m + 2) := by
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [mul_nonneg hm hm, mul_nonneg hm (sub_nonneg.2 hJ')]

lemma lam_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (j : ℕ) : 0 ≤ lam κ j := by
  unfold lam; positivity

lemma lam_le {κ : ℝ} (hκ : 0 ≤ κ) (j : ℕ) : lam κ j ≤ κ * (((j : ℝ) + 2) ^ 2 / 2 ^ j) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h : √((j : ℝ) + 1) ≤ ((j : ℝ) + 2) ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [pow_nonneg hj 2, pow_nonneg hj 3, pow_nonneg hj 4]
  unfold lam
  rw [mul_div_assoc]
  gcongr

/-- The size of the terms after the index `J`, when the oscillating factor is `≤ (m + 1) / J`. -/
lemma lam_mul_le {κ W d : ℝ} (hκ : 0 ≤ κ) (m J : ℕ) (hJ : 1 ≤ J) (hW : 0 ≤ W) (hd0 : 0 ≤ d)
    (hd : d ≤ (m + 1) / J) :
    lam κ (m + J) * (W * d) ≤ (κ * W / (2 ^ J * √J)) * (((m : ℝ) + 2) ^ 2 / 2 ^ m) := by
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have e1 : lam κ (m + J) ≤ κ * (√J * (m + 2)) / 2 ^ (m + J) := by
    unfold lam
    push_cast
    gcongr
    exact sqrt_add_le m J hJ
  have e2 : d ≤ (m + 2) / J := hd.trans (by gcongr; norm_num)
  have h2 : 0 ≤ κ * (√J * ((m : ℝ) + 2)) / 2 ^ (m + J) := by positivity
  calc lam κ (m + J) * (W * d)
      ≤ (κ * (√J * (m + 2)) / 2 ^ (m + J)) * (W * ((m + 2) / J)) :=
        mul_le_mul e1 (mul_le_mul_of_nonneg_left e2 hW) (mul_nonneg hW hd0) h2
    _ = (κ * W * ((m : ℝ) + 2) ^ 2 / (2 ^ m * 2 ^ J)) * (√J / J) := by rw [pow_add]; ring
    _ = (κ * W / (2 ^ J * √J)) * (((m : ℝ) + 2) ^ 2 / 2 ^ m) := by
        rw [Real.sqrt_div_self']; ring

/-- The terms of the series used for a point with coordinates `x` and `z`. -/
noncomputable def term (κ U x z : ℝ) (j : ℕ) : ℝ := lam κ j * (U * c j * x - z)

lemma summable_term {κ : ℝ} (hκ : 0 ≤ κ) (U x z : ℝ) : Summable fun j => |term κ U x z j| := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_)
    ((summable_C₀.mul_left κ).mul_right (|U| * |x| + |z|))
  unfold term
  rw [abs_mul, abs_of_nonneg (lam_nonneg hκ j)]
  refine mul_le_mul (lam_le hκ j) ?_ (abs_nonneg _) (by positivity)
  calc |U * c j * x - z| ≤ |U * c j * x| + |z| := abs_sub _ _
    _ = |U| * |c j| * |x| + |z| := by rw [abs_mul, abs_mul]
    _ ≤ |U| * 1 * |x| + |z| := by gcongr; exact abs_c_le j
    _ = |U| * |x| + |z| := by ring

/-- **Null slices.** If `x ≠ 0` and `|z| ≤ U |x|`, the subsums form a null set. -/
lemma volume_range_term {κ U x z : ℝ} (hκ : 0 ≤ κ) (hU : 0 < U) (hx : x ≠ 0)
    (hz : |z| ≤ U * |x|) : volume (range (digitSum (term κ U x z))) = 0 := by
  have hx' : 0 < |x| := abs_pos.2 hx
  have hUx : 0 < U * |x| := by positivity
  set τ : ℝ := z / (U * x) with hτ
  have hUx' : U * x ≠ 0 := mul_ne_zero hU.ne' hx
  have hτabs : |τ| ≤ 1 := by
    rw [hτ, abs_div, abs_mul, abs_of_pos hU]
    exact (div_le_one hUx).2 hz
  obtain ⟨hτ1, hτ2⟩ := abs_le.1 hτabs
  have hfac : ∀ j, term κ U x z j = lam κ j * (U * x * (c j - τ)) := by
    intro j
    unfold term
    rw [hτ]
    field_simp
  set K : ℝ := 2 * (κ * (U * |x|) * C₀) with hK
  have hK0 : 0 ≤ K := by have := C₀_nonneg; positivity
  have key : ∀ N : ℕ, volume (range (digitSum (term κ U x z)))
      ≤ ENNReal.ofReal (K / √((N : ℝ) + 1)) := by
    intro N
    obtain ⟨J, hJN, hJ1, hJ⟩ := exists_c_near hτ1 hτ2 (N + 1)
    have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ1
    refine (volume_range_digitSum_le (summable_term hκ U x z) J).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hterm : ∀ m : ℕ, |term κ U x z (m + J)|
        ≤ (κ * (U * |x|) / (2 ^ J * √J)) * (((m : ℝ) + 2) ^ 2 / 2 ^ m) := by
      intro m
      rw [hfac, abs_mul, abs_of_nonneg (lam_nonneg hκ _), abs_mul, abs_mul, abs_of_pos hU]
      exact lam_mul_le hκ m J hJ1 hUx.le (abs_nonneg _) (hJ m)
    have htail : ∑' m, |term κ U x z (m + J)| ≤ (κ * (U * |x|) / (2 ^ J * √J)) * C₀ := by
      rw [C₀, ← tsum_mul_left]
      have hs1 : Summable fun m => |term κ U x z (m + J)| :=
        (summable_nat_add_iff (f := fun j => |term κ U x z j|) J).2 (summable_term hκ U x z)
      exact hs1.tsum_le_tsum hterm (summable_C₀.mul_left _)
    have hsJ : 0 < √(J : ℝ) := Real.sqrt_pos.2 hJpos
    calc (2 : ℝ) ^ J * (2 * ∑' m, |term κ U x z (m + J)|)
        ≤ 2 ^ J * (2 * ((κ * (U * |x|) / (2 ^ J * √J)) * C₀)) := by gcongr
      _ = K / √J := by rw [hK]; field_simp
      _ ≤ K / √((N : ℝ) + 1) := by
          have : √((N : ℝ) + 1) ≤ √J := Real.sqrt_le_sqrt (by exact_mod_cast hJN)
          gcongr
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (K / √((N : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop ?_)
    exact Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hle : volume (range (digitSum (term κ U x z))) ≤ 0 := ge_of_tendsto' hlim key
  exact nonpos_iff_eq_zero.1 hle

lemma digitSum_neg (r : ℕ → ℝ) (ω : ℕ → Bool) :
    digitSum (fun j => -r j) ω = -digitSum r ω := by
  unfold digitSum
  rw [← tsum_neg]
  refine tsum_congr fun j => ?_
  split_ifs <;> simp

/-- **Full slices.** If `z > 0` and `|x| ≤ z / (2U)`, the subsums contain `[-κz/2, 0]`. -/
lemma exists_digitSum_term_eq {κ U x z y : ℝ} (hκ : 0 < κ) (hU : 0 < U) (hz : 0 < z)
    (hx : |x| ≤ z / (2 * U)) (hy0 : y ≤ 0) (hy : -(κ * z / 2) ≤ y) :
    ∃ ω, digitSum (term κ U x z) ω = y := by
  have hux : U * |x| ≤ z / 2 := by
    calc U * |x| ≤ U * (z / (2 * U)) := mul_le_mul_of_nonneg_left hx hU.le
      _ = z / 2 := by field_simp
  have hcx : ∀ j, |U * c j * x| ≤ z / 2 := by
    intro j
    rw [abs_mul, abs_mul, abs_of_pos hU]
    calc U * |c j| * |x| ≤ U * 1 * |x| := by gcongr; exact abs_c_le j
      _ ≤ z / 2 := by linarith
  have hlow : ∀ j, z / 2 ≤ z - U * c j * x := fun j => by linarith [(abs_le.1 (hcx j)).2]
  let v : ℕ → ℝ := fun j => √((j : ℝ) + 1) * (z - U * c j * x)
  have hv0 : ∀ j, 0 ≤ v j := fun j =>
    mul_nonneg (Real.sqrt_nonneg _) (by linarith [hlow j])
  have hstep : ∀ j, v j ≤ v (j + 1) := by
    intro j
    have hn : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hd : |U * c (j + 1) * x - U * c j * x| ≤ (z / 2) * (1 / (3 * ((j : ℝ) + 1))) := by
      have e : U * c (j + 1) * x - U * c j * x = U * x * (c (j + 1) - c j) := by ring
      rw [e, abs_mul, abs_mul, abs_of_pos hU]
      exact mul_le_mul hux (abs_c_succ_sub j) (abs_nonneg _) (by positivity)
    have hD : z - U * c j * x
        ≤ (z - U * c (j + 1) * x) * (1 + 1 / (3 * ((j : ℝ) + 1))) := by
      have h1 := (abs_le.1 hd).2
      have h3 : (z / 2) * (1 / (3 * ((j : ℝ) + 1)))
          ≤ (z - U * c (j + 1) * x) * (1 / (3 * ((j : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right (hlow (j + 1)) (by positivity)
      rw [mul_add, mul_one]
      linarith
    have hs : √((j : ℝ) + 1) * (1 + 1 / (3 * ((j : ℝ) + 1))) ≤ √((j : ℝ) + 1 + 1) := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt hn.le]
      have e : ((j : ℝ) + 1) * (1 + 1 / (3 * ((j : ℝ) + 1))) ^ 2
          = (j + 1) + 2 / 3 + 1 / (9 * ((j : ℝ) + 1)) := by
        field_simp
        ring
      have h9 : 1 / (9 * ((j : ℝ) + 1)) ≤ 1 / 9 := by
        apply one_div_le_one_div_of_le (by norm_num)
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      rw [e]
      linarith
    calc v j = √((j : ℝ) + 1) * (z - U * c j * x) := rfl
      _ ≤ √((j : ℝ) + 1) * ((z - U * c (j + 1) * x) * (1 + 1 / (3 * ((j : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left hD (Real.sqrt_nonneg _)
      _ = (√((j : ℝ) + 1) * (1 + 1 / (3 * ((j : ℝ) + 1)))) * (z - U * c (j + 1) * x) := by
          ring
      _ ≤ √((j : ℝ) + 1 + 1) * (z - U * c (j + 1) * x) :=
          mul_le_mul_of_nonneg_right hs (by linarith [hlow (j + 1)])
      _ = v (j + 1) := by simp only [v]; push_cast; ring_nf
  have hmono : Monotone v := monotone_nat_of_le_succ hstep
  let r : ℕ → ℝ := fun j => κ * v j / 2 ^ j
  have hr : ∀ j, r j = -term κ U x z j := by
    intro j
    simp only [r, v, term, lam]
    ring
  have h0 : ∀ j, 0 ≤ r j := fun j =>
    div_nonneg (mul_nonneg hκ.le (hv0 j)) (by positivity)
  have hrsum : Summable r := by
    have h := (summable_term hκ.le U x z).of_abs.neg
    exact h.congr fun j => (hr j).symm
  have hk : ∀ j, r j ≤ ∑' k, r (k + (j + 1)) := by
    intro j
    conv_lhs => rw [← tsum_geometric_two' (r j)]
    refine Summable.tsum_le_tsum (fun k => ?_) (summable_geometric_two' _)
      ((summable_nat_add_iff (j + 1)).2 hrsum)
    have hm : v j ≤ v (k + (j + 1)) := hmono (by omega)
    calc r j / 2 / 2 ^ k = κ * v j / 2 ^ (k + (j + 1)) := by
          simp only [r]
          rw [pow_add, pow_succ]
          field_simp
      _ ≤ κ * v (k + (j + 1)) / 2 ^ (k + (j + 1)) := by gcongr
  have hr0 : κ * z / 2 ≤ ∑' k, r k := by
    refine le_trans ?_ (hrsum.le_tsum 0 fun j _ => h0 j)
    have := mul_le_mul_of_nonneg_left (hlow 0) hκ.le
    have e : r 0 = κ * (z - U * c 0 * x) := by simp [r, v]
    rw [e]
    linarith
  obtain ⟨ω, hω⟩ := exists_digits h0 hrsum hk (y := -y) (by linarith) (by linarith)
  refine ⟨ω, ?_⟩
  have e : term κ U x z = fun j => -r j := by
    funext j
    rw [hr j, neg_neg]
  rw [e, digitSum_neg, hω, neg_neg]

lemma digitSum_term_eq {κ : ℝ} (hκ : 0 ≤ κ) (U x z : ℝ) (ω : ℕ → Bool) :
    digitSum (term κ U x z) ω
      = digitSum (term κ U 1 0) ω * x + digitSum (term κ U 0 1) ω * z := by
  have h1 := summable_digits (summable_term hκ U 1 0) ω
  have h2 := summable_digits (summable_term hκ U 0 1) ω
  unfold digitSum
  rw [← tsum_mul_right, ← tsum_mul_right,
    ← (h1.mul_right x).tsum_add (h2.mul_right z)]
  refine tsum_congr fun j => ?_
  split_ifs
  · simp only [term]; ring
  · simp

lemma abs_slope_le {κ U : ℝ} (hκ : 0 ≤ κ) (hU : 0 ≤ U) (ω : ℕ → Bool) :
    |digitSum (term κ U 1 0) ω| ≤ U * (κ * C₀) := by
  refine (abs_digitSum_le (summable_term hκ U 1 0) ω).trans ?_
  rw [C₀, ← tsum_mul_left, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun j => ?_) (summable_term hκ U 1 0)
    ((summable_C₀.mul_left κ).mul_left U)
  unfold term
  rw [abs_mul, abs_of_nonneg (lam_nonneg hκ j), mul_one, sub_zero, abs_mul, abs_of_nonneg hU]
  calc lam κ j * (U * |c j|) ≤ (κ * (((j : ℝ) + 2) ^ 2 / 2 ^ j)) * (U * 1) := by
        gcongr
        · exact lam_le hκ j
        · exact abs_c_le j
    _ = U * (κ * (((j : ℝ) + 2) ^ 2 / 2 ^ j)) := by ring

end StarKakeya
