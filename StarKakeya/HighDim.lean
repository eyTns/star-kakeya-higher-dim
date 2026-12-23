import StarKakeya.Motion

/-!
# 보조정리 6: 4차원 이상에서 한 번의 움직임으로 모든 방향 지나기

기본 블록의 평면들은 칸토어 집합의 점으로 번호가 매겨져 있다. 칸토어 집합의 빈틈마다 양 끝의 평면을
일차식으로 이으면 평면들의 연속 곡선이 된다. 새로 더해지는 것은 선분으로 번호가 매겨진 평면족
가산 개뿐이고, 4차원부터는 그런 평면족의 부피가 0이다.

* `continuousOn_interp`: 빈틈을 일차식으로 이은 함수는 연속이다.
* `volume_sweep_digits`, `volume_sweep_segment`: 두 종류의 평면족은 부피가 0이다.
* `exists_null_cap_motion`: 부피 0인 집합 안의 한 움직임이 어떤 열린 집합의 방향을 모두 지난다.
* `exists_null_motion`: 부피 0인 집합 안의 한 움직임이 모든 방향을 지난다.
-/

open MeasureTheory Set Filter Topology

namespace StarKakeya

/-! ### Linear interpolation across the gaps of a compact set of reals -/

section Interpolation

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The last point of `K` up to the time `t`. -/
noncomputable def lastPt (K : Set ℝ) (t : ℝ) : ℝ := sSup (K ∩ Iic t)

/-- The first point of `K` from the time `t` on. -/
noncomputable def nextPt (K : Set ℝ) (t : ℝ) : ℝ := sInf (K ∩ Ici t)

/-- Linear interpolation of `g` across the gaps of `K`. -/
noncomputable def interp (K : Set ℝ) (g : ℝ → W) (t : ℝ) : W :=
  g (lastPt K t)
    + ((t - lastPt K t) / (nextPt K t - lastPt K t)) • (g (nextPt K t) - g (lastPt K t))

variable {K : Set ℝ} {t : ℝ}

lemma lastPt_mem (hK : IsCompact K) (h0 : (0 : ℝ) ∈ K) (ht : t ∈ Icc (0 : ℝ) 1) :
    lastPt K t ∈ K ∧ lastPt K t ≤ t :=
  (hK.inter_right isClosed_Iic).sSup_mem ⟨0, h0, ht.1⟩

lemma nextPt_mem (hK : IsCompact K) (h1 : (1 : ℝ) ∈ K) (ht : t ∈ Icc (0 : ℝ) 1) :
    nextPt K t ∈ K ∧ t ≤ nextPt K t :=
  (hK.inter_right isClosed_Ici).sInf_mem ⟨1, h1, ht.2⟩

lemma le_lastPt (hK : IsCompact K) {k : ℝ} (hk : k ∈ K) (hkt : k ≤ t) : k ≤ lastPt K t :=
  le_csSup (hK.inter_right isClosed_Iic).bddAbove ⟨hk, hkt⟩

lemma nextPt_le (hK : IsCompact K) {k : ℝ} (hk : k ∈ K) (hkt : t ≤ k) : nextPt K t ≤ k :=
  csInf_le (hK.inter_right isClosed_Ici).bddBelow ⟨hk, hkt⟩

lemma interp_of_mem (hK : IsCompact K) (h0 : (0 : ℝ) ∈ K) (g : ℝ → W) (ht : t ∈ Icc (0 : ℝ) 1)
    (htK : t ∈ K) : interp K g t = g t := by
  have h : lastPt K t = t := le_antisymm (lastPt_mem hK h0 ht).2 (le_lastPt hK htK le_rfl)
  unfold interp
  rw [h, sub_self, zero_div, zero_smul, add_zero]

/-- The interpolation weight lies in `[0, 1]`. -/
lemma weight_mem (hK : IsCompact K) (h0 : (0 : ℝ) ∈ K) (h1 : (1 : ℝ) ∈ K)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (t - lastPt K t) / (nextPt K t - lastPt K t) ∈ Icc (0 : ℝ) 1 := by
  have hl := (lastPt_mem hK h0 ht).2
  have hr := (nextPt_mem hK h1 ht).2
  exact ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

lemma interp_mem_segment (hK : IsCompact K) (h0 : (0 : ℝ) ∈ K) (h1 : (1 : ℝ) ∈ K) (g : ℝ → W)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    interp K g t ∈ segment ℝ (g (lastPt K t)) (g (nextPt K t)) := by
  rw [segment_eq_image']
  exact ⟨_, weight_mem hK h0 h1 ht, rfl⟩

/-- All times inside one gap have the same neighbours in `K`. -/
lemma same_gap (hK : IsCompact K) {s : ℝ} (hs : s ∈ Ioo (lastPt K t) (nextPt K t)) :
    lastPt K s = lastPt K t ∧ nextPt K s = nextPt K t := by
  have e1 : K ∩ Iic s = K ∩ Iic t := by
    ext k
    refine ⟨fun ⟨hk, hks⟩ => ⟨hk, ?_⟩, fun ⟨hk, hkt⟩ => ⟨hk, ?_⟩⟩
    · by_contra hcon
      have := nextPt_le hK hk (not_le.1 hcon).le
      exact absurd (this.trans hks) (not_le.2 hs.2)
    · exact (le_lastPt hK hk hkt).trans hs.1.le
  have e2 : K ∩ Ici s = K ∩ Ici t := by
    ext k
    refine ⟨fun ⟨hk, hks⟩ => ⟨hk, ?_⟩, fun ⟨hk, hkt⟩ => ⟨hk, ?_⟩⟩
    · by_contra hcon
      have := le_lastPt hK hk (not_le.1 hcon).le
      exact absurd (le_trans hks this) (not_le.2 hs.1)
    · exact hs.2.le.trans (nextPt_le hK hk hkt)
  exact ⟨by unfold lastPt; rw [e1], by unfold nextPt; rw [e2]⟩

lemma strict_gap (hK : IsCompact K) (h0 : (0 : ℝ) ∈ K) (h1 : (1 : ℝ) ∈ K)
    (ht : t ∈ Icc (0 : ℝ) 1) (htK : t ∉ K) : t ∈ Ioo (lastPt K t) (nextPt K t) := by
  obtain ⟨hl, hl'⟩ := lastPt_mem hK h0 ht
  obtain ⟨hr, hr'⟩ := nextPt_mem hK h1 ht
  exact ⟨lt_of_le_of_ne hl' fun h => htK (h ▸ hl), lt_of_le_of_ne hr' fun h => htK (h ▸ hr)⟩

/-- Outside `K` the interpolation uses only countably many segments, indexed by the rationals. -/
lemma exists_rat_gap (hK : IsCompact K) (h0 : (0 : ℝ) ∈ K) (h1 : (1 : ℝ) ∈ K) (g : ℝ → W)
    (ht : t ∈ Icc (0 : ℝ) 1) (htK : t ∉ K) :
    ∃ q : ℚ, interp K g t ∈ segment ℝ (g (lastPt K q)) (g (nextPt K q)) := by
  have hgap := strict_gap hK h0 h1 ht htK
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (hgap.1.trans hgap.2)
  obtain ⟨e1, e2⟩ := same_gap hK (s := (q : ℝ)) ⟨hq1, hq2⟩
  refine ⟨q, ?_⟩
  rw [e1, e2]
  exact interp_mem_segment hK h0 h1 g ht

/-- An endpoint of the gap that is far from `t₀ ∈ K` has a small weight when `t` is near `t₀`. -/
lemma small_weight {δ η x y : ℝ} (hη : η ≤ δ / 2) (hη0 : 0 < η) (hx : x ≤ η)
    (hy : δ / 2 ≤ y) : x / y ≤ 2 * η / δ := by
  have hδ : 0 < δ := by linarith
  rw [div_le_div_iff₀ (by linarith) hδ]
  nlinarith

/-- **The interpolation is continuous.** -/
lemma continuousOn_interp (hK : IsCompact K) (h0 : (0 : ℝ) ∈ K) (h1 : (1 : ℝ) ∈ K) {g : ℝ → W}
    (hg : ContinuousOn g K) : ContinuousOn (interp K g) (Icc 0 1) := by
  intro t₀ ht₀
  by_cases hmem : t₀ ∈ K
  · -- at a point of `K`
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg
    obtain ⟨B, hB, hBg⟩ : ∃ B : ℝ, 0 < B ∧ ∀ k ∈ K, ‖g k - g t₀‖ ≤ B := by
      refine ⟨|M| + |M| + 1, by positivity, fun k hk => (norm_sub_le _ _).trans ?_⟩
      linarith [(hM k hk).trans (le_abs_self M), (hM t₀ hmem).trans (le_abs_self M)]
    obtain ⟨δ, hδ, hδg⟩ := Metric.continuousWithinAt_iff.1 (hg t₀ hmem) (ε / 3) (by positivity)
    obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ / 2 ∧ 2 * η / δ * B ≤ ε / 3 := by
      refine ⟨min (δ / 2) (δ * ε / (6 * B)), lt_min (by positivity) (by positivity),
        min_le_left _ _, ?_⟩
      have h := min_le_right (δ / 2) (δ * ε / (6 * B))
      calc 2 * min (δ / 2) (δ * ε / (6 * B)) / δ * B
          ≤ 2 * (δ * ε / (6 * B)) / δ * B := by gcongr
        _ = ε / 3 := by field_simp; norm_num
    refine ⟨η, hη0, fun t ht htη => ?_⟩
    rw [Real.dist_eq, abs_lt] at htη
    obtain ⟨hl, hlt⟩ := lastPt_mem hK h0 ht
    obtain ⟨hr, hrt⟩ := nextPt_mem hK h1 ht
    have hw := weight_mem hK h0 h1 ht
    set l := lastPt K t with hldef
    set r := nextPt K t with hrdef
    set θ : ℝ := (t - l) / (r - l) with hθ
    have near : ∀ k ∈ K, |k - t₀| < δ → ‖g k - g t₀‖ ≤ ε / 3 := fun k hk hkd => by
      have := hδg hk (by rwa [Real.dist_eq])
      rw [dist_eq_norm] at this
      exact this.le
    -- the left endpoint
    have cl : (1 - θ) * ‖g l - g t₀‖ ≤ ε / 3 := by
      by_cases hd : |l - t₀| < δ
      · calc (1 - θ) * ‖g l - g t₀‖ ≤ 1 * ‖g l - g t₀‖ := by
              gcongr; linarith [hw.1]
          _ ≤ ε / 3 := by rw [one_mul]; exact near l hl hd
      · have hd' : l ≤ t₀ - δ := by
          rcases le_abs.1 (not_lt.1 hd) with h | h <;> linarith
        have htt : t ≤ t₀ := by
          by_contra hcon
          have := le_lastPt hK hmem (not_le.1 hcon).le
          linarith
        have hrt₀ : r ≤ t₀ := nextPt_le hK hmem htt
        have hrl : 0 < r - l := by linarith
        have e : 1 - θ = (r - t) / (r - l) := by rw [hθ]; field_simp; ring
        rw [e]
        calc (r - t) / (r - l) * ‖g l - g t₀‖ ≤ 2 * η / δ * B :=
              mul_le_mul (small_weight hη1 hη0 (by linarith) (by linarith)) (hBg l hl)
                (norm_nonneg _) (by positivity)
          _ ≤ ε / 3 := hη2
    -- the right endpoint
    have cr : θ * ‖g r - g t₀‖ ≤ ε / 3 := by
      by_cases hd : |r - t₀| < δ
      · calc θ * ‖g r - g t₀‖ ≤ 1 * ‖g r - g t₀‖ := by gcongr; exact hw.2
          _ ≤ ε / 3 := by rw [one_mul]; exact near r hr hd
      · have hd' : t₀ + δ ≤ r := by
          rcases le_abs.1 (not_lt.1 hd) with h | h <;> linarith
        have htt : t₀ ≤ t := by
          by_contra hcon
          have := nextPt_le hK hmem (not_le.1 hcon).le
          linarith
        have hlt₀ : t₀ ≤ l := le_lastPt hK hmem htt
        rw [hθ]
        calc (t - l) / (r - l) * ‖g r - g t₀‖ ≤ 2 * η / δ * B :=
              mul_le_mul (small_weight hη1 hη0 (by linarith) (by linarith)) (hBg r hr)
                (norm_nonneg _) (by positivity)
          _ ≤ ε / 3 := hη2
    have e : interp K g t - interp K g t₀ = (1 - θ) • (g l - g t₀) + θ • (g r - g t₀) := by
      rw [interp_of_mem hK h0 g ht₀ hmem]
      unfold interp
      rw [← hldef, ← hrdef, ← hθ]
      module
    rw [dist_eq_norm, e]
    calc ‖(1 - θ) • (g l - g t₀) + θ • (g r - g t₀)‖
        ≤ ‖(1 - θ) • (g l - g t₀)‖ + ‖θ • (g r - g t₀)‖ := norm_add_le _ _
      _ = (1 - θ) * ‖g l - g t₀‖ + θ * ‖g r - g t₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [hw.2] : 0 ≤ 1 - θ), abs_of_nonneg hw.1]
      _ < ε := by linarith
  · -- inside a gap
    have hgap := strict_gap hK h0 h1 ht₀ hmem
    have hc : ContinuousAt (fun t => g (lastPt K t₀)
        + ((t - lastPt K t₀) / (nextPt K t₀ - lastPt K t₀))
          • (g (nextPt K t₀) - g (lastPt K t₀))) t₀ := by fun_prop
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [Ioo_mem_nhds hgap.1 hgap.2] with s hs
    obtain ⟨e1, e2⟩ := same_gap hK hs
    unfold interp
    rw [e1, e2]

end Interpolation

/-! ### Families of planes -/

section Sweep

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The point with coordinates `(x, z)` on the plane with parameters `w = (α, β, b, σ)`. The plane
is spanned by `v₀ + α v₁` and `v₂ + β v₁ + b`; the last parameter is used for the needle only. -/
def planePt (v : Fin 3 → V) (w : ℝ × ℝ × V × ℝ) (x z : ℝ) : V :=
  x • (v 0 + w.1 • v 1) + z • (v 2 + w.2.1 • v 1 + w.2.2.1)

/-- The pieces `|z| ≤ U |x|` of the planes whose parameters lie in `S`. -/
def sweep (U : ℝ) (v : Fin 3 → V) (S : Set (ℝ × ℝ × V × ℝ)) : Set V :=
  {p | |inner ℝ (v 2) p| ≤ U * |inner ℝ (v 0) p| ∧
    ∃ w ∈ S, p = planePt v w (inner ℝ (v 0) p) (inner ℝ (v 2) p)}

lemma sweep_mono {U : ℝ} {v : Fin 3 → V} {S T : Set (ℝ × ℝ × V × ℝ)} (h : S ⊆ T) :
    sweep U v S ⊆ sweep U v T := fun _ ⟨h1, w, hw, hp⟩ => ⟨h1, w, h hw, hp⟩

lemma isClosed_sweep (U : ℝ) (v : Fin 3 → V) {S : Set (ℝ × ℝ × V × ℝ)} (hS : IsCompact S) :
    IsClosed (sweep U v S) := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let Q : Set (V × S) := {q | |inner ℝ (v 2) q.1| ≤ U * |inner ℝ (v 0) q.1| ∧
    q.1 = planePt v q.2 (inner ℝ (v 0) q.1) (inner ℝ (v 2) q.1)}
  have ci : ∀ i, Continuous fun q : V × S => (inner ℝ (v i) q.1 : ℝ) := fun i =>
    continuous_const.inner continuous_fst
  have cw : Continuous fun q : V × S => (q.2 : ℝ × ℝ × V × ℝ) :=
    continuous_subtypeVal.comp continuous_snd
  have hQ : IsClosed Q := by
    refine (isClosed_le (ci 2).abs (continuous_const.mul (ci 0).abs)).inter
      (isClosed_eq continuous_fst ?_)
    exact ((ci 0).smul (continuous_const.add (cw.fst.smul continuous_const))).add
      ((ci 2).smul ((continuous_const.add (cw.snd.fst.smul continuous_const)).add
        cw.snd.snd.fst))
  have e : sweep U v S = Prod.fst '' Q := by
    ext p
    constructor
    · rintro ⟨h1, w, hw, hp⟩
      exact ⟨(p, ⟨w, hw⟩), ⟨h1, hp⟩, rfl⟩
    · rintro ⟨⟨q, w⟩, ⟨h1, hp⟩, rfl⟩
      exact ⟨h1, w, w.2, hp⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ hQ

lemma starConvex_sweep (U : ℝ) (v : Fin 3 → V) (S : Set (ℝ × ℝ × V × ℝ)) :
    StarConvex ℝ 0 (sweep U v S) := by
  rw [starConvex_zero_iff]
  rintro p ⟨h1, w, hw, hp⟩ a ha0 -
  refine ⟨?_, w, hw, ?_⟩
  · rw [inner_smul_right, inner_smul_right, abs_mul, abs_mul]
    calc |a| * |inner ℝ (v 2) p| ≤ |a| * (U * |inner ℝ (v 0) p|) := by gcongr
      _ = U * (|a| * |inner ℝ (v 0) p|) := by ring
  · nth_rewrite 1 [hp]
    rw [inner_smul_right, inner_smul_right]
    simp only [planePt, smul_add, smul_smul, mul_assoc]

/-- The planes over the digit sums are the planes of the basic block, up to a shear in the
directions orthogonal to `v`, so they form a null set. -/
lemma volume_sweep_digits [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {κ U : ℝ}
    (hκ : 0 ≤ κ) (hU : 0 < U) {v : Fin 3 → V} (hv : Orthonormal ℝ v)
    {S : Set (ℝ × ℝ × V × ℝ)} (hS : ∀ w ∈ S, (∀ i, inner ℝ (v i) w.2.2.1 = 0) ∧
      ∃ ω, w.1 = digitSum (term κ U 1 0) ω ∧ w.2.1 = digitSum (term κ U 0 1) ω) :
    volume (sweep U v S) = 0 := by
  have hne : (ℝ ∙ v 0)ᗮ ≠ ⊤ := by
    rw [Ne, Submodule.orthogonal_eq_top_iff, Submodule.span_singleton_eq_bot]
    exact hv.ne_zero 0
  refine measure_mono_null (t := slab κ U v ∪ ((ℝ ∙ v 0)ᗮ : Submodule ℝ V)) ?_
    (measure_union_null (volume_slab hκ hU hv) (Measure.addHaar_submodule volume _ hne))
  rintro p ⟨h1, w, hw, hp⟩
  by_cases h0 : inner ℝ (v 0) p = 0
  · exact Or.inr (Submodule.mem_orthogonal_singleton_iff_inner_right.2 h0)
  · obtain ⟨hb, ω, hω1, hω2⟩ := hS w hw
    refine Or.inl ⟨h0, h1, ω, ?_⟩
    have h10 : inner ℝ (v 1) (v 0) = 0 := hv.2 (by decide)
    have h12 : inner ℝ (v 1) (v 2) = 0 := hv.2 (by decide)
    have h11 : inner ℝ (v 1) (v 1) = 1 := by rw [real_inner_self_eq_norm_sq, hv.1 1, one_pow]
    have h := congrArg (fun q => (inner ℝ (v 1) q : ℝ)) hp
    simp only [planePt, inner_add_right, inner_smul_right, h10, h11, h12, hb 1] at h
    rw [digitSum_term_eq hκ, ← hω1, ← hω2]
    linarith

lemma isAddHaarMeasure_volume_prod : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure volume volume

/-- A segment in the plane has area zero. -/
lemma volume_segment_prod (A B : ℝ × ℝ) : volume (segment ℝ A B) = 0 := by
  have := isAddHaarMeasure_volume_prod
  have hne : Submodule.span ℝ {B - A} ≠ ⊤ := by
    intro h
    have h1 := finrank_span_finset_le_card (R := ℝ) ({B - A} : Finset (ℝ × ℝ))
    rw [Finset.coe_singleton, Set.finrank, h, finrank_top, Module.finrank_prod,
      Module.finrank_self, Finset.card_singleton] at h1
    omega
  have hsub : segment ℝ A B ⊆ (fun p => -A + p) ⁻¹' (Submodule.span ℝ {B - A} : Set (ℝ × ℝ)) := by
    rw [segment_eq_image']
    rintro _ ⟨θ, -, rfl⟩
    change -A + (A + θ • (B - A)) ∈ Submodule.span ℝ {B - A}
    rw [neg_add_cancel_left]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine measure_mono_null hsub ?_
  rw [measure_preimage_add]
  exact Measure.addHaar_submodule volume _ hne

/-- The planes whose parameters run through one segment form a null set, as soon as there is a
fourth direction `n`. -/
lemma volume_sweep_segment [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (U : ℝ)
    {v : Fin 3 → V} (hv : Orthonormal ℝ v) {n : V} (hn : ‖n‖ = 1)
    (hvn : ∀ i, inner ℝ (v i) n = 0) (A B : ℝ × ℝ × V × ℝ) :
    volume (sweep U v (segment ℝ A B)) = 0 := by
  have hcomp : IsCompact (segment ℝ A B) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  have h01 : inner ℝ (v 0) (v 1) = 0 := hv.2 (by decide)
  have h21 : inner ℝ (v 2) (v 1) = 0 := hv.2 (by decide)
  have h10 : inner ℝ (v 1) (v 0) = 0 := hv.2 (by decide)
  have h12 : inner ℝ (v 1) (v 2) = 0 := hv.2 (by decide)
  have h11 : inner ℝ (v 1) (v 1) = 1 := by rw [real_inner_self_eq_norm_sq, hv.1 1, one_pow]
  have hnv : ∀ i, inner ℝ n (v i) = 0 := fun i => by rw [real_inner_comm]; exact hvn i
  have hnn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  let L : ℝ × ℝ →ₗ[ℝ] V :=
    (LinearMap.toSpanSingleton ℝ V (v 1)).coprod (LinearMap.toSpanSingleton ℝ V n)
  have hL : ∀ q : ℝ × ℝ, L q = q.1 • v 1 + q.2 • n := fun q => by simp [L]
  have := isAddHaarMeasure_volume_prod
  have h : ∀ᵐ p ∂(volume : Measure V), p ∈ (sweep U v (segment ℝ A B))ᶜ := by
    refine ae_mem_of_ae_add_linearMap_mem L (volume : Measure (ℝ × ℝ)) volume
      (isClosed_sweep U v hcomp).measurableSet.compl (fun y => ?_)
    rw [ae_iff]
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = inner ℝ (v 0) y := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = inner ℝ (v 2) y := ⟨_, rfl⟩
    let T : ℝ × ℝ × V × ℝ → ℝ × ℝ := fun w =>
      (x * w.1 + z * w.2.1 + z * inner ℝ (v 1) w.2.2.1 - inner ℝ (v 1) y,
        z * inner ℝ n w.2.2.1 - inner ℝ n y)
    refine measure_mono_null (t := segment ℝ (T A) (T B)) ?_ (volume_segment_prod _ _)
    intro q hq
    simp only [mem_ofPred_eq, mem_compl_iff, not_not] at hq
    obtain ⟨-, w, hw, hp⟩ := hq
    rw [hL] at hp
    have c0 : inner ℝ (v 0) (y + (q.1 • v 1 + q.2 • n)) = x := by
      simp only [inner_add_right, inner_smul_right, h01, hvn 0, hx]; ring
    have c2 : inner ℝ (v 2) (y + (q.1 • v 1 + q.2 • n)) = z := by
      simp only [inner_add_right, inner_smul_right, h21, hvn 2, hz]; ring
    rw [c0, c2] at hp
    have c1 := congrArg (fun q => (inner ℝ (v 1) q : ℝ)) hp
    have cn := congrArg (fun q => (inner ℝ n q : ℝ)) hp
    simp only [planePt, inner_add_right, inner_smul_right, h10, h11, h12, hvn, hnv, hnn] at c1 cn
    have hqT : q = T w := Prod.ext (by simp only [T]; linarith) (by simp only [T]; linarith)
    rw [hqT]
    rw [segment_eq_image'] at hw ⊢
    obtain ⟨θ, hθ, rfl⟩ := hw
    refine ⟨θ, hθ, ?_⟩
    refine Prod.ext ?_ ?_
    · simp only [T, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul, inner_add_right, inner_smul_right, inner_sub_right]
      ring
    · simp only [T, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul, inner_add_right, inner_smul_right, inner_sub_right]
      ring
  rw [ae_iff] at h
  simpa using h

/-! ### The needle in each plane -/

/-- The allowed parameters. They form a convex set. -/
def params (v : Fin 3 → V) (A τ : ℝ) : Set (ℝ × ℝ × V × ℝ) :=
  {w | |w.1| ≤ A ∧ (∀ i, inner ℝ (v i) w.2.2.1 = 0) ∧ |w.2.2.2| ≤ τ}

lemma convex_params (v : Fin 3 → V) (A τ : ℝ) : Convex ℝ (params v A τ) := by
  have key : ∀ (M p q a b : ℝ), |p| ≤ M → |q| ≤ M → 0 ≤ a → 0 ≤ b → a + b = 1 →
      |a * p + b * q| ≤ M := by
    intro M p q a b hp hq ha hb hab
    calc |a * p + b * q| ≤ |a * p| + |b * q| := abs_add_le _ _
      _ = a * |p| + b * |q| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * M + b * M := by gcongr
      _ = M := by rw [← add_mul, hab, one_mul]
  rintro w ⟨h1, h2, h3⟩ w' ⟨h1', h2', h3'⟩ a b ha hb hab
  refine ⟨?_, fun i => ?_, ?_⟩
  · simpa using key A w.1 w'.1 a b h1 h1' ha hb hab
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, inner_add_right,
      inner_smul_right, h2 i, h2' i, mul_zero, add_zero]
  · simpa using key τ w.2.2.2 w'.2.2.2 a b h3 h3' ha hb hab

/-- The direction of the needle in the plane with parameters `w`, not yet normalised. -/
def dirV (v : Fin 3 → V) (w : ℝ × ℝ × V × ℝ) : V := planePt v w w.2.2.2 1

/-- The needle in the plane with parameters `w`; its midpoint is `(1 / U) • (v₀ + α v₁)`. -/
noncomputable def needleAt (U : ℝ) (v : Fin 3 → V) (w : ℝ × ℝ × V × ℝ) : V × V :=
  ((1 / U) • (v 0 + w.1 • v 1) - (1 / 2 : ℝ) • (‖dirV v w‖⁻¹ • dirV v w),
    ‖dirV v w‖⁻¹ • dirV v w)

lemma inner_planePt {v : Fin 3 → V} (hv : Orthonormal ℝ v) {w : ℝ × ℝ × V × ℝ}
    (hb : ∀ i, inner ℝ (v i) w.2.2.1 = 0) (x z : ℝ) :
    inner ℝ (v 0) (planePt v w x z) = x ∧ inner ℝ (v 2) (planePt v w x z) = z := by
  have h00 : inner ℝ (v 0) (v 0) = 1 := by rw [real_inner_self_eq_norm_sq, hv.1 0, one_pow]
  have h22 : inner ℝ (v 2) (v 2) = 1 := by rw [real_inner_self_eq_norm_sq, hv.1 2, one_pow]
  have h01 : inner ℝ (v 0) (v 1) = 0 := hv.2 (by decide)
  have h02 : inner ℝ (v 0) (v 2) = 0 := hv.2 (by decide)
  have h20 : inner ℝ (v 2) (v 0) = 0 := hv.2 (by decide)
  have h21 : inner ℝ (v 2) (v 1) = 0 := hv.2 (by decide)
  constructor
  · simp only [planePt, inner_add_right, inner_smul_right, h00, h01, h02, hb 0]; ring
  · simp only [planePt, inner_add_right, inner_smul_right, h20, h21, h22, hb 2]; ring

lemma one_le_norm_dirV {v : Fin 3 → V} (hv : Orthonormal ℝ v) {w : ℝ × ℝ × V × ℝ}
    (hb : ∀ i, inner ℝ (v i) w.2.2.1 = 0) : 1 ≤ ‖dirV v w‖ := by
  have h : inner ℝ (v 2) (dirV v w) = 1 := (inner_planePt hv hb _ _).2
  calc (1 : ℝ) = |inner ℝ (v 2) (dirV v w)| := by rw [h, abs_one]
    _ ≤ ‖v 2‖ * ‖dirV v w‖ := abs_real_inner_le_norm _ _
    _ = ‖dirV v w‖ := by rw [hv.1 2, one_mul]

lemma needleAt_mem {U R A : ℝ} (hU : 0 < U) (hR : 1 / 2 + 1 / U * (1 + A) ≤ R)
    {v : Fin 3 → V} (hv : Orthonormal ℝ v) {S : Set (ℝ × ℝ × V × ℝ)} {w : ℝ × ℝ × V × ℝ}
    (hwS : w ∈ S) (hw : w ∈ params v A (1 / (2 * U))) :
    needleAt U v w ∈ Needles (Metric.closedBall 0 R ∩ sweep U v S) := by
  obtain ⟨hα, hb, hσ⟩ := hw
  have hN := one_le_norm_dirV hv hb
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ‖dirV v w‖⁻¹ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ inv_nonneg.2 (norm_nonneg _)
  have hM1 : M ≤ 1 := hM ▸ inv_le_one_of_one_le₀ hN
  have he : ‖M • dirV v w‖ = 1 := by
    rw [hM]
    exact norm_smul_inv_norm (norm_pos_iff.1 (by linarith))
  have hq : needleAt U v w = ((1 / U) • (v 0 + w.1 • v 1) - (1 / 2 : ℝ) • (M • dirV v w),
      M • dirV v w) := by rw [hM]; rfl
  rw [hq]
  refine ⟨he, ?_⟩
  rw [segment_eq_image']
  rintro _ ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = θ - 1 / 2 := ⟨_, rfl⟩
  have hs' : |s| ≤ 1 / 2 := abs_le.2 ⟨by rw [hs]; linarith, by rw [hs]; linarith⟩
  have hp : (1 / U) • (v 0 + w.1 • v 1) - (1 / 2 : ℝ) • (M • dirV v w)
      + θ • ((1 / U) • (v 0 + w.1 • v 1) - (1 / 2 : ℝ) • (M • dirV v w) + M • dirV v w
        - ((1 / U) • (v 0 + w.1 • v 1) - (1 / 2 : ℝ) • (M • dirV v w)))
      = (1 / U) • (v 0 + w.1 • v 1) + s • (M • dirV v w) := by
    rw [hs, sub_smul, add_sub_cancel_left]
    abel
  have hp' : (1 / U) • (v 0 + w.1 • v 1) + s • (M • dirV v w)
      = planePt v w (1 / U + s * M * w.2.2.2) (s * M) := by
    simp only [dirV, planePt]
    module
  simp only [hp]
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    calc ‖(1 / U) • (v 0 + w.1 • v 1) + s • (M • dirV v w)‖
        ≤ ‖(1 / U) • (v 0 + w.1 • v 1)‖ + ‖s • (M • dirV v w)‖ := norm_add_le _ _
      _ = 1 / U * ‖v 0 + w.1 • v 1‖ + |s| := by
          rw [norm_smul, norm_smul s, he, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (by positivity : 0 < 1 / U)]
      _ ≤ 1 / U * (‖v 0‖ + ‖w.1 • v 1‖) + 1 / 2 := by
          gcongr; exact norm_add_le _ _
      _ = 1 / U * (1 + |w.1|) + 1 / 2 := by
          rw [norm_smul, hv.1 0, hv.1 1, Real.norm_eq_abs, mul_one]
      _ ≤ 1 / U * (1 + A) + 1 / 2 := by gcongr
      _ ≤ R := by linarith
  · rw [hp']
    obtain ⟨i0, i2⟩ := inner_planePt hv hb (1 / U + s * M * w.2.2.2) (s * M)
    refine ⟨?_, w, hwS, by rw [i0, i2]⟩
    rw [i0, i2]
    have hsM : |s * M| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hM0]
      calc |s| * M ≤ 1 / 2 * 1 := by gcongr
        _ = 1 / 2 := mul_one _
    have hsmall : |s * M * w.2.2.2| ≤ 1 / (4 * U) := by
      rw [abs_mul]
      calc |s * M| * |w.2.2.2| ≤ 1 / 2 * (1 / (2 * U)) := by gcongr
        _ = 1 / (4 * U) := by field_simp; norm_num
    have hpos : 3 / (4 * U) ≤ 1 / U + s * M * w.2.2.2 := by
      have h34 : 3 / (4 * U) = 1 / U - 1 / (4 * U) := by field_simp; norm_num
      linarith [(abs_le.1 hsmall).1]
    calc |s * M| ≤ 1 / 2 := hsM
      _ ≤ U * (3 / (4 * U)) := by
          have : U * (3 / (4 * U)) = 3 / 4 := by field_simp
          rw [this]; norm_num
      _ ≤ U * |1 / U + s * M * w.2.2.2| := by
          gcongr
          exact hpos.trans (le_abs_self _)

end Sweep

/-! ### The curve of parameters -/

lemma one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  refine mem_iInter.2 fun n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [preCantorSet_succ]
    exact Or.inr ⟨1, ih, by norm_num⟩

section ParamCurve

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A continuous curve over the Cantor set that runs through all required parameters. -/
lemma exists_param_curve {κ : ℝ} (hκ : 0 ≤ κ) (U : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (v : Fin 3 → V) :
    ∃ g : ℝ → ℝ × ℝ × V × ℝ, ContinuousOn g cantorSet ∧
      (∀ t ∈ cantorSet, (∀ i, inner ℝ (v i) (g t).2.2.1 = 0) ∧ |(g t).2.2.2| ≤ τ ∧
        ∃ ω, (g t).1 = digitSum (term κ U 1 0) ω ∧ (g t).2.1 = digitSum (term κ U 0 1) ω) ∧
      ∀ (ω : ℕ → Bool) (b : V) (σ : ℝ), (∀ i, inner ℝ (v i) b = 0) → ‖b‖ ≤ 1 → |σ| ≤ τ →
        ∃ t ∈ cantorSet, g t = (digitSum (term κ U 1 0) ω, digitSum (term κ U 0 1) ω, b, σ) := by
  classical
  let C₁ : Set V := Metric.closedBall 0 1 ∩ ⋂ i, {b : V | (inner ℝ (v i) b : ℝ) = 0}
  have hC₁ : IsCompact C₁ := (isCompact_closedBall 0 1).inter_right
    (isClosed_iInter fun i => isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  let F : (ℕ → Bool) × (V × ℝ) → ℝ × ℝ × V × ℝ := fun q =>
    (digitSum (term κ U 1 0) q.1, digitSum (term κ U 0 1) q.1, q.2.1, q.2.2)
  have hF : Continuous F :=
    ((continuous_digitSum (summable_term hκ U 1 0)).comp continuous_fst).prodMk
      (((continuous_digitSum (summable_term hκ U 0 1)).comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)))
  let C : Set (ℝ × ℝ × V × ℝ) := F '' (univ ×ˢ (C₁ ×ˢ Icc (-τ) τ))
  have hC : IsCompact C := (isCompact_univ.prod (hC₁.prod isCompact_Icc)).image hF
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have : Nonempty C := ⟨⟨F (fun _ => false, 0, 0), ⟨_, ⟨mem_univ _,
    ⟨⟨Metric.mem_closedBall_self zero_le_one, mem_iInter.2 fun i => inner_zero_right _⟩,
      ⟨by linarith, hτ⟩⟩⟩, rfl⟩⟩⟩
  obtain ⟨f, hf, hfs⟩ := exists_nat_bool_continuous_surjective_of_compact C
  let g : ℝ → ℝ × ℝ × V × ℝ := fun t =>
    if h : t ∈ cantorSet then (f (cantorSetHomeomorphNatToBool ⟨t, h⟩) : ℝ × ℝ × V × ℝ) else 0
  have hg : ∀ t : cantorSet, g t = f (cantorSetHomeomorphNatToBool t) := fun t => by
    simp only [g, dite_eq_left t.2, Subtype.coe_eta]
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : cantorSet.domRestrict g
        = fun t => (f (cantorSetHomeomorphNatToBool t) : ℝ × ℝ × V × ℝ) := funext hg
    rw [e]
    exact continuous_subtypeVal.comp (hf.comp cantorSetHomeomorphNatToBool.continuous)
  · intro t ht
    obtain ⟨⟨ω, b, σ⟩, ⟨-, hb, hσ⟩, h⟩ := (f (cantorSetHomeomorphNatToBool ⟨t, ht⟩)).2
    rw [hg ⟨t, ht⟩, ← h]
    exact ⟨fun i => mem_iInter.1 hb.2 i, abs_le.2 hσ, ω, rfl, rfl⟩
  · intro ω b σ hb hb1 hσ
    obtain ⟨ω', hω'⟩ := hfs ⟨F (ω, b, σ), ⟨_, ⟨mem_univ _,
      ⟨⟨mem_closedBall_zero_iff.2 hb1, mem_iInter.2 hb⟩, abs_le.1 hσ⟩⟩, rfl⟩⟩
    obtain ⟨t, ht⟩ := cantorSetHomeomorphNatToBool.surjective ω'
    exact ⟨t, t.2, by rw [hg t, ht, hω']⟩

end ParamCurve

/-! ### A null set with one motion through an open set of directions -/

section FourDim

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The part of a vector orthogonal to `v`. -/
def rest (v : Fin 3 → V) (e : V) : V :=
  e - (inner ℝ (v 0) e • v 0 + inner ℝ (v 1) e • v 1 + inner ℝ (v 2) e • v 2)

omit [FiniteDimensional ℝ V] in
lemma inner_rest {v : Fin 3 → V} (hv : Orthonormal ℝ v) (e : V) (i : Fin 3) :
    inner ℝ (v i) (rest v e) = 0 := by
  have h00 : inner ℝ (v 0) (v 0) = 1 := by rw [real_inner_self_eq_norm_sq, hv.1 0, one_pow]
  have h11 : inner ℝ (v 1) (v 1) = 1 := by rw [real_inner_self_eq_norm_sq, hv.1 1, one_pow]
  have h22 : inner ℝ (v 2) (v 2) = 1 := by rw [real_inner_self_eq_norm_sq, hv.1 2, one_pow]
  have h01 : inner ℝ (v 0) (v 1) = 0 := hv.2 (by decide)
  have h02 : inner ℝ (v 0) (v 2) = 0 := hv.2 (by decide)
  have h10 : inner ℝ (v 1) (v 0) = 0 := hv.2 (by decide)
  have h12 : inner ℝ (v 1) (v 2) = 0 := hv.2 (by decide)
  have h20 : inner ℝ (v 2) (v 0) = 0 := hv.2 (by decide)
  have h21 : inner ℝ (v 2) (v 1) = 0 := hv.2 (by decide)
  fin_cases i <;>
    simp only [rest, inner_sub_right, inner_add_right, inner_smul_right, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, h00, h11, h22, h01, h02, h10, h12, h20, h21] <;> ring

/-- The directions served by the null set below. -/
def openCone (κ U : ℝ) (v : Fin 3 → V) : Set V :=
  goodCone κ U v ∩ {e | ‖rest v e‖ < inner ℝ (v 2) e}

omit [FiniteDimensional ℝ V] in
lemma isOpen_openCone (κ U : ℝ) (v : Fin 3 → V) : IsOpen (openCone κ U v) := by
  have ci : ∀ i, Continuous fun e : V => (inner ℝ (v i) e : ℝ) := fun i =>
    continuous_const.inner continuous_id
  have cr : Continuous fun e : V => rest v e :=
    continuous_id.sub ((((ci 0).smul continuous_const).add ((ci 1).smul continuous_const)).add
      ((ci 2).smul continuous_const))
  exact (isOpen_goodCone κ U v).inter (isOpen_lt cr.norm (ci 2))

omit [FiniteDimensional ℝ V] in
lemma exists_unit_mem_openCone {κ U : ℝ} (hκ : 0 < κ) (hU : 0 < U) {v : Fin 3 → V}
    (hv : Orthonormal ℝ v) : ∃ w : V, ‖w‖ = 1 ∧ w ∈ openCone κ U v := by
  obtain ⟨w, hw1, hwO, hws⟩ := exists_unit_mem_goodCone hκ hU hv
  refine ⟨w, hw1, hwO, ?_⟩
  have h : rest v w = 0 := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hws
    have hi : ∀ i, inner ℝ (v i) w = c i := fun i => by
      rw [← hc]; exact hv.inner_right_fintype c i
    rw [rest, hi, hi, hi, ← hc, Fin.sum_univ_three, sub_self]
  change ‖rest v w‖ < _
  rw [h, norm_zero]
  exact hwO.1

omit [FiniteDimensional ℝ V] in
/-- Every direction of the cone is the direction of the needle for some allowed parameter. -/
lemma exists_param_of_mem {κ U : ℝ} (hκ : 0 < κ) (hU : 0 < U) {v : Fin 3 → V}
    (hv : Orthonormal ℝ v) {e : V} (he : ‖e‖ = 1) (heO : e ∈ openCone κ U v) :
    ∃ (ω : ℕ → Bool) (b : V) (σ : ℝ), (∀ i, inner ℝ (v i) b = 0) ∧ ‖b‖ ≤ 1 ∧
      |σ| ≤ 1 / (2 * U) ∧
      (needleAt U v (digitSum (term κ U 1 0) ω, digitSum (term κ U 0 1) ω, b, σ)).2 = e := by
  obtain ⟨⟨h2, h0, h1, h1'⟩, hr⟩ := heO
  change ‖rest v e‖ < inner ℝ (v 2) e at hr
  obtain ⟨ω, hω⟩ := exists_digitSum_term_eq hκ hU h2 h0.le h1.le h1'.le
  rw [digitSum_term_eq hκ.le] at hω
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = inner ℝ (v 2) e := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = inner ℝ (v 0) e := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = digitSum (term κ U 1 0) ω := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = digitSum (term κ U 0 1) ω := ⟨_, rfl⟩
  rw [← hz, ← hx, ← hα, ← hβ] at hω
  rw [← hz] at h2 h0 hr
  rw [← hx] at h0
  have hzi : 0 < z⁻¹ := inv_pos.2 h2
  refine ⟨ω, z⁻¹ • rest v e, z⁻¹ * x, fun i => ?_, ?_, ?_, ?_⟩
  · rw [inner_smul_right, inner_rest hv, mul_zero]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hzi]
    calc z⁻¹ * ‖rest v e‖ ≤ z⁻¹ * z := by gcongr
      _ = 1 := inv_mul_cancel₀ h2.ne'
  · rw [abs_mul, abs_of_pos hzi]
    calc z⁻¹ * |x| ≤ z⁻¹ * (z / (2 * U)) := by gcongr
      _ = 1 / (2 * U) := by field_simp
  · rw [← hα, ← hβ]
    have hd : dirV v (α, β, z⁻¹ • rest v e, z⁻¹ * x) = z⁻¹ • e := by
      have h3 : z⁻¹ * x * α + β = z⁻¹ * inner ℝ (v 1) e := by
        rw [← hω]; field_simp
      calc dirV v (α, β, z⁻¹ • rest v e, z⁻¹ * x)
          = (z⁻¹ * x) • v 0 + (z⁻¹ * x * α + β) • v 1 + v 2 + z⁻¹ • rest v e := by
            simp only [dirV, planePt]; module
        _ = z⁻¹ • e := by
            rw [h3, rest, ← hz, ← hx]
            have h4 : v 2 = (z⁻¹ * z) • v 2 := by rw [inv_mul_cancel₀ h2.ne', one_smul]
            nth_rewrite 1 [h4]
            module
    change ‖dirV v (α, β, z⁻¹ • rest v e, z⁻¹ * x)‖⁻¹
      • dirV v (α, β, z⁻¹ • rest v e, z⁻¹ * x) = e
    rw [hd, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hzi, inv_inv, smul_smul,
      mul_inv_cancel₀ h2.ne', one_smul]

variable [MeasurableSpace V] [BorelSpace V]

/-- **The four-dimensional block.** A null set, star-shaped about the origin, in which one
continuous motion of the needle runs through a whole open set of directions. -/
lemma exists_null_cap_motion (h4 : 4 ≤ Module.finrank ℝ V) {R : ℝ} (hR : 1 / 2 < R) :
    ∃ (O : Set V) (w₀ : V) (E : Set V) (Γ : ℝ → V × V), IsOpen O ∧ ‖w₀‖ = 1 ∧ w₀ ∈ O ∧
      volume E = 0 ∧ StarConvex ℝ 0 E ∧ E ⊆ Metric.closedBall 0 R ∧ Continuous Γ ∧
      (∀ t, Γ t ∈ Needles E) ∧ ∀ u ∈ O, ‖u‖ = 1 → ∃ t ∈ Icc (0 : ℝ) 1, (Γ t).2 = u := by
  -- four orthonormal vectors
  obtain ⟨v', hv'⟩ : ∃ v' : Fin 4 → V, Orthonormal ℝ v' :=
    ⟨(stdOrthonormalBasis ℝ V) ∘ Fin.castLE h4,
      (stdOrthonormalBasis ℝ V).orthonormal.comp _ (Fin.castLE_injective h4)⟩
  obtain ⟨v, hvdef⟩ : ∃ v : Fin 3 → V, v = v' ∘ Fin.castSucc := ⟨_, rfl⟩
  have hv : Orthonormal ℝ v := hvdef ▸ hv'.comp _ (Fin.castSucc_injective 3)
  have hn : ‖v' (Fin.last 3)‖ = 1 := hv'.1 _
  have hvn : ∀ i, inner ℝ (v i) (v' (Fin.last 3)) = 0 := fun i => by
    rw [hvdef]; exact hv'.2 (Fin.castSucc_lt_last i).ne
  -- the parameters
  have hC := C₀_nonneg
  have hδ : 0 < R - 1 / 2 := by linarith
  obtain ⟨U, hU, hU2⟩ : ∃ U : ℝ, 0 < U ∧ 1 / U = (R - 1 / 2) / 2 :=
    ⟨2 / (R - 1 / 2), by positivity, by rw [one_div_div]⟩
  obtain ⟨κ, hκ, hκ2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * C₀ ≤ (R - 1 / 2) / 2 := by
    refine ⟨(R - 1 / 2) / 2 / (C₀ + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hpar : 1 / 2 + 1 / U * (1 + U * (κ * C₀)) ≤ R := by
    have : 1 / U * (1 + U * (κ * C₀)) = 1 / U + κ * C₀ := by field_simp
    rw [this, hU2]; linarith
  obtain ⟨w₀, hw₀, hw₀O⟩ := exists_unit_mem_openCone hκ hU hv
  -- the curve of parameters, first over the Cantor set, then over the unit interval
  obtain ⟨g, hgc, hgp, hgs⟩ := exists_param_curve hκ.le U (τ := 1 / (2 * U)) (by positivity) v
  have k0 := zero_mem_cantorSet
  have k1 := one_mem_cantorSet
  have hK : IsCompact cantorSet := isCompact_cantorSet
  have hKI : ∀ t ∈ cantorSet, t ∈ Icc (0 : ℝ) 1 := fun t ht => cantorSet_subset_unitInterval ht
  have hgP : ∀ t ∈ cantorSet, g t ∈ params v (U * (κ * C₀)) (1 / (2 * U)) := by
    intro t ht
    obtain ⟨hb, hσ, ω, hω, -⟩ := hgp t ht
    exact ⟨by rw [hω]; exact abs_slope_le hκ.le hU.le ω, hb, hσ⟩
  have hGc : ContinuousOn (interp cantorSet g) (Icc 0 1) := continuousOn_interp hK k0 k1 hgc
  have hGP : ∀ t ∈ Icc (0 : ℝ) 1,
      interp cantorSet g t ∈ params v (U * (κ * C₀)) (1 / (2 * U)) := fun t ht =>
    (convex_params v _ _).segment_subset (hgP _ (lastPt_mem hK k0 ht).1)
      (hgP _ (nextPt_mem hK k1 ht).1) (interp_mem_segment hK k0 k1 g ht)
  obtain ⟨S, hS⟩ : ∃ S, S = interp cantorSet g '' Icc 0 1 := ⟨_, rfl⟩
  -- the set is null
  have hnull : volume (sweep U v S) = 0 := by
    have hsub : sweep U v S ⊆ sweep U v (g '' cantorSet) ∪
        ⋃ q : ℚ, sweep U v (segment ℝ (g (lastPt cantorSet q)) (g (nextPt cantorSet q))) := by
      rintro p ⟨h1, w, hw, hp⟩
      rw [hS] at hw
      obtain ⟨t, ht, rfl⟩ := hw
      by_cases htK : t ∈ cantorSet
      · refine Or.inl ⟨h1, _, ⟨t, htK, rfl⟩, ?_⟩
        rwa [interp_of_mem hK k0 g ht htK] at hp
      · obtain ⟨q, hq⟩ := exists_rat_gap hK k0 k1 g ht htK
        exact Or.inr (mem_iUnion.2 ⟨q, h1, _, hq, hp⟩)
    refine measure_mono_null hsub (measure_union_null ?_ (measure_iUnion_null fun q => ?_))
    · refine volume_sweep_digits hκ.le hU hv ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨(hgp t ht).1, (hgp t ht).2.2⟩
    · exact volume_sweep_segment U hv hn hvn _ _
  -- the motion
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ × ℝ × V × ℝ,
      G = fun t => interp cantorSet g (projIcc (0 : ℝ) 1 zero_le_one t) := ⟨_, rfl⟩
  have hG : Continuous G := by
    rw [hGdef]
    exact hGc.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) fun t =>
      (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hGm : ∀ t, G t ∈ S ∧ G t ∈ params v (U * (κ * C₀)) (1 / (2 * U)) := fun t => by
    rw [hGdef, hS]
    exact ⟨mem_image_of_mem _ (projIcc (0 : ℝ) 1 zero_le_one t).2,
      hGP _ (projIcc (0 : ℝ) 1 zero_le_one t).2⟩
  have hdir : Continuous fun t => dirV v (G t) :=
    (hG.snd.snd.snd.smul (continuous_const.add (hG.fst.smul continuous_const))).add
      (continuous_const.smul ((continuous_const.add (hG.snd.fst.smul continuous_const)).add
        hG.snd.snd.fst))
  have hdir' : Continuous fun t => ‖dirV v (G t)‖⁻¹ • dirV v (G t) :=
    (hdir.norm.inv₀ fun t => by
      have := one_le_norm_dirV hv (hGm t).2.2.1
      linarith).smul hdir
  refine ⟨openCone κ U v, w₀, Metric.closedBall 0 R ∩ sweep U v S, fun t => needleAt U v (G t),
    isOpen_openCone κ U v, hw₀, hw₀O, measure_mono_null inter_subset_right hnull, ?_,
    inter_subset_left, ?_, fun t => needleAt_mem hU hpar hv (hGm t).1 (hGm t).2, ?_⟩
  · exact ((convex_closedBall 0 R).starConvex (Metric.mem_closedBall_self (by linarith))).inter
      (starConvex_sweep U v S)
  · exact ((continuous_const.smul (continuous_const.add (hG.fst.smul continuous_const))).sub
      (continuous_const.smul hdir')).prodMk hdir'
  · intro u huO hu
    obtain ⟨ω, b, σ, hb, hb1, hσ, hneedle⟩ := exists_param_of_mem hκ hU hv hu huO
    obtain ⟨t, ht, hgt⟩ := hgs ω b σ hb hb1 hσ
    refine ⟨t, hKI t ht, ?_⟩
    have hGt : G t = g t := by
      rw [hGdef]
      change interp cantorSet g (projIcc (0 : ℝ) 1 zero_le_one t) = g t
      rw [projIcc_of_mem zero_le_one (hKI t ht)]
      exact interp_of_mem hK k0 g (hKI t ht) ht
    change (needleAt U v (G t)).2 = u
    rw [hGt, hgt]
    exact hneedle

/-- **One continuous motion through all directions in a null set, in dimension at least four.** -/
theorem exists_null_motion (h4 : 4 ≤ Module.finrank ℝ V) {R : ℝ} (hR : 1 / 2 < R) :
    ∃ E : Set V, E ⊆ Metric.closedBall 0 R ∧ volume E = 0 ∧ StarConvex ℝ 0 E ∧
      ∃ Γ : ℝ → V × V, Continuous Γ ∧ Γ 0 = Γ 1 ∧ (∀ t, Γ t ∈ Needles E) ∧
        ∀ u : V, ‖u‖ = 1 → ∃ t ∈ Icc (0 : ℝ) 1, (Γ t).2 = u := by
  classical
  have h3 : 3 ≤ Module.finrank ℝ V := by omega
  obtain ⟨O, w₀, B, Γ, hO, hw₀, hw₀O, hB0, hBs, hBR, hΓc, hΓn, hΓs⟩ := exists_null_cap_motion h4 hR
  obtain ⟨t, ht⟩ := exists_finset_isometries_into hO hw₀ hw₀O
  -- the motion in each isometric copy
  let Γ' : (V ≃ₗᵢ[ℝ] V) → ℝ → V × V := fun ρ s => (ρ.symm (Γ s).1, ρ.symm (Γ s).2)
  have hΓ'c : ∀ ρ, Continuous (Γ' ρ) := fun ρ =>
    (ρ.symm.continuous.comp hΓc.fst).prodMk (ρ.symm.continuous.comp hΓc.snd)
  have hΓ'n : ∀ (ρ : V ≃ₗᵢ[ℝ] V) (s : ℝ), Γ' ρ s ∈ Needles (ρ ⁻¹' B) := fun ρ s =>
    (joinedIn_symm_image ρ (JoinedIn.refl (hΓn s))).source_mem
  have hball : ∀ ρ : V ≃ₗᵢ[ℝ] V, ρ ⁻¹' B ⊆ Metric.closedBall 0 R := fun ρ p hp => by
    rw [mem_closedBall_zero_iff, ← ρ.norm_map p]
    exact mem_closedBall_zero_iff.1 (hBR hp)
  -- links to a common starting needle
  have hlink : ∀ ρ : V ≃ₗᵢ[ℝ] V, ∃ Z : Set V, volume Z = 0 ∧ StarConvex ℝ 0 Z ∧
      Z ⊆ Metric.closedBall 0 R ∧
      JoinedIn (Needles Z) ((-(1 / 2) : ℝ) • w₀, w₀) (Γ' ρ 0) := fun ρ => by
    have h := hΓ'n ρ 0
    have h1 := mem_closedBall_zero_iff.1 (hball ρ (Needles.add_smul_mem h le_rfl zero_le_one))
    have h2 := mem_closedBall_zero_iff.1 (hball ρ (Needles.add_smul_mem h zero_le_one le_rfl))
    rw [zero_smul, add_zero] at h1
    rw [one_smul] at h2
    exact exists_link h3 hR.le hw₀ h.1 h1 h2
  choose Z hZ0 hZs hZb hZj using hlink
  let E : Set V := ⋃ ρ ∈ t, (ρ ⁻¹' B ∪ Z ρ)
  have hsub : ∀ ρ ∈ t, ρ ⁻¹' B ∪ Z ρ ⊆ E := fun ρ hρ =>
    subset_biUnion_of_mem (u := fun ρ : V ≃ₗᵢ[ℝ] V => ρ ⁻¹' B ∪ Z ρ) hρ
  obtain ⟨ρ₀, hρ₀, -⟩ := ht w₀ hw₀
  have hb : ((-(1 / 2) : ℝ) • w₀, w₀) ∈ Needles E :=
    Needles.mono (subset_union_right.trans (hsub ρ₀ hρ₀)) (hZj ρ₀).source_mem
  obtain ⟨γ, hγE, hγs⟩ := exists_loop hb t Γ' hΓ'c
    (fun ρ hρ s => Needles.mono (subset_union_left.trans (hsub ρ hρ)) (hΓ'n ρ s))
    (fun ρ hρ => (hZj ρ).mono (Needles.mono (subset_union_right.trans (hsub ρ hρ))))
  refine ⟨E, ?_, ?_, ?_, γ.extend, γ.continuous_extend, by simp, ?_, ?_⟩
  · exact iUnion₂_subset fun ρ _ => union_subset (hball ρ) (hZb ρ)
  · refine (measure_biUnion_null_iff t.countable_toSet).2 fun ρ _ => ?_
    exact measure_union_null
      (ρ.measurePreserving.quasiMeasurePreserving.preimage_null hB0) (hZ0 ρ)
  · refine starConvex_iUnion₂ fun ρ _ => StarConvex.union ?_ (hZs ρ)
    rw [starConvex_zero_iff] at hBs ⊢
    intro p hp a ha0 ha1
    change ρ (a • p) ∈ B
    rw [map_smul]
    exact hBs hp ha0 ha1
  · intro s
    have hs : γ.extend s ∈ range γ := by rw [← γ.extend_range]; exact ⟨s, rfl⟩
    obtain ⟨s', hs'⟩ := hs
    rw [← hs']
    exact hγE s'
  · intro u hu
    obtain ⟨ρ, hρ, hρu⟩ := ht u hu
    obtain ⟨s, hs, hsu⟩ := hΓs (ρ u) hρu (by rw [ρ.norm_map, hu])
    obtain ⟨s', hs'⟩ := hγs ρ hρ s hs
    refine ⟨s', s'.2, ?_⟩
    rw [γ.extend_apply s'.2, Subtype.coe_eta, hs']
    change ρ.symm (Γ s).2 = u
    rw [hsu, ρ.symm_apply_apply]

end FourDim

end StarKakeya
