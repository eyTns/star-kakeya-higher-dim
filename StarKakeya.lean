import StarKakeya.HighDim
import StarKakeya.Joined
import StarKakeya.LowDim

/-!
# 별 모양 집합 안에서 바늘 돌리기: 최종 결과

원점을 중심으로 별 모양인 집합 `E` 안에 길이 1인 바늘을 넣는다. `E`의 부피가 정확히 0일 수 있는
차원은 다음과 같다.

* 모든 방향의 바늘이 들어 있다: 3차원 이상 (`null_every_direction_iff`)
* 어느 두 방향 사이든 바늘을 끊김 없이 돌릴 수 있다: 3차원 이상 (`null_two_directions_iff`)
* 끊김 없는 움직임 하나가 모든 방향을 지난다: 4차원 이상 (`null_one_motion_iff`)

집합의 크기까지 밝힌 정리도 함께 싣는다. 여기 있는 증명은 짧고, 본 내용은 `StarKakeya` 폴더의
보조정리 파일 여섯 개에 있다.
-/

open MeasureTheory Set

namespace StarKakeya

/-! ## 정의 -/

/-- `n`차원 공간. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- 원점을 중심으로 별 모양이다: 원점과 `E`의 점을 잇는 선분이 모두 `E`에 들어 있다. -/
def StarShaped (E : Set (Space n)) : Prop :=
  0 ∈ E ∧ ∀ p ∈ E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t • p ∈ E

/-- `e` 방향으로 놓인 바늘이 `E`에 들어 있다. 바늘은 `a`에서 `a + e`까지의 선분이다. -/
def HasNeedle (E : Set (Space n)) (e : Space n) : Prop :=
  ∃ a, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → a + s • e ∈ E

/-- 길이 1인 바늘이 `E` 안에서 끊김 없이 움직인다. 시각 `t`의 바늘은 `a t`에서 `a t + e t`까지의
선분이다. -/
def Moves (E : Set (Space n)) (a e : ℝ → Space n) : Prop :=
  Continuous a ∧ Continuous e ∧ (∀ t, ‖e t‖ = 1) ∧
    ∀ t s : ℝ, 0 ≤ s → s ≤ 1 → a t + s • e t ∈ E

/-! ## 보조정리 파일의 표현과 맞추기 -/

private lemma StarShaped.starConvex {E : Set (Space n)} (h : StarShaped E) : StarConvex ℝ 0 E :=
  starConvex_zero_iff.2 fun p hp t h0 h1 => h.2 p hp t h0 h1

private lemma starShaped_of {E : Set (Space n)} (h : StarConvex ℝ 0 E) (hne : E.Nonempty) :
    StarShaped E := by
  rw [starConvex_zero_iff] at h
  obtain ⟨p, hp⟩ := hne
  exact ⟨by simpa using h hp le_rfl zero_le_one, fun p hp t h0 h1 => h hp h0 h1⟩

private lemma hasNeedle_iff {E : Set (Space n)} {e : Space n} :
    HasNeedle E e ↔ ∃ a, segment ℝ a (a + e) ⊆ E := by
  refine exists_congr fun a => ?_
  rw [segment_eq_image']
  constructor
  · rintro h _ ⟨s, hs, rfl⟩
    simpa using h s hs.1 hs.2
  · intro h s h0 h1
    exact h ⟨s, ⟨h0, h1⟩, by simp⟩

private lemma moves_of {E : Set (Space n)} {Γ : ℝ → Space n × Space n} (hc : Continuous Γ)
    (h : ∀ t, Γ t ∈ Needles E) : Moves E (fun t => (Γ t).1) (fun t => (Γ t).2) :=
  ⟨hc.fst, hc.snd, fun t => (h t).1, fun t _ h0 h1 => Needles.add_smul_mem (h t) h0 h1⟩

private lemma nonempty_of_needles {E : Set (Space n)} {q : Space n × Space n}
    (h : q ∈ Needles E) : E.Nonempty := ⟨_, Needles.add_smul_mem h le_rfl zero_le_one⟩

private lemma exists_unit (hn : 1 ≤ n) : ∃ u : Space n, ‖u‖ = 1 :=
  ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩

/-! ## 크기를 밝힌 정리 -/

/-- **모든 방향.** 3차원 이상에서 `R > 1/2`이면, 반지름 `R`인 공 안에 모든 방향의 바늘을 담는
부피 0의 별 모양 집합이 있다. -/
theorem null_every_direction (hn : 3 ≤ n) {R : ℝ} (hR : 1 / 2 < R) :
    ∃ E : Set (Space n), E ⊆ Metric.closedBall 0 R ∧ StarShaped E ∧ volume E = 0 ∧
      ∀ e, ‖e‖ = 1 → HasNeedle E e := by
  obtain ⟨E, hER, hE0, hEs, hE⟩ := exists_null_starConvex_kakeya_euclidean hn hR
  obtain ⟨u, hu⟩ := exists_unit (n := n) (by omega)
  obtain ⟨a, ha⟩ := hE u hu
  exact ⟨E, hER, starShaped_of hEs ⟨a, ha (left_mem_segment ℝ _ _)⟩, hE0,
    fun e he => hasNeedle_iff.2 (hE e he)⟩

/-- 위 정리의 `1/2`은 더 줄일 수 없다. 반지름이 `1/2`이면 공 전체만 모든 방향의 바늘을 담는다. -/
theorem eq_ball_of_radius_half (hn : 1 ≤ n) {E : Set (Space n)}
    (hE : E ⊆ Metric.closedBall 0 (1 / 2)) (hs : StarShaped E)
    (h : ∀ e, ‖e‖ = 1 → HasNeedle E e) : E = Metric.closedBall 0 (1 / 2) := by
  have : Nontrivial (Space n) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  exact eq_closedBall_of_radius_half hE hs.starConvex fun e he => hasNeedle_iff.1 (h e he)

/-- **두 방향.** 3차원 이상에서 `R > 1`이면, 반지름 `R`인 공 안의 부피 0인 별 모양 집합 하나에서
바늘을 어느 방향 `u`에서 어느 방향 `w`로든 끊김 없이 돌릴 수 있다. 바늘의 출발 위치는 `u`와 `w`에 따라
고른다. -/
theorem null_two_directions (hn : 3 ≤ n) {R : ℝ} (hR : 1 < R) :
    ∃ E : Set (Space n), E ⊆ Metric.closedBall 0 R ∧ StarShaped E ∧ volume E = 0 ∧
      ∀ u w, ‖u‖ = 1 → ‖w‖ = 1 → ∃ a e, Moves E a e ∧ e 0 = u ∧ e 1 = w := by
  obtain ⟨E, hER, hE0, hEs, hj⟩ :=
    exists_null_joined (V := Space n) (by rw [finrank_euclideanSpace_fin]; exact hn) hR
  obtain ⟨u, hu⟩ := exists_unit (n := n) (by omega)
  obtain ⟨p, q, h0⟩ := hj u u hu hu
  refine ⟨E, hER, starShaped_of hEs (nonempty_of_needles h0.source_mem), hE0,
    fun u w hu hw => ?_⟩
  obtain ⟨p, q, γ, hγ⟩ := hj u w hu hw
  refine ⟨_, _, moves_of γ.continuous_extend fun t => ?_, by simp, by simp⟩
  have ht : γ.extend t ∈ range γ := by rw [← γ.extend_range]; exact ⟨t, rfl⟩
  obtain ⟨s, hs⟩ := ht
  rw [← hs]
  exact hγ s

/-- **한 번의 움직임, 4차원 이상.** 4차원 이상에서 `R > 1/2`이면, 반지름 `R`인 공 안의 부피 0인
별 모양 집합에서 바늘이 끊김 없이 움직여 모든 방향을 지나고 처음 자리로 돌아온다. -/
theorem null_one_motion (hn : 4 ≤ n) {R : ℝ} (hR : 1 / 2 < R) :
    ∃ E : Set (Space n), E ⊆ Metric.closedBall 0 R ∧ StarShaped E ∧ volume E = 0 ∧
      ∃ a e, Moves E a e ∧ a 0 = a 1 ∧ e 0 = e 1 ∧
        ∀ u, ‖u‖ = 1 → ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ e t = u := by
  obtain ⟨E, hER, hE0, hEs, Γ, hc, h01, hN, hu⟩ :=
    exists_null_motion (V := Space n) (by rw [finrank_euclideanSpace_fin]; exact hn) hR
  refine ⟨E, hER, starShaped_of hEs (nonempty_of_needles (hN 0)), hE0, _, _, moves_of hc hN,
    congrArg Prod.fst h01, congrArg Prod.snd h01, fun u h => ?_⟩
  obtain ⟨t, ht, hte⟩ := hu u h
  exact ⟨t, ht.1, ht.2, hte⟩

/-- 4차원 이상이면 `null_two_directions`의 반지름도 `1/2`보다 크기만 하면 된다. -/
theorem null_two_directions_of_four_le (hn : 4 ≤ n) {R : ℝ} (hR : 1 / 2 < R) :
    ∃ E : Set (Space n), E ⊆ Metric.closedBall 0 R ∧ StarShaped E ∧ volume E = 0 ∧
      ∀ u w, ‖u‖ = 1 → ‖w‖ = 1 → ∃ a e, Moves E a e ∧ e 0 = u ∧ e 1 = w := by
  obtain ⟨E, hER, hs, h0, a, e, ⟨ha, he, he1, hm⟩, -, -, h⟩ := null_one_motion hn hR
  refine ⟨E, hER, hs, h0, fun u w hu hw => ?_⟩
  obtain ⟨t, -, -, rfl⟩ := h u hu
  obtain ⟨t', -, -, rfl⟩ := h w hw
  have hc : Continuous fun s : ℝ => t + s * (t' - t) := by fun_prop
  exact ⟨fun s => a (t + s * (t' - t)), fun s => e (t + s * (t' - t)),
    ⟨ha.comp hc, he.comp hc, fun _ => he1 _, fun _ => hm _⟩, by simp, by simp⟩

/-- **한 번의 움직임, 3차원의 불가능.** 3차원에서 끊김 없는 움직임 하나가 모든 방향을 지나는 별 모양
집합은 부피가 0일 수 없다. -/
theorem volume_ne_zero_of_one_motion {E : Set (Space 3)} (hE : StarShaped E)
    {a e : ℝ → Space 3} (hm : Moves E a e) (hall : ∀ u, ‖u‖ = 1 → ∃ t, e t = u) :
    volume E ≠ 0 := by
  refine (volume_pos_of_motion hE.starConvex (Γ := fun t => (a t, e t)) (hm.1.prodMk hm.2.1)
    (fun t => ⟨hm.2.2.1 t, ?_⟩) (fun u hu => ?_)).ne'
  · rw [segment_eq_image']
    rintro _ ⟨s, hs, rfl⟩
    simpa using hm.2.2.2 t s hs.1 hs.2
  · obtain ⟨t, ht⟩ := hall u hu
    exact ⟨t, Or.inl ht⟩

/-- **한 번의 움직임, 3차원에서 가능한 부피.** 3차원 이상에서 `R > 1/2`이면, 반지름 `R`인 공 안에서
부피를 어떤 양수 `ε`보다도 작게 할 수 있다. 바늘은 모든 방향을 지나고 처음 자리로 돌아온다. -/
theorem small_volume_one_motion (hn : 3 ≤ n) {R : ℝ} (hR : 1 / 2 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set (Space n), E ⊆ Metric.closedBall 0 R ∧ StarShaped E ∧
      volume E < ENNReal.ofReal ε ∧
      ∃ a e, Moves E a e ∧ a 0 = a 1 ∧ e 0 = e 1 ∧
        ∀ u, ‖u‖ = 1 → ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ e t = u := by
  obtain ⟨E, hER, hEv, hEs, Γ, hc, h01, hN, hu⟩ :=
    exists_motion_small_volume (V := Space n) (by rw [finrank_euclideanSpace_fin]; exact hn) hR
      (ENNReal.ofReal_pos.2 hε)
  refine ⟨E, hER, starShaped_of hEs (nonempty_of_needles (hN 0)), hEv, _, _, moves_of hc hN,
    congrArg Prod.fst h01, congrArg Prod.snd h01, fun u h => ?_⟩
  obtain ⟨t, ht, hte⟩ := hu u h
  exact ⟨t, ht.1, ht.2, hte⟩

/-! ## 부피 0이 가능한 차원 -/

/-- **결과 1.** 모든 방향의 바늘을 담는 부피 0의 별 모양 집합은 3차원 이상에서만, 그리고 그 모든
차원에서 존재한다. -/
theorem null_every_direction_iff :
    (∃ E : Set (Space n), StarShaped E ∧ volume E = 0 ∧ ∀ e, ‖e‖ = 1 → HasNeedle E e) ↔
      3 ≤ n := by
  constructor
  · rintro ⟨E, hs, h0, h⟩
    by_contra hn
    exact (volume_pos_of_finrank_le_two (by rw [finrank_euclideanSpace_fin]; omega) hs.1
      hs.starConvex fun e he => hasNeedle_iff.1 (h e he)).ne' h0
  · intro hn
    obtain ⟨E, -, h⟩ := null_every_direction hn (show (1 / 2 : ℝ) < 1 by norm_num)
    exact ⟨E, h⟩

/-- **결과 2.** 어느 두 방향 사이든 바늘을 끊김 없이 돌릴 수 있는 부피 0의 별 모양 집합은 3차원
이상에서만, 그리고 그 모든 차원에서 존재한다. -/
theorem null_two_directions_iff :
    (∃ E : Set (Space n), StarShaped E ∧ volume E = 0 ∧
      ∀ u w, ‖u‖ = 1 → ‖w‖ = 1 → ∃ a e, Moves E a e ∧ e 0 = u ∧ e 1 = w) ↔ 3 ≤ n := by
  constructor
  · rintro ⟨E, hs, h0, h⟩
    refine null_every_direction_iff.1 ⟨E, hs, h0, fun u hu => ?_⟩
    obtain ⟨a, e, hm, rfl, -⟩ := h u u hu hu
    exact ⟨a 0, hm.2.2.2 0⟩
  · intro hn
    obtain ⟨E, -, h⟩ := null_two_directions hn (show (1 : ℝ) < 2 by norm_num)
    exact ⟨E, h⟩

/-- **결과 3.** 끊김 없는 움직임 하나가 모든 방향을 지나는 부피 0의 별 모양 집합은 4차원 이상에서만,
그리고 그 모든 차원에서 존재한다. -/
theorem null_one_motion_iff :
    (∃ E : Set (Space n), StarShaped E ∧ volume E = 0 ∧
      ∃ a e, Moves E a e ∧ ∀ u, ‖u‖ = 1 → ∃ t, e t = u) ↔ 4 ≤ n := by
  constructor
  · rintro ⟨E, hs, h0, a, e, hm, h⟩
    have h3 : 3 ≤ n := null_every_direction_iff.1 ⟨E, hs, h0, fun u hu => by
      obtain ⟨t, rfl⟩ := h u hu
      exact ⟨a t, hm.2.2.2 t⟩⟩
    by_contra hn
    obtain rfl : n = 3 := by omega
    exact volume_ne_zero_of_one_motion hs hm h h0
  · intro hn
    obtain ⟨E, -, hs, h0, a, e, hm, -, -, h⟩ :=
      null_one_motion hn (show (1 / 2 : ℝ) < 1 by norm_num)
    exact ⟨E, hs, h0, a, e, hm, fun u hu => (h u hu).imp fun t ht => ht.2.2⟩

/-! ## 용어 확인 -/

/-- `volume`은 보통의 부피이다: 단위 정육면체의 부피가 1이다. -/
example : volume (parallelepiped ℝ (EuclideanSpace.basisFun (Fin n) ℝ)) = 1 :=
  OrthonormalBasis.volume_parallelepiped _

/-- `‖p‖`는 보통의 길이이다. -/
example (p : Space n) : ‖p‖ = √(∑ i, p i ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp

end StarKakeya
