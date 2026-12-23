# Star-shaped Kakeya sets of measure zero in dimension three and higher

A Lean 4 / mathlib formalization that answers the following question:

> In which dimensions can a **star-shaped** set of volume exactly **zero** hold a unit needle in every direction, or let the needle turn continuously?

The main results concern dimension three and higher. The case `n ≤ 2`, where volume zero is impossible, is included only to complete the classification. In the plane, much stronger lower bounds are known (see [Related work](#related-work)).

[한국어 설명](#한국어)

## Results

A set `E ⊆ ℝⁿ` is star-shaped if it contains the segment from the origin to each of its points. Volume is Lebesgue measure.

| A star-shaped set of volume zero can … | Dimensions | Theorem |
|---|---|---|
| contain a unit needle in every direction | exactly `n ≥ 3` | `null_every_direction_iff` |
| let a needle turn continuously between any two directions | exactly `n ≥ 3` | `null_two_directions_iff` |
| let one continuous motion pass through all directions | exactly `n ≥ 4` | `null_one_motion_iff` |

In the second row, the starting position may depend on the two directions.

The following theorems also control the size of the set. Balls are centred at the origin.

| Statement | Theorem |
|---|---|
| For `n ≥ 3`, needles in every direction fit in a null set inside the ball of radius `R`, for every `R > 1/2`. | `null_every_direction` |
| In the ball of radius `1/2`, only the whole ball contains needles in every direction. | `eq_ball_of_radius_half` |
| For `n ≥ 3`, any two directions can be joined in a null set inside the ball of radius `R`, for every `R > 1`. | `null_two_directions` |
| For `n ≥ 4`, the previous statement holds for every `R > 1/2`. | `null_two_directions_of_four_le` |
| For `n ≥ 4` and `R > 1/2`, one closed motion passes through all directions in a null set. | `null_one_motion` |
| For `n = 3`, a set that allows one motion through all directions never has volume zero. | `volume_ne_zero_of_one_motion` |
| For `n ≥ 3` and `R > 1/2`, one motion through all directions fits in volume less than any `ε > 0`. | `small_volume_one_motion` |

## Files

| File | Content |
|---|---|
| `StarKakeya.lean` | Definitions and final results. Start here. |
| `StarKakeya/Series.lean` | Subsums of an explicit series |
| `StarKakeya/Block.lean` | The basic null set, built from pieces of planes |
| `StarKakeya/Motion.lean` | Continuous motions of a needle |
| `StarKakeya/Joined.lean` | Joining any two directions |
| `StarKakeya/LowDim.lean` | Impossibility results for `n ≤ 3` |
| `StarKakeya/HighDim.lean` | One motion through all directions for `n ≥ 4` |

## Build

Requires Lean 4.37.1 and mathlib v4.37.1.

```
lake exe cache get
lake build
```

## Verification

- There is no `sorry`. The final theorems use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
- The proofs were rechecked with `leanchecker` and with `nanoda`, an independent kernel written in Rust.

## Status

- The mathematics and the Lean code were produced with Claude, an AI model by Anthropic.
- The work has not been peer reviewed.
- A literature search found no earlier solution in dimension three or higher. This is not a claim of priority. If you know of related work, please open an issue.

## Related work

- F. Cunningham, *The Kakeya problem for simply connected and for star-shaped sets*, Amer. Math. Monthly 78 (1971), 114–129. In the plane, star-shaped Kakeya sets have positive area.
- E. Järvenpää, M. Järvenpää, T. Keleti, A. Máthé, *Continuously parametrized Besicovitch sets in ℝⁿ*, Ann. Acad. Sci. Fenn. Math. 36 (2011), 411–421. Without the star-shaped condition, one motion through all directions is possible in a null set for `n ≥ 3`.
- Shaoqi Li, *An improved lower bound for star-shaped Kakeya sets*, Ann. Fenn. Math. 51 (2026), 377–392, [arXiv:2509.05711](https://arxiv.org/abs/2509.05711). It improves the bound in the plane and mentions dimensions three and higher as a related problem.
- [subfish-zhou/star-shaped-kakeya-lean](https://github.com/subfish-zhou/star-shaped-kakeya-lean): a Lean proof that star-shaped Kakeya sets in the plane have outer area at least `1/10`. This is much stronger than the positivity proved here for `n = 2`. It treats the plane only, and no code from it is used here.

## 한국어

원점을 중심으로 별 모양이고 부피가 정확히 0인 집합 안에서 길이 1인 바늘을 어디까지 돌릴 수 있는지를 차원별로 정리하고, Lean 4로 증명한 저장소입니다. 중심 내용은 3차원 이상이고, 2차원 이하는 분류를 완성하려고 넣었습니다. 평면에서는 훨씬 강한 결과가 이미 알려져 있습니다.

- **모든 방향의 바늘 담기:** 3차원 이상에서만 가능합니다.
- **아무 두 방향 사이를 끊김 없이 돌리기:** 3차원 이상에서만 가능합니다. 출발 위치는 두 방향에 따라 고릅니다.
- **한 번의 움직임으로 모든 방향 지나기:** 4차원 이상에서만 가능합니다. 3차원에서는 부피를 0에 얼마든지 가깝게 할 수 있지만 0으로 만들 수는 없습니다.

최종 결과는 `StarKakeya.lean`에 있고, 보조정리는 `StarKakeya` 폴더에 있습니다.

수학적 내용과 Lean 코드는 Anthropic의 AI 모델인 Claude로 만들었습니다. 동료 심사는 받지 않았습니다. 문헌 검색에서 3차원 이상을 먼저 해결한 연구는 찾지 못했지만, 최초라고 주장하지는 않습니다.
