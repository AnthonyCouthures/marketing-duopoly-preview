# Notes on the formalization

Paper: V. S. Varma, I.-C. Morărescu, S. Lasaulce, S. Martin, *Marketing resource allocation in
duopolies over social networks*, IEEE Control Systems Letters 2(4), 2018, pp. 593–598
([hal-01814187](https://hal.science/hal-01814187)). Equation numbers are those of the HAL version.

Names below live in `MarketingDuopoly.Campaign` unless a prefix is given. Firm 1 is
`TwoPlayer.row` and Firm 2 is `TwoPlayer.col`.

## Map from the paper to Lean

| Paper | Lean | Status |
|---|---|---|
| (1) action sets | `actions` | definition |
| (2), (3) campaign | `MarketingDuopoly.phi`, `postOpinion` | definition |
| `φ` maps into `(0,1)`, symmetry after (2) | `phi_mem_Ioo`, `phi_symm` | proved |
| (4), (5) limits | `eq4`, `eq5` | proved |
| (6), (8) opinion dynamics | hypotheses of `Network.sum_opinion_eq` | |
| (7) Laplacian | `Network.laplacian` | definition |
| (9), Definition 1, `ρₙ > 0` | `Network.aip`, `Network.aip_pos` | proved |
| Revenue is linear in `x(0⁺)` | `Network.sum_opinion_eq` | proved |
| (10), (11) are revenue at time `T` minus expenses | `Network.payoff_row_eq`, `Network.payoff_col_eq` | proved |
| (10)–(12) game | `game` (a GameTheoryLib `ConstrainedGame`) | definition |
| (13), Definition 2 | GameTheoryLib `IsNashEquilibrium` | library |
| (14), (15), (20) | `eq14`, `eq15`, `eq20` | proved |
| Lemma 1 | `lemma1`, `lemma1_strict` | proved |
| (16)–(18), Definition 3 | `pseudoGradient`, `IsDiagonallyStrictlyConcave` | definition |
| Lemma 2 | `lemma2` | proved |
| **Theorem 1** | `theorem1_exists`, `theorem1` | proved, one added assumption |
| (22) | `isNashEquilibrium_iff`, `eq22` | proved |
| **Proposition 1**, (23), (24) | `proposition1`, `proposition1_of_lam_pos` | proved, one added assumption |
| (29) | `eq29` | proved after a correction |
| **Proposition 2**, (30) | `proposition2`, `proposition2_compare` | proved, one added assumption |
| (33), (34) | `uba`, `uba_mem_iff`, `got`, `got_nonneg` | definition, basic facts proved |
| (21) dynamics converge to the equilibrium | – | **not formalized** |
| Section IV, Figures 1–3 | – | **not formalized** (numerical) |

## What needs a correction in the paper

1. **Theorem 1 needs `γᵢ > 0` or `λᵢ > 0` for each firm.** The paper allows `γᵢ ≥ 0` and `λᵢ ≥ 0`.
   With `γᵢ = λᵢ = 0` for both firms all profiles are equilibria (`theorem1_fails`). Existence needs
   no extra assumption. The proof of Lemma 2 divides by `γᵢ`, so it covers only `γᵢ > 0`; the case
   `γᵢ = 0 < λᵢ` is proved separately, because that firm then invests nothing. The same assumption
   is used in Propositions 1 and 2.
2. **Equation (24) can divide by zero.** If advertising is free (`λᵢ = 0`) and the budget does not
   bind, then `μ₀;ᵢ = 0`. The fraction must be read as `+∞`, so that (23) gives `bᵢ`. The definition
   `allocation` says this explicitly. `proposition1_of_lam_pos` is the printed formula for `λᵢ > 0`.
3. **The factor `γᵢ` is missing in (27)–(29).** The proof of Proposition 1 defines
   `dᵢ,ₙ = ρₙ(x₀,ₙ;₋ᵢ + a₋ᵢ,ₙ)`, but (24) and (26) need `γᵢ ρₙ(x₀,ₙ;₋ᵢ + a₋ᵢ,ₙ)`. Equation (29) also
   assumes that the budget binds and that `W₂` is not empty. `eq29` is the corrected formula.
4. **The remark on sorting after Proposition 1 is false as stated.** An agent with a lower value of
   `(1 + a₋ᵢ,ₙ)/√dᵢ,ₙ` need not have a larger `βᵢ,ₙ`: see `sorting_remark_fails`, where indices
   `1/2 < 5/8` come with allocations `1 < 6`. What is true (`alpha_pos_iff`) is that
   the agents with positive `αᵢ,ₙ` are those below a common threshold. So sorting finds the agents
   with zero allocation, but not the ones at the cap `bᵢ`.
5. **"Increases proportionally with `ρₙ`" should be "is affine and increasing in `ρₙ`"**, because of
   the term `-x₀,ₙ;ᵢ` in (30). It holds for agents in the third case (`proposition2_compare`).
6. **Section IV-A uses `ρₙ ∈ {1, C}`, which (9) cannot produce.** Without self-loops
   `L 1 = 0`, so the influence powers sum to `N` (`Network.sum_aip`), and `ρₙ ∈ {1, C}` with `C > 1`
   and at least one leader sums to more. The values in Section IV-B do sum to 15. The game itself
   makes sense for all `ρₙ > 0`, and all results here are proved in that generality.

Small misprints: `λ₁` in (27) should be `λᵢ`; `W₃` should be `W₂`; `βᵢ(x₀;ᵢ, aᵢ)` after (21) should
have the argument `a₋ᵢ`; in the KKT system the multipliers of `aᵢ,ₙ ≥ 0` and `aᵢ,ₙ ≤ bᵢ` are
exchanged between the text and the complementarity conditions.

## Implicit assumptions made explicit

- The weights `Ω` are nonnegative. The paper does not say so, but `ρₙ > 0` depends on it. No
  self-loops are assumed only where needed: in `Network.sum_aip`, and in `Network.payoff_col_eq`,
  because (11) equals the revenue of Firm 2 at time `T` only if `L 1 = 0`.
- `bᵢ ≥ 0`, so that the action sets are not empty.
- In (5) both investments tend to `+∞` along an arbitrary filter, which covers sequences and
  continuous limits. The limit does not depend on the initial opinion.
- The uniform allocation (33) is feasible only if `Bᵢ/N ≤ bᵢ` (`uba_mem_iff`).

## What is not proved

The paper says that the best-response dynamics (21) converge to the equilibrium and cites the
literature. This is not proved here. `normalized_payoff_add` records the structure that makes it
plausible: after scaling by `1/γᵢ` and adding terms that depend only on the action of the rival, the
game has constant sum, which is the setting of Hofbauer and Sorin [20]. Also not proved: the
convergence of the discrete-time iteration mentioned in Section III-C.

## Blind audit

`BLIND_AUDIT.md` was written by a separate agent from the Lean file without its comments and without
the paper. It found no unsatisfiable hypothesis and no vacuous theorem. Two of its points led to
changes made after the audit, so they are not reflected there: `Network.payoff_row_eq` and
`Network.payoff_col_eq` were added, and `sorting_remark_fails` now uses influence powers that sum to
the number of agents. Remaining limits: outside the third case of Proposition 2 there is no closed
form (as in the paper), and `got` is defined for Firm 1 only (as in (34)).
