# Marketing resource allocation in duopolies over social networks (Lean 4)

![0 sorry](https://img.shields.io/badge/sorry-0-146c43) ![Standard axioms](https://img.shields.io/badge/axioms-standard%20only-146c43) ![Lean v4.36.0](https://img.shields.io/badge/Lean-v4.36.0-4d227a) [![Built with GameTheoryLib](https://img.shields.io/badge/Built%20with-GameTheoryLib-4a237a)](https://hassanmunif.github.io/GameTheoryLib/) ![Blind LaTeX Audit](https://img.shields.io/badge/blind%20audit-included-9c1963)

Lean 4 formalization of **Vineeth S. Varma, Irina-C. Morărescu, Samson Lasaulce, Samuel Martin**, *Marketing resource allocation in duopolies over social networks*, IEEE Control Systems Letters, 2(4), 593–598, (2018), built on [GameTheoryLib](https://github.com/hassanmunif/GameTheoryLib).

[Preprint](https://hal.science/hal-01814187) · [Interactive Audit Report](https://anthonycouthures.github.io/marketing-duopoly-preview/AUDIT_REPORT.html) · [Interactive Blueprint Graph](https://anthonycouthures.github.io/marketing-duopoly-preview/dep_graph.html) · [Audit Report (PDF)](AUDIT_REPORT.pdf) · [LaTeX Source](AUDIT_REPORT.tex) · [Blind LaTeX Audit](BLIND_AUDIT.md)

## Formalization scorecard

| Proved as stated | Proved (fixed / qualified) | Refuted (counterexample) | Out of scope | Axioms |
|---:|---:|---:|---:|---|
| **5** | **4** | **2** | **1** | `propext`, `Classical.choice`, `Quot.sound` |

## Audit findings

*Summary: 4 discrepancies / counterexamples · 1 strengthening.*

- 🔧 **Theorem 1 uniqueness needs γᵢ > 0 or λᵢ > 0 for each firm** (Theorem 1, p. 595 · *Discrepancy*): Existence still holds unconditionally (`theorem1_exists`), but uniqueness fails when $\gamma_i = \lambda_i = 0$ for both firms because payoffs are identically zero and every feasible profile is Nash. (`MarketingDuopoly.Campaign.theorem1_fails`)
- 🔧 **Factor γᵢ is missing in equations (27)–(29) and eq. (24) can divide by zero** (Proposition 1 & Eq. (29), p. 596 · *Discrepancy*): Equations (24), (26), and (29) require $d_{i,n} = \gamma_i \rho_n(x_{0,n;-i} + a_{-i,n})$; when $\lambda_i = 0$ and the budget does not bind, $\mu_{0;i} = 0$ and the optimal spend hits the cap $b_i$. (`MarketingDuopoly.Campaign.eq29`)
- ❌ **Post-Proposition 1 sorting remark is false as stated** (Remark after Prop. 1, p. 596 · *Counterexample*): Sorting correctly identifies which agents receive positive investment (below a common threshold), but does not order the magnitudes of positive investments. (`MarketingDuopoly.Campaign.sorting_remark_fails`)
- 🔧 **Interior spend in Proposition 2 is affine in ρₙ, not proportional** (Proposition 2 & Eq. (30), p. 596 · *Discrepancy*): Equation (30) contains the additive offset $-x_{i,n}$, so spend is affine and increasing in $\rho_n$ (not proportional unless $x_{i,n} = 0$). (`MarketingDuopoly.Campaign.proposition2_compare`)
- ✨ **Pure Nash equilibrium existence holds without γᵢ > 0 or λᵢ > 0** (Theorem 1 (Existence), p. 595 · *Strengthening*): Existence itself holds for all $\gamma_i \ge 0, \lambda_i \ge 0$ (including zero-payoff degenerate cases) via Debreu–Glicksberg–Fan on compact convex action sets. (`MarketingDuopoly.Campaign.theorem1_exists`)

## Modeling assumptions & verification scope

- **Influence weights ρₙ:** `Campaign` takes any positive vector $\rho_n > 0$ directly as a structure field, while `Network.sum_opinion_eq` independently proves $\rho_n > 0$ and $\sum_n x_n(T) = \rho^\top x(0^+)$ from $\dot x = -Lx$. *(Game-theoretic results hold for any positive weights $\rho_n > 0$ (strictly more general); the network link is proved in the `Network` section.)*
- **Best-response dynamics & plots:** Marked Out of scope; static equilibrium existence, uniqueness, and KKT characterizations are formalized. *(Dynamic convergence (21) and numerical figures are not machine-checked here.)*

## Dependency graph (classical Lean blueprint)

[![Blueprint dependency graph](dep_graph.svg)](https://anthonycouthures.github.io/marketing-duopoly-preview/dep_graph.html)

*Click the graph (or open [the interactive blueprint](https://anthonycouthures.github.io/marketing-duopoly-preview/dep_graph.html)) for full-screen pan/zoom, search, hover prerequisite/dependent highlighting, and clickable LaTeX statement popups.*

> **Legend:** Rectangles = definitions & structures · Ellipses = theorems & lemmas · Green = proved as stated · Amber = proved with corrected hypothesis/formula · Red = refuted by counterexample · Dashed = out of scope · Purple = `GameTheoryLib` foundation.

## Paper-to-Lean map

| Paper result | Status | Lean declaration | Notes |
|---|---|---|---|
| **Opinion Network & AIP** | ✅ Proved | [`MarketingDuopoly.Network.sum_opinion_eq`](https://github.com/darthpsykoz/marketing-duopoly-lean/blob/41303400ec0e76a33b2ba796f54333dcee668c9e/MarketingDuopoly.lean#L1223) | Laplacian dynamics $\dot x = -Lx$, positive agent influence powers $\rho_n > 0$, and total opinion identity $\sum_n x_n(T) = \rho^\top x(0^+)$. |
| **Duopoly Game (10)–(12)** | ✅ Proved | [`MarketingDuopoly.Campaign.game`](https://github.com/darthpsykoz/marketing-duopoly-lean/blob/41303400ec0e76a33b2ba796f54333dcee668c9e/MarketingDuopoly.lean#L129) | Two-firm marketing allocation game with response $\phi(x,a,a') = (x+a)/(1+a+a')$, budget caps $B_i$, per-node caps $b_i$, and limits (4)–(5). |
| **Lemma 1 (Concavity)** | ✅ Proved | [`MarketingDuopoly.Campaign.lemma1`](https://github.com/darthpsykoz/marketing-duopoly-lean/blob/41303400ec0e76a33b2ba796f54333dcee668c9e/MarketingDuopoly.lean#L366) | Each firm's payoff $a_i \mapsto U_i(a_i, a_{-i})$ is concave on $A_i$, and strictly concave when $\gamma_i > 0$. |
| **Lemma 2 (Rosen DSC)** | ✅ Proved | [`MarketingDuopoly.Campaign.lemma2`](https://github.com/darthpsykoz/marketing-duopoly-lean/blob/41303400ec0e76a33b2ba796f54333dcee668c9e/MarketingDuopoly.lean#L467) | When $\gamma_1, \gamma_2 > 0$, the marketing game is diagonally strictly concave with weights $r_i = 1/\gamma_i$. |
| **Theorem 1 (Existence)** | ✅ Proved | [`MarketingDuopoly.Campaign.theorem1_exists`](https://github.com/darthpsykoz/marketing-duopoly-lean/blob/41303400ec0e76a33b2ba796f54333dcee668c9e/MarketingDuopoly.lean#L586) | A pure Nash equilibrium always exists without extra assumptions on $\gamma_i, \lambda_i$. |
| **Theorem 1 (Uniqueness)** | 🔧 Proved (fixed) | [`MarketingDuopoly.Campaign.theorem1`](https://github.com/darthpsykoz/marketing-duopoly-lean/blob/41303400ec0e76a33b2ba796f54333dcee668c9e/MarketingDuopoly.lean#L610) | Unique pure Nash equilibrium holds provided $\gamma_i > 0$ or $\lambda_i > 0$ for each firm; fails when $\gamma_i = \lambda_i = 0$. |
| **Uniqueness Counterexample** | ❌ Counterexample | [`MarketingDuopoly.Campaign.theorem1_fails`](https://github.com/darthpsykoz/marketing-duopoly-lean/blob/41303400ec0e76a33b2ba796f54333dcee668c9e/MarketingDuopoly.lean#L1378) | 1-node counterexample with $\gamma_i = \lambda_i = 0$ where every feasible profile is a Nash equilibrium. |
| **Proposition 1 (KKT)** | 🔧 Proved (fixed) | [`MarketingDuopoly.Campaign.proposition1`](https://github.com/darthpsykoz/marketing-duopoly-lean/blob/41303400ec0e76a33b2ba796f54333dcee668c9e/MarketingDuopoly.lean#L796) | Water-filling KKT best-response characterization (23)–(24), fixing the $\lambda_i = \mu_i = 0$ division-by-zero boundary case. |
| **Eq. (29) Multiplier** | 🔧 Proved (fixed) | [`MarketingDuopoly.Campaign.eq29`](https://github.com/darthpsykoz/marketing-duopoly-lean/blob/41303400ec0e76a33b2ba796f54333dcee668c9e/MarketingDuopoly.lean#L901) | Closed-form Lagrange multiplier identity (29) after restoring the missing factor $\gamma_i$ inside the square root. |
| **Sorting Remark** | ❌ Counterexample | [`MarketingDuopoly.Campaign.sorting_remark_fails`](https://github.com/darthpsykoz/marketing-duopoly-lean/blob/41303400ec0e76a33b2ba796f54333dcee668c9e/MarketingDuopoly.lean#L1339) | 2-node counterexample refuting that smaller sorting index $(1 + a_{-i,n})/\sqrt{d_{i,n}}$ implies larger spend (indices $0.5 < 0.625$ give spends $1 < 6$). |
| **Proposition 2 (Interior NE)** | 🔧 Proved (fixed) | [`MarketingDuopoly.Campaign.proposition2`](https://github.com/darthpsykoz/marketing-duopoly-lean/blob/41303400ec0e76a33b2ba796f54333dcee668c9e/MarketingDuopoly.lean#L957) | Interior Nash equilibrium formula (30): affine and strictly increasing in $\rho_n$ (rather than proportional, due to $-x_{i,n}$). |
| **Eq. (21) BR Convergence** | ⏭️ Out of scope | — | Convergence of continuous/discrete best-response dynamics (21) and numerical plots (Section IV); not formalized. |

## Verify locally

```sh
lake exe cache get          # download Mathlib binaries
lake build                  # verify 0 sorry (-EhasSorry)
lake env lean Axioms.lean   # print axioms of headline theorems
```

Regenerate this README, `dep_graph.svg`, `AUDIT_REPORT.html`, and `AUDIT_REPORT.tex` from the pinned `GameTheoryLib` checkout:

```sh
node .lake/packages/GameTheoryLib/scripts/paper-report/generate.mjs \
  --manifest paper.json --audit BLIND_AUDIT.md --out .
```
