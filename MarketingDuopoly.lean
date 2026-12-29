import GameTheoryLib.NormalForm.ConcaveVI
import GameTheoryLib.NormalForm.Existence
import GameTheoryLib.NormalForm.TwoPlayer
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-!
# Marketing resource allocation in duopolies over social networks

A formalization of V. S. Varma, I.-C. Morărescu, S. Lasaulce and S. Martin, *Marketing
resource allocation in duopolies over social networks*, IEEE Control Systems Letters 2(4),
2018, pp. 593-598, on top of GameTheoryLib.

Firm 1 is `TwoPlayer.row` and Firm 2 is `TwoPlayer.col`. Assumptions that the paper leaves
implicit, and the corrections that were needed, are listed in `NOTES.md`.
-/

namespace MarketingDuopoly

open GameTheoryLib MathlibExtras Set Filter Topology
open scoped RealInnerProductSpace Matrix

/-- The two firms. `row` is Firm 1 and `col` is Firm 2. -/
abbrev Firm := TwoPlayer

/-- The other firm, written `-i` in the paper. -/
def rival : Firm → Firm
  | .row => .col
  | .col => .row

@[simp] theorem rival_row : rival .row = .col := rfl
@[simp] theorem rival_col : rival .col = .row := rfl
@[simp] theorem rival_rival (i : Firm) : rival (rival i) = i := by cases i <;> rfl
theorem rival_ne (i : Firm) : rival i ≠ i := by cases i <;> decide

/-! ## The campaign: equations (2) to (5) -/

/-- Equation (2). The opinion in favour of a firm after the campaign, if it was `x` before, the
firm spends `a` on the agent and the rival spends `a'`. -/
noncomputable def phi (x a a' : ℝ) : ℝ := (x + a) / (1 + a + a')

/-- The campaign keeps opinions in `(0, 1)`. -/
theorem phi_mem_Ioo {x a a' : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a) (ha' : 0 ≤ a') :
    phi x a a' ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hx
  have : 0 < 1 + a + a' := by positivity
  exact ⟨div_pos (by linarith) this, (div_lt_one this).mpr (by linarith)⟩

/-- The symmetry between the firms stated after equation (2). -/
theorem phi_symm {x a a' : ℝ} (h : 1 + a + a' ≠ 0) : phi x a a' = 1 - phi (1 - x) a' a := by
  have h' : 1 + a' + a ≠ 0 := by rwa [add_right_comm]
  unfold phi
  field_simp
  ring

/-- Equation (4). Small campaigns preserve the initial opinion. -/
theorem eq4 (x : ℝ) : Tendsto (fun p : ℝ × ℝ => phi x p.1 p.2) (𝓝 (0, 0)) (𝓝 x) := by
  have h1 : ContinuousAt (fun p : ℝ × ℝ => x + p.1) (0, 0) := by fun_prop
  have h2 : ContinuousAt (fun p : ℝ × ℝ => 1 + p.1 + p.2) (0, 0) := by fun_prop
  have h := h1.div h2 (by norm_num)
  simpa [phi, ContinuousAt, Pi.div_def] using h

/-- Equation (5). If both investments tend to infinity and the ratio of the rival's to the own
investment tends to `c`, the opinion tends to `1 / (1 + c)`, whatever it was initially. -/
theorem eq5 {ι : Type*} {l : Filter ι} [l.NeBot] {a a' : ι → ℝ} {c : ℝ} (x : ℝ)
    (ha : Tendsto a l atTop) (ha' : Tendsto a' l atTop)
    (hc : Tendsto (fun s => a' s / a s) l (𝓝 c)) :
    Tendsto (fun s => phi x (a s) (a' s)) l (𝓝 (1 / (1 + c))) := by
  have hc0 : 0 ≤ c := ge_of_tendsto hc (by
    filter_upwards [ha.eventually_ge_atTop 0, ha'.eventually_ge_atTop 0] with s h h'
    exact div_nonneg h' h)
  have hinv := tendsto_inv_atTop_zero.comp ha
  have h : Tendsto (fun s => (x * (a s)⁻¹ + 1) / ((a s)⁻¹ + 1 + a' s / a s)) l
      (𝓝 ((x * 0 + 1) / (0 + 1 + c))) :=
    ((hinv.const_mul x).add_const 1).div ((hinv.add_const 1).add hc) (by positivity)
  have e : (x * 0 + 1) / (0 + 1 + c) = 1 / (1 + c) := by ring_nf
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [ha.eventually_gt_atTop 0, ha'.eventually_ge_atTop 0] with s h h'
  unfold phi
  have : 1 + a s + a' s ≠ 0 := by positivity
  field_simp

/-! ## The game: equations (1) and (10) to (13) -/

variable {V : Type*} [Fintype V]

/-- The data of the game `G` in equation (12) for a finite set `V` of agents. The agent influence
powers `ρ` are any positive numbers here; `Network.aip` below computes them from a graph. -/
structure Campaign (V : Type*) where
  /-- The agent influence powers. -/
  ρ : V → ℝ
  ρ_pos : ∀ n, 0 < ρ n
  /-- The initial opinions in favour of Firm 1. -/
  x₀ : V → ℝ
  x₀_mem : ∀ n, x₀ n ∈ Ioo (0 : ℝ) 1
  /-- The revenue per consumer of each firm. -/
  γ : Firm → ℝ
  γ_nonneg : ∀ i, 0 ≤ γ i
  /-- The price `λᵢ` of advertising for each firm. -/
  lam : Firm → ℝ
  lam_nonneg : ∀ i, 0 ≤ lam i
  /-- The largest investment of each firm in one agent. -/
  b : Firm → ℝ
  b_nonneg : ∀ i, 0 ≤ b i
  /-- The total budget of each firm. -/
  B : Firm → ℝ
  b_le_B : ∀ i, b i ≤ B i

namespace Campaign

/-- The initial opinion `x₀,ₙ;ᵢ` of agent `n` in favour of firm `i`. -/
def opinion (C : Campaign V) : Firm → V → ℝ
  | .row, n => C.x₀ n
  | .col, n => 1 - C.x₀ n

/-- The action set `Aᵢ` of equation (1). -/
def actions (C : Campaign V) (i : Firm) : Set (EuclideanSpace ℝ V) :=
  {a | (∀ n, a n ∈ Icc 0 (C.b i)) ∧ ∑ n, a n ≤ C.B i}

/-- The opinions `x(0⁺)` in favour of Firm 1 just after the campaign, equation (3). -/
noncomputable def postOpinion (C : Campaign V) (a : Firm → EuclideanSpace ℝ V) (n : V) : ℝ :=
  phi (C.x₀ n) (a .row n) (a .col n)

/-- The game of equation (12), with the utilities (10) and (11). -/
noncomputable def game (C : Campaign V) :
    ConstrainedGame Firm (fun _ => EuclideanSpace ℝ V) ℝ where
  actions := C.actions
  payoff a
    | .row => C.γ .row * ∑ n, C.ρ n * C.postOpinion a n - C.lam .row * ∑ n, a .row n
    | .col => C.γ .col * ∑ n, C.ρ n * (1 - C.postOpinion a n) - C.lam .col * ∑ n, a .col n

/-- The utility of firm `i` as a function of its own action `a` and the rival's action `z`, in the
form that treats both firms alike. -/
noncomputable def utility (C : Campaign V) (i : Firm) (a z : EuclideanSpace ℝ V) : ℝ :=
  C.γ i * ∑ n, C.ρ n * phi (C.opinion i n) (a n) (z n) - C.lam i * ∑ n, a n

/-- `a` is a best response of firm `i` to the action `z` of its rival: a feasible action that
maximizes the utility over all feasible actions. -/
def IsBestResponse (C : Campaign V) (i : Firm) (z a : EuclideanSpace ℝ V) : Prop :=
  a ∈ C.actions i ∧ ∀ c ∈ C.actions i, C.utility i c z ≤ C.utility i a z

/-- The derivative (14) of the utility of firm `i` in its investment `t` in agent `n`, if the rival
invests `z` in this agent. -/
noncomputable def marginal (C : Campaign V) (i : Firm) (n : V) (z t : ℝ) : ℝ :=
  C.γ i * C.ρ n * (C.opinion (rival i) n + z) / (1 + t + z) ^ 2 - C.lam i

variable (C : Campaign V) {i : Firm} {a c z : EuclideanSpace ℝ V}

omit [Fintype V] in
theorem opinion_pos (i : Firm) (n : V) : 0 < C.opinion i n := by
  have := C.x₀_mem n
  cases i <;> simp only [opinion] <;> linarith [this.1, this.2]

omit [Fintype V] in
theorem opinion_add_rival (i : Firm) (n : V) : C.opinion i n + C.opinion (rival i) n = 1 := by
  cases i <;> simp [opinion]

omit [Fintype V] in
theorem B_nonneg (i : Firm) : 0 ≤ C.B i := (C.b_nonneg i).trans (C.b_le_B i)

theorem zero_mem (i : Firm) : (0 : EuclideanSpace ℝ V) ∈ C.actions i :=
  ⟨fun _ => ⟨le_rfl, C.b_nonneg i⟩, by simpa using C.B_nonneg i⟩

theorem convex_actions (i : Firm) : Convex ℝ (C.actions i) := by
  intro x hx y hy s t hs ht hst
  refine ⟨fun n => (convex_Icc 0 (C.b i)) (hx.1 n) (hy.1 n) hs ht hst, ?_⟩
  have : ∑ n, (s • x + t • y) n = s * ∑ n, x n + t * ∑ n, y n := by
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  rw [this]
  have h1 := mul_le_mul_of_nonneg_left hx.2 hs
  have h2 := mul_le_mul_of_nonneg_left hy.2 ht
  have h3 : s * C.B i + t * C.B i = C.B i := by rw [← add_mul, hst, one_mul]
  linarith

theorem isCompact_actions (i : Firm) : IsCompact (C.actions i) := by
  have h := (isCompact_univ_pi fun _ : V => isCompact_Icc (a := (0 : ℝ)) (b := C.b i)).image
    (PiLp.continuous_toLp 2 fun _ : V => ℝ)
  refine h.of_isClosed_subset ?_ fun a ha => ⟨WithLp.ofLp a, fun n _ => ha.1 n, rfl⟩
  change IsClosed ({a : EuclideanSpace ℝ V | ∀ n, a n ∈ Icc 0 (C.b i)} ∩ {a | ∑ n, a n ≤ C.B i})
  refine IsClosed.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun n => isClosed_Icc.preimage (by fun_prop)
  · exact isClosed_le (by fun_prop) continuous_const

/-- For nonnegative investments, the utilities (10) and (11) both have the symmetric form. -/
theorem payoff_eq_utility (x : Firm → EuclideanSpace ℝ V) (h : ∀ n, 1 + x .row n + x .col n ≠ 0)
    (i : Firm) : C.game.payoff x i = C.utility i (x i) (x (rival i)) := by
  cases i
  · rfl
  · simp only [game, utility, postOpinion, rival_col, opinion]
    congr 2
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [phi_symm (h n)]
    ring

theorem ownPayoff_eq_utility (x : Firm → EuclideanSpace ℝ V) (i : Firm) (a : EuclideanSpace ℝ V)
    (h : ∀ n, 1 + a n + x (rival i) n ≠ 0) :
    C.game.ownPayoff x i a = C.utility i a (x (rival i)) := by
  rw [ConstrainedGame.ownPayoff, payoff_eq_utility]
  · simp [Function.update_of_ne (rival_ne i)]
  · intro n
    have := h n
    cases i
    · simpa using this
    · simpa [add_right_comm] using this

/-! ### Derivatives: equations (14), (15) and (20) -/

omit [Fintype V] in
/-- Equation (14), with the simplification of equation (26). -/
theorem eq14 (i : Firm) (n : V) {z t : ℝ} (h : 1 + t + z ≠ 0) :
    HasDerivAt (fun s => C.γ i * C.ρ n * phi (C.opinion i n) s z - C.lam i * s)
      (C.marginal i n z t) t := by
  have h1 : HasDerivAt (fun s : ℝ => C.opinion i n + s) 1 t := (hasDerivAt_id t).const_add _
  have h2 : HasDerivAt (fun s : ℝ => 1 + s + z) 1 t := ((hasDerivAt_id t).const_add _).add_const _
  have := ((h1.div h2 h).const_mul (C.γ i * C.ρ n)).sub ((hasDerivAt_id t).const_mul (C.lam i))
  refine this.congr_deriv ?_
  have e : C.opinion i n = 1 - C.opinion (rival i) n := by linarith [C.opinion_add_rival i n]
  unfold marginal
  rw [e]
  field_simp
  ring

omit [Fintype V] in
/-- Equation (15). The second derivative in the own investment. -/
theorem eq15 (i : Firm) (n : V) {z t : ℝ} (h : 1 + t + z ≠ 0) :
    HasDerivAt (C.marginal i n z)
      (-(2 * C.γ i * C.ρ n * (1 - C.opinion i n + z) / (1 + t + z) ^ 3)) t := by
  have h2 : HasDerivAt (fun s : ℝ => (1 + s + z) ^ 2) (2 * (1 + t + z)) t := by
    simpa using (((hasDerivAt_id t).const_add 1).add_const z).fun_pow 2
  have := ((hasDerivAt_const t (C.γ i * C.ρ n * (C.opinion (rival i) n + z))).div h2
    (pow_ne_zero 2 h)).sub_const (C.lam i)
  refine this.congr_deriv ?_
  have e : C.opinion i n = 1 - C.opinion (rival i) n := by linarith [C.opinion_add_rival i n]
  rw [e]
  field_simp
  ring

omit [Fintype V] in
/-- Equation (20), before the division by `γᵢ`. The mixed second derivative for one agent. -/
theorem eq20 (i : Firm) (n : V) {z t : ℝ} (h : 1 + t + z ≠ 0) :
    HasDerivAt (fun s => C.marginal i n s t)
      (C.γ i * (C.ρ n * ((-1 - z + 2 * C.opinion i n + t) / (1 + t + z) ^ 3))) z := by
  have h1 : HasDerivAt (fun s : ℝ => C.γ i * C.ρ n * (C.opinion (rival i) n + s))
      (C.γ i * C.ρ n) z := by
    simpa using ((hasDerivAt_id z).const_add (C.opinion (rival i) n)).const_mul (C.γ i * C.ρ n)
  have h2 : HasDerivAt (fun s : ℝ => (1 + t + s) ^ 2) (2 * (1 + t + z)) z := by
    simpa using ((hasDerivAt_id z).const_add (1 + t)).fun_pow 2
  have := (h1.div h2 (pow_ne_zero 2 h)).sub_const (C.lam i)
  refine this.congr_deriv ?_
  have e : C.opinion i n = 1 - C.opinion (rival i) n := by linarith [C.opinion_add_rival i n]
  rw [e]
  field_simp
  ring

/-! ### Lemma 1: concavity -/

omit [Fintype V] in
/-- The exact error of the tangent at `t`, for one agent. -/
theorem cell_sub (i : Firm) (n : V) {z t s : ℝ} (ht : 1 + t + z ≠ 0) (hs : 1 + s + z ≠ 0) :
    (C.γ i * C.ρ n * phi (C.opinion i n) s z - C.lam i * s) -
      (C.γ i * C.ρ n * phi (C.opinion i n) t z - C.lam i * t) =
    C.marginal i n z t * (s - t) - C.γ i * C.ρ n * (C.opinion (rival i) n + z) * (s - t) ^ 2 /
      ((1 + t + z) ^ 2 * (1 + s + z)) := by
  have e : C.opinion i n = 1 - C.opinion (rival i) n := by linarith [C.opinion_add_rival i n]
  unfold marginal phi
  rw [e]
  field_simp
  ring

theorem utility_eq_sum (i : Firm) (a z : EuclideanSpace ℝ V) : C.utility i a z =
    ∑ n, (C.γ i * C.ρ n * phi (C.opinion i n) (a n) (z n) - C.lam i * a n) := by
  simp only [utility, Finset.mul_sum, Finset.sum_sub_distrib, mul_assoc]

theorem utility_sub (ha : ∀ n, 0 ≤ a n) (hc : ∀ n, 0 ≤ c n) (hz : ∀ n, 0 ≤ z n) :
    C.utility i c z - C.utility i a z = ∑ n, C.marginal i n (z n) (a n) * (c n - a n) -
      ∑ n, C.γ i * C.ρ n * (C.opinion (rival i) n + z n) * (c n - a n) ^ 2 /
        ((1 + a n + z n) ^ 2 * (1 + c n + z n)) := by
  rw [utility_eq_sum, utility_eq_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => C.cell_sub i n ?_ ?_
  · have := ha n; have := hz n; positivity
  · have := hc n; have := hz n; positivity

/-- The tangent bound that expresses concavity. -/
theorem utility_le_tangent (ha : ∀ n, 0 ≤ a n) (hc : ∀ n, 0 ≤ c n) (hz : ∀ n, 0 ≤ z n) :
    C.utility i c z ≤ C.utility i a z + ∑ n, C.marginal i n (z n) (a n) * (c n - a n) := by
  have h := C.utility_sub (i := i) ha hc hz
  have : 0 ≤ ∑ n, C.γ i * C.ρ n * (C.opinion (rival i) n + z n) * (c n - a n) ^ 2 /
      ((1 + a n + z n) ^ 2 * (1 + c n + z n)) := Finset.sum_nonneg fun n _ => by
    have := ha n; have := hz n; have := hc n; have := C.γ_nonneg i; have := C.ρ_pos n
    have := C.opinion_pos (rival i) n
    positivity
  linarith

/-- The tangent bound is strict away from the point of contact if revenue matters. -/
theorem utility_lt_tangent (hγ : 0 < C.γ i) (ha : ∀ n, 0 ≤ a n) (hc : ∀ n, 0 ≤ c n)
    (hz : ∀ n, 0 ≤ z n) (hne : c ≠ a) :
    C.utility i c z < C.utility i a z + ∑ n, C.marginal i n (z n) (a n) * (c n - a n) := by
  have h := C.utility_sub (i := i) ha hc hz
  obtain ⟨m, hm⟩ : ∃ m, c m ≠ a m := by
    by_contra! hh
    exact hne (PiLp.ext hh)
  have : 0 < ∑ n, C.γ i * C.ρ n * (C.opinion (rival i) n + z n) * (c n - a n) ^ 2 /
      ((1 + a n + z n) ^ 2 * (1 + c n + z n)) := by
    refine Finset.sum_pos' (fun n _ => ?_) ⟨m, Finset.mem_univ m, ?_⟩
    · have := ha n; have := hz n; have := hc n; have := C.ρ_pos n
      have := C.opinion_pos (rival i) n
      positivity
    · have := ha m; have := hz m; have := hc m; have := C.ρ_pos m
      have := C.opinion_pos (rival i) m
      have := sq_pos_of_ne_zero (sub_ne_zero.mpr hm)
      positivity
  linarith

private theorem sum_combo (g : V → ℝ) (x y : EuclideanSpace ℝ V) {s t : ℝ} (hst : s + t = 1) :
    s * ∑ n, g n * (x n - (s • x + t • y) n) + t * ∑ n, g n * (y n - (s • x + t • y) n) = 0 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun n _ => ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain rfl : t = 1 - s := by linarith
  ring

theorem concaveOn_utility (hz : ∀ n, 0 ≤ z n) :
    ConcaveOn ℝ (C.actions i) fun a => C.utility i a z := by
  refine ⟨C.convex_actions i, fun x hx y hy s t hs ht hst => ?_⟩
  have hm := C.convex_actions i hx hy hs ht hst
  have h1 := C.utility_le_tangent (i := i) (fun n => (hm.1 n).1) (fun n => (hx.1 n).1) hz
  have h2 := C.utility_le_tangent (i := i) (fun n => (hm.1 n).1) (fun n => (hy.1 n).1) hz
  have h3 := sum_combo (fun n => C.marginal i n (z n) ((s • x + t • y) n)) x y hst
  simp only [smul_eq_mul]
  have e : C.utility i (s • x + t • y) z =
    s * C.utility i (s • x + t • y) z + t * C.utility i (s • x + t • y) z := by
      rw [← add_mul, hst, one_mul]
  linarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 ht]

theorem strictConcaveOn_utility (hγ : 0 < C.γ i) (hz : ∀ n, 0 ≤ z n) :
    StrictConcaveOn ℝ (C.actions i) fun a => C.utility i a z := by
  refine ⟨C.convex_actions i, fun x hx y hy hxy s t hs ht hst => ?_⟩
  have hm := C.convex_actions i hx hy hs.le ht.le hst
  have hne : x ≠ s • x + t • y := by
    intro h
    obtain rfl : s = 1 - t := by linarith
    have : t • (x - y) = 0 := by
      have : x - ((1 - t) • x + t • y) = t • (x - y) := by module
      rw [← this, ← h, sub_self]
    exact hxy (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left ht.ne'))
  have h1 := C.utility_lt_tangent hγ (fun n => (hm.1 n).1) (fun n => (hx.1 n).1) hz hne
  have h2 := C.utility_le_tangent (i := i) (fun n => (hm.1 n).1) (fun n => (hy.1 n).1) hz
  have h3 := sum_combo (fun n => C.marginal i n (z n) ((s • x + t • y) n)) x y hst
  simp only [smul_eq_mul]
  have e : C.utility i (s • x + t • y) z =
    s * C.utility i (s • x + t • y) z + t * C.utility i (s • x + t • y) z := by
      rw [← add_mul, hst, one_mul]
  linarith [mul_lt_mul_of_pos_left h1 hs, mul_le_mul_of_nonneg_left h2 ht.le]

theorem den_ne {i : Firm} {x : Firm → EuclideanSpace ℝ V} (hx : ∀ j, x j ∈ C.actions j)
    (ha : a ∈ C.actions i) (n : V) : 1 + a n + x (rival i) n ≠ 0 := by
  have := (ha.1 n).1; have := ((hx (rival i)).1 n).1; positivity

/-- **Lemma 1.** The utility of each firm is concave in its own action, for every feasible action
of the rival. -/
theorem lemma1 {x : Firm → EuclideanSpace ℝ V} (hx : ∀ j, x j ∈ C.actions j) (i : Firm) :
    ConcaveOn ℝ (C.actions i) (C.game.ownPayoff x i) :=
  (C.concaveOn_utility fun n => ((hx (rival i)).1 n).1).congr fun a ha =>
    (C.ownPayoff_eq_utility x i a (C.den_ne hx ha)).symm

/-- The strict form of Lemma 1 that its proof announces. It needs `γᵢ > 0`. -/
theorem lemma1_strict {x : Firm → EuclideanSpace ℝ V} (hx : ∀ j, x j ∈ C.actions j) {i : Firm}
    (hγ : 0 < C.γ i) : StrictConcaveOn ℝ (C.actions i) (C.game.ownPayoff x i) :=
  (C.strictConcaveOn_utility hγ fun n => ((hx (rival i)).1 n).1).congr fun a ha =>
    (C.ownPayoff_eq_utility x i a (C.den_ne hx ha)).symm

/-! ### Lemma 2: diagonal strict concavity -/

/-- The gradient of the utility in the own action. Its coordinates are the derivatives (14). -/
theorem hasGradientAt_ownPayoff {x : Firm → EuclideanSpace ℝ V} (hx : ∀ j, x j ∈ C.actions j)
    (i : Firm) (ha : a ∈ C.actions i) : HasGradientAt (C.game.ownPayoff x i)
      (WithLp.toLp 2 fun n => C.marginal i n (x (rival i) n) (a n)) a := by
  have hden := C.den_ne hx ha
  have hev : C.game.ownPayoff x i =ᶠ[𝓝 a] fun c => ∑ n, (C.γ i * C.ρ n *
      phi (C.opinion i n) (c n) (x (rival i) n) - C.lam i * c n) := by
    have : ∀ᶠ c : EuclideanSpace ℝ V in 𝓝 a, ∀ n, 1 + c n + x (rival i) n ≠ 0 :=
      eventually_all.mpr fun n =>
        (show ContinuousAt (fun c : EuclideanSpace ℝ V => 1 + c n + x (rival i) n) a by
          fun_prop).eventually_ne (hden n)
    filter_upwards [this] with c hc
    rw [C.ownPayoff_eq_utility x i c hc, utility_eq_sum]
  rw [hasGradientAt_iff_hasFDerivAt]
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  let P (n : V) : EuclideanSpace ℝ V →L[ℝ] ℝ := PiLp.proj 2 (fun _ : V => ℝ) n
  have h : HasFDerivAt (fun c : EuclideanSpace ℝ V => ∑ n, (C.γ i * C.ρ n *
      phi (C.opinion i n) (c n) (x (rival i) n) - C.lam i * c n))
      (∑ n, C.marginal i n (x (rival i) n) (a n) • P n) a :=
    HasFDerivAt.fun_sum fun n _ =>
      HasDerivAt.comp_hasFDerivAt (f := fun c : EuclideanSpace ℝ V => c n) a
        (C.eq14 i n (hden n)) (P n).hasFDerivAt
  refine h.congr_fderiv ?_
  ext1 v
  simp [P, PiLp.inner_apply, mul_comm]

/-- The pseudo-gradient `g(a, r)` of equation (17). -/
noncomputable def pseudoGradient (r : Firm → ℝ) (x : PiLp 2 fun _ : Firm => EuclideanSpace ℝ V) :
    PiLp 2 fun _ : Firm => EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i => r i • gradient (C.game.ownPayoff x i) (x i)

/-- **Definition 3.** Diagonal strict concavity for the weights `r`, on the feasible profiles. -/
def IsDiagonallyStrictlyConcave (r : Firm → ℝ) : Prop :=
  ∀ x ∈ C.game.feasible, ∀ y ∈ C.game.feasible, x ≠ y →
    ⟪x - y, C.pseudoGradient r x - C.pseudoGradient r y⟫ < 0

/-- Rosen's condition is strict monotonicity of the field of GameTheoryLib, which has the
opposite sign. -/
theorem isDiagonallyStrictlyConcave_iff (r : Firm → ℝ) :
    C.IsDiagonallyStrictlyConcave r ↔
      StrictlyMonotoneOn C.game.feasible (C.game.weightedGradient r) := by
  have h (x) : C.game.weightedGradient r x = -C.pseudoGradient r x := by
    ext1 i
    simp [ConstrainedGame.weightedGradient, pseudoGradient]
  refine forall₂_congr fun x _ => forall₂_congr fun y _ => imp_congr_right fun _ => ?_
  rw [h, h, neg_sub_neg, ← neg_sub (C.pseudoGradient r x), inner_neg_left, neg_pos,
    real_inner_comm]

/-- The two-firm inequality behind Lemma 2 for a single agent. Here `p` and `q` are the numerators
of the two opinions. -/
private theorem cell_identity {p q p' q' : ℝ} (h : p + q ≠ 0) (h' : p' + q' ≠ 0) :
    (p - p') * (q / (p + q) ^ 2 - q' / (p' + q') ^ 2) +
      (q - q') * (p / (p + q) ^ 2 - p' / (p' + q') ^ 2) =
    -((p' * q + q' * p) * ((p + q) - (p' + q')) ^ 2 + 2 * (p * q' - p' * q) ^ 2) /
      ((p + q) ^ 2 * (p' + q') ^ 2) := by
  field_simp
  ring

private theorem cell_nonpos {p q p' q' : ℝ} (hp : 0 < p) (hq : 0 < q) (hp' : 0 < p')
    (hq' : 0 < q') : (p - p') * (q / (p + q) ^ 2 - q' / (p' + q') ^ 2) +
      (q - q') * (p / (p + q) ^ 2 - p' / (p' + q') ^ 2) ≤ 0 := by
  rw [cell_identity (by positivity) (by positivity), neg_div, neg_nonpos]
  positivity

private theorem cell_neg {p q p' q' : ℝ} (hp : 0 < p) (hq : 0 < q) (hp' : 0 < p')
    (hq' : 0 < q') (hne : p ≠ p' ∨ q ≠ q') :
    (p - p') * (q / (p + q) ^ 2 - q' / (p' + q') ^ 2) +
      (q - q') * (p / (p + q) ^ 2 - p' / (p' + q') ^ 2) < 0 := by
  rw [cell_identity (by positivity) (by positivity), neg_div, neg_lt_zero]
  refine div_pos ?_ (by positivity)
  rcases eq_or_ne (p + q) (p' + q') with hs | hs
  · have : p * q' - p' * q ≠ 0 := by
      intro h0
      have h1 : (p - p') * (p + q) = 0 := by linear_combination h0 + p * hs
      have h2 : p = p' := by
        rcases mul_eq_zero.mp h1 with h | h
        · linarith
        · exact absurd h (by positivity)
      rcases hne with h | h
      · exact h h2
      · exact h (by linarith)
    have := sq_pos_of_ne_zero this
    positivity
  · have := sq_pos_of_ne_zero (sub_ne_zero.mpr hs)
    positivity

/-- **Lemma 2.** With the weights `rᵢ = 1 / γᵢ` the game is diagonally strictly concave. The weights
only make sense for `γᵢ > 0`. -/
theorem lemma2 (hγ : ∀ i, 0 < C.γ i) : C.IsDiagonallyStrictlyConcave fun i => 1 / C.γ i := by
  intro x hx y hy hne
  have hgrad (w) (hw : w ∈ C.game.feasible) (i : Firm) (n : V) :
      C.pseudoGradient (fun i => 1 / C.γ i) w i n =
        1 / C.γ i * C.marginal i n (w (rival i) n) (w i n) := by
    simp only [pseudoGradient]
    rw [(C.hasGradientAt_ownPayoff hw i (hw i)).gradient]
    simp
  let p (w : PiLp 2 fun _ : Firm => EuclideanSpace ℝ V) (n : V) := C.x₀ n + w .row n
  let q (w : PiLp 2 fun _ : Firm => EuclideanSpace ℝ V) (n : V) := 1 - C.x₀ n + w .col n
  have hp (w) (hw : w ∈ C.game.feasible) (n : V) : 0 < p w n :=
    add_pos_of_pos_of_nonneg (C.opinion_pos .row n) ((hw .row).1 n).1
  have hq (w) (hw : w ∈ C.game.feasible) (n : V) : 0 < q w n :=
    add_pos_of_pos_of_nonneg (C.opinion_pos .col n) ((hw .col).1 n).1
  have key : ⟪x - y, C.pseudoGradient (fun i => 1 / C.γ i) x -
      C.pseudoGradient (fun i => 1 / C.γ i) y⟫ = ∑ n, C.ρ n *
      ((p x n - p y n) * (q x n / (p x n + q x n) ^ 2 - q y n / (p y n + q y n) ^ 2) +
      (q x n - q y n) * (p x n / (p x n + q x n) ^ 2 - p y n / (p y n + q y n) ^ 2)) := by
    have hu : (Finset.univ : Finset Firm) = {.row, .col} := rfl
    rw [PiLp.inner_apply, hu, Finset.sum_pair (by decide), PiLp.inner_apply, PiLp.inner_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [PiLp.sub_apply, hgrad x hx, hgrad y hy, marginal, rival_row, rival_col, opinion,
      RCLike.inner_apply, conj_trivial, p, q]
    have h1 := (hγ .row).ne'
    have h2 := (hγ .col).ne'
    have e (s t : ℝ) : C.x₀ n + s + (1 - C.x₀ n + t) = 1 + s + t := by ring
    have e' (s t : ℝ) : 1 + t + s = 1 + s + t := by ring
    rw [e, e, e' (x .row n), e' (y .row n)]
    have d1 : 1 + x .row n + x .col n ≠ 0 := by
      have := ((hx .row).1 n).1; have := ((hx .col).1 n).1; positivity
    have d2 : 1 + y .row n + y .col n ≠ 0 := by
      have := ((hy .row).1 n).1; have := ((hy .col).1 n).1; positivity
    field_simp
    ring
  rw [key]
  obtain ⟨m, hm⟩ : ∃ m, p x m ≠ p y m ∨ q x m ≠ q y m := by
    by_contra! hh
    refine hne (PiLp.ext fun i => PiLp.ext fun n => ?_)
    have := hh n
    cases i
    · exact add_left_cancel this.1
    · exact add_left_cancel this.2
  refine Finset.sum_neg' (fun n _ => ?_) ⟨m, Finset.mem_univ m, ?_⟩
  · exact mul_nonpos_of_nonneg_of_nonpos (C.ρ_pos n).le
      (cell_nonpos (hp x hx n) (hq x hx n) (hp y hy n) (hq y hy n))
  · exact mul_neg_of_pos_of_neg (C.ρ_pos m)
      (cell_neg (hp x hx m) (hq x hx m) (hp y hy m) (hq y hy m) hm)

/-! ### Theorem 1: existence and uniqueness of the equilibrium -/

/-- A profile is an equilibrium if and only if each action is a best response to the other. This is
Definition 2, and equation (22). -/
theorem isNashEquilibrium_iff (σ : C.game.toStrategicGame.Profile) :
    C.game.toStrategicGame.IsNashEquilibrium σ ↔
      ∀ i, C.IsBestResponse i (σ (rival i)).val (σ i).val := by
  rw [ConstrainedGame.isNashEquilibrium_iff_isMaxOn]
  refine forall_congr' fun i => ?_
  have hx : ∀ j, (C.game.profileEquiv σ).val j ∈ C.actions j := fun j => (σ j).property
  have h (c) (hc : c ∈ C.actions i) := C.ownPayoff_eq_utility
    (C.game.profileEquiv σ).val i c (C.den_ne hx hc)
  rw [isMaxOn_iff]
  constructor
  · intro hm
    refine ⟨(σ i).property, fun c hc => ?_⟩
    have := hm c hc
    rwa [h c hc, h _ (σ i).property] at this
  · intro hm c hc
    rw [h c hc, h _ (σ i).property]
    exact hm.2 c hc

theorem continuousOn_utility {T : Type*} [TopologicalSpace T] {s : Set T}
    {f g : T → EuclideanSpace ℝ V} (i : Firm) (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (h : ∀ t ∈ s, ∀ n, 1 + f t n + g t n ≠ 0) :
    ContinuousOn (fun t => C.utility i (f t) (g t)) s := by
  have hf' (n : V) : ContinuousOn (fun t => f t n) s :=
    (PiLp.continuous_apply 2 (fun _ : V => ℝ) n).comp_continuousOn hf
  have hg' (n : V) : ContinuousOn (fun t => g t n) s :=
    (PiLp.continuous_apply 2 (fun _ : V => ℝ) n).comp_continuousOn hg
  have hphi (n : V) : ContinuousOn (fun t => phi (C.opinion i n) (f t n) (g t n)) s :=
    (continuousOn_const.add (hf' n)).div ((continuousOn_const.add (hf' n)).add (hg' n))
      fun t ht => h t ht n
  exact (continuousOn_const.mul (continuousOn_finsetSum _ fun n _ =>
    continuousOn_const.mul (hphi n))).sub
      (continuousOn_const.mul (continuousOn_finsetSum _ fun n _ => hf' n))

/-- There is a best response to every nonnegative action. -/
theorem exists_isBestResponse (i : Firm) (hz : ∀ n, 0 ≤ z n) : ∃ a, C.IsBestResponse i z a := by
  have hcont : ContinuousOn (fun a => C.utility i a z) (C.actions i) := by
    refine C.continuousOn_utility i continuousOn_id continuousOn_const fun a ha n => ?_
    have h1 := (ha.1 n).1; have h2 := hz n
    change 1 + a n + z n ≠ 0
    positivity
  obtain ⟨a, ha, hm⟩ := (C.isCompact_actions i).exists_isMaxOn ⟨0, C.zero_mem i⟩ hcont
  exact ⟨a, ha, fun c hc => hm hc⟩

/-- A firm that earns nothing from consumers and pays for advertising does not advertise. -/
theorem IsBestResponse.eq_zero {C : Campaign V} (h : C.IsBestResponse i z a) (hγ : C.γ i = 0)
    (hl : 0 < C.lam i) : a = 0 := by
  have h0 := h.2 0 (C.zero_mem i)
  have hs : ∑ n, a n ≤ 0 := by
    simp only [utility, hγ, zero_mul, zero_sub, PiLp.zero_apply, Finset.sum_const_zero, mul_zero,
      neg_zero] at h0
    by_contra! hpos
    linarith [mul_pos hl hpos]
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun n _ => (h.1.1 n).1).mp
    (le_antisymm hs (Finset.sum_nonneg fun n _ => (h.1.1 n).1))
  exact PiLp.ext fun n => h1 n (Finset.mem_univ n)

/-- The best response is unique if the firm has revenue or costs. -/
theorem IsBestResponse.unique {C : Campaign V} (hi : 0 < C.γ i ∨ 0 < C.lam i)
    (hz : ∀ n, 0 ≤ z n) (ha : C.IsBestResponse i z a) (hc : C.IsBestResponse i z c) : a = c := by
  rcases (C.γ_nonneg i).eq_or_lt with hγ | hγ
  · have hl := hi.resolve_left hγ.not_lt
    rw [ha.eq_zero hγ.symm hl, hc.eq_zero hγ.symm hl]
  · exact (C.strictConcaveOn_utility hγ hz).eq_of_isMaxOn (fun x hx => ha.2 x hx)
      (fun x hx => hc.2 x hx) ha.1 hc.1

/-- **Theorem 1, existence.** The game has a pure Nash equilibrium. -/
theorem theorem1_exists : ∃ σ, C.game.toStrategicGame.IsNashEquilibrium σ := by
  refine ConstrainedGame.exists_isNashEquilibrium_of_concaveOn (fun i => ⟨0, C.zero_mem i⟩)
    C.isCompact_actions (fun i => ?_) fun x hx i => C.lemma1 (fun j => hx j (mem_univ j)) i
  have h : ContinuousOn (fun x : Firm → EuclideanSpace ℝ V => C.utility i (x i) (x (rival i)))
      (univ.pi C.actions) := by
    refine C.continuousOn_utility i (continuous_apply _).continuousOn
      (continuous_apply _).continuousOn fun x hx n => ?_
    have := ((hx i (mem_univ _)).1 n).1; have := ((hx (rival i) (mem_univ _)).1 n).1; positivity
  refine h.congr fun x hx => C.payoff_eq_utility x (fun n => ?_) i
  have := ((hx .row (mem_univ _)).1 n).1; have := ((hx .col (mem_univ _)).1 n).1; positivity

/-- Uniqueness by Rosen's theorem from Lemma 2, as in the paper. -/
theorem unique_of_pos (hγ : ∀ i, 0 < C.γ i) {σ τ : C.game.toStrategicGame.Profile}
    (hσ : C.game.toStrategicGame.IsNashEquilibrium σ)
    (hτ : C.game.toStrategicGame.IsNashEquilibrium τ) : σ = τ :=
  ConstrainedGame.isNashEquilibrium_eq_of_strictlyMonotone (G := C.game)
    (r := fun i => 1 / C.γ i)
    (fun i => one_div_pos.mpr (hγ i)) (fun x hx i => C.lemma1 (x := x.ofLp) hx i)
    (fun x hx i => (C.hasGradientAt_ownPayoff (x := x.ofLp) hx i (hx i)).differentiableAt)
    ((C.isDiagonallyStrictlyConcave_iff _).mp (C.lemma2 hγ)) hσ hτ

/-- **Theorem 1.** The game has exactly one pure Nash equilibrium, if each firm has positive revenue
per consumer or a positive price of advertising. The paper only asks for nonnegative constants,
which is not enough: see `theorem1_fails`. -/
theorem theorem1 (h : ∀ i, 0 < C.γ i ∨ 0 < C.lam i) :
    ∃! σ, C.game.toStrategicGame.IsNashEquilibrium σ := by
  obtain ⟨σ, hσ⟩ := C.theorem1_exists
  refine ⟨σ, hσ, fun τ hτ => ?_⟩
  by_cases hγ : ∀ i, 0 < C.γ i
  · exact C.unique_of_pos hγ hτ hσ
  push Not at hγ
  obtain ⟨i, hi⟩ := hγ
  have h0 : C.γ i = 0 := le_antisymm hi (C.γ_nonneg i)
  have hl := (h i).resolve_left hi.not_gt
  have hσ' := (C.isNashEquilibrium_iff σ).mp hσ
  have hτ' := (C.isNashEquilibrium_iff τ).mp hτ
  have e1 : τ i = σ i := Subtype.ext (((hτ' i).eq_zero h0 hl).trans ((hσ' i).eq_zero h0 hl).symm)
  have e2 : τ (rival i) = σ (rival i) := by
    have h1 := hτ' (rival i)
    have h2 := hσ' (rival i)
    rw [rival_rival] at h1 h2
    rw [e1] at h1
    exact Subtype.ext (h1.unique (h _) (fun n => ((σ i).property.1 n).1) h2)
  funext j
  cases i <;> cases j <;> first | exact e1 | exact e2

/-! ### Proposition 1: the best response -/

/-- The first-order condition: no feasible direction improves the utility. -/
theorem IsBestResponse.sum_marginal_le {C : Campaign V} (hz : ∀ n, 0 ≤ z n)
    (h : C.IsBestResponse i z a) (hc : c ∈ C.actions i) :
    ∑ n, C.marginal i n (z n) (a n) * (c n - a n) ≤ 0 := by
  set A := ∑ n, C.marginal i n (z n) (a n) * (c n - a n) with hA
  let K := ∑ n, C.γ i * C.ρ n * (C.opinion (rival i) n + z n) * (c n - a n) ^ 2
  have hK : 0 ≤ K := Finset.sum_nonneg fun n _ => by
    have := hz n; have := C.γ_nonneg i; have := C.ρ_pos n; have := C.opinion_pos (rival i) n
    positivity
  have key (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) : A ≤ t * K := by
    have hm : a + t • (c - a) ∈ C.actions i :=
      (C.convex_actions i).add_smul_sub_mem h.1 hc ⟨ht.le, ht1⟩
    have h1 := h.2 _ hm
    have h2 := C.utility_sub (i := i) (fun n => (h.1.1 n).1) (fun n => (hm.1 n).1) hz
    have h3 : ∑ n, C.marginal i n (z n) (a n) * ((a + t • (c - a)) n - a n) = t * A := by
      rw [hA, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    have h4 : ∑ n, C.γ i * C.ρ n * (C.opinion (rival i) n + z n) *
        ((a + t • (c - a)) n - a n) ^ 2 / ((1 + a n + z n) ^ 2 *
          (1 + (a + t • (c - a)) n + z n)) ≤ t * (t * K) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      have e : (a + t • (c - a)) n - a n = t * (c n - a n) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring
      have := hz n; have := C.γ_nonneg i; have := C.ρ_pos n; have := C.opinion_pos (rival i) n
      have h5 := (h.1.1 n).1
      have h6 := (hm.1 n).1
      rw [e]
      refine (div_le_self (by positivity) ?_).trans (le_of_eq (by ring))
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
    rw [h3] at h2
    have : t * A ≤ t * (t * K) := by linarith
    exact le_of_mul_le_mul_left this ht
  by_contra! hpos
  have hd : 0 < A + K + 1 := by linarith
  have h1 := key (A / (A + K + 1)) (by positivity) ((div_le_one hd).mpr (by linarith))
  rw [div_mul_eq_mul_div, le_div_iff₀ hd] at h1
  nlinarith

/-- The multiplier `μ₀` of the budget constraint, with the conditions of Karush, Kuhn and Tucker.
The multipliers of the bounds are eliminated. -/
def IsMultiplier (C : Campaign V) (i : Firm) (z a : EuclideanSpace ℝ V) (μ : ℝ) : Prop :=
  0 ≤ μ ∧ μ * (∑ n, a n - C.B i) = 0 ∧ ∀ n,
    (a n < C.b i → C.marginal i n (z n) (a n) ≤ μ) ∧
    (0 < a n → μ ≤ C.marginal i n (z n) (a n))

/-- The Karush-Kuhn-Tucker conditions are sufficient. -/
theorem IsMultiplier.isBestResponse {C : Campaign V} {μ : ℝ} (hz : ∀ n, 0 ≤ z n)
    (ha : a ∈ C.actions i) (h : C.IsMultiplier i z a μ) : C.IsBestResponse i z a := by
  obtain ⟨hμ, hs, hn⟩ := h
  refine ⟨ha, fun c hc => ?_⟩
  have h1 := C.utility_le_tangent (i := i) (fun n => (ha.1 n).1) (fun n => (hc.1 n).1) hz
  have h2 : ∑ n, (C.marginal i n (z n) (a n) - μ) * (c n - a n) ≤ 0 := by
    refine Finset.sum_nonpos fun n _ => ?_
    rcases le_total (c n) (a n) with hle | hle
    · rcases hle.eq_or_lt with he | hlt
      · simp [he]
      · exact mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr ((hn n).2 ((hc.1 n).1.trans_lt hlt))) (sub_nonpos.mpr hle)
    · rcases hle.eq_or_lt with he | hlt
      · simp [he]
      · exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr ((hn n).1 (hlt.trans_le (hc.1 n).2))) (sub_nonneg.mpr hle)
  have h3 : ∑ n, (C.marginal i n (z n) (a n) - μ) * (c n - a n) =
      ∑ n, C.marginal i n (z n) (a n) * (c n - a n) - μ * (∑ n, c n - ∑ n, a n) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have h4 : μ * ∑ n, c n ≤ μ * C.B i := mul_le_mul_of_nonneg_left hc.2 hμ
  linarith

/-- The Karush-Kuhn-Tucker conditions are necessary. -/
theorem IsBestResponse.exists_isMultiplier {C : Campaign V} (hz : ∀ n, 0 ≤ z n)
    (h : C.IsBestResponse i z a) : ∃ μ, C.IsMultiplier i z a μ := by
  classical
  let g (n : V) := C.marginal i n (z n) (a n)
  -- Move `s` to agent `n` and take `t` from agent `m`.
  have move (n m : V) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hn : a n + s ≤ C.b i)
      (hm : t ≤ a m) (hB : ∑ k, a k + s - t ≤ C.B i) : g n * s ≤ g m * t := by
    let c : EuclideanSpace ℝ V := WithLp.toLp 2 fun k =>
      a k + (if k = n then s else 0) - (if k = m then t else 0)
    have hc : c ∈ C.actions i := by
      refine ⟨fun k => ?_, ?_⟩
      · have := h.1.1 k
        simp only [c]
        constructor
        · split_ifs <;> subst_vars <;> linarith [this.1]
        · split_ifs <;> subst_vars <;> linarith [this.2]
      · simpa [c, Finset.sum_sub_distrib, Finset.sum_add_distrib] using hB
    have h1 := h.sum_marginal_le hz hc
    have h2 : ∑ k, C.marginal i k (z k) (a k) * (c k - a k) = g n * s - g m * t := by
      have (k : V) : C.marginal i k (z k) (a k) * (c k - a k) =
          (if k = n then g k * s else 0) - (if k = m then g k * t else 0) := by
        simp only [c, g]
        split_ifs <;> ring
      simp [this, Finset.sum_sub_distrib]
    linarith
  have hsum := h.1.2
  have down (m : V) (hm : 0 < a m) : 0 ≤ g m := by
    have := move m m 0 (a m) le_rfl hm.le (by simpa using (h.1.1 m).2) le_rfl (by linarith)
    rw [mul_zero] at this
    exact nonneg_of_mul_nonneg_left this hm
  rcases hsum.lt_or_eq with hlt | heq
  · refine ⟨0, le_rfl, by simp, fun n => ⟨fun hn => ?_, down n⟩⟩
    let s := min (C.b i - a n) (C.B i - ∑ k, a k)
    have hs : 0 < s := lt_min (by linarith) (by linarith)
    have h1 : s ≤ C.b i - a n := min_le_left _ _
    have h2 : s ≤ C.B i - ∑ k, a k := min_le_right _ _
    have := move n n s 0 hs.le le_rfl (by linarith) (h.1.1 n).1 (by linarith)
    rw [mul_zero] at this
    exact nonpos_of_mul_nonpos_left this hs
  by_cases hall : ∀ n, a n < C.b i → g n ≤ 0
  · exact ⟨0, le_rfl, by simp, fun n => ⟨hall n, down n⟩⟩
  push Not at hall
  obtain ⟨n₀, hn₀, hg₀⟩ := hall
  obtain ⟨n, hn, hmax⟩ := (Finset.univ.filter fun n => a n < C.b i).exists_max_image g
    ⟨n₀, by simpa using hn₀⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn hmax
  refine ⟨g n, hg₀.le.trans (hmax n₀ hn₀), by rw [heq, sub_self, mul_zero],
    fun m => ⟨hmax m, fun hm => ?_⟩⟩
  let s := min (C.b i - a n) (a m)
  have hs : 0 < s := lt_min (by linarith) hm
  have := move n m s s hs.le hs.le (by linarith [min_le_left (C.b i - a n) (a m)])
    (min_le_right _ _) (by linarith)
  exact le_of_mul_le_mul_right this hs

/-- Equation (24). The unconstrained allocation for the multiplier `μ`. -/
noncomputable def alpha (C : Campaign V) (i : Firm) (μ : ℝ) (z : EuclideanSpace ℝ V) (n : V) : ℝ :=
  √(C.γ i * C.ρ n * (C.opinion (rival i) n + z n) / (μ + C.lam i)) - 1 - z n

/-- Equation (23). For `μ + λᵢ = 0` the fraction in (24) is infinite and the minimum in (23) is
`bᵢ`. This case occurs if advertising is free and the budget does not bind. -/
noncomputable def allocation (C : Campaign V) (i : Firm) (μ : ℝ) (z : EuclideanSpace ℝ V) (n : V) :
    ℝ :=
  if μ + C.lam i = 0 then C.b i else min (C.b i) (max 0 (C.alpha i μ z n))

omit [Fintype V] in
theorem marginal_le_iff {μ t : ℝ} {n : V} (hμ : 0 < μ + C.lam i) (hz : 0 ≤ z n) (ht : 0 ≤ t) :
    C.marginal i n (z n) t ≤ μ ↔ C.alpha i μ z n ≤ t := by
  have hw : 0 ≤ C.γ i * C.ρ n * (C.opinion (rival i) n + z n) := by
    have := C.γ_nonneg i; have := C.ρ_pos n; have := C.opinion_pos (rival i) n; positivity
  have hd : 0 < 1 + t + z n := by positivity
  unfold marginal alpha
  have hκ : 0 ≤ C.γ i * C.ρ n * (C.opinion (rival i) n + z n) / (μ + C.lam i) :=
    div_nonneg hw hμ.le
  rw [sub_le_iff_le_add, div_le_comm₀ (by positivity) hμ, sub_sub, sub_le_iff_le_add,
    Real.sqrt_le_left (by positivity)]
  ring_nf

omit [Fintype V] in
theorem le_marginal_iff {μ t : ℝ} {n : V} (hμ : 0 < μ + C.lam i) (hz : 0 ≤ z n) (ht : 0 ≤ t) :
    μ ≤ C.marginal i n (z n) t ↔ t ≤ C.alpha i μ z n := by
  have hd : 0 < 1 + t + z n := by positivity
  unfold marginal alpha
  rw [le_sub_iff_add_le, le_div_comm₀ hμ (by positivity), sub_sub, le_sub_iff_add_le,
    Real.le_sqrt' (by positivity)]
  ring_nf

/-- **Proposition 1.** An action is a best response if and only if it is given by equations (23) and
(24) for a multiplier `μ₀ ≥ 0` that satisfies the budget and complementarity conditions. -/
theorem proposition1 (hi : 0 < C.γ i ∨ 0 < C.lam i) (hz : ∀ n, 0 ≤ z n) :
    C.IsBestResponse i z a ↔ ∃ μ : ℝ, 0 ≤ μ ∧ (∀ n, a n = C.allocation i μ z n) ∧
      ∑ n, a n ≤ C.B i ∧ μ * (∑ n, a n - C.B i) = 0 := by
  have hb := C.b_nonneg i
  have hl := C.lam_nonneg i
  constructor
  · intro h
    obtain ⟨μ, hμ, hs, hn⟩ := h.exists_isMultiplier hz
    refine ⟨μ, hμ, fun n => ?_, h.1.2, hs⟩
    have hn0 := (h.1.1 n).1
    have hnb := (h.1.1 n).2
    unfold allocation
    split_ifs with h0
    · by_contra hne
      have h1 := (hn n).1 (lt_of_le_of_ne hnb hne)
      have hl0 : C.lam i = 0 := by linarith
      have hγ := hi.resolve_right hl0.not_gt
      have : 0 < C.marginal i n (z n) (a n) := by
        have := C.ρ_pos n; have := C.opinion_pos (rival i) n; have := hz n
        rw [marginal, hl0, sub_zero]
        positivity
      linarith
    · have hpos : 0 < μ + C.lam i := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have h1 := fun h => (C.marginal_le_iff hpos (hz n) hn0).mp ((hn n).1 h)
      have h2 := fun h => (C.le_marginal_iff hpos (hz n) hn0).mp ((hn n).2 h)
      rcases hnb.eq_or_lt with e | hlt
      · rcases hn0.eq_or_lt with e0 | h0'
        · rw [← e, ← e0, min_eq_left (le_max_left _ _)]
        · rw [← e, min_eq_left ((h2 h0').trans (le_max_right _ _))]
      · rcases hn0.eq_or_lt with e0 | h0'
        · have := h1 hlt
          rw [← e0] at this ⊢
          rw [max_eq_left this, min_eq_right hb]
        · have e := le_antisymm (h2 h0') (h1 hlt)
          rw [← e, max_eq_right hn0, min_eq_right hnb]
  · rintro ⟨μ, hμ, hf, hB, hs⟩
    have hmem : a ∈ C.actions i := by
      refine ⟨fun n => ?_, hB⟩
      rw [hf n, allocation]
      split_ifs
      · exact ⟨hb, le_rfl⟩
      · exact ⟨le_min hb (le_max_left _ _), min_le_left _ _⟩
    refine IsMultiplier.isBestResponse hz hmem ⟨hμ, hs, fun n => ?_⟩
    have hn := hf n
    have hn0 := (hmem.1 n).1
    unfold allocation at hn
    split_ifs at hn with h0
    · refine ⟨fun h => absurd h hn.not_lt, fun _ => ?_⟩
      have : 0 ≤ C.γ i * C.ρ n * (C.opinion (rival i) n + z n) / (1 + a n + z n) ^ 2 := by
        have := C.ρ_pos n; have := C.opinion_pos (rival i) n; have := hz n
        have := C.γ_nonneg i
        positivity
      unfold marginal
      linarith
    · have hpos : 0 < μ + C.lam i := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      rw [C.marginal_le_iff hpos (hz n) hn0, C.le_marginal_iff hpos (hz n) hn0]
      constructor
      · intro h
        rw [hn, min_lt_iff] at h
        have h := h.resolve_left (lt_irrefl _)
        rw [hn, min_eq_right h.le]
        exact le_max_right _ _
      · intro h
        have h1 : a n ≤ max 0 (C.alpha i μ z n) := hn ▸ min_le_right _ _
        rcases le_max_iff.mp h1 with h2 | h2
        · exact absurd h h2.not_gt
        · exact h2

/-- The best-response function `βᵢ`. -/
noncomputable def bestResponse (C : Campaign V) (i : Firm) (z : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ V :=
  open Classical in if h : ∃ a, C.IsBestResponse i z a then h.choose else 0

theorem isBestResponse_bestResponse (i : Firm) (hz : ∀ n, 0 ≤ z n) :
    C.IsBestResponse i z (C.bestResponse i z) := by
  have h := C.exists_isBestResponse i hz
  rw [bestResponse, dite_eq_left h]
  exact h.choose_spec

/-- Equations (23) and (24) exactly as printed, for a positive price of advertising. -/
theorem proposition1_of_lam_pos (hl : 0 < C.lam i) (hz : ∀ n, 0 ≤ z n) :
    ∃ μ : ℝ, 0 ≤ μ ∧
      (∀ n, C.bestResponse i z n = min (C.b i) (max 0
        (√(C.γ i * C.ρ n * (C.opinion (rival i) n + z n) / (μ + C.lam i)) - 1 - z n))) ∧
      ∑ n, C.bestResponse i z n ≤ C.B i ∧ μ * (∑ n, C.bestResponse i z n - C.B i) = 0 := by
  obtain ⟨μ, hμ, hf, h⟩ :=
    (C.proposition1 (.inr hl) hz).mp (C.isBestResponse_bestResponse i hz)
  refine ⟨μ, hμ, fun n => ?_, h⟩
  rw [hf n, allocation, ite_eq_right (by positivity)]
  rfl

/-- Equation (22) with the best-response functions: the equilibria are the rest points of the
dynamics (21). -/
theorem eq22 (h : ∀ i, 0 < C.γ i ∨ 0 < C.lam i) (σ : C.game.toStrategicGame.Profile) :
    C.game.toStrategicGame.IsNashEquilibrium σ ↔
      ∀ i, C.bestResponse i (σ (rival i)).val - (σ i).val = 0 := by
  rw [isNashEquilibrium_iff]
  refine forall_congr' fun i => ?_
  have hz (n) := ((σ (rival i)).property.1 n).1
  have hβ := C.isBestResponse_bestResponse i hz
  rw [sub_eq_zero]
  exact ⟨fun hσ => hβ.unique (h i) hz hσ, fun e => e ▸ hβ⟩

/-- Equation (29), corrected: the numerator needs the factor `γᵢ`, and the budget must bind. Here
`W₁` are the agents with the largest allocation and `W₂` are those strictly between the bounds. -/
theorem eq29 {μ : ℝ} (hμ : 0 < μ + C.lam i) (hf : ∀ n, a n = C.allocation i μ z n)
    (hB : ∑ n, a n = C.B i) (hγ : 0 < C.γ i) (hz : ∀ n, 0 ≤ z n) {W₁ W₂ : Finset V}
    (h₁ : ∀ n, n ∈ W₁ ↔ a n = C.b i) (h₂ : ∀ n, n ∈ W₂ ↔ 0 < a n ∧ a n < C.b i)
    (hne : W₂.Nonempty) :
    μ = ((∑ n ∈ W₂, √(C.γ i * C.ρ n * (C.opinion (rival i) n + z n))) /
      (C.B i - C.b i * W₁.card + W₂.card + ∑ n ∈ W₂, z n)) ^ 2 - C.lam i := by
  classical
  set S := ∑ n ∈ W₂, √(C.γ i * C.ρ n * (C.opinion (rival i) n + z n)) with hS
  have hSpos : 0 < S := Finset.sum_pos (fun n _ => Real.sqrt_pos.mpr (by
    have := C.ρ_pos n; have := C.opinion_pos (rival i) n; have := hz n; positivity)) hne
  have hdisj : Disjoint W₁ W₂ := Finset.disjoint_left.mpr fun n h h' =>
    ((h₂ n).mp h').2.ne ((h₁ n).mp h)
  have hsplit : ∑ n, a n = ∑ n ∈ W₁, a n + ∑ n ∈ W₂, a n := by
    rw [← Finset.sum_union hdisj]
    refine (Finset.sum_subset (Finset.subset_univ _) fun n _ hn => ?_).symm
    rw [Finset.mem_union, not_or, h₁, h₂, not_and'] at hn
    have hle : a n ≤ C.b i := by
      rw [hf n, allocation, ite_eq_right hμ.ne']; exact min_le_left _ _
    have h0 : 0 ≤ a n := by
      rw [hf n, allocation, ite_eq_right hμ.ne']; exact le_min (C.b_nonneg i) (le_max_left _ _)
    exact le_antisymm (not_lt.mp (hn.2 (lt_of_le_of_ne hle hn.1))) h0
  have hW₁ : ∑ n ∈ W₁, a n = C.b i * W₁.card := by
    rw [Finset.sum_congr rfl fun n hn => (h₁ n).mp hn, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hW₂ : ∑ n ∈ W₂, a n = S / √(μ + C.lam i) - W₂.card - ∑ n ∈ W₂, z n := by
    have (n) (hn : n ∈ W₂) : a n =
        √(C.γ i * C.ρ n * (C.opinion (rival i) n + z n)) / √(μ + C.lam i) - 1 - z n := by
      obtain ⟨h0, hb⟩ := (h₂ n).mp hn
      have e := hf n
      rw [allocation, ite_eq_right hμ.ne'] at e
      have h3 : max 0 (C.alpha i μ z n) < C.b i := by
        by_contra! hh
        rw [min_eq_left hh] at e
        exact hb.ne e
      rw [min_eq_right h3.le] at e
      have h4 : 0 < C.alpha i μ z n := by
        by_contra! hh
        rw [max_eq_left hh] at e
        exact h0.ne' e
      rw [max_eq_right h4.le, alpha, Real.sqrt_div' _ hμ.le] at e
      exact e
    rw [Finset.sum_congr rfl this]
    simp [Finset.sum_sub_distrib, Finset.sum_div, hS]
  have hκ : 0 < √(μ + C.lam i) := Real.sqrt_pos.mpr hμ
  have hD : C.B i - C.b i * W₁.card + W₂.card + ∑ n ∈ W₂, z n = S / √(μ + C.lam i) := by
    linarith
  rw [hD, div_div_cancel₀ hSpos.ne', Real.sq_sqrt hμ.le]
  ring

/-! ### Proposition 2: the equilibrium -/

/-- The constant `kᵢ = γᵢ / (λᵢ + μ₀;ᵢ)` of Proposition 2. -/
noncomputable def k (C : Campaign V) (μ : Firm → ℝ) (i : Firm) : ℝ := C.γ i / (C.lam i + μ i)

/-- **Proposition 2.** At an equilibrium there is one multiplier for each firm, common to all
agents, that gives all allocations by (23). For each agent, some firm invests nothing, or
some firm invests its maximum, or both allocations are given by equation (30). -/
theorem proposition2 (h : ∀ i, 0 < C.γ i ∨ 0 < C.lam i) {σ : C.game.toStrategicGame.Profile}
    (hσ : C.game.toStrategicGame.IsNashEquilibrium σ) :
    ∃ μ : Firm → ℝ, (∀ i, 0 ≤ μ i ∧ μ i * (∑ n, (σ i).val n - C.B i) = 0) ∧
      (∀ i n, (σ i).val n = C.allocation i (μ i) (σ (rival i)).val n) ∧
      ∀ n, (∃ i, (σ i).val n = 0) ∨ (∃ i, (σ i).val n = C.b i) ∨
        ∀ i, (σ i).val n ∈ Ioo 0 (C.b i) ∧ 0 < C.lam i + μ i ∧ 0 < C.k μ i ∧
          (σ i).val n = (C.k μ i / (C.k μ i + C.k μ (rival i))) ^ 2 * C.k μ (rival i) * C.ρ n -
            C.opinion i n := by
  have hz (i n) : 0 ≤ (σ i).val n := ((σ i).property.1 n).1
  have hBR := (C.isNashEquilibrium_iff σ).mp hσ
  choose μ hμ hf hB hs using fun i => (C.proposition1 (h i) (hz (rival i))).mp (hBR i)
  refine ⟨μ, fun i => ⟨hμ i, hs i⟩, hf, fun n => ?_⟩
  by_cases h0 : ∃ i, (σ i).val n = 0
  · exact .inl h0
  by_cases hb : ∃ i, (σ i).val n = C.b i
  · exact .inr (.inl hb)
  push Not at h0 hb
  refine .inr (.inr ?_)
  have hI (i) : (σ i).val n ∈ Ioo 0 (C.b i) :=
    ⟨lt_of_le_of_ne (hz i n) (h0 i).symm, lt_of_le_of_ne ((σ i).property.1 n).2 (hb i)⟩
  have hκ (i) : 0 < C.lam i + μ i := by
    refine lt_of_le_of_ne (add_nonneg (C.lam_nonneg i) (hμ i)) fun e => hb i ?_
    rw [hf i n, allocation, ite_eq_left (by rw [add_comm, ← e])]
  -- The first-order condition holds with equality.
  have hfoc (i) : C.γ i * C.ρ n * (C.opinion (rival i) n + (σ (rival i)).val n) =
      (C.lam i + μ i) * (1 + (σ i).val n + (σ (rival i)).val n) ^ 2 := by
    have hκ' : 0 < μ i + C.lam i := by linarith [hκ i]
    have e := hf i n
    rw [allocation, ite_eq_right hκ'.ne'] at e
    have h3 : max 0 (C.alpha i (μ i) (σ (rival i)).val n) < C.b i := by
      by_contra! hh
      rw [min_eq_left hh] at e
      exact hb i e
    rw [min_eq_right h3.le] at e
    have h4 : 0 < C.alpha i (μ i) (σ (rival i)).val n := by
      by_contra! hh
      rw [max_eq_left hh] at e
      exact h0 i e
    rw [max_eq_right h4.le] at e
    have h5 := (C.marginal_le_iff hκ' (hz (rival i) n) (hz i n)).mpr e.ge
    have h6 := (C.le_marginal_iff hκ' (hz (rival i) n) (hz i n)).mpr e.le
    have h7 := le_antisymm h5 h6
    have hd : 0 < 1 + (σ i).val n + (σ (rival i)).val n := by
      linarith [hz i n, hz (rival i) n]
    rw [marginal, sub_eq_iff_eq_add, div_eq_iff (by positivity)] at h7
    rw [h7]; ring
  have hγ (i) : 0 < C.γ i := by
    refine lt_of_le_of_ne (C.γ_nonneg i) fun e => ?_
    have := hfoc i
    rw [← e, zero_mul, zero_mul] at this
    have hd : 0 < 1 + (σ i).val n + (σ (rival i)).val n := by
      linarith [hz i n, hz (rival i) n]
    exact absurd this (by have := hκ i; positivity)
  have hk (i) : 0 < C.k μ i := div_pos (hγ i) (hκ i)
  refine fun i => ⟨hI i, hκ i, hk i, ?_⟩
  -- Write `p` and `q` for the numerators of the two opinions and `S` for their sum.
  set p := C.opinion i n + (σ i).val n with hp
  set q := C.opinion (rival i) n + (σ (rival i)).val n with hq
  have hp0 : 0 < p := add_pos_of_pos_of_nonneg (C.opinion_pos i n) (hz i n)
  have hq0 : 0 < q := add_pos_of_pos_of_nonneg (C.opinion_pos (rival i) n) (hz _ n)
  have hS : 1 + (σ i).val n + (σ (rival i)).val n = p + q := by
    linarith [C.opinion_add_rival i n]
  have hS' : 1 + (σ (rival i)).val n + (σ i).val n = p + q := by linarith
  have e1 : C.k μ i * C.ρ n * q = (p + q) ^ 2 := by
    have := hfoc i
    rw [hS] at this
    have hh := (hκ i).ne'
    unfold k
    field_simp
    linarith
  have e2 : C.k μ (rival i) * C.ρ n * p = (p + q) ^ 2 := by
    have := hfoc (rival i)
    rw [rival_rival, hS'] at this
    have hh := (hκ (rival i)).ne'
    unfold k
    field_simp
    linarith
  have hρ := C.ρ_pos n
  have h1 := hk i
  have h2 := hk (rival i)
  generalize C.k μ i = k₁ at *
  generalize C.k μ (rival i) = k₂ at *
  have e3 : k₁ * q = k₂ * p := by
    have : C.ρ n * (k₁ * q) = C.ρ n * (k₂ * p) := by linarith
    exact mul_left_cancel₀ hρ.ne' this
  have e4 : k₁ * (p + q) = p * (k₁ + k₂) := by linarith
  have e5 : p * (k₁ + k₂) ^ 2 = k₁ ^ 2 * k₂ * C.ρ n := by
    have : p * (p * (k₁ + k₂) ^ 2) = p * (k₁ ^ 2 * k₂ * C.ρ n) := by
      calc p * (p * (k₁ + k₂) ^ 2) = (p * (k₁ + k₂)) ^ 2 := by ring
        _ = k₁ ^ 2 * (p + q) ^ 2 := by rw [← e4]; ring
        _ = p * (k₁ ^ 2 * k₂ * C.ρ n) := by rw [← e2]; ring
    exact mul_left_cancel₀ hp0.ne' this
  have e6 : p = (k₁ / (k₁ + k₂)) ^ 2 * k₂ * C.ρ n := by
    rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (by positivity), e5]
  linarith

/-- The comparison stated before Proposition 2, for two agents in the third case. The allocation of
each firm is an increasing affine function of the influence power, not a proportional one, and it
decreases in the initial opinion in favour of the firm. -/
theorem proposition2_compare (h : ∀ i, 0 < C.γ i ∨ 0 < C.lam i)
    {σ : C.game.toStrategicGame.Profile} (hσ : C.game.toStrategicGame.IsNashEquilibrium σ)
    (i : Firm) : ∃ s : ℝ, 0 < s ∧ ∀ m n, (∀ j, (σ j).val m ∈ Ioo 0 (C.b j)) →
      (∀ j, (σ j).val n ∈ Ioo 0 (C.b j)) → (σ i).val m - (σ i).val n =
        s * (C.ρ m - C.ρ n) - (C.opinion i m - C.opinion i n) := by
  obtain ⟨μ, -, -, hc⟩ := C.proposition2 h hσ
  have key (n) (hn : ∀ j, (σ j).val n ∈ Ioo 0 (C.b j)) := ((hc n).resolve_left
    fun ⟨j, hj⟩ => (hn j).1.ne' hj).resolve_left fun ⟨j, hj⟩ => (hn j).2.ne hj
  by_cases hex : ∃ n, ∀ j, (σ j).val n ∈ Ioo 0 (C.b j)
  · obtain ⟨n₀, hn₀⟩ := hex
    have h1 := (key n₀ hn₀ i).2.2.1
    have h2 := (key n₀ hn₀ (rival i)).2.2.1
    refine ⟨(C.k μ i / (C.k μ i + C.k μ (rival i))) ^ 2 * C.k μ (rival i), by positivity,
      fun m n hm hn => ?_⟩
    rw [(key m hm i).2.2.2, (key n hn i).2.2.2]
    ring
  · exact ⟨1, one_pos, fun m n hm _ => absurd ⟨m, hm⟩ hex⟩

/-- Up to positive scaling and terms that depend only on the action of the rival, the game is
constant-sum. This is why the best-response dynamics (21) are expected to converge. -/
theorem normalized_payoff_add (hγ : ∀ i, 0 < C.γ i) (x : Firm → EuclideanSpace ℝ V) :
    C.game.payoff x .row / C.γ .row + C.game.payoff x .col / C.γ .col =
      ∑ n, C.ρ n - C.lam .row / C.γ .row * ∑ n, x .row n -
        C.lam .col / C.γ .col * ∑ n, x .col n := by
  have h1 := (hγ .row).ne'
  have h2 := (hγ .col).ne'
  simp only [game, mul_sub, mul_one, Finset.sum_sub_distrib]
  field_simp
  ring

/-! ## Uniform allocation and the gain of targeting: equations (33) and (34) -/

/-- Equation (33). The uniform budget allocation. -/
noncomputable def uba (C : Campaign V) (i : Firm) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun _ => C.B i / Fintype.card V

/-- The uniform allocation is feasible exactly if `Bᵢ / N ≤ bᵢ`, which the paper leaves implicit. -/
theorem uba_mem_iff [Nonempty V] (i : Firm) :
    C.uba i ∈ C.actions i ↔ C.B i / Fintype.card V ≤ C.b i := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by simp
  constructor
  · exact fun h => (h.1 (Classical.arbitrary V)).2
  · refine fun h => ⟨fun _ => ⟨div_nonneg (C.B_nonneg i) (by positivity), h⟩, le_of_eq ?_⟩
    simp only [uba, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

/-- Equation (34). The gain of targeting for Firm 1. -/
noncomputable def got (C : Campaign V) : ℝ :=
  (C.utility .row (C.bestResponse .row (C.uba .col)) (C.uba .col) -
    C.utility .row (C.uba .row) (C.uba .col)) / C.utility .row (C.uba .row) (C.uba .col)

/-- The gain of targeting is nonnegative if uniform allocation is feasible for Firm 1 and
profitable. -/
theorem got_nonneg [Nonempty V] (hb : C.B .row / Fintype.card V ≤ C.b .row)
    (hu : 0 < C.utility .row (C.uba .row) (C.uba .col)) : 0 ≤ C.got := by
  have hz (n) : 0 ≤ C.uba .col n := div_nonneg (C.B_nonneg .col) (by positivity)
  exact div_nonneg (sub_nonneg.mpr ((C.isBestResponse_bestResponse .row hz).2 _
    ((C.uba_mem_iff .row).mpr hb))) hu.le

end Campaign

/-! ## The social network: equations (6) to (9) -/

/-- A weighted directed graph on `V` and the time `T` at which revenue is collected. The paper does
not state the sign of the weights. They must be nonnegative for the influence powers to be
positive. -/
structure Network (V : Type*) where
  /-- The matrix `Ω` of weights. -/
  weight : Matrix V V ℝ
  weight_nonneg : ∀ m n, 0 ≤ weight m n
  /-- The time `T`. -/
  T : ℝ
  T_pos : 0 < T

namespace Network

variable [DecidableEq V] (N : Network V)

/-- Equation (7). The Laplacian matrix. -/
def laplacian : Matrix V V ℝ :=
  Matrix.of fun m n => if m = n then ∑ k, N.weight m k else -N.weight m n

/-- **Definition 1**, equation (9). The agent influence powers `ρ = 1ᵀ exp(-L T)`. -/
noncomputable def aip : V → ℝ :=
  1 ᵥ* NormedSpace.exp (-(N.T • N.laplacian))

section Exp

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The exponential of a matrix with nonnegative entries is at least the identity. -/
private theorem one_le_exp {M : Matrix V V ℝ} (hM : ∀ m n, 0 ≤ M m n) (m n : V) :
    (1 : Matrix V V ℝ) m n ≤ NormedSpace.exp M m n := by
  have hpow (k : ℕ) : ∀ m n, 0 ≤ (M ^ k) m n := by
    induction k with
    | zero => intro m n; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ k ih =>
      intro m n
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih m l) (hM l n)
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M
  have h' : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • M ^ k) m n) (NormedSpace.exp M m n) :=
    h.map (Matrix.entryAddMonoidHom ℝ m n) (continuous_id.matrix_elem m n)
  have := le_hasSum h' 0 fun k _ => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (hpow k m n)
  simpa using this

/-- The exponential `exp(-t L)` has nonnegative entries, and positive ones on the diagonal. -/
theorem exp_bound {t : ℝ} (ht : 0 ≤ t) : ∃ c > (0 : ℝ), ∀ m n,
    c * (1 : Matrix V V ℝ) m n ≤ NormedSpace.exp (-(t • N.laplacian)) m n := by
  let s := t * ∑ m, ∑ n, N.weight m n
  refine ⟨Real.exp (-s), Real.exp_pos _, fun m n => ?_⟩
  let M : Matrix V V ℝ := s • 1 - t • N.laplacian
  have hM (m n : V) : 0 ≤ M m n := by
    simp only [M, laplacian, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Matrix.one_apply]
    split_ifs with h
    · have h1 : ∑ k, N.weight m k ≤ ∑ m, ∑ n, N.weight m n :=
        Finset.single_le_sum (f := fun m => ∑ k, N.weight m k)
          (fun m _ => Finset.sum_nonneg fun n _ => N.weight_nonneg m n) (Finset.mem_univ m)
      have := mul_le_mul_of_nonneg_left h1 ht
      simp only [s]
      linarith
    · have := mul_nonneg ht (N.weight_nonneg m n)
      linarith
  have e : -(t • N.laplacian) = (-s) • (1 : Matrix V V ℝ) + M := by
    simp only [M]; module
  have hexp : NormedSpace.exp ((-s) • (1 : Matrix V V ℝ)) = Real.exp (-s) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ]
    exact (NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := Matrix V V ℝ) (-s)).symm
  rw [e, Matrix.exp_add_of_commute _ _ ((Commute.one_left M).smul_left _), hexp, smul_mul_assoc,
    one_mul, Matrix.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (one_le_exp hM m n) (Real.exp_pos _).le

private theorem hasDerivAt_exp (M : Matrix V V ℝ) (T t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (-((T - s) • M)))
      (NormedSpace.exp (-((T - t) • M)) * M) t := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) M (t - T)
  have h2 : HasDerivAt (fun s : ℝ => s - T) 1 t := (hasDerivAt_id t).sub_const T
  have h3 := h1.scomp t h2
  rw [one_smul] at h3
  have e (s : ℝ) : -((T - s) • M) = (s - T) • M := by module
  simp only [e]
  exact h3

private theorem hasDerivAt_exp' (M : Matrix V V ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (-(s • M))) (-(M * NormedSpace.exp (-(t • M)))) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-M) t
  simp only [smul_neg, neg_mul] at h
  exact h

end Exp

/-- The positivity claimed in Definition 1. -/
theorem aip_pos (n : V) : 0 < N.aip n := by
  obtain ⟨c, hc, h⟩ := N.exp_bound N.T_pos.le
  have h0 (m k : V) : 0 ≤ c * (1 : Matrix V V ℝ) m k :=
    mul_nonneg hc.le (by rw [Matrix.one_apply]; split_ifs <;> norm_num)
  simp only [aip, Matrix.vecMul, dotProduct, Pi.one_apply, one_mul]
  refine Finset.sum_pos' (fun m _ => (h0 m n).trans (h m n)) ⟨n, Finset.mem_univ n, ?_⟩
  exact lt_of_lt_of_le (by simpa using hc) (h n n)

/-- The revenue model. Along every solution of the opinion dynamics (8) that starts from the
opinions `x 0 = x(0⁺)` after the campaign, the total opinion at time `T` is `ρ x(0⁺)`. This is why
the utilities (10) and (11) are linear in the opinions after the campaign. -/
theorem sum_opinion_eq {x : ℝ → V → ℝ} (hc : ContinuousOn x (Icc 0 N.T))
    (hx : ∀ t ∈ Ioo 0 N.T, HasDerivAt x (-(N.laplacian *ᵥ x t)) t) :
    ∑ n, x N.T n = N.aip ⬝ᵥ x 0 := by
  let P (t : ℝ) := NormedSpace.exp (-((N.T - t) • N.laplacian))
  have hPe (m k : V) (t : ℝ) : HasDerivAt (fun s => P s m k) ((P t * N.laplacian) m k) t := by
    have h := hasDerivAt_exp N.laplacian N.T t
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp h m) k
  let f (t : ℝ) := ∑ m, ∑ k, P t m k * x t k
  have hf : ContinuousOn f (Icc 0 N.T) :=
    continuousOn_finsetSum _ fun m _ => continuousOn_finsetSum _ fun k _ =>
      (continuous_iff_continuousAt.mpr fun t => (hPe m k t).continuousAt).continuousOn.mul
        ((continuous_apply k).comp_continuousOn hc)
  have hd (t) (ht : t ∈ Ioo 0 N.T) : HasDerivAt f 0 t := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun m _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        (hPe m k t).mul (hasDerivAt_pi.mp (hx t ht) k)
    refine h.congr_deriv (Finset.sum_eq_zero fun m _ => ?_)
    have e : ((P t * N.laplacian) *ᵥ x t) m = (P t *ᵥ (N.laplacian *ᵥ x t)) m := by
      rw [Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct] at e
    simp only [Finset.sum_add_distrib, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
      Matrix.mulVec, dotProduct]
    rw [e, add_neg_cancel]
  have hconst : f N.T = f 0 := by
    obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) N.T_pos hf hd
    rw [eq_div_iff (sub_pos.mpr N.T_pos).ne', zero_mul] at ht
    linarith
  have hT : f N.T = ∑ n, x N.T n := by
    simp [f, P, Matrix.one_apply]
  have h0 : f 0 = N.aip ⬝ᵥ x 0 := by
    simp only [f, P, sub_zero, aip, Matrix.vecMul, dotProduct, Pi.one_apply, one_mul,
      Finset.sum_mul]
    exact Finset.sum_comm
  rw [← hT, hconst, h0]

/-- Without self-loops, the influence powers sum to the number of agents. So `ρₙ ∈ {1, C}` as in
Section IV-A does not come from a graph through (9), unless all `ρₙ` are equal to one. -/
theorem sum_aip (h : ∀ n, N.weight n n = 0) : ∑ n, N.aip n = Fintype.card V := by
  have hL : N.laplacian *ᵥ 1 = 0 := by
    funext m
    simp only [laplacian, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.one_apply, mul_one,
      Pi.zero_apply]
    have (n : V) : (if m = n then ∑ k, N.weight m k else -N.weight m n) =
        (if m = n then ∑ k, N.weight m k else 0) - N.weight m n := by
      split_ifs with hmn
      · subst hmn; simp [h]
      · simp
    simp [this, Finset.sum_sub_distrib]
  have := N.sum_opinion_eq (x := fun _ => 1) continuousOn_const fun t _ => by
    rw [hL, neg_zero]; exact hasDerivAt_const t _
  simpa [dotProduct] using this.symm

/-- The link between the network and the game. Take a game with the influence powers of the network,
and a solution of the opinion dynamics (8) that starts from the opinions after the campaign. Then
the utility (10) of Firm 1 is its revenue from the opinions at time `T` minus its expenses. -/
theorem payoff_row_eq (C : Campaign V) (hρ : C.ρ = N.aip) (a : Firm → EuclideanSpace ℝ V)
    {x : ℝ → V → ℝ} (h0 : x 0 = C.postOpinion a) (hc : ContinuousOn x (Icc 0 N.T))
    (hx : ∀ t ∈ Ioo 0 N.T, HasDerivAt x (-(N.laplacian *ᵥ x t)) t) :
    C.game.payoff a .row = C.γ .row * ∑ n, x N.T n - C.lam .row * ∑ n, a .row n := by
  rw [N.sum_opinion_eq hc hx, h0, ← hρ]
  rfl

/-- The same for the utility (11) of Firm 2, whose revenue comes from the opinions `1 - xₙ(T)`. This
needs a network without self-loops. -/
theorem payoff_col_eq (hN : ∀ n, N.weight n n = 0) (C : Campaign V) (hρ : C.ρ = N.aip)
    (a : Firm → EuclideanSpace ℝ V) {x : ℝ → V → ℝ} (h0 : x 0 = C.postOpinion a)
    (hc : ContinuousOn x (Icc 0 N.T))
    (hx : ∀ t ∈ Ioo 0 N.T, HasDerivAt x (-(N.laplacian *ᵥ x t)) t) :
    C.game.payoff a .col = C.γ .col * ∑ n, (1 - x N.T n) - C.lam .col * ∑ n, a .col n := by
  have h1 := N.sum_opinion_eq hc hx
  have h2 := N.sum_aip hN
  rw [h0] at h1
  simp only [dotProduct] at h1
  simp only [Campaign.game, hρ, mul_sub, mul_one, Finset.sum_sub_distrib, h1, h2,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- If the columns of the Laplacian sum to zero, all influence powers are one. -/
theorem aip_eq_one (h : 1 ᵥ* N.laplacian = 0) (n : V) : N.aip n = 1 := by
  let f (t : ℝ) := ∑ m, NormedSpace.exp (-(t • N.laplacian)) m n
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun m _ =>
      hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_exp' N.laplacian t) m) n
    refine h1.congr_deriv ?_
    have h2 : (1 ᵥ* (N.laplacian * NormedSpace.exp (-(t • N.laplacian)))) n = 0 := by
      rw [← Matrix.vecMul_vecMul, h, Matrix.zero_vecMul, Pi.zero_apply]
    simpa [Matrix.vecMul, dotProduct] using h2
  have h0 := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
    N.T 0
  simpa [f, aip, Matrix.vecMul, dotProduct, Matrix.one_apply] using h0

end Network

/-! ## Remarks that need a correction -/

namespace Campaign

/-- The index `(1 + a₋ᵢ,ₙ) / √dᵢ,ₙ` by which the paper sorts the agents after Proposition 1. -/
noncomputable def sortingIndex (C : Campaign V) (i : Firm) (z : EuclideanSpace ℝ V) (n : V) : ℝ :=
  (1 + z n) / √(C.γ i * C.ρ n * (C.opinion (rival i) n + z n))

omit [Fintype V] in
/-- What sorting by the index does give: the unconstrained allocation (24) is positive exactly for
the agents with an index below a common threshold. -/
theorem alpha_pos_iff (C : Campaign V) {i : Firm} {z : EuclideanSpace ℝ V} {μ : ℝ} {n : V}
    (hμ : 0 < μ + C.lam i) (hγ : 0 < C.γ i) (hz : 0 ≤ z n) :
    0 < C.alpha i μ z n ↔ C.sortingIndex i z n < 1 / √(μ + C.lam i) := by
  have hd : 0 < C.γ i * C.ρ n * (C.opinion (rival i) n + z n) := by
    have := C.ρ_pos n; have := C.opinion_pos (rival i) n; positivity
  have h1 := Real.sqrt_pos.mpr hd
  have h2 := Real.sqrt_pos.mpr hμ
  rw [alpha, sortingIndex, Real.sqrt_div' _ hμ.le, div_lt_div_iff₀ h1 h2, sub_sub, sub_pos,
    lt_div_iff₀ h2, one_mul]

/-- The paper says that an agent with a lower index "will necessarily have a larger" allocation.
This fails, already for two agents and a budget that does not bind. The influence powers sum to the
number of agents, as they do for a network. -/
theorem sorting_remark_fails : ∃ (C : Campaign (Fin 2)) (z a : EuclideanSpace ℝ (Fin 2)),
    ∑ n, C.ρ n = 2 ∧ z ∈ C.actions .col ∧ C.IsBestResponse .row z a ∧
      C.sortingIndex .row z 0 < C.sortingIndex .row z 1 ∧ a 0 < a 1 := by
  let C : Campaign (Fin 2) :=
    { ρ := ![38 / 83, 128 / 83]
      ρ_pos := by intro n; fin_cases n <;> norm_num
      x₀ := fun _ => 1 / 2
      x₀_mem := fun _ => by norm_num
      γ := fun _ => 332 / 19
      γ_nonneg := fun _ => by norm_num
      lam := fun _ => 1
      lam_nonneg := fun _ => by norm_num
      b := fun _ => 10
      b_nonneg := fun _ => by norm_num
      B := fun _ => 100
      b_le_B := fun _ => by norm_num }
  refine ⟨C, !₂[0, 9], !₂[1, 6], ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · norm_num [C, Fin.sum_univ_two]
  · intro n; fin_cases n <;> norm_num [C]
  · norm_num [C, Fin.sum_univ_two]
  · refine IsMultiplier.isBestResponse (μ := 0) ?_ ⟨?_, ?_⟩ ⟨le_rfl, by simp, ?_⟩
    · intro n; fin_cases n <;> norm_num
    · intro n; fin_cases n <;> norm_num [C]
    · norm_num [C, Fin.sum_univ_two]
    · intro n; fin_cases n <;> norm_num [C, marginal, opinion]
  · have h1 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    have h2 : √(256 : ℝ) = 16 := by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    have e1 : C.sortingIndex .row !₂[0, 9] 0 = 1 / √4 := by
      norm_num [C, sortingIndex, opinion]
    have e2 : C.sortingIndex .row !₂[0, 9] 1 = 10 / √256 := by
      norm_num [C, sortingIndex, opinion]
    rw [e1, e2, h1, h2]
    norm_num
  · norm_num

/-- Uniqueness in Theorem 1 fails for constants that the paper allows. If `γᵢ = λᵢ = 0` for both
firms, every profile is an equilibrium. -/
theorem theorem1_fails :
    ∃ C : Campaign (Fin 1), ¬ ∃! σ, C.game.toStrategicGame.IsNashEquilibrium σ := by
  let C : Campaign (Fin 1) :=
    { ρ := fun _ => 1
      ρ_pos := fun _ => one_pos
      x₀ := fun _ => 1 / 2
      x₀_mem := fun _ => by norm_num
      γ := fun _ => 0
      γ_nonneg := fun _ => le_rfl
      lam := fun _ => 0
      lam_nonneg := fun _ => le_rfl
      b := fun _ => 1
      b_nonneg := fun _ => zero_le_one
      B := fun _ => 1
      b_le_B := fun _ => le_rfl }
  have hall (σ : C.game.toStrategicGame.Profile) : C.game.toStrategicGame.IsNashEquilibrium σ := by
    rw [isNashEquilibrium_iff]
    exact fun i => ⟨(σ i).property, fun c _ => by simp [utility, C]⟩
  have h1 (i : Firm) : WithLp.toLp 2 (fun _ => 1) ∈ C.actions i :=
    ⟨fun _ => ⟨zero_le_one, le_rfl⟩, by simp [C]⟩
  refine ⟨C, ?_⟩
  rintro ⟨σ, -, hσ⟩
  have h := (hσ (fun i => ⟨0, C.zero_mem i⟩) (hall _)).trans
    (hσ (fun i => ⟨_, h1 i⟩) (hall _)).symm
  have h2 := congrArg (fun τ : C.game.toStrategicGame.Profile => (τ .row).val 0) h
  simp at h2

end Campaign

/-! ## A concrete game

Two agents influence each other with weight one. The other constants are those of Section IV:
`γ₁ = γ₂ = 1`, `λ₁ = λ₂ = 0.1`, `B₁ = B₂ = 10`, with neutral initial opinions. -/

/-- Two agents who influence each other. -/
def exampleNetwork : Network (Fin 2) where
  weight := !![0, 1; 1, 0]
  weight_nonneg := by intro m n; fin_cases m <;> fin_cases n <;> norm_num
  T := 1
  T_pos := one_pos

/-- The game on this network. -/
noncomputable def exampleCampaign : Campaign (Fin 2) where
  ρ := exampleNetwork.aip
  ρ_pos := exampleNetwork.aip_pos
  x₀ _ := 1 / 2
  x₀_mem _ := by norm_num
  γ _ := 1
  γ_nonneg _ := zero_le_one
  lam _ := 1 / 10
  lam_nonneg _ := by norm_num
  b _ := 3
  b_nonneg _ := by norm_num
  B _ := 10
  b_le_B _ := by norm_num

theorem exampleNetwork_aip (n : Fin 2) : exampleNetwork.aip n = 1 := by
  refine exampleNetwork.aip_eq_one ?_ n
  funext n
  fin_cases n <;>
    simp [Matrix.vecMul, dotProduct, Network.laplacian, exampleNetwork, Fin.sum_univ_two]

/-- Theorem 1 applies to the example. -/
example : ∃! σ, exampleCampaign.game.toStrategicGame.IsNashEquilibrium σ :=
  exampleCampaign.theorem1 fun _ => .inl one_pos

/-- The profile in which both firms invest two units in each agent, as in equation (30) with
`k₁ = k₂ = 10`: `(1/2)² · 10 · 1 - 1/2 = 2`. -/
noncomputable def exampleProfile : exampleCampaign.game.toStrategicGame.Profile := fun _ =>
  ⟨WithLp.toLp 2 fun _ => 2, fun _ => by norm_num [exampleCampaign], by
    norm_num [exampleCampaign]⟩

theorem exampleProfile_isNashEquilibrium :
    exampleCampaign.game.toStrategicGame.IsNashEquilibrium exampleProfile := by
  rw [Campaign.isNashEquilibrium_iff]
  intro i
  refine Campaign.IsMultiplier.isBestResponse (μ := 0) (fun _ => ?_) (exampleProfile i).property
    ⟨le_rfl, by simp, fun n => ?_⟩
  · norm_num [exampleProfile]
  · have h : exampleCampaign.marginal i n 2 2 = 0 := by
      have : exampleCampaign.ρ n = 1 := exampleNetwork_aip n
      rw [Campaign.marginal, this]
      cases i <;> norm_num [exampleCampaign, Campaign.opinion]
    exact ⟨fun _ => h.le, fun _ => h.ge⟩

/-- So it is the only equilibrium of the example. -/
theorem example_unique (σ : exampleCampaign.game.toStrategicGame.Profile)
    (hσ : exampleCampaign.game.toStrategicGame.IsNashEquilibrium σ) : σ = exampleProfile :=
  (exampleCampaign.theorem1 fun _ => .inl one_pos).unique hσ exampleProfile_isNashEquilibrium

/-- All agents of the example are in the third case of Proposition 2. -/
example (i : Firm) (n : Fin 2) : (exampleProfile i).val n ∈ Ioo 0 (exampleCampaign.b i) := by
  norm_num [exampleProfile, exampleCampaign]

end MarketingDuopoly
