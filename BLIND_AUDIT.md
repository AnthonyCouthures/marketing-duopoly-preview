# Blind audit of the Lean file

Reconstructed from the comment-free code and the library definitions only. The source paper was not consulted, and proofs were not checked.

## 1. The model

**Conventions.** $V$ is a finite type (possibly empty) of nodes and $N=|V|$. The firms are `row` and `col`. $\bar\imath=$ `rival i` is the other firm. Vectors live in `EuclideanSpace ℝ V`. In Lean $x/0=0$ and $\sqrt{y}=0$ for $y<0$.

### Network (`Network V`)
- Data: $w\in\mathbb R^{V\times V}$ with $w_{mn}\ge 0$, and a horizon $T>0$. **Nothing is assumed about the diagonal**, symmetry or connectivity.
- `laplacian`: 
$$L_{mn}=\begin{cases}\sum_{k} w_{mk} & m=n\\ -w_{mn} & m\ne n.\end{cases}$$
 The diagonal sum includes $k=m$, so $\sum_n L_{mn}=w_{mm}$, which is $0$ only if there is no self-weight.
- `aip`: $v^\top=\mathbf 1^\top e^{-TL}$, i.e. $v_n=\sum_m (e^{-TL})_{mn}$ (column sums).

### Response function
`phi`: $\displaystyle \phi(x,a,a')=\frac{x+a}{1+a+a'}$ for all real arguments ($0$ if the denominator vanishes).
(`phi_mem_Ioo`: $x\in(0,1)$, $a,a'\ge0\Rightarrow\phi\in(0,1)$.)

### Campaign (`Campaign V`)
- $\rho_n>0$; $x_{0,n}\in(0,1)$ for every $n$.
- For each firm $i$: $\gamma_i\ge0$, $\lambda_i\ge0$, $b_i\ge0$, $B_i\ge b_i$ (hence $B_i\ge 0$).
- $\rho$ is a **free positive vector**. The structure contains no network, and nothing requires $\rho=$ `aip`.
- `opinion`: $x_{\rm row,n}=x_{0,n}$, $x_{\rm col,n}=1-x_{0,n}$, so $x_{i,n}+x_{\bar\imath,n}=1$ and both are $>0$.

**Actions.** $\displaystyle A_i=\{a\in\mathbb R^V: 0\le a_n\le b_i\ \forall n,\ \sum_n a_n\le B_i\}$ (nonempty, convex, compact).

**Payoffs** (`game`). With $\phi_n=\phi(x_{0,n},a_{{\rm row},n},a_{{\rm col},n})$ (`postOpinion`),
$$U_{\rm row}=\gamma_{\rm row}\sum_n\rho_n\phi_n-\lambda_{\rm row}\sum_n a_{{\rm row},n},\qquad U_{\rm col}=\gamma_{\rm col}\sum_n\rho_n(1-\phi_n)-\lambda_{\rm col}\sum_n a_{{\rm col},n}.$$
Payoffs are defined on all of $\mathbb R^V\times\mathbb R^V$; the strategic game restricts firm $i$ to $A_i$. `ownPayoff x i a` is $U_i$ with firm $i$'s action in $x$ replaced by $a$.

**`utility`.** $\displaystyle u_i(a,z)=\gamma_i\sum_n\rho_n\phi(x_{i,n},a_n,z_n)-\lambda_i\sum_n a_n$. It equals $U_i$ when all $1+a_n+z_n\neq0$, in particular at feasible profiles.

**Best response.** `IsBestResponse i z a`: $a\in A_i$ and $u_i(c,z)\le u_i(a,z)$ for all $c\in A_i$. The function `bestResponse i z` $=\beta_i(z)$ is *some chosen* best response if one exists, and $0$ otherwise. One exists whenever $z\ge0$.

**`marginal`.** $\displaystyle M_{i,n}(z,t)=\frac{\gamma_i\rho_n(x_{\bar\imath,n}+z)}{(1+t+z)^2}-\lambda_i$ ($z$ = rival's spend, $t$ = own spend, $x_{\bar\imath,n}=1-x_{i,n}$).

**`alpha`.** $\displaystyle \alpha_{i,n}(\mu,z)=\sqrt{\frac{\gamma_i\rho_n(x_{\bar\imath,n}+z_n)}{\mu+\lambda_i}}-1-z_n.$

**`allocation`.** 
$$f_{i,n}(\mu,z)=\begin{cases} b_i & \mu+\lambda_i=0\\ \min\{b_i,\max\{0,\alpha_{i,n}(\mu,z)\}\} & \text{otherwise.}\end{cases}$$

**`k`.** $k_i(\mu)=\gamma_i/(\lambda_i+\mu_i)$ for $\mu:\text{Firm}\to\mathbb R$.

**`uba`.** $\bar a_i=(B_i/N)\mathbf 1$ (uniform budget allocation; not always feasible).

**`got`** (a single real number, for firm `row` only):
$$\mathrm{got}=\frac{u_{\rm row}(\beta_{\rm row}(\bar a_{\rm col}),\bar a_{\rm col})-u_{\rm row}(\bar a_{\rm row},\bar a_{\rm col})}{u_{\rm row}(\bar a_{\rm row},\bar a_{\rm col})}.$$

**`sortingIndex`.** $\displaystyle s_{i,n}(z)=\frac{1+z_n}{\sqrt{\gamma_i\rho_n(x_{\bar\imath,n}+z_n)}}.$

**`pseudoGradient`.** For weights $r$, $g(x,r)=\big(r_i\nabla_{x_i}U_i(x)\big)_i$, where the gradient is Mathlib's `gradient` ($0$ if not differentiable).

**`IsDiagonallyStrictlyConcave r`.** For all feasible $x\neq y$: $\langle x-y,\;g(x,r)-g(y,r)\rangle<0$. This is Rosen's condition; the file shows it equivalent to strict monotonicity of the library's $-g$.

**Auxiliary `IsMultiplier i z a μ`** (KKT): $\mu\ge0$; $\mu(\sum a_n-B_i)=0$; for all $n$, $a_n<b_i\Rightarrow M_{i,n}(z_n,a_n)\le\mu$ and $a_n>0\Rightarrow M_{i,n}(z_n,a_n)\ge\mu$.

**Nash equilibrium** (library): $\sigma_i\in A_i$ and $U_i(c,\sigma_{\bar\imath})\le U_i(\sigma)$ for all $i$, $c\in A_i$ (pure strategies).

## 2. Statements

Unless stated otherwise, $C$ is an arbitrary campaign on an arbitrary finite $V$.

- **`eq4`**. For all $x\in\mathbb R$: $\phi(x,a,a')\to x$ as $(a,a')\to(0,0)$ in $\mathbb R^2$.
- **`eq5`**. Along any nontrivial filter, if $a\to+\infty$, $a'\to+\infty$, $a'/a\to c\in\mathbb R$, then $\phi(x,a,a')\to\frac1{1+c}$, for every $x\in\mathbb R$.
- **`phi_symm`**. If $1+a+a'\ne0$: $\phi(x,a,a')=1-\phi(1-x,a',a)$.
- **`eq14`**. If $1+t+z\neq0$: $\frac{d}{ds}\big[\gamma_i\rho_n\phi(x_{i,n},s,z)-\lambda_is\big]_{s=t}=M_{i,n}(z,t)$.
- **`eq15`**. If $1+t+z\ne0$: $\displaystyle\partial_tM_{i,n}(z,t)=-\frac{2\gamma_i\rho_n(1-x_{i,n}+z)}{(1+t+z)^3}$.
- **`eq20`**. If $1+t+z\ne0$: $\displaystyle\partial_zM_{i,n}(z,t)=\gamma_i\rho_n\frac{-1-z+2x_{i,n}+t}{(1+t+z)^3}$.
- **`lemma1`**. If $x_j\in A_j$ for both $j$, then for each $i$, $a\mapsto U_i(a,x_{\bar\imath})$ is concave on $A_i$.
- **`lemma1_strict`**. Same, with $\gamma_i>0$: strictly concave on $A_i$.
- **`lemma2`**. If $\gamma_i>0$ for both firms, the game is diagonally strictly concave with $r_i=1/\gamma_i$.
- **`theorem1_exists`**. A pure Nash equilibrium exists (no extra hypothesis).
- **`theorem1`**. If for each $i$, $\gamma_i>0$ or $\lambda_i>0$, there is exactly one pure Nash equilibrium.
- **`isNashEquilibrium_iff`**. For a feasible profile $\sigma$: $\sigma$ is Nash $\iff$ for each $i$, $\sigma_i$ is a best response (for $u_i$) to $\sigma_{\bar\imath}$.
- **`proposition1`**. If ($\gamma_i>0$ or $\lambda_i>0$) and $z\ge0$ componentwise, then for any $a\in\mathbb R^V$, $a$ is a best response to $z$ $\iff$
$$\exists\mu\ge0:\ a_n=f_{i,n}(\mu,z)\ \forall n,\quad \sum_na_n\le B_i,\quad \mu\Big(\sum_na_n-B_i\Big)=0.$$
- **`proposition1_of_lam_pos`**. If $\lambda_i>0$ and $z\ge0$: $\exists\mu\ge0$ with
$$\beta_{i,n}(z)=\min\Big\{b_i,\max\Big\{0,\sqrt{\tfrac{\gamma_i\rho_n(x_{\bar\imath,n}+z_n)}{\mu+\lambda_i}}-1-z_n\Big\}\Big\}\ \forall n,$$
 $\sum_n\beta_{i,n}(z)\le B_i$ and $\mu(\sum_n\beta_{i,n}(z)-B_i)=0$.
- **`eq22`**. If for each $i$, $\gamma_i>0$ or $\lambda_i>0$, then for a feasible profile: $\sigma$ is Nash $\iff\beta_i(\sigma_{\bar\imath})-\sigma_i=0$ for both $i$.
- **`eq29`**. Let $\mu+\lambda_i>0$, $a_n=f_{i,n}(\mu,z)$ for all $n$, $\sum_na_n=B_i$, $\gamma_i>0$, $z\ge0$, $W_1=\{n:a_n=b_i\}$, $W_2=\{n:0<a_n<b_i\}$ and $W_2\neq\emptyset$. Then
$$\mu=\left(\frac{\sum_{n\in W_2}\sqrt{\gamma_i\rho_n(x_{\bar\imath,n}+z_n)}}{B_i-b_i|W_1|+|W_2|+\sum_{n\in W_2}z_n}\right)^2-\lambda_i.$$
- **`proposition2`**. Let each $i$ have $\gamma_i>0$ or $\lambda_i>0$, and let $\sigma$ be Nash. Then there is $\mu:\text{Firm}\to\mathbb R$ such that
 1. $\mu_i\ge0$ and $\mu_i(\sum_n\sigma_{i,n}-B_i)=0$;
 2. $\sigma_{i,n}=f_{i,n}(\mu_i,\sigma_{\bar\imath})$ for all $i,n$;
 3. for each $n$, one of: some firm has $\sigma_{i,n}=0$; or some firm has $\sigma_{i,n}=b_i$; or for **both** $i$: $0<\sigma_{i,n}<b_i$, $\lambda_i+\mu_i>0$, $k_i>0$ and
$$\sigma_{i,n}=\Big(\frac{k_i}{k_i+k_{\bar\imath}}\Big)^2k_{\bar\imath}\,\rho_n-x_{i,n}.$$
- **`proposition2_compare`**. Same hypotheses, $i$ fixed: $\exists s>0$ such that for all $m,n$ at which both firms are strictly interior, $\sigma_{i,m}-\sigma_{i,n}=s(\rho_m-\rho_n)-(x_{i,m}-x_{i,n})$.
- **`normalized_payoff_add`**. If both $\gamma_i>0$, for every $x$ (feasible or not):
$$\frac{U_{\rm row}}{\gamma_{\rm row}}+\frac{U_{\rm col}}{\gamma_{\rm col}}=\sum_n\rho_n-\frac{\lambda_{\rm row}}{\gamma_{\rm row}}\sum_nx_{{\rm row},n}-\frac{\lambda_{\rm col}}{\gamma_{\rm col}}\sum_nx_{{\rm col},n}.$$
- **`uba_mem_iff`**. If $V\ne\emptyset$: $\bar a_i\in A_i\iff B_i/N\le b_i$.
- **`got_nonneg`**. If $V\neq\emptyset$, $B_{\rm row}/N\le b_{\rm row}$ and $u_{\rm row}(\bar a_{\rm row},\bar a_{\rm col})>0$, then $\mathrm{got}\ge0$.
- **`aip_pos`**. For every network and $n$: $v_n>0$.
- **`sum_opinion_eq`**. If $x:\mathbb R\to\mathbb R^V$ is continuous on $[0,T]$ and $\dot x=-Lx$ on $(0,T)$, then $\sum_nx_n(T)=v^\top x(0)$.
- **`sum_aip`**. If $w_{nn}=0$ for all $n$: $\sum_nv_n=N$.
- **`aip_eq_one`**. If $\mathbf 1^\top L=0$: $v_n=1$ for all $n$.
- **`alpha_pos_iff`**. If $\mu+\lambda_i>0$, $\gamma_i>0$, $z_n\ge0$: $\alpha_{i,n}(\mu,z)>0\iff s_{i,n}(z)<1/\sqrt{\mu+\lambda_i}$.
- **`sorting_remark_fails`**. There exist a two-node campaign, $z\in A_{\rm col}$ and a best response $a$ of `row` to $z$ with $s_{{\rm row},0}(z)<s_{{\rm row},1}(z)$ but $a_0<a_1$. Witness: $\rho=(8,512/19)$, $x_0\equiv\frac12$, $\gamma=\lambda=1$, $b=10$, $B=100$, $z=(0,9)$, $a=(1,6)$, indices $0.5<0.625$.
- **`theorem1_fails`**. There is a one-node campaign without a unique Nash equilibrium. Witness: $\gamma=\lambda=0$ for both firms.
- **`exampleProfile_isNashEquilibrium`**. Two nodes, $w_{01}=w_{10}=1$, zero diagonal, $T=1$, $\rho=$ `aip` $=(1,1)$, $x_0\equiv\frac12$, $\gamma=1$, $\lambda=\frac1{10}$, $b=3$, $B=10$: both firms spending $2$ at each node is Nash.
- **`example_unique`**. Every Nash equilibrium of that example equals that profile.

## 3. Suspicions

**Overall.** I found no unsatisfiable hypothesis and no vacuous theorem. The example campaign satisfies the hypotheses of the main results, with an interior equilibrium. The points below are gaps in strength or scope, most serious first.

1. **`sorting_remark_fails` is narrower than its name.**
 - $z=(0,9)$ is only a *feasible* rival action. The pair is not claimed to be an equilibrium, so the theorem does not refute an ordering claim restricted to equilibria.
 - Its $\rho$ sums to about $34.9$. By `sum_aip`, a two-node network without self-weights has $\sum v_n=2$, and self-weights can only lower this. So **this $\rho$ is not the `aip` of any two-node network**. This looks repairable, since only the products $\gamma_i\rho_n$ enter $s$, $M$ and $f$: rescale $\rho$ down and $\gamma$ up. The file does not do so.
 - It refutes "smaller index $\Rightarrow$ at least as much spend". It does not refute "smaller index $\Rightarrow$ funded first": `alpha_pos_iff` in fact supports that, and both nodes are funded in the witness. Which claim the source makes must be checked.

2. **The network and the game are not connected by any theorem.** `Campaign` takes any $\rho>0$. Only `exampleCampaign` sets $\rho=$ `aip`. No theorem says that $\sum_n\rho_n\phi_n$ is the total opinion at time $T$ when the dynamics start from the post-campaign opinions. This follows from `sum_opinion_eq` with $x(0)=$ `postOpinion`, but is not stated. The game results are more general as a result, so this is a presentation gap, not an error.

3. **Self-weights.** $L_{nn}$ includes $w_{nn}$, so with self-weights $L\mathbf 1\ne0$, constants are not preserved and $L$ is not a Laplacian in the usual sense. `sum_aip` correctly assumes a zero diagonal. `aip_pos` and `sum_opinion_eq` hold regardless. In `aip_eq_one` the hypothesis $\mathbf 1^\top L=0$ already forces a zero diagonal (sum it over the columns), so it means exactly "weight-balanced, no self-weights".

4. **`proposition2_compare` hides the slope.** It gives only *some* $s>0$, not $s=(k_i/(k_i+k_{\bar\imath}))^2k_{\bar\imath}$, even though the proof uses that value. If no node is interior for both firms it is vacuous ($s=1$ is used); with only one, it is trivial.

5. **`proposition2` says little at boundary nodes.** If *either* firm is at $0$ or at its cap at node $n$, part 3 gives no closed form, not even for the other firm; only the implicit formula in part 2 remains. The cases are not claimed to be exclusive. $\mu$ is existential, with no uniqueness.

6. **The case $\mu+\lambda_i=0$ is patched by hand.** `allocation` returns $b_i$ there. Without the patch, Lean's $x/0=0$ would give $\alpha=-1-z_n$ and allocation $0$, which is wrong. The patch is the right limit when $\gamma_i>0$. If the source states the formula without this case, `proposition1` is a corrected version; `proposition1_of_lam_pos` is the literal formula, under $\lambda_i>0$.

7. **Extra hypothesis "$\gamma_i>0$ or $\lambda_i>0$"** in `theorem1`, `proposition1`, `eq22` and `proposition2`. It is genuinely needed in general: `theorem1_fails` shows this for uniqueness. That counterexample is the degenerate one, where both payoffs are identically $0$. It shows the hypothesis cannot simply be dropped, not that it is necessary in each instance (e.g. $b=0$ gives uniqueness anyway).

8. **`got`.**
 - It is defined for `row` only.
 - If the denominator is $0$ then `got` $=0$, and if it is negative the sign flips. `got_nonneg` avoids both by assuming the denominator is positive, and assumes the uniform allocation of `row` is feasible.
 - Feasibility of the rival's uniform allocation is neither required nor mentioned, so `got` may be measured against an infeasible rival action.
 - The hypothesis `Nonempty V` is redundant (positive utility implies it).

9. **`eq29` is implicit and conditional.** $W_1,W_2$ depend on $a$, hence on $\mu$, so it is an identity satisfied by $\mu$, not a way to compute it. A binding budget is assumed, as is $W_2\ne\emptyset$. It does not mention best responses or equilibria, and does not assert $\mu\ge0$. The hypothesis $\mu+\lambda_i>0$ is redundant given $W_2\neq\emptyset$. The denominator is positive under the hypotheses, so $x/0$ plays no role.

10. **`eq14`, `eq15`, `eq20` are scalar, per-node statements**, not derivatives of $U_i$. The link for first derivatives is a separate theorem, `hasGradientAt_ownPayoff`, at feasible points. Nothing states the second-order version: vanishing cross-node second derivatives, the Hessian, or the sign of either expression.

11. **`eq5` covers finite $c$ only.** The case $a'/a\to\infty$ (limit $0$) is not included. $c\ge0$ is automatic. **`eq4`** is just continuity of $\phi$ at $(0,0)$, and is stronger than a one-sided limit.

12. **`bestResponse` is an arbitrary choice.** It is a true best response for $z\ge0$, and unique if $\gamma_i>0$ or $\lambda_i>0$, which `eq22` assumes. For other $z$ it may be the default $0$. No stated theorem uses it there.

13. **Degenerate cases allowed.** $V=\emptyset$ or $b_i=0$ gives one-point action sets. `lemma1_strict`, `lemma2` and uniqueness are then trivial. This is harmless.

14. **Weight on `lemma2`.** It needs both $\gamma_i>0$, so it does not cover all cases of `theorem1`; the file treats $\gamma_i=0<\lambda_i$ separately. The property is strict, with no strong-monotonicity constant. The gradient is a true one at feasible points (denominators are $\ge1$), so the default value $0$ is not used.

15. **`alpha_pos_iff` is about $\alpha$, not about spend.** To conclude $a_n>0$ one also needs $a=f(\mu,z)$ and $b_i>0$; this is not stated.

16. **Assumption $b_i\le B_i$** is used only to get $B_i\ge0$. Initial opinions exactly $0$ or $1$ are excluded.

**No concerns** for: `phi_symm` (its hypothesis is necessary, since both $\phi$ terms are $0$ otherwise), `lemma1`, `theorem1_exists`, `isNashEquilibrium_iff`, `normalized_payoff_add` (it holds even at zero denominators because $U_{\rm col}$ is defined through $1-\phi_n$), `uba_mem_iff`, `aip_pos`, `sum_opinion_eq`, `exampleProfile_isNashEquilibrium` and `example_unique`. In the example neither the caps nor the budgets bind, so it does not illustrate $\mu>0$. The square roots in `alpha` and `sortingIndex` never have negative arguments when $z\ge0$ and $\mu+\lambda_i>0$ (resp. $z\geq 0$).
