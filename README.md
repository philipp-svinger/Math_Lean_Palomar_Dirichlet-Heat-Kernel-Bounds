# Dirichlet heat kernel estimates for parabolic nonlocal equations

This is a Lean 4 / Mathlib formalization of the main results of *Dirichlet heat kernel estimates for parabolic nonlocal equations* by Philipp Svinger and Marvin Weidner (*Journal de Mathématiques Pures et Appliquées*).

The paper treats symmetric, uniformly elliptic kernels that may depend on time and are locally Hölder continuous in time and under simultaneous translations of both spatial arguments. Theorems 1.1 and 1.2 establish sharp boundary regularity, a parabolic Hopf lemma, and a higher-order boundary Harnack estimate. Theorem 1.3 gives sharp two-sided bounds for the Dirichlet heat kernel.

[Paper (DOI)](https://doi.org/10.1016/j.matpur.2026.104024) · [arXiv preprint](https://arxiv.org/abs/2512.01919) · [Proof outline](PROOF_OUTLINE.md)

| Paper | Lean declaration in `MathLeanDirichletHeatKernelBounds` |
| --- | --- |
| Theorem 1.1(i), sharp boundary regularity | `theorem_1_1_i` |
| Theorem 1.1(ii), parabolic Hopf lemma | `theorem_1_1_ii` |
| Theorem 1.2, higher-order boundary Harnack estimate | `theorem_1_2` |
| Theorem 1.3, two-sided Dirichlet heat-kernel estimate | `theorem_1_3` |

## Mathematical setting

Let $0<s<1$, $d>2s$, $0<\alpha,\sigma<s$ and $0<\lambda\leq\Lambda$. The domain $\Omega\subset\mathbb R^d$ is open, connected and of class $C^{1,\alpha}$. Write $d_\Omega(x)=\mathrm{dist}(x,\Omega^c)$, $B_R=B_R(0)$ and

```math
Q_R^\Omega=(-R^{2s},0)\times(\Omega\cap B_R),\qquad Q_R=(-R^{2s},0)\times B_R.
```

In principal-value notation the operator has the form

```math
-\mathcal L_t u(t,x)=\mathrm{p.v.}\,\int_{\mathbb R^d}(u(t,x)-u(t,y))K(t,x,y)\,dy.
```

An **admissible kernel on** $A$ is a jointly Borel-measurable function $K$ with values in $[0,\infty]$, symmetric in $x,y$ at every time, satisfying the following two conditions. For every $t$ and $x\ne y$,

```math
\frac{\lambda}{|x-y|^{d+2s}}\leq K(t,x,y)\leq\frac{\Lambda}{|x-y|^{d+2s}}.
```

Whenever $(t,x),(t,y)\in A$, $x\ne y$, $-1<\tau\leq0$ and $|h|<1$, the kernel satisfies the parabolic Hölder estimate

```math
\bigl|K(t+\tau,x+h,y+h)-K(t,x,y)\bigr|\leq\Lambda\,\frac{|h|^\sigma+|\tau|^{\sigma/(2s)}}{|x-y|^{d+2s}}.
```

Only the unshifted points must belong to $A$. The equation is understood in the energy sense of Section 2. On a cylinder $I\times D$, for each admissible test function $\varphi$ with weak time derivative, the identity is

```math
-\int_I\!\int_D u\,\partial_t\varphi\,dx\,dt+\int_I\mathcal E_t(u,\varphi)\,dt=\int_I\!\int_D f\varphi\,dx\,dt,
```

where $\mathcal E_t(v,w)$ is one half of the integral of $(v(x)-v(y))(w(x)-w(y))K(t,x,y)$ over all spatial pairs. The energy class, test functions and integrability conditions are specified in [Definitions.lean](MathLeanDirichletHeatKernelBounds/Interface/Definitions.lean).

A continuous representative on a set is a function continuous there that agrees with the weak solution almost everywhere there. The parabolic norm used below is

```math
\|v\|_{C_{\mathrm p}^\gamma(E)}=\sup_{z\in E}|v(z)|+\sup_{\substack{(t,x),(t',x')\in E\\(t,x)\ne(t',x')}}\frac{|v(t,x)-v(t',x')|}{|t-t'|^{\gamma/(2s)}+|x-x'|^\gamma}.
```

### Local hypotheses for Theorems 1.1 and 1.2

Assume $0\in\partial\Omega$, take $A=Q_1$ and write $I=(-1,0)$. The time and space exponents satisfy

```math
2 \lt p \leq \infty,\qquad 1 \leq q,r \leq \infty,\qquad \frac{1}{q}+\frac{d}{2sr} \lt \frac{1}{2},
```

with $1/\infty=0$. Each solution and source pair $(u,f)$ satisfies

```math
\partial_t u-\mathcal L_tu=f\quad\text{weakly in }Q_1^\Omega,\qquad u=0\quad\text{a.e. on }I\times(B_1\setminus\Omega).
```

The source belongs to $L^q(I;L^r(\Omega\cap B_1))$, and $T_{1/2}u\in L^p(I)$, where the tail and the data norm are

```math
T_Ru(t)=R^{2s}\int_{\mathbb R^d\setminus B_R}\frac{|u(t,y)|}{|y|^{d+2s}}\,dy,
```

```math
N(u,f)=\|u\|_{L^2(Q_1^\Omega)}+\|T_{1/2}u\|_{L^p(I)}+\|f\|_{L^q(I;L^r(\Omega\cap B_1))}.
```

In the three local statements, the structural parameters are $d,s,\alpha,\sigma,\lambda,\Lambda,p,q,r,\Omega$. Set $t_* = -(3/4)^{2s}$.

## Theorem 1.1(i) — Sharp boundary regularity

There exists $C>0$ depending only on the structural parameters such that, for every admissible $K$ and every solution and source pair $(u,f)$ as above, $u$ has a continuous representative $v$ on the ambient cylinder $Q_1$. The same $v$ is continuous on $\overline{Q_{1/2}^\Omega}$ and satisfies

```math
\|v\|_{C_{\mathrm p}^s(\overline{Q_{1/2}^\Omega})}\leq C\,N(u,f).
```

Thus the estimate gives exponent $s$ in space and $1/2$ in time, up to the boundary and the terminal time.

## Theorem 1.1(ii) — Parabolic Hopf lemma

Fix $u,f$. There exists $c>0$, depending on the structural parameters and on $u,f$, which works for every admissible $K$ for which the local hypotheses hold. Suppose also that $f\geq0$ almost everywhere on $Q_1^\Omega$ and $u\geq0$ almost everywhere on $I\times\mathbb R^d$. Then $u$ has a continuous representative $v$ on $Q_1$ with the following property. If $v(t_*,x_0)>0$ for some $x_0\in\Omega\cap B_{1/2}$, then

```math
v(t,x)\geq c\,d_\Omega(x)^s\qquad\text{for every }(t,x)\in Q_{1/2}^\Omega.
```

## Theorem 1.2 — Higher-order boundary Harnack estimate

Fix $c_0,\delta>0$ and an exponent $\beta$ satisfying

```math
0<\beta\leq\min\!\left\{\sigma,\ s-\frac{2s}{q}-\frac{d}{r},\ s-\frac{2s}{p}\right\}.
```

There exists $C>0$ depending only on the structural parameters and $\beta,c_0,\delta$ with the following property. Let $(u_1,f_1)$ and $(u_2,f_2)$ satisfy the local hypotheses for the same kernel, with $N(u_i,f_i)\leq1$ for each $i$. Assume $f_2\geq0$ almost everywhere on $Q_1^\Omega$ and $u_2\geq0$ almost everywhere on $I\times\mathbb R^d$. Let $v_2$ be any continuous representative of $u_2$ on $Q_1^\Omega$, and let $x_0\in\Omega\cap B_{1/2}$ satisfy $d_\Omega(x_0)=\delta$ and $v_2(t_*,x_0)\geq c_0$. Then $u_1/u_2$ has a continuous representative $v$ on $Q_{1/2}^\Omega$ which extends continuously to its closure and satisfies

```math
\|v\|_{C_{\mathrm p}^\beta(\overline{Q_{1/2}^\Omega})}\leq C.
```

The quotient is taken inside the domain. Its values on the boundary are given by the extension. The exponent range includes equality at the minimum displayed above.

## Theorem 1.3 — Two-sided Dirichlet heat-kernel estimate

Let $\Omega$ be bounded and let $\Omega'$ be open with $\overline\Omega\subseteq\Omega'$. There exists $C=C(d,s,\alpha,\sigma,\lambda,\Lambda,\Omega,\Omega')>0$ such that every admissible kernel on $(0,1)\times\Omega'$ has a time-zero Dirichlet heat kernel $p_\Omega$, jointly continuous on $(0,1)\times\Omega\times\Omega$. For every $0<t<1$ and every $x,y\in\Omega$,

```math
C^{-1}H_\Omega(t,x,y)\leq p_\Omega(t,x,y)\leq C\,H_\Omega(t,x,y).
```

Writing $a\wedge b=\min(a,b)$, the profile is

```math
H_\Omega(t,x,y)=\left(1\wedge\frac{d_\Omega(x)}{t^{1/(2s)}}\right)^s\left(1\wedge\frac{d_\Omega(y)}{t^{1/(2s)}}\right)^s S(t,x,y),
```

```math
S(t,x,y)=\begin{cases}t^{-d/(2s)}\wedge\dfrac{t}{|x-y|^{d+2s}},& x\ne y,\\[3pt]t^{-d/(2s)},& x=y.\end{cases}
```

The kernel is measurable, is nonnegative for $0<t<1$, and vanishes at those times whenever either spatial argument lies outside $\Omega$. For each $g\in L^2(\Omega)$ the solution is represented at every $0<t<1$ and $x\in\mathbb R^d$ by the absolutely convergent integral

```math
u(t,x)=\int_\Omega p_\Omega(t,x,y)g(y)\,dy.
```

This weak solution of the homogeneous equation on $(0,1)\times\Omega$ has zero exterior data and initial trace $g$. Every weak solution with these data agrees with it almost everywhere on $(0,1)\times\mathbb R^d$. Here initial trace means convergence to $g$ in $L^2(F)$ as $t\downarrow0$ for every compact $F\subseteq\Omega$.

## Lean interface and build

From a fresh checkout with [elan](https://github.com/leanprover/elan) installed, run the following in the repository root. Lean and Mathlib are pinned to **v4.37.0-rc2**.

```sh
lake exe cache get
lake build
```

The default target builds the library containing the four theorems. Import it with `import MathLeanDirichletHeatKernelBounds`. To build the two standalone Palomar modules explicitly, run `lake build Challenge Solution`.

| File | Purpose |
| --- | --- |
| [Definitions.lean](MathLeanDirichletHeatKernelBounds/Interface/Definitions.lean) | Domains, kernels, weak solutions, representatives, norms and the comparison profile. |
| [MainTheorems.lean](MathLeanDirichletHeatKernelBounds/Interface/MainTheorems.lean) | The four public declarations with their proofs. |
| [Challenge.lean](Challenge.lean) | Self-contained statements with Mathlib imports and four deliberate theorem placeholders. |
| [Solution.lean](Solution.lean) | Imports the proved interface under the names in the Challenge. |
| [comparator.json](comparator.json) | Selects the four theorems for comparison and lists the permitted axioms. |
| [formalization.yaml](formalization.yaml) | Records the source, scope, authorship, automation and review. |

## Relation to the manuscript

The four public Lean statements were manually checked against Theorems 1.1(i), 1.1(ii), 1.2 and 1.3 of the paper. The overall proof strategy follows that of the paper (see the [proof outline](PROOF_OUTLINE.md)).

## Automation and AI

The mathematical goals were set by the human author, who also supervised proof development. OpenAI Codex was used to divide the paper’s arguments into smaller tasks and to implement, test and refine the corresponding Lean proofs. Early Codex sessions were run through a Python script that carried progress from one session to the next. Later work was done in direct Codex sessions.

## License

The formalization is released under the [Apache-2.0 license](LICENSE).
