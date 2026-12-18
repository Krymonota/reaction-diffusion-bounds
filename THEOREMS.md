# A sharp growth criterion for boundedness in a conservative reaction-diffusion system

1. [When does a ceiling on the reaction rate guarantee bounded concentrations?](#result-growth-test)
2. [When does one bound hold for all time in the whole space?](#result-large-ages)

<a name="result-growth-test"></a>

## A growth test for every admissible rate

**Assumptions.** In dimension $n\ge1$, the reactant $c$ and product $v$ have diffusivities 1 and $a\gt 1$. The same rate $f(c,v)$ removes reactant and adds product. Initial data are bounded, measurable and nonnegative.

- The rate is autonomous, nonnegative, locally Lipschitz and zero without reactant.
- For bounded $c$, the rate is at most a constant times $1+F(v)$, where $F$ is finite, nonnegative, nondecreasing and unbounded.

**Result.** Put $B(v)=\log(1+F(v))$ and choose $v_0$ so that $B(v_0)\gt e$. The deciding integral is

$$
\int_{v_0}^{\infty}
\left(\frac{v}{B(v)(\log B(v))^{n/2}}\right)^{a-1}\thinspace \mathrm{d}v.
$$

- **If it diverges**, every solution stays uniformly bounded in time on each smooth bounded domain with reflecting walls. In the whole space the bound holds on every finite time interval.
- **If it converges**, there are smooth bounded nonnegative data and a smooth rate for which the product blows up at the origin in finite time. This holds on a unit ball with reflecting walls and, separately, in the whole space. The reactant stays bounded away from zero. The rate can be nondecreasing in both arguments and satisfy $0\le f(c,v)\le\min(1,c)F(v)$.

**Scope.** Convergence permits a counterexample. It does not identify which prescribed rate will blow up or guarantee an example on every domain.

<details>
<summary>Proof idea</summary>

The same reaction depletes one field and feeds the other. Compare the two heat kernels. To show failure of a universal bound, concentrate the source on a shrinking shell and recover a rate from the resulting fields.

</details>

### Does the result apply?

**Case 1.** Take $a=2$ and $F(v)=\exp(v^2)$ under the assumptions of the growth test. The dimension is two.

**Claim.** Every admissible reaction satisfying this cap keeps both concentrations uniformly bounded for all time on every smooth bounded reflecting domain.

<details>
<summary>Show the answer</summary>

**Supported.** The test has the same convergence as $\int^\infty dv/(v\log v)$. This integral diverges, including at the logarithmic endpoint.

</details>

**Case 2.** Take $a=2$ and $F(v)=\exp(v^2)$ under the assumptions of the growth test. The dimension is three.

**Claim.** Every admissible reaction satisfying this cap keeps both concentrations uniformly bounded for all time on every smooth bounded reflecting domain.

<details>
<summary>Show the answer</summary>

**Refuted.** The integral with logarithmic power $3/2$ converges. The theorem supplies an admissible law and smooth data on a ball for which the product blows up. It does not specify the law in advance.

</details>

**Case 3.** Take $a=2$ and $F(v)=\exp(v^2)$ under the assumptions of the growth test. The dimension is either two or three. It is not recorded.

**Claim.** Every admissible reaction satisfying this cap keeps both concentrations uniformly bounded for all time on every smooth bounded reflecting domain.

<details>
<summary>Show the answer</summary>

**Undetermined.** The two-dimensional guarantee holds for every admissible law. The three-dimensional ball admits a counterexample. Both dimensions fit the information supplied.

</details>

[Original statement](paper/statement.tex) · `main`

<a name="result-large-ages"></a>

## Uniform bounds on the whole space

**Assumptions.** On $\mathbb R^n$ assume the hypotheses of the [growth test](#result-growth-test) and divergence of its integral. Write $m=n/2$, $\beta=1-1/a$ and $\gamma=1/\beta$. In addition assume at least one of the following.

- **Decay.** With $S_1(t)$ denoting free heat evolution of the initial reactant, the quantity $[\log t\cdot(\log\log t)^m]^\beta\lVert S_1(t)c_0\rVert_\infty$ is bounded for $t\ge e^e$.
- **Consumption.** Write $M=\lVert c_0\rVert_\infty\gt 0$. For fixed $K,\vartheta\gt 0$ and all sufficiently small $\delta\gt 0$, whenever $\delta\le c\le M$ and $v\ge\vartheta$,

$$
f(c,v)\ge\exp\left(-\frac{K\delta^{-\gamma}}{(\log(1/\delta))^m}\right).
$$

**Result.** The solution stays uniformly bounded for all time. Two examples illustrate the alternatives.

- Bounded initial reactant in $L^p$ for finite $p\ge1$ satisfies the decay condition.
- The consumption condition holds if $f(c,v)\ge k c^\alpha$ at sufficiently high $v$ throughout the reachable reactant range, for fixed $k\gt 0$ and $\alpha\ge1$.

**Scope.** These are sufficient conditions for one bound over the entire time axis. Divergence alone gives bounds on finite time intervals in the whole space.

<details>
<summary>Proof idea</summary>

Separate conversions older than one time unit. Control their contribution using decay of the freely diffusing reactant or depletion where product levels are high.

</details>

[Original statement](paper/ages.tex) · `whole`

## What was checked

The [Lean proofs](lean/Statement.lean) check the logarithmic tests, the exponential example and the [nested-cylinder estimate](lean/LogTest/Exclusion.lean). The [formalization record](formalization.yaml) lists their assumptions. The [checks](checks/verify.py) verify identities and examples. The [written proof in version 2](https://hexagonmath.org/2612.03890v2) derives the energy and kernel estimates in Section 2 and proves both implications of Theorem 1.1.
