<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All seven main results are proved, given the cited results from the literature listed below. There are zero custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proofs have the stated types. | Passed |
| nanoda | An independent kernel checked the proofs exported by Comparator. | Passed |
| Comparator | The theorems proved match the separately stated Lean theorems. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_even_log_concave_quadratic_variance/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 2 of the paper.

# The Sharp Slicing Conjecture for Symmetric Convex Bodies and Its Entropy Form Stand or Fall Together, Equality Cases Included

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_even_log_concave_quadratic_variance).

The main result is an equivalence. Neither sharp slicing conjecture is proved here. Both sides of Corollary 1.4 quantify over all positive dimensions and include the equality cases.

## What is proved

For $n\ge1$ and an upper semicontinuous even log-concave probability density $f$ on $\mathbb R^n$, write $\Phi(f)=n\log 12+\log\det\operatorname{Cov}(f)-2h(f)$ and $G(f)=-\Phi(f)$. Here $h$ is differential entropy and all logarithms are natural. Each body is compact, convex, symmetric about zero and has nonempty interior. We evaluate $G$ on its uniform law. Write $U=\log f(0)-\log f(X)$, $m=\mathbb E U$ and $v=\operatorname{Var} U$ for $X$ with density $f$.

For the power perturbation, let $f_t$ be the normalized density proportional to $f^t$ for $t>0$, and set $W(x)=-\log f(x)-h(f)$ where $f(x)>0$. For the lift, use the density proportional to $f(x)$ on the points $(x,y)$ with $f(x)>0$ and $\lvert y\rvert+sW(x)\le1$, and zero elsewhere.

For the random body, let $k\ge11$ be an integer. Take $R$ independent of $X$ with gamma distribution of shape $k+1$ and rate one, and set $I(1)=h(U+R)-h(R)$. For $a>0$ the fiber $K(a)$ consists of the pairs $(x,z)$ in $\mathbb R^n\times\mathbb R^k$ with $f(x)>0$ and $\log f(0)-\log f(x)+\lVert z\rVert_\infty\le a$.

| Statement | Conclusion | Inputs below |
| --- | --- | --- |
| Theorem 1.1 | For isotropic $X$ ($\operatorname{Cov}(X)=I_n$) and real symmetric $M$, $\operatorname{Var}(X^T M X)\le 5.49\operatorname{tr}(M^2)$. | A, B |
| Theorem 1.2 | A nonuniform law admits a strict increase of $\Phi$. If the derivative of $\Phi(f_t)$ at one is nonzero, there are positive $t$ arbitrarily close to one on the side given by its sign for which $f_t$ is an admissible law with strictly larger $\Phi$. At stationarity the one-coordinate lift works for every sufficiently small $s>0$. Its marginal density in $x$ is proportional to $f(x)(1-sW(x))_+$ on the positive set and zero elsewhere. | A, B |
| Corollary 1.3 | For each nonuniform law and every dimension $N$ above a threshold that may depend on the law, there exists an origin-symmetric convex body $K_N$ in dimension $N$ with strictly larger $\Phi$. | A, B |
| Corollary 1.4 | Sharp slicing in all positive dimensions with the parallelepiped equality cases is equivalent to the entropy inequality in all positive dimensions with uniform laws on centered parallelepipeds as the equality cases. | A, B |
| Theorem 6.1 | There is a universal $c>0$ such that for every $f$ some origin-symmetric convex body $B$ in dimension $n+11$ satisfies $G(f)-G(B)\ge c(m/n+\log(1+v))$. | A, C |
| Corollary 6.2 | The geometric inequality in dimension $n+11$ gives the entropy inequality in dimension $n$, strictly for nonuniform laws. The classification of equality also assumes rigidity in dimension $n+11$. | A, C |
| Theorem 6.3 | For every integer $k\ge11$, $G(f)-\mathbb E\,G(K(U+R))\ge I(1)/100$. | A, C |

## What is assumed

The named hypotheses are the external results listed in groups A, B and C. The last column specifies which ones each theorem assumes. The external inputs are stated as hypotheses in Lean. Their proofs are not formalized here. The paper also discusses several of these results or gives proofs of them. These include square integrability of the Jacobian derivatives, approximation by regular laws, smooth Sobolev approximation and density of the generator range. Lean takes those facts from the cited sources as hypotheses. The following groups list the six named hypotheses across the seven statements. Each theorem takes only the indicated groups. The hypotheses are parameters, so they do not appear in Lean's list of axioms.

- **A** covers Kipp and Milman’s transport and approximation results (`KippMilman`, `KippMilmanApprox`), the scalar Gaussian Hermite and Mehler identities (`GaussianCalculus`), and smooth approximation in the weighted Sobolev space (`BartheKlartagDensity`).
- **B** is the negative Sobolev variance inequality of Barthe and Klartag (`BartheKlartag`).
- **C** is density of the generator range (`GeneratorDense`, Cordero-Erausquin, Fradelizi and Maurey).

Lean proves compact integration by parts, the integrated Bochner formula, uniqueness of the transport gradient, the Fradelizi–Marín Sola cube limit and the case of Ball’s radial theorem used here.

The [reading guide](WHAT_TO_READ.md) relates these inputs to the sources, including the Kipp and Milman preprint. [Definitions](SharpSlicing/Definitions.lean) gives their precise types. [The claim map](CLAIM_MAP.tsv) identifies the compared declarations and supporting results. [The axiom audit](AUDIT.md) reports the kernel dependencies.

## Scope

The comparison covers the seven statements in the table. It makes no claim that 5.49 or the eleven added dimensions are optimal. The library includes the intermediate results in the claim map. Several use the same outside inputs. Without outside inputs, Lean proves the path lemma for any nonnegative coefficient and $k\ge3$ under its pointwise hypothesis, as well as the asymptotic calculations of Section 11. Given A and C, it proves the mixed inequality for $k\ge3$ and the bracket estimate for $k\ge11$, both for $0<t\le1$. Those supplementary results are outside the seven-statement comparison. The deductions in Section 11 about growth rates assume the geometric inequality as in the paper. Symmetric exponential products give the lower bound 5 on any universal quadratic variance constant. At a nonuniform isotropic stationary law, if the bound of Theorem 1.1 holds with a constant $c\ge0$, the coefficient of $s^2$ in the increase of $\Phi$ for the one-coordinate lift is at least $(3-c/2)v$. This lower bound is positive exactly for $c<6$. Historical comparisons are outside the formalization.

## How to verify

Install [Elan](https://github.com/leanprover/elan) and Python 3. From this folder run

```sh
./scripts/check.sh
```

The project pins Lean and Mathlib 4.37.1. The script fetches the Mathlib cache if needed, builds the library, checks the mapped declarations and compares the reported axioms with the allowed list. Its final line is `PASS Build, source scan and mapped declaration audit.`

For the separate statement comparison, from the same folder run

```sh
PATH="$(lean --print-prefix)/bin:$PATH" lake comparator --config=comparator.json
```

The comparator checks the solution against [RegistryChallenge.lean](RegistryChallenge.lean). The seven open proof bodies in that file specify the tasks. Their proofs are in the library imported by [RegistrySolution.lean](RegistrySolution.lean). A successful comparison ends with `Your solution is okay!`

Copyright (C) Dave Goel 2026–now. All rights reserved for the original Lean code and documentation. The Tau Ceti excerpts keep their separate terms in [NOTICE](NOTICE) and [LICENSES](LICENSES/TauCeti.txt).
