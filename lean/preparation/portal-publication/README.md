# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The limiting two-color partition counts are not eventually periodic modulo two

## Original statement

    Let $C(q)=\sum_{n\ge0}c(n)q^n=\sum_{n\ge0}q^{2n+1}\frac{(-q^{2n+2};q^2)_\infty}{(q^{2n+1};q^2)_\infty^2}$, the limit as $k\to\infty$ of the two-color partition series $C_k(q)$. The sequence $c(n)$ is not eventually periodic modulo $2$: there are no integers $T\ge1$ and $N_0\ge0$ such that $c(n+T)\equiv c(n)\pmod 2$ for all $n\ge N_0$.

## Source or original work

    George E. Andrews and Mohamed El Bachraoui, Periodicity of two-color partitions and their limits, arXiv version 1, Section 6, Remark 3, and Corollary 3 with its proof in Section 5.

## Definitions and assumptions

    $(a;q)_\infty=\prod_{j\ge0}(1-aq^j)$, and $C(q)$ is expanded as a formal power series in $q$ with integer coefficients.
