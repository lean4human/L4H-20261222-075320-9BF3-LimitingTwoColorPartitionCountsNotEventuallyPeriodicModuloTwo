# The limiting two-color partition counts are not eventually periodic modulo two

## Original statement

Let $C(q)=\sum_{n\ge0}c(n)q^n=\sum_{n\ge0}q^{2n+1}\frac{(-q^{2n+2};q^2)_\infty}{(q^{2n+1};q^2)_\infty^2}$, the limit as $k\to\infty$ of the two-color partition series $C_k(q)$. The sequence $c(n)$ is not eventually periodic modulo $2$: there are no integers $T\ge1$ and $N_0\ge0$ such that $c(n+T)\equiv c(n)\pmod 2$ for all $n\ge N_0$.

## Source or original work

George E. Andrews and Mohamed El Bachraoui, Periodicity of two-color partitions and their limits, arXiv version 1, Section 6, Remark 3, and Corollary 3 with its proof in Section 5.

## Definitions and assumptions

$(a;q)_\infty=\prod_{j\ge0}(1-aq^j)$, and $C(q)$ is expanded as a formal power series in $q$ with integer coefficients.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 6, further questions and conjectures

https://arxiv.org/pdf/2612.08279v1

Paper 6b29fa7f003f8976b91607db / 6 / s6

SHA-256: da6f4959cb90528273c8c34a91666739f3d8e220023beaaba681b9da8a6f870a

Page 12, Section 6, Remark 3, second and third sentences

Besides, Corollary 3 shows that the sequence c(n) is not eventually periodic modulo 2. It would be interesting to understand how these congruences along arithmetic progressions interact with the mod 2 nonperiodicity.
