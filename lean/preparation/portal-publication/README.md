# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Snellman’s positive-gap Perron-root ratio for Kozlov transfer matrices

## Original statement

    Let $S_n$ be the set of distinct $f$-vectors of simplicial complexes on $[n]$ that contain the empty face and every singleton. The coordinate $f_k$ counts the faces of cardinality $k$. Let $L_n=\operatorname{conv}_{\mathbb R}(S_n)\cap\mathbb Z^{n+1}$.
    
    For $f$ in either set, let $\operatorname{top}(f)$ be its largest occupied degree and let $\operatorname{indeg}(f)$ be the first degree $k$ with $f_k<\binom nk$, using $n+1$ when every coordinate is full. Given a gap $\delta$, define the proper transfer $P_{n,\delta}$ on degrees $-1,0,1,\ldots,n$ and the lattice transfer $B_{n,\delta}$ on degrees $1,\ldots,n$. In each matrix the entry in row $a$ and column $b$ is
    $$
    \#\{f\in X\mid \operatorname{top}(f)=b,\ a<\operatorname{indeg}(f)+\delta\},
    $$
    where $X=S_n$ for $P_{n,\delta}$ and $X=L_n$ for $B_{n,\delta}$. Write $\rho$ for the spectral radius after casting the matrix entries to $\mathbb C$.
    
    Prove that for every integer $n\ge 4$ and every integer $\delta\ge1$, $\rho(B_{n,\delta})>0$ and
    $$
    \frac{\rho(P_{n,\delta})}{\rho(B_{n,\delta})}<1.
    $$

## Source or original work

    Jan Snellman, Hilbert functions over the exterior algebra and f-vectors in higher rank III: Lattice points of the Kozlov polytope, arXiv:2611.26110v1 (19 November 2026). §10, item 2 (Fill rates), p. 52, Perron-root ratio clause. Observation 22, §4.3, p. 22. The transfer matrices are described in §6.2, equation (42) and Corollary 33, p. 29, together with §7 of Part II, arXiv:2610.14985v1.

## Definitions and assumptions

    The number of vertices $n$ and the constant gap $\delta$ are natural numbers with $n\ge4$ and $\delta\ge1$. Matrices count distinct vectors. The row is the predecessor degree and the column is the incoming degree. The Lean lattice carrier uses the equivalent inequalities $1=\mu_0=\mu_1\ge\mu_2\ge\cdots\ge\mu_n\ge0$ of Proposition 2, with $\mu_k=f_k/\binom nk$.
