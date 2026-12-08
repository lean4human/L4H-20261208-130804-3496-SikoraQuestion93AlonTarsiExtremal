# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sikora’s Question 9.3 on the extremal Alon–Tarsi join threshold

## Original statement

    Let $F(n)=\max\{f(G):|V(G)|=n\}$ over all finite simple graphs of order $n$. Is $F(n)=f(K_{\lceil n/2\rceil,\lfloor n/2\rfloor})$ for every $n\geq 1$? In other words, does the balanced complete bipartite graph attain the maximum?

## Source or original work

    Witold Sikora, An Alon–Tarsi Analogue of Ohba’s Theorem, arXiv:2611.37757v1 (27 November 2026). Section 9, Question 9.3, p. 21. Section 5, p. 13 defines the extremal function. [Question 9.3](https://arxiv.org/html/2611.37757v1#S9.Thmtheorem3)

## Definitions and assumptions

    Graphs are finite, simple and nonempty. Disconnected graphs and isolated vertices are allowed. The join $G\vee K_k$ adjoins $k$ pairwise adjacent vertices, each adjacent to every vertex of $G$. Define $f(G)=\min\{k\geq 0:\operatorname{AT}(G\vee K_k)=\chi(G)+k\}$, where $\chi$ is the chromatic number and $\operatorname{AT}(H)$ is the least $d$ such that the product of one oriented difference $x_u-x_v$ per edge of $H$ has a nonzero integer coefficient on a monomial with every exponent less than $d$. For $n=1$, the balanced graph has parts of sizes $1$ and $0$.
