# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do independence polynomials identify antiregular hypergraphs within the second threshold class?

## Original statement

    For each integer $k\ge 3$, let $H$ be a finite antiregular $k$-uniform hypergraph and let $K$ be any finite $T_2$-threshold $k$-uniform hypergraph. If $I(H;x)=I(K;x)$, must there be a bijection from the vertices of $H$ to the vertices of $K$ that carries the edge set of $H$ onto that of $K$?

## Source or original work

    Erchuan Zhang’s paper on independence polynomials and thresholds of antiregular uniform hypergraphs, first arXiv version, posted 2 March 2023. The comparison class is given immediately before Example Three on page seventeen. The question is the first in the closing paragraph of the conclusion on page eighteen.

## Definitions and assumptions

    A finite $k$-uniform hypergraph $H=(V,E)$ consists of a finite vertex set $V$ and a set $E$ of $k$-element subsets of $V$. It is $T_2$-threshold if there exist a labeling $c\colon V\to\mathbb{R}$ and a threshold $\tau\in\mathbb{R}$ such that, for every $k$-element subset $S\subseteq V$,
    $$
    S\in E \iff \sum_{v\in S}c(v)>\tau.
    $$
    A subset $S\subseteq V$ is independent if it contains no hyperedge. The independence polynomial is
    $$
    I(H;x)=\sum_{\substack{S\subseteq V\\ S\text{ independent in }H}}x^{|S|}.
    $$
    
    A $k$-uniform hypergraph with at least one vertex is antiregular if it admits the following vertex order. Begin with $k-1$ isolated vertices, or exhaust the vertex set with isolated vertices if it has fewer than $k-1$. From the $k$th vertex onward, alternate isolated and dominating additions, starting with either kind. An isolated addition creates no edges. A dominating addition creates every edge made up of that new vertex and $k-1$ earlier vertices.
