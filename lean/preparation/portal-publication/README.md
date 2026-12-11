# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum edge boundary from the four-cycle count in a square lattice

## Original statement

    For each positive integer $N$, let $C$ be any cluster with $N$ vertices. Suppose that
    $$
    q_4(C)=\left\lfloor(\sqrt{N}-1)^2\right\rfloor.
    $$
    Must every cluster $D$ with $N$ vertices satisfy $\sigma(C)\leq \sigma(D)$?

## Source or original work

    Silvia Rognone and Vincenzo Nicosia. Clusters in randomly-coloured spatial networks. arXiv preprint, version one, August 2023. Section Four, subsection F, page fourteen, Equation Seven and the first conclusion immediately after it. Definitions of clusters and their surface are in Section Two, subsection A, page two.

## Definitions and assumptions

    Work on the infinite square lattice $\mathbb{Z}^2$. Two vertices are adjacent when their coordinates agree in one component and differ by one in the other. A cluster is a finite nonempty set of vertices connected by nearest-neighbour paths within the set. The number $\sigma(C)$ counts undirected lattice edges with exactly one endpoint in $C$. The number $q_4(C)$ counts simple cycles of length four with all vertices in $C$, each counted once regardless of starting vertex or orientation. Each such cycle is the boundary of a unit lattice square.
