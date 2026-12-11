# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does Cayley equivalence preserve the largest pattern letter?

## Original statement

    For a Cayley pattern $p$ and each nonnegative integer $n$, let $A_p(n)$ be the total number of length-$n$ Cayley permutations that avoid $p$, counting hosts of every possible maximum.
    
    For every nonnegative integer $m$ and every pair of Cayley patterns $p,q$ of length $m$, does the following implication hold?
    $$
    \bigl(\forall n\in\mathbb{Z}_{\ge 0},\ A_p(n)=A_q(n)\bigr)
    \ \Longrightarrow\ \max(p)=\max(q).
    $$

## Source or original work

    Cerbai, Claesson, Ernst, and Golab, Pattern-avoiding Cayley permutations via combinatorial species, Section Eight, Conjecture Eight dot Seven, on printed page 296. The common pattern length is specified in the preamble on printed page 295.

## Definitions and assumptions

    A Cayley permutation is a word of positive integers in which the set of letters is an initial interval. A nonempty word with maximum $k$ therefore uses exactly the letters $1,\ldots,k$. We assign maximum zero to the empty word.
    
    Let $p=p_1\cdots p_m$ and $w=w_1\cdots w_n$. The host $w$ contains the pattern $p$ if there are positions $1\le i_1<\cdots<i_m\le n$ such that for every $1\le a<b\le m$ both equivalences hold.
    $$
    w_{i_a}<w_{i_b}\iff p_a<p_b,\qquad
    w_{i_a}=w_{i_b}\iff p_a=p_b.
    $$
    The host avoids $p$ if no such selection of positions exists.
