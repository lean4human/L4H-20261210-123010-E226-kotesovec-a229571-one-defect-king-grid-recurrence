# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kotesovec’s recurrence for one-defect king-grid colorings (OEIS A229571)

## Original statement

    Let $a(n)$ count colorings of an $n\times n$ array with colors $0,1,2,3$. Join horizontally, vertically or diagonally adjacent cells, including both diagonal directions. Count each unordered pair once. A coloring is counted if exactly one such pair is monochromatic and the colors that appear are first introduced in the order $0,1,2,3$ when the cells are read row by row, from left to right within each row.
    
    Does the following recurrence hold for every integer $n\ge 9$?
    
    $$
    \begin{aligned}
    a(n)={}&9a(n-1)-33a(n-2)+63a(n-3)\\
          &-66a(n-4)+36a(n-5)-8a(n-6).
    \end{aligned}
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229571 (entry dated 26 September 2013; bibkey hardin2013a229571). Vaclav Kotesovec, empirical recurrence in FORMULA, 14 February 2014.

## Definitions and assumptions

    The boundary is free in both directions, with no wraparound. Color names are normalized by the order of first appearance. Cell positions are distinguished, and unused colors are allowed. The recurrence is an equality in $\mathbb{Z}$.
