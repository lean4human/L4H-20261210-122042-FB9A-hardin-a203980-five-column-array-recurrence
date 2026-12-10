# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s OEIS A203980 recurrence for five-column arrays

## Original statement

    For each integer $n\ge 1$, let $a(n)$ count the $(n+1)\times 5$ arrays with entries in $\{0,1,2\}$ satisfying the following conditions. In each contiguous $2\times 2$ block, the two entries on the main diagonal are unequal, and the two entries on the other diagonal are also unequal. Scan the whole array row by row, from left to right in each row. Whenever an entry is $c$, every label smaller than $c$ must have appeared earlier in that scan. Labels may be unused.
    
    Prove that for every integer $n\ge 5$,
    $$
    a(n)=15a(n-1)-270a(n-3)+324a(n-4).
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A203980. See NAME, OFFSET and the first line of FORMULA, labelled “Empirical”.

## Definitions and assumptions

    The OEIS indices start at $1$. The recurrence is an equality in $\mathbb{Z}$.
