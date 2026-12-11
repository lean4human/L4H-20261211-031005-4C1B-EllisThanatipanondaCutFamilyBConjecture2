# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ellis–Thanatipanonda Conjecture 2 on the nim-sequences of Family B cut games

## Original statement

    Let $X$ be any nonempty set of even integers at least $4$, and let $Y$ be any nonempty set of odd integers at least $5$. Set $x=\min X$, $y=\min Y$, and $C=\{1\}\cup X\cup Y$. Conjecture 2 asserts that if $3x<y$, then for every positive integer $n$,
    
    $$G_C(n)=G_{\{1,x\}}(n).$$

## Source or original work

    Paul Ellis and Thotsaporn Aek Thanatipanonda, arXiv:2203.02457v1, Section 7. The Family B setup appears on PDF page 18 and Conjecture 2 opens page 19.

## Definitions and assumptions

    In the partition game **cut** with cut-set $D$ of positive integers, a legal move chooses one pile and splits it into $d+1$ nonempty piles for some $d\in D$, preserving the total number of tokens. Under normal play, the last player to make a legal move wins. For a single pile of size $n$, the nim-value $G_D(n)$ is the least nonnegative integer missing from the values of its legal options. A split into piles of sizes $h_0,\ldots,h_d$ has nim-value $G_D(h_0)\oplus\cdots\oplus G_D(h_d)$, where $\oplus$ is bitwise xor.
