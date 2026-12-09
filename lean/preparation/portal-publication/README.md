# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kriepke’s Conjecture 7.28 on cycle counts for bifix-free binary words

## Original statement

    Prove that for every positive integer $n$, every integer $m\ge 2$, every bifix-free binary word $w$ of length $m$, and every positive integer $d$, the number of directed cycles of length $d$ of $F_w$ on $\mathbb F_2^n$ equals the number of directed cycles of length $d$ of $\chi^{(m)}=F_{0^{m-1}1}$ on the same space.

## Source or original work

    Björn Kriepke, Shift-invariant functions with the polynomial composition property, arXiv:2611.41513v1 (2026). Chapter 7, Conjecture 7.28, printed and PDF p. 87. See §2.4 for cyclic indexing, Remark 4.3 for bifix-freeness, and Chapter 7, p. 69, for the reference map and cycle counts.

## Definitions and assumptions

    The word $w=a_1\cdots a_m$ is bifix-free if none of its nonempty proper prefixes equals the suffix of the same length. For a state $x\in\mathbb F_2^n$, define the update $F_w$ simultaneously at every site by
    
    $$
    (F_w(x))_s=x_s+\mathbf 1_{\{x_{s+i}=a_i\text{ for all }1\le i\le m\}}.
    $$
    
    Site indices are taken modulo $n$, and addition is in $\mathbb F_2$. The reference word consists of $m-1$ zeros followed by a one. A cycle of length $d$ is the orbit of a state of least period $d$, counted once under cyclic changes of starting point.
