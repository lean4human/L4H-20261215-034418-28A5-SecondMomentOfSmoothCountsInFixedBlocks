# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős’s second-moment claim for smooth numbers in fixed-length blocks

## Original statement

    Does the following second-moment limit hold for every fixed block length and exponent?
    
    $$\lim_{k\to\infty}\frac{1}{r^2 k^\alpha}\sum_{n=1}^{\lfloor k^\alpha\rfloor}g(n,k,r)^2=c_\alpha^2.$$

## Source or original work

    Paul Erdős, Problems and results on consecutive integers, Publicationes Mathematicae Debrecen 23 (1976), 271–282. Printed page 273, equation (5), with the fixed block length and exponent used in the preceding paragraph.

## Definitions and assumptions

    Fix a positive integer $r$ and a real number $\alpha\ge 1$. The limit is through positive integers $k$, with $r$ and $\alpha$ fixed. Write $P(m)$ for the largest prime factor of $m$ when $m>1$, and count $1$ as smooth. Let $U(x,k)=\#\{m\in\mathbb{Z}_{>0}: m\le x,\ P(m)\le k\}$ with that convention. Equation (2) defines $c_\alpha=\lim_{k\to\infty}U(k^\alpha,k)/k^\alpha$. Define $g(n,k,r)=\#\{1\le i\le r:P(n+i)\le k\}$ as on printed page 271.
