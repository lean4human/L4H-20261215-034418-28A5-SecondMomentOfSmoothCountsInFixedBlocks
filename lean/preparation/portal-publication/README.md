# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős’s second-moment claim for smooth numbers in fixed-length blocks

## Original statement

    Does the following second-moment limit hold for every fixed block length and exponent?
    
    $$\lim_{k\to\infty}\frac{1}{r^2 k^\alpha}\sum_{n=1}^{\lfloor k^\alpha\rfloor}g(n,k,r)^2=c_\alpha^2.$$

## Source or original work

    Paul Erdős, Problems and results on consecutive integers, Publicationes Mathematicae Debrecen 23 (1976), 271–282. Printed page 273, equation (5), with the fixed block length and exponent used in the preceding paragraph. The same paper gives the first-moment limit on printed page 273 and the explicit constant on printed page 272. Together they refute equation (5) at block length one and exponent two.

## Definitions and assumptions

    Fix a positive integer $r$ and a real number $\alpha\ge 1$. The limit is through positive integers $k$, with $r$ and $\alpha$ fixed. Write $P(m)$ for the largest prime factor of $m$ when $m>1$, and count $1$ as smooth. Let $U(x,k)=\#\{m\in\mathbb{Z}_{>0}: m\le x,\ P(m)\le k\}$ with that convention. Equation (2) defines $c_\alpha=\lim_{k\to\infty}U(k^\alpha,k)/k^\alpha$. Define $g(n,k,r)=\#\{1\le i\le r:P(n+i)\le k\}$ as on printed page 271.

## Source attribution

Authors: Paul Erdős

Location: Printed page 273, equation (5) and the preceding first-moment display. See page 271 for the count in a block and page 272, equation (2), for the constant.

Paul Erdős suggested the second-moment identity. At block length one the count is an indicator, so its square equals the count. The first-moment limit on page 273 and the explicit constant on page 272 directly refute the fixed-length identity.

Previous manuscript commit: `cef2c59ab3ed84f93ca85ff04c72d639ff527a9a`

## 中文题名

埃尔德什关于固定长度整数块中光滑数计数的二阶矩命题

## 中文题面

对每个固定块长和指数，下列二阶矩极限是否成立？

$$\lim_{k\to\infty}\frac{1}{r^2 k^\alpha}\sum_{n=1}^{\lfloor k^\alpha\rfloor}g(n,k,r)^2=c_\alpha^2.$$

## 中文假设

固定正整数 $r$ 和实数 $\alpha\ge 1$。令正整数 $k$ 趋于无穷，保持 $r$ 和 $\alpha$ 固定。设 $P(m)$ 为 $m>1$ 的最大素因子，并按光滑数计入 $1$。依此约定令 $U(x,k)=\#\{m\in\mathbb{Z}_{>0}:m\le x,\ P(m)\le k\}$。式（2）定义 $c_\alpha=\lim_{k\to\infty}U(k^\alpha,k)/k^\alpha$。 按印刷第 271 页定义 $g(n,k,r)=\#\{1\le i\le r:P(n+i)\le k\}$。

## 中文来源说明

Paul Erdős, Problems and results on consecutive integers, Publicationes Mathematicae Debrecen 23 (1976), 271–282. 印刷第 273 页式（5），沿用同段前文固定块长和指数的读法。 同篇原刊第 273 页给出一阶矩极限，第 272 页给出显式常数。两式共同否证式（5）在块长一、指数二的情形。
