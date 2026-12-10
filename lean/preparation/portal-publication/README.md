# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Chen–Fu–Li–Wang Chinese remainder bijection for centralization of hyperplane arrangements

## Original statement

    For the given integral affine row system, let $\mathcal{L}$ be the set of rational flats of its centralization, namely the subspaces $V=\bigcap_{i\in S}\ker\ell_i^{\mathbb{Q}}$ for $S\subseteq I$. The empty intersection is $\mathbb{Q}^n$. For each $V\in\mathcal{L}$, put $J(V)=\{i\in I\mid \ell_i^{\mathbb{Q}}(v)=0\text{ for every }v\in V\}$.
    
    For $m>1$, put $R_m=\mathbb{Z}/m\mathbb{Z}$ and let $C_m$ be the complement of the affine equations modulo $m$,
    $$
    C_m=\{z\in R_m^n\mid \ell_i^{R_m}(z)\ne[b_i]_m\text{ for every }i\in I\}.
    $$
    For each flat $V$, define
    $$
    \begin{aligned}
    X_p(V)&=\{x\in R_p^n\mid \ell_i^{R_p}(x)\ne[b_i]_p\text{ for every }i\in J(V)\},\\
    Y_q(V)&=\{y\in R_q^n\mid \text{for every }i\in I,\ \bigl(\ell_i^{R_q}(y)=0\iff i\in J(V)\bigr)\}.
    \end{aligned}
    $$
    Here $X_p(V)$ is the complement of the affine localization in the ambient space modulo $p$. At moduli of good reduction, $Y_q(V)$ is the complement in the reduced flat of the proper homogeneous restrictions modulo $q$.
    
    Does there exist a positive integer $D$ depending only on the row system such that, for all integers $p,q>1$ with $\gcd(p,q)=\gcd(p,D)=\gcd(q,D)=1$, there is a bijection
    $$
    C_{pq}\longrightarrow\bigsqcup_{V\in\mathcal{L}}\bigl(X_p(V)\times Y_q(V)\bigr)
    $$
    whose image $(V,x,y)$ at each $z\in C_{pq}$ has $x$ equal to the coordinatewise reduction of $z$ modulo $p$?

## Source or original work

    Yanru Chen, Houshan Fu, Ang Li, Suijie Wang, Convolution-type Identity for Characteristic Polynomials of Geometric Semilattices, arXiv:2606.00599v1 (2026). DOI 10.48550/arXiv.2606.00599. §4.2, final paragraph after the proof of Theorem 4.6, printed and PDF p. 17, referring to Corollary 1.2 on p. 3.

## Definitions and assumptions

    Let $I$ be a finite index set, $n$ a nonnegative integer, and $a_i\in\mathbb{Z}^n$, $b_i\in\mathbb{Z}$ for each $i\in I$. For $R=\mathbb{Q}$ or $R=\mathbb{Z}/m\mathbb{Z}$, write $\ell_i^R(u)=\sum_{j=1}^n a_{ij}u_j$ for the row evaluated with its coefficients in $R$. Write $[b_i]_m$ for the residue of $b_i$ modulo $m$.
