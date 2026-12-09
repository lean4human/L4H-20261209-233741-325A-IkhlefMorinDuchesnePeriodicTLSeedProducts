# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ikhlef–Morin-Duchesne Conjectures C.1 and C.2 on periodic Temperley–Lieb seed states

## Original statement

    Let $q,x,w\in\mathbb C^\times$, with $q$ not a root of unity, and let $\varepsilon\in\{1,-1\}$. For each integer $N\ge 0$, define the product
    $$
    P_N(q,x,w,\varepsilon)=(wx)^{-N}
    \prod_{j=0}^{N-1}
    (xq^{-N+1+2j}+\varepsilon w)(\varepsilon q^{-N+1+2j}+xw),
    $$
    with the empty product equal to $1$. The two conjectures assert the following for all integer indices in the stated ranges.
    $$
    \begin{aligned}
    X_m^{(p)}(w,x,\varepsilon q^m)&=P_{m-p}(q,x,w,\varepsilon)
    && (1\le p\le m,\ \text{C.1}),\\
    \sigma_{0,m}^{(0)}(w,x,\varepsilon q^m)&=P_m(q,x,w,\varepsilon)
    && (m\ge 0,\ \text{C.2}).
    \end{aligned}
    $$
    Each evaluation uses the single value $y=\varepsilon q^m$ throughout its recurrence.

## Source or original work

    Yacine Ikhlef and Alexi Morin-Duchesne, Fusion of irreducible modules in the periodic Temperley–Lieb algebra, arXiv:2312.14837v2 (3 September 2024). SciPost Phys. 17, 132 (2024). DOI 10.21468/SciPostPhys.17.5.132. Appendix C, Conjecture C.1, equation (C.5), p. 62, with Proposition C.1 and equations (C.3)–(C.4) on p. 61. Conjecture C.2, equation (C.26), and Proposition C.2, equations (C.24)–(C.25), on p. 65.

## Definitions and assumptions

    For fixed $q,x,w,y$ with $y\in\mathbb C^\times$, use the notation
    $$
    [k]=\frac{q^k-q^{-k}}{q-q^{-1}},\qquad
    \{k\}=q^k+q^{-k},\qquad \alpha_z=z+z^{-1}.
    $$
    
    Write $X_k^{(p)}=X_k^{(p)}(w,x,y)$, using $w$ in place of the paper’s $\omega$. Proposition C.1, equations (C.3)–(C.4), determines this sequence by
    $$
    \begin{aligned}
    X_p^{(p)}&=1,\qquad X_{p+1}^{(p)}=\alpha_x+\frac{\alpha_y\alpha_w}{\{p+1\}},\\
    X_{k+1}^{(p)}&=
    \left(\alpha_x+\frac{\{p\}\alpha_y\alpha_w}{\{k\}\{k+1\}}\right)X_k^{(p)}\\
    &\quad+
    \frac{(\{p\}^2-\{k\}^2)(\alpha_y^2-\{k\}^2)(\alpha_w^2-\{k\}^2)}
    {(q-q^{-1})^2[2k-1][2k+1]\{k\}^2}\,X_{k-1}^{(p)}
    \qquad(k\ge p+1).
    \end{aligned}
    $$
    
    Write $\sigma_k=\sigma^{(0)}_{0,k}(w,x,y)$. Proposition C.2, equations (C.24)–(C.25), determines this sequence by
    $$
    \begin{aligned}
    \sigma_0&=1,\qquad \sigma_1=\alpha_x+\frac{\alpha_y\alpha_w}{\{1\}},\\
    \sigma_{k+1}&=
    \left(\alpha_x+\frac{2\alpha_y\alpha_w}{\{k\}\{k+1\}}\right)\sigma_k\\
    &\quad-
    \frac{[k]^2(\alpha_y^2-\{k\}^2)(\alpha_w^2-\{k\}^2)}
    {[2k+1][2k-1]\{k\}^2}\,\sigma_{k-1}\qquad(k\ge 1).
    \end{aligned}
    $$
