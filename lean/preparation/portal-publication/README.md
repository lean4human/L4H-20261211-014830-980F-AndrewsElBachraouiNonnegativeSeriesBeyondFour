# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nonnegative two-color partition coefficients beyond multiplicity threshold four

## Original statement

    For a positive integer $m$, define the coefficients $C'(2,m,n)$ by the expansion at $q=0$
    
    $$\sum_{n\ge 0} C'(2,m,n)q^n=\sum_{j\ge 0} q^{m(2j+1)}\frac{(q^{2j+2},q^{2j+4};q^2)_\infty}{(q^{2j+1};q^2)_\infty^2}.$$
    
    Does there exist a positive integer $m>4$ such that $C'(2,m,n)\ge 0$ for every integer $n\ge 0$?

## Source or original work

    George E. Andrews and Mohamed El Bachraoui, Certain positive q-series and inequalities for two-color partitions (2025). The authors pose Open Problem 1 in Section 8 on page 10 and also state it in the introduction on page 2. On page 1, they define positivity and give the coefficient definition in equation (1.2).

## Definitions and assumptions

    The paper takes $q$ complex with $|q|<1$ and uses the infinite q-Pochhammer products
    
    $$ (a;q)_\infty=\prod_{i=0}^{\infty}(1-aq^i),\qquad (a,b;q)_\infty=(a;q)_\infty(b;q)_\infty. $$
    
    The question fixes $k=2$ in the defining series. Its coefficient inequality is weak and includes the constant coefficient at $n=0$. In the partition interpretation, $m$ is the minimum number of blue occurrences of the odd smallest part.
