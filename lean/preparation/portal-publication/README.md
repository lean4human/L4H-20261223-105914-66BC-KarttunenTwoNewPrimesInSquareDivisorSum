# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Must the divisor sum of a square with consecutive prime factors contain two new primes?

## Original statement

    Let $B$ consist of the positive integers with at least two distinct prime factors such that every prime strictly between any two of those factors also divides the integer. Let $S$ consist of the perfect squares in $B$.
    
    For $N\in S$, let $\sigma(N)$ be the sum of all positive divisors of $N$, and let $D(N)$ be the largest positive divisor of $\sigma(N)$ coprime to $N$.
    
    Must $D(N)$ have at least two distinct prime divisors for every $N\in S$? Equivalently, must there always be two different primes dividing $\sigma(N)$ that do not divide $N$?

## Source or original work

    Antti Karttunen posed this conjecture in A401378. Angel Miranda treats powers of two and three together and squares of products of adjacent primes. In Open Math Agents, masmt555 also covers the block two, three, five. The general question remains open there.

## Definitions and assumptions

    Use positive integers. There must be at least two distinct prime divisors, with no prime missing between the least and the greatest. Multiplicities are unrestricted except that a square has even exponents.
