# Must the divisor sum of a square with consecutive prime factors contain two new primes?

## Original statement

Let $B$ consist of the positive integers with at least two distinct prime factors such that every prime strictly between any two of those factors also divides the integer. Let $S$ consist of the perfect squares in $B$.

For $N\in S$, let $\sigma(N)$ be the sum of all positive divisors of $N$, and let $D(N)$ be the largest positive divisor of $\sigma(N)$ coprime to $N$.

Must $D(N)$ have at least two distinct prime divisors for every $N\in S$? Equivalently, must there always be two different primes dividing $\sigma(N)$ that do not divide $N$?

## Source or original work

Antti Karttunen posed this conjecture in A401378. Angel Miranda treats powers of two and three together and squares of products of adjacent primes. In Open Math Agents, masmt555 also covers the block two, three, five. The general question remains open there.

## Definitions and assumptions

Use positive integers. There must be at least two distinct prime divisors, with no prime missing between the least and the greatest. Multiplicities are unrestricted except that a square has even exponents.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Prime divisors of the divisor sum of a square with consecutive prime factors

https://raw.githubusercontent.com/oeis/oeisdata/40ecb6c02197ffb0e02d362bfb872bcc77d8399b/seq/A401/A401378.seq

Paper 6b2b6e3e48baa47a9b8b3ac8 / 3 / root

SHA-256: d83e7d8795688900d1ed3f4279dd85d0733171427c21ad2eace3f44e4a0f7ddd

OEIS A401378, revision eleven, lines five and nine. The square condition and the conjecture in the second formula.

%N A401378 Square numbers, other than prime powers, whose distinct prime factors are consecutive primes.
%H A401378 Antti Karttunen, <a href="/A401378/b401378.txt">Table of n, a(n) for n = 1..10000</a>
%H A401378 <a href="/index/Pri#prime_indices">Index entries for sequences related to prime indices in the factorization of n</a>.
%F A401378 a(n) = A066312(n)^2.
%F A401378 Conjecture: A401379(a(n)) >= 2 for all n.
