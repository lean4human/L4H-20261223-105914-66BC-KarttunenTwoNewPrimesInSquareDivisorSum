# A prime-power criterion for Karttunen's divisor-sum question

Let $S$ be the prime support of a square $N$, and let $B=\max S$. Write $N=\prod_{p\in S}p^{e_p}$ and $L_p=e_p+1$. All the lengths $L_p$ are odd. If for one $p\in S$ the integer $L_p$ has two distinct prime-power divisors at least $B$, then $D(N)$ has at least two distinct prime divisors. The prime powers may have the same prime base. In particular, the criterion applies when $\ell^j\ge B$ and $\ell^{j+1}\mid L_p$ for an odd prime $\ell$ and a positive integer $j$.

To prove this, take any prime power $d=\ell^j$ dividing $L_p$, with $d\ge B$. Set $z=p^{\ell^{j-1}}$. The geometric sum $1+z+\cdots+z^{\ell-1}$ has a prime divisor $r$ with $\ell\mid r-1$ by the prime-length lemma of masmt555. In particular $r>\ell$. The defining sum vanishes modulo $r$, so $z^\ell=1\bmod r$, while $z=1\bmod r$ would make the sum equal to $\ell$ modulo $r$, a contradiction. Thus $p$ has exact order $\ell^j$ modulo $r$. Fermat's theorem gives $d\mid r-1$, hence $r>B$.

The sum for $z$ divides $1+p+\cdots+p^{L_p-1}$. Indeed the latter is divisible by $1+p+\cdots+p^{d-1}$, and one can split that sum into blocks of length $\ell^{j-1}$, giving the sum for $z$ as a factor. By multiplicativity, $r\mid\sigma(N)$. Since $r>B$, it does not divide $N$, and so it divides $D(N)$. Two different values of $d$ give two different primes, because the order of a fixed $p$ modulo a fixed prime is unique. [Prime-length lemma](https://github.com/lefttosolve2/open-math-agents/blob/e93a9269e7103b29b15f1c8fcfaf2d031d51ad84/reductions/oeis-a401378.R1.lean#L232)

For $N=5^{26}\cdot7^2$, the prime support is the consecutive pair $5,7$, and $L_5=27$ is divisible by $9$ and $27$. The primes 19 and 109 have orders 9 and 27, respectively, for the base 5. The residues $5^3\bmod19=11$ and $5^9\bmod109=63$ distinguish the exact orders from the proper divisors. The Lean companion checks trial primality, both divisibilities, the two coprimalities and the four modular equalities for these values. Run it with Lean 4.35.0 using `lean KarttunenExample.lean`.

This proves the stated sufficient condition. The unrestricted conjecture includes lengths with no two such prime-power divisors. Miranda's fixed exposition gives the general cyclotomic reduction and different unconditional cases, including the support $\{2,3\}$ and squares of products of two consecutive primes. [Karttunen's exact question](https://oeis.org/A401378) · [Miranda's results](https://doi.org/10.5281/zenodo.24660683)

## A quadratic-factor criterion

Suppose (p) is the least prime factor of (N), (pge7), (pequiv1pmod3), and (3mid L_p). If every prime factor (s) of (N) satisfies (3s<p^2+p+1), then (D(N)) has at least two distinct prime divisors.

Since the length is divisible by three, grouping the powers in blocks of three shows that (p^2+p+1) divides (sigma(N)). Put (t=(p^2+p+1)/3). Writing (p=3u+1) gives (t=3u(u+1)+1), so (3) is absent from (t). It is also absent from (N), whose least prime factor is at least seven. If a least prime factor (r) of (t) divided (N), then (rge p). A composite (t) would satisfy (r^2le t<p^2). A prime (t) would force (r=t), violating (3r<p^2+p+1). Thus (3) and (r) both divide (D(N)).

For (N=7^2cdot11^4=717409), the lengths are three and five. The divisor sum is (917985), and Lean verifies that (3) and (19) divide the coprime divisor in the admitted target. The fixed target permits other residues and lengths, so the general conjecture remains open.

[QuadraticFactor.lean](./QuadraticFactor.lean) was compiled and replayed with Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Use `lean -o Target.olean lean/targets/proposition/Target.lean` and `lean -o QuadraticFactor.olean research/karttunen-prime-power-lengths/QuadraticFactor.lean` in the pinned topic environment with the working directory on `LEAN_PATH), then run `leanchecker -v QuadraticFactor`.

Antti Karttunen posed the original question. Miranda's Section 2 gives the cyclotomic reduction, and Section 4 resolves the exponent-two pair case. The related residue criterion in the topic discussion uses a length divisible by nine and excludes old primes congruent to one modulo three. [Original question](https://oeis.org/A401378) · [Miranda's results](https://doi.org/10.5281/zenodo.24660683) · [Residue criterion](https://github.com/lean4human/L4H-20261223-105914-66BC-KarttunenTwoNewPrimesInSquareDivisorSum/issues/3#issuecomment-8017754108)
