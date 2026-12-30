# Prime support and clipped incidences for Erdős #1073

This is a partial result. Neither side of the growth question has been proved. [Jain](https://zenodo.org/records/25141004), [Cebrián Fraile](https://github.com/mateocebrian2-afk/erdos-1073-research/blob/ec653af031f164e243e8f255bedf1a8ce752811d/THREE_FACTORS.md) and [Foundation-0](https://github.com/Foundation-0/math0/pull/183) provide the background. The last two give existing semiprime reductions. [Cebrián's incidence argument](https://github.com/mateocebrian2-afk/erdos-1073-research/blob/ec653af031f164e243e8f255bedf1a8ce752811d/PIGEONHOLE.md) uses all occurrences, then pays for possible repetition of a semiprime.

Write $F_n=n!+1$. Let $B(Y)$ be the number of pairs $p\le q\le Y$ of primes such that $pq\mid F_n$ for some $n$. Include $p=q$ only for an actual square lift. Let $E(Y)$ count the distinct primes appearing in those pairs. The two statements below count numbers without witness multiplicity.

## A finite lower test

For any finite set S of natural indices put $r_d=\#\{n\in S:d\mid F_n\}$. For every natural cap L,

$$
 \sum_{p\le Y}\big(\min(L,r_p)+\min(L,r_{p^2})\big)
 \le |S|+L B(Y)\le |S|+L A(Y^2+1).
$$

Here and below sums over p are over primes. For a strict pair charge its larger endpoint at most L times, regardless of how often the same factorization arises. Primes never appearing as the larger endpoint of a strict pair have disjoint row sets, since sharing a row would give such a pair. Each lifted prime square contributes at most L and pays for itself. One may discard rows with no hits before applying this argument.

For L equal to one, only the distinct prime and prime-square divisors of the product's constituent rows matter. In particular, if the number of distinct primes at most Y dividing the product of those rows exceeds $|S|$ by $Y^\delta$ for some fixed $\delta>0$ along unbounded Y, the conjecture fails. Prime squares in a product alone can come from two separate rows and must be omitted unless lifted on one row. The excess hypothesis is unproved.

## An upper test and its converse

Always $E(Y)\le 2B(Y)\le2A(Y^2+1)$. Conversely take $s>0$. Suppose $4E(y)^2\le y^s$ for each integer $y\ge t$. For any finite ascending list of distinct larger endpoints $q\ge t$, its kth entry satisfies $4k^2\le q^s$. Thus the sum of $q^{-s}$ is at most $1/2$, by comparison to $1/(2k(k+1))$.

Let D be the sum of $u^{-s}$ over the composites counted by $A(X)$. Those with $u<t!+2$ cost at most $t!+2$. For the rest any witness exceeds t. Peel off the larger q of two prime factors with multiplicity. Then $q>t$, and $u/q$ is either another counted composite or a prime from a pair with both endpoints at most X. The pair $(q,u/q)$ recovers u. Hence

$$
 D \le t!+2 + \tfrac12(D+E(X)),\qquad
 A(X)\le X^s(2(t!+2)+E(X))\quad (X\ge1).
$$

Subpower growth of E gives the premise for every s and absorbs the parenthesis by taking s sufficiently small. This proves an equivalence with the exact upstream growth condition. The unproved arithmetic question is how often a prime has any partner at polynomial scale.

## Finite tests

The verifier checks 98,304 clipped inequalities for all subsets of rows $0\le n<Y$ and all integer caps from zero through Y, for Y from 1 to 12. It checks selected sets at larger cutoffs. At Y equal to 1024 it obtains 83 active primes and 78 sorted pairs. An independent test for activity uses $\gcd(F_n,(Y!)^2)$, which contains every eligible prime and available square. A direct scan of moduli through $Y^2$ at selected $Y\le128$ checks peeling and the OEIS prefix. No witness with $n\ge P^-(u)$ can occur. The exact rational tail checks include saturated lists $q_k=2k$ at $s=2$. These tests serve as diagnostics, with no extrapolation.

At the strict cutoff 842 the three primes 19, 23 and 29 divide $F_{18}$. All pairs fit and the triple does not. This falsifies unrestricted subset counting even when every individual prime is below the square root of the cutoff.

Run the support checks with `./verify.sh`. Dropping the square at row 4 must give exit 10. Restoring it gives exit 0.

## Direct lower tests

A single row with k distinct prime factors at most Y supplies $k(k-1)/2$ distinct sorted pairs. For the Wilson rows one can charge every prime q dividing $W_p=((p-1)!+1)/p$ with $pq<X$, including $q=p$. Wilson's theorem gives the integer quotient. Since q must exceed $p-1$, the charged product recovers p as its smaller prime, so no collision is possible. At $p=11$, $W_{11}=329891$ is prime and exceeds $11^4$. This only rules out a uniform claim for every p at that exponent. The fraction of primes for which a polynomial cutoff suffices remains undetermined.

## A test using products over selected factorial rows

For a subset S of the primes at most Y form $m=\prod_{p\in S}p$. For $n<Y$ put $g_n=\gcd(m,F_n)$ and form the integer

$$
 R_S=\prod_{n<Y,\ g_n>1} F_n/g_n.
$$

Write $C_Y(S)$ for the set of primes up to Y dividing this integer. Equivalently, test the rows individually. The upper limit is automatic since every prime divisor of $F_n$ exceeds n. Then

$$
 |C_Y(S)|\le B(Y),\qquad
 \exists S:\ E(Y)=|C_Y(S)\cup C_Y(S^c)|.
$$

A prime q outside S survives exactly when it has a partner in S. A prime q inside S survives exactly when $q^2$ divides a row, since m is squarefree. Each cross-part pair can be charged only to its outside endpoint and a square can be charged only to its root. Choose S maximal with no two distinct members sharing a row. Every outside vertex has a neighbor inside S by maximality. Every inside vertex with a distinct partner has one outside. Squares survive on their own side. Thus the growth question is equivalent to subpower growth of these prime counts uniformly in the chosen prime product. The required upper or lower growth estimate for the row products is still missing.

The verifier compares the gcd construction with explicit pairs on all masks at the tested cutoffs through 31 and checks the greedy maximal set and its complement at every tested cutoff. Prime 5 in S and row 4 exercise division by exactly one copy of a lifted prime.

There is also a predetermined family. For $Y<2^k$ and $k>0$, use both values of each of the k binary digits to split the primes up to Y. The union of the $2k$ sets of surviving primes is exactly the active set. Every pair of distinct primes differs in a tested digit, and every lifted prime belongs to one side of every split. These tests need no prior knowledge of which pairs occur. Consequently one can replace the arbitrary choice of S in the subpower condition with these fixed splits using $k=1+\lfloor\log_2 Y\rfloor$ for $Y\ge1$. The extra factor $2k$ is subpower. The verifier checks the union using the indicated bit length even at powers of two.
