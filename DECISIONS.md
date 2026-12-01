# Decision log

**Residues as natural numbers.** ℤ/pℤ uses ℕ as carrier with `x ≈ y = x ≡%[ p ] y`, not `Fin p`. Sums and products of representatives need no reduction, so executable code (transforms, decoders) can reduce only when values must stay small, and proofs work up to `≈`. Canonical representatives are characterized separately (`canonical-unique`).

**Modulus p = k + 2.** The modules are indexed by k. Then `%` needs no `NonZero` argument and 0 ≢ 1 holds by computation.

**Binary exponents from the standard library.** `Power.Binary` recurses on `Data.Nat.Binary.ℕᵇ`, which has one representation per number, and relates the result to the standard monoid power `n × x`. Certificates state facts about the ring power `a ^ m` and evaluate only the binary algorithm.

**Proth's theorem instead of per-prime certificates.** The earlier development proved the Goldilocks prime with a dedicated half-power certificate and the ML-DSA modulus by trial division. Both arguments are instances of Proth's theorem, which now covers all three primes. Pocklington's and Lucas's criteria would cover primes without the Proth shape; none of the current applications needs them.

**Orders in monoids.** Periods, gcds and the pigeonhole bound are stated for any `Monoid`, so they apply to residues, polynomial quotients and matrices alike.
