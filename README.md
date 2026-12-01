# Number theory in Agda

Constructive proofs about modular arithmetic, multiplicative orders, prime fields and primality certificates. The results are used by number-theoretic transforms and lattice cryptography (ML-KEM, ML-DSA).

Depends on the Agda standard library 2.4.1 only.

[Tutorials](TUTORIALS.md) · [Decisions](DECISIONS.md)

## The ring ℤ/pℤ

[Modular/Ring.agda](src/Modular/Ring.agda), for the modulus `p = k + 2`. Elements are natural numbers; `x ≈ y` is the standard library's congruence `x ≡%[ p ] y` (equal remainders).

| Agda | Mathematical content |
|---|---|
| `commutativeRing : CommutativeRing _ _` | ℤ/pℤ with ordinary `+`, `*` on representatives, `normalize x = x % p` and `negative x = p ∸ normalize x`. |
| `canonical-unique : x < p → y < p → x ≈ y → x ≡ y` | Each residue has exactly one representative in [0, p). |
| `modulus-shift : x ≈ (p + x)` | Representatives may differ by p. |
| [`Divisor.project`](src/Modular/Divisor.agda), `project-half-power` | For d ∣ n, reduction ℤ/nℤ → ℤ/dℤ preserves congruence, negation and powers. |

## Powers

| Agda | Mathematical content |
|---|---|
| [`Power.Binary.power-correct : ∀ n x → power n x ≈ toℕ n × x`](src/Power/Binary.agda) | Square-and-multiply on a binary natural (`Data.Nat.Binary`) computes the monoid power, in any monoid and with any value-preserving normalization. |
| [`Modular.Power.powMod-correct`, `binary-correct`](src/Modular/Power.agda) | Repeated and binary modular exponentiation agree with the ring power `a ^ n`. |

## Multiplicative order

[Order/Period.agda](src/Order/Period.agda), for any monoid. `Period x n` means xⁿ = 1.

| Agda | Mathematical content |
|---|---|
| `period-gcd : Period x m → Period x n → Period x (gcd m n)` | Periods are closed under gcd (by Bézout, using only monoid laws). |
| `prime-power-minimal` | If x^(pⁿ⁺¹) = 1 and x^(pⁿ) ≠ 1 for a prime p, then no smaller positive exponent is a period: the order is pⁿ⁺¹. |
| `finite-order-bound` | If the monoid embeds in `Fin d`, the order is at most d (pigeonhole). |
| [`Order.Modular.half-power-bound`](src/Order/Modular.agda) | If (aᶜ)^(2ⁿ) ≡ −1 ≢ 1 (mod p) then 2ⁿ⁺¹ ≤ p. |
| [`Order.Examples.ml-kem-root`, `ml-dsa-root`](src/Order/Examples.agda) | 17 has order 256 modulo 3329; 1753 has order 512 modulo 8380417. |

[`Prime.PowerDivisors.prime-power-divisor`](src/Prime/PowerDivisors.agda): a divisor of pⁿ⁺¹ is pⁿ⁺¹ or divides pⁿ.

## Prime fields

[Prime/Field.agda](src/Prime/Field.agda), for `Prime (modulus k)`.

| Agda | Mathematical content |
|---|---|
| `no-zero-divisors : (a * b) ≈ 0 → a ≈ 0 ⊎ b ≈ 0` | Euclid's lemma (stdlib `euclidsLemma`). |
| `nonzero-inverse : ¬ (a ≈ 0) → Σ ℕ (λ b → (a * b) ≈ 1)` | Every nonzero residue is invertible; the inverse is found by searching the residues. |
| `residue-permutation` | Multiplication by a ≢ 0 permutes 1, …, p − 1. |
| `fermat : ¬ (a ≈ 0) → (a ^ suc k) ≈ 1` | [Fermat's little theorem](https://en.wikipedia.org/wiki/Fermat%27s_little_theorem) a^(p−1) ≡ 1. |

The algebra behind these lives in reusable modules: [`Prime.Domain`](src/Prime/Domain.agda) (`cancel-left`, `fermat-from-permutation` in any commutative ring without zero divisors), [`Finite.Injection.injective-surjective`](src/Finite/Injection.agda) and [`Finite.UniquePermutation.unique-same-members-permutation`](src/Finite/UniquePermutation.agda).

## Primality certificates

| Agda | Mathematical content |
|---|---|
| [`Primality.Proth.proth`](src/Primality/Proth.agda) | [Proth's theorem](https://en.wikipedia.org/wiki/Proth%27s_theorem): if N = c·2ᵗ + 1, c < 2ᵗ and a^((N−1)/2) ≡ −1 (mod N) for some a, then N is prime. |
| [`Primality.Examples`](src/Primality/Examples.agda) `prime-3329`, `prime-8380417`, `goldilocks` | 3329 = 13·2⁸ + 1, 8380417 = 1023·2¹³ + 1 and 2⁶⁴ − 2³² + 1 are prime. Each certificate is one modular power, evaluated by binary powering. |

## References

- Hardy and Wright, *An Introduction to the Theory of Numbers*, 6th ed., §6.1 (Fermat's theorem), §6.5 (primitive roots).
- F. Proth, *Théorèmes sur les nombres premiers*, Comptes rendus 87 (1878), 926.
- NIST [FIPS 203](https://doi.org/10.6028/NIST.FIPS.203) §4.3 (ζ = 17, q = 3329) and [FIPS 204](https://doi.org/10.6028/NIST.FIPS.204) §7.5 (ζ = 1753, q = 8380417).

Related formalizations: Mathlib [`ZMod.pow_card_sub_one_eq_one`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/FieldTheory/Finite/Basic.html) (Fermat), [`orderOf`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/OrderOfElement.html), [`Nat.Prime` via `lucas_primality`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LucasPrimality.html) (Lucas's test, a relative of Proth's); Rocq/Coqprime [Pocklington certificates](https://github.com/thery/coqprime); Agda stdlib [`Data.Nat.Primality`](https://github.com/agda/agda-stdlib/blob/v2.4.1/src/Data/Nat/Primality.agda) (`prime?`, `euclidsLemma`, `rough∧square>⇒prime`).

## Provenance

Ported from the earlier unpublished development; see DECISIONS.md for what changed.

| Module | Source file | Change |
|---|---|---|
| `Modular.Base`, `Modular.Ring` | agda-sumcheck `Modular/Operations.agda`, `Modular/Ring.agda`; `Shared/Residues.agda` | Merged; canonical representatives added. |
| `Power.Binary`, `Modular.Power` | `BinaryMonoidPower.agda`, `Shared/ModularPower*.agda` | Exponent as `Data.Nat.Binary.ℕᵇ` instead of a list of bits. |
| `Order.Period`, `Prime.PowerDivisors`, `Order.Modular` | `FinitePowerOrder.agda`, `PrimePowerDivisors.agda`, `ModuloPowerOrder.agda` | Unchanged statements. |
| `Modular.Divisor` | `ModuloDivisor.agda` | Unchanged statements. |
| `Primality.Proth` | `GoldilocksProthStep.agda` | The argument for one prime generalized to Proth's theorem. |
| `Prime.Domain`, `Prime.Field`, `Finite.*` | `FiniteFermat.agda`, `PrimeResidues.agda`, `PrimeResidueBijection.agda`, `PrimeResidueFermat.agda`, `FiniteInjection.agda`, `UniquePermutation.agda` | Merged into one field module; local subtraction lemmas replaced by `Algebra.Properties.Group`. |
