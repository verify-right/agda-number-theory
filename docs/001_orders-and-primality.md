# Orders of residues and Proth's theorem

This tutorial follows one argument through the library: how a single modular power proves that 3329 is prime, and why the same computation shows that 17 is a primitive 256-th root of unity modulo 3329.

## Residues as natural numbers

`Modular.Ring k` treats the natural numbers as residues modulo p = k + 2. Two numbers are equal when they leave the same remainder:

```agda
_≈_ : ℕ → ℕ → Set
x ≈ y = x ≡%[ p ] y          -- x % p ≡ y % p
```

Addition and multiplication are those of ℕ. The ring laws hold because `x % p` respects them (`%-distribˡ-+`, `%-distribˡ-*`). The result is a standard library `CommutativeRing`, so its powers `a ^ n`, its ring lemmas and every library built on `CommutativeRing` apply to ℤ/pℤ unchanged.

Writing p = k + 2 means that p ≥ 2 always holds, so `%` needs no side condition, and that 0 and 1 are different residues.

## Computing powers

The ring power `a ^ n` multiplies n times. It is the right definition for proofs, but evaluating 7^(9223372034707292160) this way is impossible. `Power.Binary` squares and multiplies instead:

```agda
power : ℕᵇ → Carrier → Carrier
power zero     x = ε
power 2[1+ n ] x = nf (square x ∙ power n (square x))   -- x^(2(n+1)) = x²·(x²)ⁿ
power 1+[2 n ] x = nf (x ∙ power n (square x))          -- x^(2n+1)   = x·(x²)ⁿ
```

`ℕᵇ` is the standard library's binary natural number, so the recursion has about log₂ n steps. `power-correct` proves `power n x ≈ toℕ n × x`, and `toℕ n × x` is literally the definition of `x ^ toℕ n`. A proof can therefore state facts about `a ^ m` and let Agda evaluate `binary m a` instead: the huge power is never unfolded.

## The order of an element

In any monoid, say that n is a period of x when xⁿ = 1. `Order.Period` proves:

- multiples and gcds of periods are periods (`period-gcd` uses Bézout's identity and only the monoid laws);
- if x^(2ⁿ⁺¹) = 1 but x^(2ⁿ) ≠ 1, then every period is a multiple of 2ⁿ⁺¹, because the gcd of a smaller period with 2ⁿ⁺¹ would divide 2ⁿ (`prime-power-minimal`);
- the powers x⁰, …, x^(t−1) below the order t are distinct, so a monoid that embeds into `Fin d` has t ≤ d (`finite-order-bound`, by pigeonhole).

Modulo p, if y^(2ⁿ) ≡ −1 then y^(2ⁿ⁺¹) ≡ 1 and, when −1 ≢ 1, y^(2ⁿ) ≢ 1. So y has order 2ⁿ⁺¹ and `half-power-bound` concludes 2ⁿ⁺¹ ≤ p.

`Order.Examples.ml-kem-root` applies this to 17 modulo 3329: Agda evaluates 17¹²⁸ ≡ 3328 and 17²⁵⁶ ≡ 1, so 17 has order 256. This is the root of unity of the ML-KEM number-theoretic transform.

## Proth's theorem

Let N = c·2ᵗ + 1 with c < 2ᵗ, and suppose a^((N−1)/2) ≡ −1 (mod N).

Take any divisor d ≥ 3 of N. Reducing modulo d keeps the congruence (`Modular.Divisor.project-half-power`), so (aᶜ)^(2ᵗ⁻¹) ≡ −1 (mod d). By the previous section 2ᵗ ≤ d. Since N is odd, 2 does not divide N either. So N has no nontrivial divisor below 2ᵗ.

But N = c·2ᵗ + 1 < 2ᵗ·2ᵗ, and a composite number has a nontrivial divisor at most its square root. The standard library packages this last step as `rough∧square>⇒prime`. Hence N is prime.

The certificates in `Primality.Examples` each provide one witness:

| N | c | t | a |
|---|---|---|---|
| 3329 | 13 | 8 | 3 |
| 8380417 | 1023 | 13 | 5 |
| 2⁶⁴ − 2³² + 1 | 2³² − 1 | 32 | 7 |

Agda evaluates `binary m a` and checks that it equals N − 1. The whole file checks in about three seconds.

## Fermat's little theorem

For prime p, `Prime.Field` shows that multiplication by a ≢ 0 is injective on the p residues, hence a bijection (`Finite.Injection`). The preimage of 1 is the inverse of a. The same bijection permutes the list 1, …, p − 1, so the product of the list equals a^(p−1) times itself. The product is nonzero and can be cancelled (`Prime.Domain.fermat-from-permutation`), which gives a^(p−1) ≡ 1.
