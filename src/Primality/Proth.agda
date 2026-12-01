{-# OPTIONS --safe --cubical-compatible #-}
-- Proth's theorem.
--
-- Let N = c·2ᵗ + 1 with c < 2ᵗ. If some a satisfies a^((N−1)/2) ≡ −1
-- (mod N), then N is prime.
--
-- Proof. Let d ≥ 3 divide N. Reducing modulo d gives (aᶜ)^(2ᵗ⁻¹) ≡ −1, so
-- aᶜ has order 2ᵗ modulo d and 2ᵗ ≤ d (Order.Modular.half-power-bound).
-- N is odd, so 2 ∤ N. Hence N has no nontrivial divisor below 2ᵗ, while
-- N < 2ᵗ·2ᵗ; a composite N would have such a divisor.
--
-- Here N = k + 2 and t = s + 1. The certificate is one modular power,
-- which Modular.Power.binary evaluates in about log₂ N steps.
module Primality.Proth where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _<_; _≤_)
import Data.Nat.Properties as N
open import Data.Nat.Divisibility using (_∣_; hasNonTrivialDivisor; n∣m⇒m%n≡0)
open import Data.Nat.DivMod using ([m+kn]%n≡m%n)
open import Data.Nat.Primality using (Prime; _Rough_; rough∧square>⇒prime)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Modular.Base using (modulus; negative)
import Modular.Ring
import Modular.Power
import Modular.Divisor
import Order.Modular

module _ (k a c s : ℕ) (shape : modulus k ≡ suc (c * 2 ^ suc s)) (small : c < 2 ^ suc s)
  (witness : Modular.Ring._≈_ k (Modular.Power._^_ k a (c * 2 ^ s)) (negative k 1)) where

  private
    t = 2 ^ suc s
    m = c * 2 ^ s

    shape′ : modulus k ≡ 1 + (c * 2 ^ s) * 2
    shape′ = trans shape (cong suc (trans (cong (c *_) (N.*-comm 2 (2 ^ s)))
      (sym (N.*-assoc c (2 ^ s) 2))))

    odd : 2 ∣ modulus k → 1 ≡ 0
    odd 2∣N = trans (sym ([m+kn]%n≡m%n 1 (c * 2 ^ s) 2))
      (trans (cong (ℕ._% 2) (sym shape′)) (n∣m⇒m%n≡0 (modulus k) 2 2∣N))

    -- Every divisor d ≥ 3 of N satisfies 2ᵗ ≤ d.
    large : ∀ i → modulus (suc i) ∣ modulus k → t ≤ modulus (suc i)
    large i d∣N = Order.Modular.half-power-bound (suc i) a c s m refl
      (Modular.Divisor.project-half-power (suc i) k d∣N a m witness)
      (Order.Modular.minus-one-distinct (suc i) i refl)

    rough : t Rough modulus k
    rough (hasNonTrivialDivisor {divisor = suc (suc zero)} d<t d∣N) with odd d∣N
    ... | ()
    rough (hasNonTrivialDivisor {divisor = suc (suc (suc i))} d<t d∣N) =
      N.<-irrefl refl (N.<-≤-trans d<t (large i d∣N))

    -- N = 1 + c·2ᵗ < 2ᵗ + c·2ᵗ = (c + 1)·2ᵗ ≤ 2ᵗ·2ᵗ, using 2ᵗ ≥ 2.
    below-square : modulus k < t * t
    below-square = subst (_< t * t) (sym shape)
      (N.<-≤-trans (N.+-monoˡ-< (c * t) two≤t) (N.*-monoˡ-≤ t small))
      where
      two≤t : 2 ≤ t
      two≤t = N.*-monoʳ-≤ 2 (N.m^n>0 2 s)

  proth : Prime (modulus k)
  proth = rough∧square>⇒prime rough below-square
