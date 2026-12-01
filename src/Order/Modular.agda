{-# OPTIONS --safe --cubical-compatible #-}
-- Orders of residues modulo p = k + 2 whose powers reach −1.
--
-- If x^(2ⁿ) ≡ −1 and −1 ≢ 1, then x has order exactly 2ⁿ⁺¹. Since the
-- powers of x are distinct residues, 2ⁿ⁺¹ ≤ p. This is the step behind
-- Proth's and Pocklington's primality tests and behind checking that a
-- root of unity used by a number-theoretic transform is primitive.
open import Data.Nat.Base using (ℕ)
module Order.Modular (k : ℕ) where

open import Data.Nat.Base as ℕ using (zero; suc; _≤_; _<_)
import Data.Nat.Properties as N
open import Data.Nat.DivMod using (m%n<n; m<n⇒m%n≡m)
open import Data.Nat.Primality using (prime[2])
open import Data.Fin.Base using (Fin; fromℕ<; toℕ)
import Data.Fin.Properties as F
open import Data.Empty using (⊥)
import Relation.Binary.PropositionalEquality as E
open E using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary.Negation using (¬_)
open import Algebra.Bundles using (CommutativeRing)
open import Modular.Base using (modulus; normalize; negative)
import Modular.Ring k as R
open CommutativeRing R.commutativeRing using (*-monoid; ring; semiring)
open import Modular.Power k using (_^_)
open import Modular.Power k public using (powMod; powMod-correct)
open import Algebra.Properties.Semiring.Exp semiring using (^-assocʳ; ^-congˡ; ^-congʳ)
import Algebra.Properties.Ring ring as Ring
import Order.Period *-monoid as Order
open Order public using (Period)

-- Residues are represented injectively by their canonical representatives.
encode : ℕ → Fin (modulus k)
encode x = fromℕ< (m%n<n x (modulus k))

encode-reflects : ∀ {x y} → encode x ≡ encode y → x R.≈ y
encode-reflects {x} {y} eq = trans
  (sym (F.toℕ-fromℕ< (m%n<n x (modulus k))))
  (trans (cong toℕ eq) (F.toℕ-fromℕ< (m%n<n y (modulus k))))

minus-one-square : (negative k 1 ^ 2) R.≈ 1
minus-one-square = trans
  (cong (normalize k) (cong (negative k 1 ℕ.*_) (N.*-identityʳ (negative k 1))))
  (trans (Ring.-1*x≈-x (negative k 1)) (Ring.-‿involutive 1))

-- If (aᶜ)^(2ⁿ) ≡ −1 ≢ 1 then aᶜ has order 2ⁿ⁺¹, so 2ⁿ⁺¹ ≤ p.
-- The exponent m = c·2ⁿ stays symbolic: aᵐ is never evaluated.
half-power-bound : (a c n m : ℕ) → m ≡ c ℕ.* (2 ℕ.^ n) →
  (a ^ m) R.≈ negative k 1 → ¬ (negative k 1 R.≈ 1) →
  2 ℕ.^ suc n ≤ modulus k
half-power-bound a c n m exponent certificate minus-one≉one =
  Order.finite-order-bound encode (λ {u} {v} → encode-reflects {u} {v}) x full
    (Order.prime-power-minimal x 2 prime[2] n full
      (λ h → minus-one≉one (trans (sym half) h)))
  where
  x = a ^ c
  h = 2 ℕ.^ n

  half : (x ^ h) R.≈ negative k 1
  half = trans (^-assocʳ a c h) (trans (^-congʳ a (E.sym exponent)) certificate)

  full : Order.Period x (2 ℕ.^ suc n)
  full = trans (^-congʳ x (N.*-comm 2 h))
    (trans (sym (^-assocʳ x h 2))
      (trans (^-congˡ 2 {x ^ h} {negative k 1} half) minus-one-square))

-- Modulo p ≥ 3 the residues −1 and 1 differ.
minus-one-distinct : (j : ℕ) → k ≡ suc j → ¬ (negative k 1 R.≈ 1)
minus-one-distinct j refl eq with trans (sym (m<n⇒m%n≡m (N.n<1+n (suc (suc j))))) eq
... | ()

-- An element a with a^(2ʲ⁺¹) = 1 and a^(2ʲ) ≠ 1 has exact order 2ʲ⁺¹.
-- Both facts are checked by evaluating powMod.
exact-dyadic : ∀ a j → powMod a (2 ℕ.^ suc j) ≡ 1 →
  normalize k (powMod a (2 ℕ.^ j)) ≢ normalize k 1 →
  ∀ r → 0 < r → r < 2 ℕ.^ suc j → ¬ Period a r
exact-dyadic a j full half = Order.prime-power-minimal a 2 prime[2] j
  (trans (sym (powMod-correct a (2 ℕ.^ suc j))) (cong (normalize k) full))
  (λ p → half (trans (powMod-correct a (2 ℕ.^ j)) p))
