{-# OPTIONS --safe --cubical-compatible #-}
-- Reduction from ℤ/nℤ to ℤ/dℤ for a divisor d of n.
--
-- With d = j + 2 and n = k + 2: congruence modulo n implies congruence
-- modulo d, so the reduction map ℤ/nℤ → ℤ/dℤ is well defined and
-- sends −x to −x and aᵐ to aᵐ.
open import Data.Nat.Base using (ℕ)
module Modular.Divisor (j k : ℕ) where

open import Data.Nat.Base using (zero; suc; _+_; _*_)
open import Data.Nat.Divisibility using (_∣_)
open import Data.Nat.DivMod using (m∣n⇒o%n%m≡o%m)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Modular.Base using (modulus; normalize; negative)
import Modular.Ring j as Small
import Modular.Ring k as Large
import Algebra.Properties.Group (CommutativeRing.+-group Small.commutativeRing) as Additive
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Large.commutativeRing)
  using () renaming (_^_ to _^L_)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Small.commutativeRing)
  using () renaming (_^_ to _^S_)

project : modulus j ∣ modulus k → (x y : ℕ) → x Large.≈ y → x Small.≈ y
project d∣n x y h = trans
  (sym (m∣n⇒o%n%m≡o%m (modulus j) (modulus k) x d∣n))
  (trans (cong (normalize j) h) (m∣n⇒o%n%m≡o%m (modulus j) (modulus k) y d∣n))

-- Negation commutes with reduction, by uniqueness of additive inverses.
project-negative : modulus j ∣ modulus k → (x : ℕ) → negative k x Small.≈ negative j x
project-negative d∣n x = Additive.inverseʳ-unique x (negative k x)
  (project d∣n (x + negative k x) 0 (Large.inverseʳ x))

-- Both rings compute powers by the same natural-number multiplication.
power-agrees : (a n : ℕ) → a ^L n ≡ a ^S n
power-agrees a zero = refl
power-agrees a (suc n) = cong (a *_) (power-agrees a n)

-- If aᵐ ≡ −1 modulo n then aᵐ ≡ −1 modulo d.
project-half-power : modulus j ∣ modulus k → (a m : ℕ) →
  (a ^L m) Large.≈ negative k 1 → (a ^S m) Small.≈ negative j 1
project-half-power d∣n a m h = trans (cong (normalize j) (sym (power-agrees a m)))
  (trans (project d∣n (a ^L m) (negative k 1) h) (project-negative d∣n 1))
