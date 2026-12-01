{-# OPTIONS --safe --cubical-compatible #-}
-- Modular exponentiation in ℤ/pℤ with p = k + 2.
--
-- Two executable algorithms, each proved equal in ℤ/pℤ to the ring power
-- a ^ n (repeated multiplication, from the standard library):
--   powMod  reduces after every multiplication (n steps);
--   binary  squares and multiplies (about log₂ n steps).
open import Data.Nat.Base using (ℕ)
module Modular.Power (k : ℕ) where

open import Data.Nat.Base using (zero; suc; _*_)
open import Relation.Binary.PropositionalEquality using (refl; trans)
import Modular.Ring k as R
open import Modular.Base using (normalize)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing R.commutativeRing using (*-monoid)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring R.commutativeRing)
  public using (_^_)

powMod : ℕ → ℕ → ℕ
powMod a zero = 1
powMod a (suc n) = normalize k (a * powMod a n)

powMod-correct : ∀ a n → powMod a n R.≈ (a ^ n)
powMod-correct a zero = refl
powMod-correct a (suc n) = trans (R.remainder-idem (a * powMod a n))
  (R.*-cong {x = a} {x' = a} {y = powMod a n} {y' = a ^ n} refl (powMod-correct a n))

open import Power.Binary *-monoid (normalize k) R.normalize-correct public
  using () renaming (pow to binary; pow-correct to binary-correct)
