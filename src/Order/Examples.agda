{-# OPTIONS --safe --cubical-compatible #-}
-- Primitive roots of unity used by number-theoretic transforms.
--   17   has order 256 modulo 3329     (ML-KEM, FIPS 203 §4.3)
--   1753 has order 512 modulo 8380417  (ML-DSA, FIPS 204 §7.5)
-- Each proof evaluates two modular powers and applies exact-dyadic.
module Order.Examples where

open import Data.Nat.Base using (ℕ; _<_)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary.Negation using (¬_)
import Order.Modular

ml-kem-root : ∀ r → 0 < r → r < 256 → ¬ Order.Modular.Period 3327 17 r
ml-kem-root = Order.Modular.exact-dyadic 3327 17 7 refl (λ ())

ml-dsa-root : ∀ r → 0 < r → r < 512 → ¬ Order.Modular.Period 8380415 1753 r
ml-dsa-root = Order.Modular.exact-dyadic 8380415 1753 8 refl (λ ())
