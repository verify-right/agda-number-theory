{-# OPTIONS --safe --cubical-compatible #-}
-- Binary (square-and-multiply) powering in a monoid.
--
-- The exponent is a binary natural number from the standard library
-- (Data.Nat.Binary), read least significant bit first. Each intermediate
-- result passes through nf, a normalization that preserves the element;
-- in ℤ/pℤ it reduces representatives so that numbers stay small.
--
-- power-correct shows that the result agrees with the unary power
-- n × x of Algebra.Properties.Monoid.Mult, which is the definition behind
-- the standard library's ring power _^_. Large exponents can therefore be
-- evaluated in about log₂ n steps, while proofs keep using _^_.
open import Algebra.Bundles using (Monoid)
module Power.Binary {a ℓ} (M : Monoid a ℓ)
  (nf : Monoid.Carrier M → Monoid.Carrier M)
  (nf-correct : ∀ x → Monoid._≈_ M (nf x) x) where

open Monoid M
open import Data.Nat.Base as ℕ using (ℕ; suc)
import Data.Nat.Properties as ℕ
open import Data.Nat.Binary.Base using (ℕᵇ; zero; 2[1+_]; 1+[2_]; toℕ; fromℕ)
open import Data.Nat.Binary.Properties using (toℕ-fromℕ)
import Algebra.Properties.Monoid.Mult M as Mult
open Mult using (_×_)

square : Carrier → Carrier
square x = nf (x ∙ x)

power : ℕᵇ → Carrier → Carrier
power zero x = ε
power 2[1+ n ] x = nf (square x ∙ power n (square x))
power 1+[2 n ] x = nf (x ∙ power n (square x))

-- Raising x² to the n-th power equals raising x to the 2n-th power.
square-power : ∀ x n → n × (x ∙ x) ≈ (2 ℕ.* n) × x
square-power x n = trans
  (Mult.×-congʳ n (∙-cong refl (sym (identityʳ x))))
  (trans (Mult.×-assocˡ x n 2) (Mult.×-congˡ (ℕ.*-comm n 2)))

power-correct : ∀ n x → power n x ≈ toℕ n × x
power-correct zero x = refl
power-correct 2[1+ n ] x = trans (nf-correct _)
  (trans (∙-cong (nf-correct (x ∙ x))
         (trans (power-correct n (square x)) (Mult.×-congʳ (toℕ n) (nf-correct (x ∙ x)))))
    (square-power x (suc (toℕ n))))
power-correct 1+[2 n ] x = trans (nf-correct _)
  (∙-cong refl (trans (power-correct n (square x))
    (trans (Mult.×-congʳ (toℕ n) (nf-correct (x ∙ x))) (square-power x (toℕ n)))))

-- The same computation with an ordinary natural-number exponent.
pow : ℕ → Carrier → Carrier
pow n = power (fromℕ n)

pow-correct : ∀ n x → pow n x ≈ n × x
pow-correct n x = trans (power-correct (fromℕ n) x) (Mult.×-congˡ (toℕ-fromℕ n))
