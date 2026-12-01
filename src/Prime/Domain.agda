{-# OPTIONS --safe --cubical-compatible #-}
-- Cancellation and the product argument behind Fermat's little theorem,
-- in any commutative ring without zero divisors in which 1 ≠ 0.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Sum.Base using (_⊎_)
open import Relation.Nullary.Negation using (¬_)
module Prime.Domain {c ℓ} (R : CommutativeRing c ℓ)
  (open CommutativeRing R)
  (domain : ∀ a b → a * b ≈ 0# → a ≈ 0# ⊎ b ≈ 0#)
  (one-nonzero : ¬ (1# ≈ 0#)) where

open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; length; map; foldr)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
import Algebra.Properties.Ring ring as Ring
import Algebra.Properties.Group +-group as Group
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as Mult
import Data.List.Relation.Binary.Permutation.Setoid setoid as Perm
import Data.List.Relation.Binary.Permutation.Setoid.Properties setoid as PermProperties

product : List Carrier → Carrier
product = foldr _*_ 1#

product-nonzero : (xs : List Carrier) → All (λ x → ¬ (x ≈ 0#)) xs → ¬ (product xs ≈ 0#)
product-nonzero [] [] h = one-nonzero h
product-nonzero (x ∷ xs) (x≉0 ∷ xs≉0) h with domain x (product xs) h
... | inj₁ x0 = x≉0 x0
... | inj₂ xs0 = product-nonzero xs xs≉0 xs0

-- A nonzero factor can be cancelled: a(b − c) = 0 forces b − c = 0.
cancel-left : (a b c : Carrier) → ¬ (a ≈ 0#) → a * b ≈ a * c → b ≈ c
cancel-left a b c a≉0 h with domain a (b - c) product-zero
  where
  product-zero : a * (b - c) ≈ 0#
  product-zero = trans (distribˡ a b (- c))
    (trans (+-cong refl (sym (Ring.-‿distribʳ-* a c))) (Group.x≈y⇒x∙y⁻¹≈ε h))
... | inj₁ a0 = ⊥-elim (a≉0 a0)
... | inj₂ b-c0 = Group.x∙y⁻¹≈ε⇒x≈y b c b-c0

product-map-scale : (a : Carrier) (xs : List Carrier) →
  product (map (a *_) xs) ≈ (a ^ length xs) * product xs
product-map-scale a [] = sym (*-identityˡ 1#)
product-map-scale a (x ∷ xs) = trans (*-cong refl (product-map-scale a xs))
  (Mult.interchange a x (a ^ length xs) (product xs))

-- If multiplication by a permutes a list xs of nonzero elements, then
-- a^|xs| = 1: both sides of a^|xs|·∏xs = ∏xs can be divided by ∏xs.
fermat-from-permutation : (a : Carrier) (xs : List Carrier) →
  All (λ x → ¬ (x ≈ 0#)) xs → Perm._↭_ (map (a *_) xs) xs →
  a ^ length xs ≈ 1#
fermat-from-permutation a xs nonzeros permutation =
  cancel-left (product xs) (a ^ length xs) 1# (product-nonzero xs nonzeros)
    (trans (*-comm (product xs) (a ^ length xs))
      (trans (sym (product-map-scale a xs))
        (trans (PermProperties.foldr-commMonoid *-isCommutativeMonoid permutation)
          (sym (*-identityʳ (product xs))))))
