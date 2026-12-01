{-# OPTIONS --safe --cubical-compatible #-}
-- Two duplicate-free lists with the same members (up to a setoid
-- equality) are permutations of each other.
open import Relation.Binary.Bundles using (Setoid)
module Finite.UniquePermutation {a ℓ} (S : Setoid a ℓ) where

open Setoid S
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ; _,_)
open import Data.Empty using (⊥; ⊥-elim)
import Data.List.Membership.Setoid S as Member
import Data.List.Relation.Unary.Unique.Setoid S as Unique
import Data.List.Relation.Binary.Permutation.Setoid S as Perm
import Data.List.Relation.Binary.Permutation.Setoid.Properties S as PermProperties
open Member using (_∈_)
open Unique using (Unique)

-- Move a member to the front; the rest of the list is kept in order.
extract : ∀ {x xs} → x ∈ xs → Σ (List Carrier) (λ ys → Perm._↭_ xs (x ∷ ys))
extract {x} {y ∷ ys} (here x≈y) = ys , Perm.prep (sym x≈y) Perm.↭-refl
extract {x} {y ∷ ys} (there p) with extract p
... | rest , ys↭x∷rest = (y ∷ rest) , Perm.trans
  (Perm.↭-prep y ys↭x∷rest) (Perm.↭-swap y x Perm.↭-refl)

fresh-member : ∀ {x z xs} → All (λ y → x ≈ y → ⊥) xs → z ∈ xs → z ≈ x → ⊥
fresh-member (x≉y ∷ xs) (here z≈y) z≈x = x≉y (trans (sym z≈x) z≈y)
fresh-member (x≉y ∷ xs) (there z∈xs) z≈x = fresh-member xs z∈xs z≈x

tail-member : ∀ {x z xs} → z ∈ (x ∷ xs) → (z ≈ x → ⊥) → z ∈ xs
tail-member (here z≈x) different = ⊥-elim (different z≈x)
tail-member (there p) different = p

unique-same-members-permutation : (xs ys : List Carrier) → Unique xs → Unique ys →
  (∀ {z} → z ∈ xs → z ∈ ys) → (∀ {z} → z ∈ ys → z ∈ xs) → Perm._↭_ xs ys
unique-same-members-permutation [] [] ux uy forward backward = Perm.↭-refl
unique-same-members-permutation [] (y ∷ ys) ux uy forward backward with backward (here refl)
... | ()
unique-same-members-permutation (x ∷ xs) ys (fresh ∷ unique-xs) unique-ys forward backward
  with extract (forward (here refl))
... | rest , move with PermProperties.Unique-resp-↭ move unique-ys
...   | fresh-rest ∷ unique-rest = Perm.trans
  (Perm.prep refl (unique-same-members-permutation xs rest unique-xs unique-rest forward-rest backward-rest))
  (Perm.↭-sym move)
  where
  forward-rest : ∀ {z} → z ∈ xs → z ∈ rest
  forward-rest member = tail-member
    (PermProperties.∈-resp-↭ move (forward (there member)))
    (fresh-member fresh member)

  backward-rest : ∀ {z} → z ∈ rest → z ∈ xs
  backward-rest member = tail-member
    (backward (PermProperties.∈-resp-↭ (Perm.↭-sym move) (there member)))
    (fresh-member fresh-rest member)
