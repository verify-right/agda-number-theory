{-# OPTIONS --safe --cubical-compatible #-}
-- An injective function from Fin n to itself is surjective.
module Finite.Injection where
open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin; punchOut)
import Data.Fin.Properties as F
open import Data.Product using (Σ; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym)

-- If y were not in the image, punching it out would give an injection
-- from Fin (suc n) into Fin n, contradicting the pigeonhole principle.
injective-surjective : ∀ {n} (f : Fin n → Fin n) →
  (∀ {i j} → f i ≡ f j → i ≡ j) → ∀ y → Σ (Fin n) (λ i → f i ≡ y)
injective-surjective {zero} f injective ()
injective-surjective {suc n} f injective y with F.any? (λ i → f i F.≟ y)
... | yes result = result
... | no missing = ⊥-elim (N.1+n≰n (F.injective⇒≤ avoid-injective))
  where
  absent : ∀ i → y ≢ f i
  absent i y≡fi = missing (i , sym y≡fi)

  avoid : Fin (suc n) → Fin n
  avoid i = punchOut (absent i)

  avoid-injective : ∀ {i j} → avoid i ≡ avoid j → i ≡ j
  avoid-injective {i} {j} eq = injective (F.punchOut-injective (absent i) (absent j) eq)
