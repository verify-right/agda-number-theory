{-# OPTIONS --safe --cubical-compatible #-}
-- Multiplicative order in a monoid.
--
-- A period of x is an n with xⁿ = 1. Periods are closed under multiples
-- and gcds, which needs only the monoid laws. A prime-power period whose
-- preceding power is not a period is the exact order. In a finite monoid
-- the order is at most the number of elements (pigeonhole).
open import Algebra.Bundles using (Monoid)
module Order.Period {a ℓ} (M : Monoid a ℓ) where

open Monoid M
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; >-nonZero)
import Data.Nat.Properties as N
open import Data.Nat.Divisibility using (_∣_; ∣⇒≤)
open import Data.Nat.GCD using (gcd; gcd-GCD; gcd[m,n]∣m; gcd[m,n]∣n; module Bézout)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Properties as F
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Relation.Binary.PropositionalEquality as E
open E using (_≡_)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.Reasoning.Setoid setoid
import Algebra.Properties.Monoid.Mult M as Mult
open import Prime.PowerDivisors using (prime-power-divisor)

infixr 8 _^_
_^_ : Carrier → ℕ → Carrier
x ^ n = n Mult.× x

Period : Carrier → ℕ → Set ℓ
Period x n = (x ^ n) ≈ ε

unit-power : ∀ n → ε ^ n ≈ ε
unit-power zero = refl
unit-power (suc n) = trans (identityˡ (ε ^ n)) (unit-power n)

period-multiple : ∀ x n → Period x n → ∀ k → Period x (k ℕ.* n)
period-multiple x n h k = trans (sym (Mult.×-assocˡ x k n))
  (trans (Mult.×-congʳ k h) (unit-power k))

period-divides : ∀ x {m n} → m ∣ n → Period x m → Period x n
period-divides x {m} {n} m∣n h = trans
  (Mult.×-congˡ (_∣_.equality m∣n))
  (period-multiple x m h (_∣_.quotient m∣n))

-- Bézout: if m and n are periods, so is gcd m n. Only monoid laws are used.
period-bezout : ∀ x {d m n} → Bézout.Identity d m n →
  Period x m → Period x n → Period x d
period-bezout x {d} {m} {n} (Bézout.+- u v eq) hm hn = begin
  x ^ d                   ≈⟨ sym (identityʳ (x ^ d)) ⟩
  x ^ d ∙ ε               ≈⟨ ∙-cong refl (sym (period-multiple x n hn v)) ⟩
  x ^ d ∙ x ^ (v ℕ.* n)  ≈⟨ sym (Mult.×-homo-+ x d (v ℕ.* n)) ⟩
  x ^ (d + v ℕ.* n)      ≈⟨ Mult.×-congˡ eq ⟩
  x ^ (u ℕ.* m)          ≈⟨ period-multiple x m hm u ⟩
  ε                       ∎
period-bezout x (Bézout.-+ u v eq) hm hn =
  period-bezout x (Bézout.+- v u eq) hn hm

period-gcd : ∀ x m n → Period x m → Period x n → Period x (gcd m n)
period-gcd x m n = period-bezout x (Bézout.identity (gcd-GCD m n))

-- A known period supplies the left inverse needed to cancel a power.
cancel-power : ∀ x t i → i ≤ t → Period x t → ∀ {u v} →
  x ^ i ∙ u ≈ x ^ i ∙ v → u ≈ v
cancel-power x t i i≤t ht {u} {v} eq = begin
  u                         ≈⟨ sym (identityˡ u) ⟩
  ε ∙ u                     ≈⟨ ∙-cong (sym inverse) refl ⟩
  (x ^ (t ∸ i) ∙ x ^ i) ∙ u ≈⟨ assoc _ _ _ ⟩
  x ^ (t ∸ i) ∙ (x ^ i ∙ u) ≈⟨ ∙-cong refl eq ⟩
  x ^ (t ∸ i) ∙ (x ^ i ∙ v) ≈⟨ sym (assoc _ _ _) ⟩
  (x ^ (t ∸ i) ∙ x ^ i) ∙ v ≈⟨ ∙-cong inverse refl ⟩
  ε ∙ v                     ≈⟨ identityˡ v ⟩
  v                         ∎
  where
  inverse : x ^ (t ∸ i) ∙ x ^ i ≈ ε
  inverse = trans (sym (Mult.×-homo-+ x (t ∸ i) i))
    (trans (Mult.×-congˡ (E.trans (N.+-comm (t ∸ i) i) (N.m+[n∸m]≡n i≤t))) ht)

collision-period : ∀ x t i j → i ≤ t → i ≤ j → Period x t →
  x ^ i ≈ x ^ j → Period x (j ∸ i)
collision-period x t i j i≤t i≤j ht eq = cancel-power x t i i≤t ht
  (trans (sym (Mult.×-homo-+ x i (j ∸ i)))
    (trans (Mult.×-congˡ (N.m+[n∸m]≡n i≤j))
      (trans (sym eq) (sym (identityʳ (x ^ i))))))

-- A prime-power period whose preceding power is not a period is exact.
prime-power-minimal : ∀ x p → Prime p → ∀ n →
  Period x (p ℕ.^ suc n) → ¬ Period x (p ℕ.^ n) →
  ∀ r → 0 < r → r < p ℕ.^ suc n → ¬ Period x r
prime-power-minimal x p pp n full half r r>0 r<full hr with
  prime-power-divisor p pp n (gcd[m,n]∣m (p ℕ.^ suc n) r)
... | inj₁ g≡full = N.<-irrefl E.refl (N.≤-<-trans
  (E.subst (_≤ r) g≡full (∣⇒≤ (gcd[m,n]∣n (p ℕ.^ suc n) r))) r<full)
  where instance _ = >-nonZero r>0
... | inj₂ g∣half = half (period-divides x g∣half
  (period-gcd x (p ℕ.^ suc n) r full hr))

-- Pigeonhole: if the monoid embeds into Fin d, the exact order t satisfies t ≤ d.
finite-order-bound : ∀ {d t} (encode : Carrier → Fin d) →
  (∀ {u v} → encode u ≡ encode v → u ≈ v) →
  ∀ x → Period x t → (∀ r → 0 < r → r < t → ¬ Period x r) → t ≤ d
finite-order-bound {d} {t} encode reflect x ht minimal =
  F.injective⇒≤ {f = λ i → encode (x ^ toℕ i)} injective
  where
  no-collision : ∀ {i j} → i < j → j < t → ¬ (x ^ i ≈ x ^ j)
  no-collision {i} {j} i<j j<t eq = minimal (j ∸ i) (N.m<n⇒0<n∸m i<j)
    (N.≤-<-trans (N.m∸n≤m j i) j<t)
    (collision-period x t i j (N.<⇒≤ (N.<-trans i<j j<t)) (N.<⇒≤ i<j) ht eq)

  injective : ∀ {i j : Fin t} → encode (x ^ toℕ i) ≡ encode (x ^ toℕ j) → i ≡ j
  injective {i} {j} eq with N.<-cmp (toℕ i) (toℕ j)
  ... | tri< i<j _ _ = ⊥-elim (no-collision i<j (F.toℕ<n j) (reflect eq))
  ... | tri≈ _ i≡j _ = F.toℕ-injective i≡j
  ... | tri> _ _ j<i = ⊥-elim (no-collision j<i (F.toℕ<n i) (sym (reflect eq)))
