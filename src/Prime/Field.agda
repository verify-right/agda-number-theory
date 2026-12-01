{-# OPTIONS --safe --cubical-compatible #-}
-- For a prime p = k + 2, ℤ/pℤ is a field.
--
-- Euclid's lemma gives no zero divisors. Multiplication by a nonzero a is
-- then an injective map of the p residues, hence a bijection (pigeonhole);
-- the preimage of 1 is the inverse of a. The same bijection permutes the
-- nonzero residues, which gives Fermat's little theorem a^(p−1) ≡ 1.
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (Prime)
open import Modular.Base using (modulus)
module Prime.Field (k : ℕ) (prime : Prime (modulus k)) where

open import Data.Nat.Base using (suc; _*_; _%_; _<_; s≤s; z≤n; s<s⁻¹)
import Data.Nat.Properties as N
open import Data.Nat.DivMod using (m%n<n)
open import Data.Nat.Divisibility using (m%n≡0⇒n∣m; n∣m⇒m%n≡0)
open import Data.Nat.Primality using (euclidsLemma)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
import Data.Fin.Properties as Fin
open import Data.List.Base using (List; applyUpTo; map; length)
import Data.List.Properties as List
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.AllPairs as Pairs
import Data.List.Relation.Unary.AllPairs.Properties as PairsProperties
open import Data.Product.Base using (Σ; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (Dec)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Modular.Base using (normalize)
import Modular.Ring k as F
open F using (_≈_; canonical-fixed; canonical-unique)
import Data.List.Membership.Setoid (CommutativeRing.setoid F.commutativeRing) as Member
import Data.List.Membership.Setoid.Properties as Membership
import Data.List.Relation.Unary.Unique.Setoid (CommutativeRing.setoid F.commutativeRing) as Unique
import Data.List.Relation.Binary.Permutation.Setoid (CommutativeRing.setoid F.commutativeRing) as Perm
import Finite.UniquePermutation (CommutativeRing.setoid F.commutativeRing) as UniquePermutation
import Finite.Injection as Injection
import Prime.Domain
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring F.commutativeRing) using (_^_)
open Member using (_∈_)

private
  module R = CommutativeRing F.commutativeRing
  S = R.setoid
  p = modulus k

_≈?_ : (a b : ℕ) → Dec (a ≈ b)
a ≈? b = normalize k a N.≟ normalize k b

no-zero-divisors : (a b : ℕ) → (a * b) ≈ 0 → a ≈ 0 ⊎ b ≈ 0
no-zero-divisors a b ab≈0 with euclidsLemma a b prime (m%n≡0⇒n∣m (a * b) p ab≈0)
... | inj₁ p∣a = inj₁ (n∣m⇒m%n≡0 a p p∣a)
... | inj₂ p∣b = inj₂ (n∣m⇒m%n≡0 b p p∣b)

one-nonzero : ¬ (1 ≈ 0)
one-nonzero ()

module Domain = Prime.Domain F.commutativeRing no-zero-divisors one-nonzero
open Domain public using (cancel-left)

------------------------------------------------------------------------
-- Inverses

-- Multiplication by a on canonical residues.
multiply : ℕ → Fin p → Fin p
multiply a i = fromℕ< (m%n<n (a * toℕ i) p)

multiply-value : (a : ℕ) (i : Fin p) → toℕ (multiply a i) ≡ normalize k (a * toℕ i)
multiply-value a i = Fin.toℕ-fromℕ< (m%n<n (a * toℕ i) p)

multiply-injective : (a : ℕ) → ¬ (a ≈ 0) → ∀ {i j} → multiply a i ≡ multiply a j → i ≡ j
multiply-injective a a≉0 {i} {j} eq = Fin.toℕ-injective
  (canonical-unique (toℕ i) (toℕ j) (Fin.toℕ<n i) (Fin.toℕ<n j)
    (cancel-left a (toℕ i) (toℕ j) a≉0
      (trans (sym (multiply-value a i)) (trans (cong toℕ eq) (multiply-value a j)))))

multiply-surjective : (a : ℕ) → ¬ (a ≈ 0) → (j : Fin p) → Σ (Fin p) (λ i → multiply a i ≡ j)
multiply-surjective a a≉0 = Injection.injective-surjective (multiply a) (multiply-injective a a≉0)

private
  1<p : 1 < p
  1<p = s≤s (s≤s z≤n)

nonzero-inverse : (a : ℕ) → ¬ (a ≈ 0) → Σ ℕ (λ b → (a * b) ≈ 1)
nonzero-inverse a a≉0 with multiply-surjective a a≉0 (fromℕ< 1<p)
... | i , eq = toℕ i , trans (sym (multiply-value a i))
  (trans (cong toℕ eq) (trans (Fin.toℕ-fromℕ< 1<p) (sym (canonical-fixed 1 1<p))))

------------------------------------------------------------------------
-- Fermat's little theorem

-- The canonical nonzero residues 1, …, p − 1.
residues : List ℕ
residues = applyUpTo suc (suc k)

private
  product-nonzero : ∀ x y → ¬ (x ≈ 0) → ¬ (y ≈ 0) → ¬ ((x * y) ≈ 0)
  product-nonzero x y x≉0 y≉0 h with no-zero-divisors x y h
  ... | inj₁ x0 = x≉0 x0
  ... | inj₂ y0 = y≉0 y0

  canonical-nonzero : (n : ℕ) → suc n < p → ¬ (suc n ≈ 0)
  canonical-nonzero n n<p h with trans (sym (canonical-fixed (suc n) n<p)) h
  ... | ()

  residue-nonzero : ∀ {z} → z ∈ residues → ¬ (z ≈ 0)
  residue-nonzero {z} member z≈0 with Membership.∈-applyUpTo⁻ S {v = z} suc member
  ... | i , i< , z≈si = canonical-nonzero i (s≤s i<) (trans (sym z≈si) z≈0)

  nonzero-representative : (z : ℕ) → ¬ (z ≈ 0) → z ∈ residues
  nonzero-representative z z≉0 = helper z (normalize k z) refl (m%n<n z p) z≉0
    where
    helper : (x r : ℕ) → normalize k x ≡ r → r < p → ¬ (x ≈ 0) → x ∈ residues
    helper x 0 eq r<p x≉0 = ⊥-elim (x≉0 eq)
    helper x (suc n) eq r<p x≉0 = Membership.∈-resp-≈ S {xs = residues} {x = suc n} {y = x}
      (trans (cong (normalize k) (sym eq)) (F.remainder-idem x))
      (Membership.∈-applyUpTo⁺ S suc {i = n} {n = suc k} (s<s⁻¹ r<p))

  residues-unique : Unique.Unique residues
  residues-unique = PairsProperties.applyUpTo⁺₁ suc (suc k) distinct
    where
    distinct : ∀ {i j} → i < j → j < suc k → ¬ (suc i ≈ suc j)
    distinct {i} {j} i<j j<k eq = N.<⇒≢ (s≤s i<j)
      (canonical-unique (suc i) (suc j) (s≤s (N.<-trans i<j j<k)) (s≤s j<k) eq)

  scaled-unique : (a : ℕ) → ¬ (a ≈ 0) → Unique.Unique (map (a *_) residues)
  scaled-unique a a≉0 = PairsProperties.map⁺ (Pairs.map preserves-distinct residues-unique)
    where
    preserves-distinct : ∀ {x y} → ¬ (x ≈ y) → ¬ ((a * x) ≈ (a * y))
    preserves-distinct {x} {y} distinct eq = distinct (cancel-left a x y a≉0 eq)

  scaled-member : (a : ℕ) → ¬ (a ≈ 0) → ∀ {z} → z ∈ map (a *_) residues → z ∈ residues
  scaled-member a a≉0 {z} member
    with Membership.∈-map⁻ S S {v = z} {xs = residues} {f = a *_} member
  ... | x , x∈residues , z≈ax = nonzero-representative z λ z≈0 →
    product-nonzero a x a≉0 (residue-nonzero {x} x∈residues) (trans (sym z≈ax) z≈0)

  residue-in-image : (a : ℕ) → ¬ (a ≈ 0) → ∀ {z} → z ∈ residues → z ∈ map (a *_) residues
  residue-in-image a a≉0 {z} z∈residues with multiply-surjective a a≉0 (fromℕ< (m%n<n z p))
  ... | i , eq = Membership.∈-resp-≈ S {xs = map (a *_) residues} {x = a * toℕ i} {y = z} ax≈z
    (Membership.∈-map⁺ S S {f = a *_} (λ {x} {y} → R.*-cong {x = a} {y = a} {u = x} {v = y} refl)
      (nonzero-representative (toℕ i) i≉0))
    where
    ax≈z : (a * toℕ i) ≈ z
    ax≈z = trans (sym (multiply-value a i))
      (trans (cong toℕ eq) (Fin.toℕ-fromℕ< (m%n<n z p)))

    i≉0 : ¬ (toℕ i ≈ 0)
    i≉0 i≈0 = residue-nonzero {z} z∈residues
      (trans (sym ax≈z) (trans (R.*-cong {x = a} {y = a} {u = toℕ i} {v = 0} refl i≈0) (R.zeroʳ a)))

-- Multiplication by a nonzero a permutes the nonzero residues.
residue-permutation : (a : ℕ) → ¬ (a ≈ 0) → Perm._↭_ (map (a *_) residues) residues
residue-permutation a a≉0 = UniquePermutation.unique-same-members-permutation _ _
  (scaled-unique a a≉0) residues-unique
  (λ {z} → scaled-member a a≉0 {z}) (λ {z} → residue-in-image a a≉0 {z})

-- Fermat's little theorem: a^(p−1) ≡ 1 for a ≢ 0.
fermat : (a : ℕ) → ¬ (a ≈ 0) → (a ^ suc k) ≈ 1
fermat a a≉0 = subst (λ n → (a ^ n) ≈ 1) (List.length-applyUpTo suc (suc k))
  (Domain.fermat-from-permutation a residues
    (All.tabulateₛ S (λ {x} → residue-nonzero {x})) (residue-permutation a a≉0))
