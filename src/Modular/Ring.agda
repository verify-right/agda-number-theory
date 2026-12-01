{-# OPTIONS --safe --cubical-compatible #-}
-- The ring ℤ/pℤ with p = k + 2, represented by natural numbers.
--
-- Two numbers are equal in the ring when they have the same remainder
-- modulo p (the standard library's _≡%[_]_). Addition and multiplication
-- are ordinary natural-number operations, so no reduction is needed
-- between steps; normalize chooses the canonical representative.
open import Data.Nat.Base using (ℕ)
module Modular.Ring (k : ℕ) where

open import Data.Nat.Base using (_+_; _∸_; _*_; _≤_; _<_)
import Data.Nat.Properties as ℕ
import Data.Nat.DivMod as DivMod
open import Data.Nat.DivMod using (_≡%[_]_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.Structures using (IsEquivalence)
import Relation.Binary.Construct.On as On
open import Relation.Binary.PropositionalEquality as Eq
  using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
import Modular.Base as Base
open Base public using (modulus)

p : ℕ
p = modulus k

-- The canonical representative and a representative of the negation.
normalize : ℕ → ℕ
normalize = Base.normalize k

negative : ℕ → ℕ
negative = Base.negative k

infix 4 _≈_
_≈_ : ℕ → ℕ → Set
x ≈ y = x ≡%[ p ] y

remainder-idem : (x : ℕ) → normalize (normalize x) ≡ normalize x
remainder-idem x = DivMod.m%n%n≡m%n x p

add-remainder : (x y : ℕ) → normalize (x + y) ≡ normalize (normalize x + normalize y)
add-remainder x y = DivMod.%-distribˡ-+ x y p

mul-remainder : (x y : ℕ) → normalize (x * y) ≡ normalize (normalize x * normalize y)
mul-remainder x y = DivMod.%-distribˡ-* x y p

+-cong : {x x' y y' : ℕ} → x ≈ x' → y ≈ y' → (x + y) ≈ (x' + y')
+-cong {x} {x'} {y} {y'} hx hy =
  trans (add-remainder x y)
    (trans (cong₂ (λ a b → normalize (a + b)) hx hy) (sym (add-remainder x' y')))

*-cong : {x x' y y' : ℕ} → x ≈ x' → y ≈ y' → (x * y) ≈ (x' * y')
*-cong {x} {x'} {y} {y'} hx hy =
  trans (mul-remainder x y)
    (trans (cong₂ (λ a b → normalize (a * b)) hx hy) (sym (mul-remainder x' y')))

-- Reducing only the left operand does not change the sum's residue.
reduce-add-left : (x y : ℕ) → normalize (x + y) ≡ normalize (normalize x + y)
reduce-add-left x y = trans (add-remainder x y)
  (sym (trans (add-remainder (normalize x) y)
    (cong (λ a → normalize (a + normalize y)) (remainder-idem x))))

inverseʳ : (x : ℕ) → (x + negative x) ≈ 0
inverseʳ x = trans (reduce-add-left x (negative x))
  (trans (cong (normalize) (ℕ.m+[n∸m]≡n bound)) (DivMod.n%n≡0 p))
  where
  bound : normalize x ≤ p
  bound = ℕ.<⇒≤ (DivMod.m%n<n x p)

inverseˡ : (x : ℕ) → (negative x + x) ≈ 0
inverseˡ x = trans (cong (normalize) (ℕ.+-comm (negative x) x)) (inverseʳ x)

neg-cong : {x y : ℕ} → x ≈ y → negative x ≈ negative y
neg-cong h = cong (λ a → normalize (p ∸ a)) h

equivalence : IsEquivalence _≈_
equivalence = On.isEquivalence (normalize) Eq.isEquivalence

open import Algebra.Structures _≈_
  using (IsMagma; IsSemigroup; IsMonoid; IsGroup; IsAbelianGroup; IsRing; IsCommutativeRing)

-- Every law of ℕ transfers because _≈_ compares images under normalize.
private
  lift : {x y : ℕ} → x ≡ y → x ≈ y
  lift = cong (normalize)

+-magma : IsMagma _+_
+-magma = record { isEquivalence = equivalence ; ∙-cong = λ {x} {y} {u} {v} → +-cong {x} {y} {u} {v} }

+-semigroup : IsSemigroup _+_
+-semigroup = record { isMagma = +-magma ; assoc = λ x y z → lift (ℕ.+-assoc x y z) }

+-monoid : IsMonoid _+_ 0
+-monoid = record
  { isSemigroup = +-semigroup
  ; identity = (λ x → lift (ℕ.+-identityˡ x)) , (λ x → lift (ℕ.+-identityʳ x))
  }

+-group : IsGroup _+_ 0 (negative)
+-group = record { isMonoid = +-monoid ; inverse = inverseˡ , inverseʳ ; ⁻¹-cong = λ {x} {y} → neg-cong {x} {y} }

+-abelian : IsAbelianGroup _+_ 0 (negative)
+-abelian = record { isGroup = +-group ; comm = λ x y → lift (ℕ.+-comm x y) }

isRing : IsRing _+_ _*_ (negative) 0 1
isRing = record
  { +-isAbelianGroup = +-abelian
  ; *-cong = λ {x} {y} {u} {v} → *-cong {x} {y} {u} {v}
  ; *-assoc = λ x y z → lift (ℕ.*-assoc x y z)
  ; *-identity = (λ x → lift (ℕ.*-identityˡ x)) , (λ x → lift (ℕ.*-identityʳ x))
  ; distrib = (λ x y z → lift (ℕ.*-distribˡ-+ x y z)) , (λ x y z → lift (ℕ.*-distribʳ-+ x y z))
  }

isCommutativeRing : IsCommutativeRing _+_ _*_ (negative) 0 1
isCommutativeRing = record { isRing = isRing ; *-comm = λ x y → lift (ℕ.*-comm x y) }

commutativeRing : CommutativeRing _ _
commutativeRing = record
  { Carrier = ℕ
  ; _≈_ = _≈_
  ; _+_ = _+_
  ; _*_ = _*_
  ; -_ = negative
  ; 0# = 0
  ; 1# = 1
  ; isCommutativeRing = isCommutativeRing
  }

-- Representatives of the same residue may differ by a multiple of p.
modulus-shift : (x : ℕ) → x ≈ (p + x)
modulus-shift x = sym (trans (cong (normalize) (ℕ.+-comm p x))
  (DivMod.[m+n]%n≡m%n x p))

------------------------------------------------------------------------
-- Canonical representatives

-- A representative is canonical when it lies in [0, p).

normalize-correct : (x : ℕ) → normalize x ≈ x
normalize-correct = remainder-idem

normalize-bounded : (x : ℕ) → normalize x < p
normalize-bounded x = DivMod.m%n<n x p

canonical-fixed : (x : ℕ) → x < p → normalize x ≡ x
canonical-fixed x = DivMod.m<n⇒m%n≡m

-- Equal residues with canonical representatives are equal numbers.
canonical-unique : (x y : ℕ) → x < p → y < p → x ≈ y → x ≡ y
canonical-unique x y bx by equal =
  trans (sym (canonical-fixed x bx)) (trans equal (canonical-fixed y by))
