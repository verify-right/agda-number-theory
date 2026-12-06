{-# OPTIONS --safe --cubical-compatible #-}
-- Divisibility criterion for the period of a modular additive shift.
module Order.GCDPeriod where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _*_; _≤_; _<_; NonZero; ≢-nonZero)
import Data.Nat.Properties as N
open import Data.Nat.DivMod using (_/_; _%_; m*[n/m]≡n; ≡%-suc-injective; %-remove-+ʳ)
open import Data.Nat.GCD using (gcd; gcd[m,n]∣m; gcd[m,n]∣n; gcd[m,n]≢0)
open import Data.Nat.Coprimality using (coprime-/gcd; coprime-divisor)
import Data.Nat.Divisibility as D
open import Data.Nat.Divisibility using (_∣_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst₂)

-- A positive modulus makes its gcd with any shift nonzero.
module Modulus (n d : ℕ) (positive : 0 Data.Nat.Base.< n) where
  g = gcd n d
  instance
    g-nonzero : NonZero g
    g-nonzero = ≢-nonZero (gcd[m,n]≢0 n d (inj₁ (N.m<n⇒n≢0 positive)))

  reduced-modulus = n / g
  reduced-shift = d / g

  n-factor : g * reduced-modulus ≡ n
  n-factor = m*[n/m]≡n (gcd[m,n]∣m n d)
  d-factor : g * reduced-shift ≡ d
  d-factor = m*[n/m]≡n (gcd[m,n]∣n n d)

  -- A step count k returns the additive shift modulo n exactly when the
  -- reduced modulus divides k. This statement is independent of an orbit
  -- representation and will supply its minimal positive period.
  forward : ∀ k → n ∣ d * k → reduced-modulus ∣ k
  forward k n∣dk = coprime-divisor (coprime-/gcd n d)
    (D.*-cancelˡ-∣ g (subst₂ _∣_ (sym n-factor)
      (trans (cong (_* k) (sym d-factor)) (N.*-assoc g reduced-shift k)) n∣dk))

  backward : ∀ k → reduced-modulus ∣ k → n ∣ d * k
  backward k divides-k = subst₂ _∣_ n-factor
    (trans (sym (N.*-assoc g reduced-shift k)) (cong (_* k) d-factor))
    (D.*-monoʳ-∣ g (D.∣n⇒∣m*n reduced-shift divides-k))

  instance
    n-nonzero : NonZero n
    n-nonzero = ≢-nonZero (N.m<n⇒n≢0 positive)

  -- Cancel the starting point in a modular equality.
  cancel-start : ∀ x a b → (x + a) % n ≡ (x + b) % n → a % n ≡ b % n
  cancel-start zero a b eq = eq
  cancel-start (suc x) a b eq = cancel-start x a b (≡%-suc-injective eq)

  return-forward : ∀ x k → (x + d * k) % n ≡ x % n → reduced-modulus ∣ k
  return-forward x k eq = forward k (D.m%n≡0⇒n∣m (d * k) n
    (trans (cancel-start x (d * k) 0 (trans eq (cong (_% n) (sym (N.+-identityʳ x))))) (D.n∣m⇒m%n≡0 0 n (n D.∣0))))

  return-backward : ∀ x k → reduced-modulus ∣ k → (x + d * k) % n ≡ x % n
  return-backward x k divides-k = %-remove-+ʳ x (backward k divides-k)

  -- Two ordered visits coincide only if their index difference is a period.
  ordered-collision : ∀ x k l → k ≤ l →
    (x + d * l) % n ≡ (x + d * k) % n → reduced-modulus ∣ (l ∸ k)
  ordered-collision x k l k≤l eq = return-forward (x + d * k) (l ∸ k)
    (trans (cong (_% n) (trans (N.+-assoc x (d * k) (d * (l ∸ k)))
      (cong (x +_) (trans (sym (N.*-distribˡ-+ d k (l ∸ k)))
        (cong (d *_) (N.m+[n∸m]≡n k≤l)))))) eq)

  private
    small-multiple-zero : ∀ q → q < reduced-modulus → reduced-modulus ∣ q → q ≡ 0
    small-multiple-zero zero q<period divides-q = refl
    small-multiple-zero (suc q) q<period divides-q =
      ⊥-elim (N.<⇒≱ q<period (D.∣⇒≤ divides-q))

  -- The first reduced-modulus visits to a given orbit are distinct.
  visits-injective : ∀ x k l → k < reduced-modulus → l < reduced-modulus →
    (x + d * k) % n ≡ (x + d * l) % n → k ≡ l
  visits-injective x k l k<period l<period eq with N.≤-total k l
  ... | inj₁ k≤l = N.≤-antisym k≤l (N.m∸n≡0⇒m≤n
    (small-multiple-zero (l ∸ k) (N.≤-<-trans (N.m∸n≤m l k) l<period)
      (ordered-collision x k l k≤l (sym eq))))
  ... | inj₂ l≤k = N.≤-antisym (N.m∸n≡0⇒m≤n
    (small-multiple-zero (k ∸ l) (N.≤-<-trans (N.m∸n≤m k l) k<period)
      (ordered-collision x l k l≤k eq))) l≤k

  -- The reduced modulus is a period and divides every other period.
  period : n ∣ d * reduced-modulus
  period = backward reduced-modulus D.∣-refl

  minimal : ∀ k → 0 Data.Nat.Base.< k → n ∣ d * k → reduced-modulus Data.Nat.Base.≤ k
  minimal k k-positive n∣dk = D.∣⇒≤ {{Data.Nat.Base.>-nonZero k-positive}} (forward k n∣dk)

module Example where
  open import Data.Nat.Base using (s≤s; z≤n)
  module TwelveEight = Modulus 12 8 (s≤s z≤n)
  reduced : TwelveEight.reduced-modulus ≡ 3
  reduced = refl
  returns : 12 ∣ 8 * 3
  returns = TwelveEight.period
  returns-from-five : (5 + 8 * 3) % 12 ≡ 5 % 12
  returns-from-five = TwelveEight.return-backward 5 3 D.∣-refl
