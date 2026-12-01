{-# OPTIONS --safe --cubical-compatible #-}
-- Divisors of a prime power.
module Prime.PowerDivisors where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_)
import Data.Nat.Properties as N
open import Data.Nat.Divisibility
  using (_∣_; divides; quotient; m∣m*n; m∣n⇒n≡m*quotient; *-monoʳ-∣; 1∣_)
open import Data.Nat.Primality
  using (Prime; prime⇒nonZero; prime⇒irreducible; euclidsLemma)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst)

-- A divisor d of p^(n+1) is either p^(n+1) itself or divides p^n.
prime-power-divisor : ∀ p → Prime p → ∀ n {d} →
  d ∣ p ^ suc n → d ≡ p ^ suc n ⊎ d ∣ p ^ n
prime-power-divisor p pp zero {d} d∣p with
  prime⇒irreducible pp (subst (d ∣_) (N.^-identityʳ p) d∣p)
... | inj₁ refl = inj₂ (1∣ 1)
... | inj₂ refl = inj₁ (sym (N.^-identityʳ p))
prime-power-divisor p pp (suc n) {d} d∣power with
  euclidsLemma (quotient d∣power) d pp
    (subst (p ∣_) (_∣_.equality d∣power) (m∣m*n (p ^ suc n)))
... | inj₁ p∣a = inj₂ (divides (quotient p∣a)
  (N.*-cancelˡ-≡ _ _ p (trans (_∣_.equality d∣power)
    (trans (cong (_* d) (m∣n⇒n≡m*quotient p∣a))
      (N.*-assoc p (quotient p∣a) d)))))
  where instance _ = prime⇒nonZero pp
... | inj₂ p∣d = finish (prime-power-divisor p pp n e∣power)
  where
  instance _ = prime⇒nonZero pp
  a = quotient d∣power
  e = quotient p∣d
  d≡p*e = m∣n⇒n≡m*quotient p∣d

  e∣power : e ∣ p ^ suc n
  e∣power = divides a (N.*-cancelˡ-≡ _ _ p
    (trans (_∣_.equality d∣power)
      (trans (cong (a *_) d≡p*e)
        (trans (sym (N.*-assoc a p e))
          (trans (cong (_* e) (N.*-comm a p)) (N.*-assoc p a e))))))

  finish : e ≡ p ^ suc n ⊎ e ∣ p ^ n →
    d ≡ p ^ suc (suc n) ⊎ d ∣ p ^ suc n
  finish (inj₁ e≡power) = inj₁ (trans d≡p*e (cong (p *_) e≡power))
  finish (inj₂ e∣half) = inj₂ (subst (_∣ p ^ suc n) (sym d≡p*e)
    (*-monoʳ-∣ p e∣half))
