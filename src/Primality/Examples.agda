{-# OPTIONS --safe --cubical-compatible #-}
-- Proth certificates for three primes used in cryptography:
--   3329                  = 13·2⁸ + 1          (ML-KEM, FIPS 203)
--   8380417               = 1023·2¹³ + 1       (ML-DSA, FIPS 204)
--   18446744069414584321  = (2³² − 1)·2³² + 1  (the Goldilocks prime 2⁶⁴ − 2³² + 1)
-- Each certificate is a single modular power a^((N−1)/2) ≡ −1, computed by
-- binary powering and transferred to the ring power by binary-correct.
module Primality.Examples where

open import Data.Nat.Base using (ℕ; _*_; _^_)
open import Data.Nat.Properties using (<ᵇ⇒<)
open import Data.Unit.Base using (tt)
open import Data.Nat.Primality using (Prime)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Modular.Base using (modulus; normalize; negative)
import Modular.Ring
import Modular.Power
open import Primality.Proth using (proth)

-- From an evaluated binary power to the hypothesis of Proth's theorem.
-- The exponent m is only compared with c·2ˢ; aᵐ itself is never unfolded.
certificate : ∀ k a m → Modular.Power.binary k m a ≡ negative k 1 →
  Modular.Ring._≈_ k (Modular.Power._^_ k a m) (negative k 1)
certificate k a m computed =
  trans (sym (Modular.Power.binary-correct k m a)) (cong (normalize k) computed)

prime-3329 : Prime 3329
prime-3329 = proth 3327 3 13 7 refl (<ᵇ⇒< 13 256 tt) (certificate 3327 3 (13 * 2 ^ 7) refl)

prime-8380417 : Prime 8380417
prime-8380417 = proth 8380415 5 1023 12 refl (<ᵇ⇒< 1023 8192 tt) (certificate 8380415 5 (1023 * 2 ^ 12) refl)

goldilocks : Prime 18446744069414584321
goldilocks = proth 18446744069414584319 7 4294967295 31 refl
  (<ᵇ⇒< 4294967295 4294967296 tt)
  (certificate 18446744069414584319 7 (4294967295 * 2 ^ 31) refl)
