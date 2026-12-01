{-# OPTIONS --safe --cubical-compatible #-}
-- Arithmetic modulo p on natural-number representatives.
--
-- The modulus is written p = k + 2, so every modulus is at least 2. This
-- makes p nonzero by construction and keeps 0 and 1 distinct residues.
module Modular.Base where

open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ; _+_; _∸_; _%_; _≡ᵇ_)

modulus : ℕ → ℕ
modulus k = 2 + k

-- The canonical representative of x: its remainder in [0, p).
normalize : ℕ → ℕ → ℕ
normalize k x = x % modulus k

-- A representative of −x. It equals p when x ≡ 0, which is still ≡ 0 mod p.
negative : ℕ → ℕ → ℕ
negative k x = modulus k ∸ normalize k x

-- Decides whether x and y have the same residue.
same : ℕ → ℕ → ℕ → Bool
same k x y = normalize k x ≡ᵇ normalize k y
