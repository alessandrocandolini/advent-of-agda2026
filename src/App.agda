{-# OPTIONS --guardedness #-}

module App where

open import Data.List.Base using (List; []; _∷_)
open import Data.String.Base using (String; _++_)
open import Data.Unit.Polymorphic.Base using (⊤)
open import IO using (IO; _>>=_)
open import Level using (0ℓ)
open import System.Environment using (getArgs)
open import System.Exit using (die)
import Day1

dispatch : List String → IO {0ℓ} ⊤
dispatch ("-d" ∷ "1" ∷ []) = Day1.program
dispatch ("-d" ∷ day ∷ []) = die ("Day not implemented: " ++ day)
dispatch _ = die "Usage: advent-of-agda2026 -d DAY (available: 1)"

program : IO {0ℓ} ⊤
program = getArgs >>= dispatch
