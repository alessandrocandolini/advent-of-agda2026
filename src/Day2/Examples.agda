{-# OPTIONS --safe #-}

module Day2.Examples where

open import Day2
open import Day2.Parser
open import Data.List.Base using ([]; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

-- Regression examples from test/Day2Spec.hs, checked by normalization.
distance-1 : distance red orange ≡ 1
distance-1 = refl
distance-2 : distance orange blue ≡ 3
distance-2 = refl
distance-3 : distance blue blue ≡ 6
distance-3 = refl
distance-4 : distance blue violet ≡ 1
distance-4 = refl
distance-5 : distance violet blue ≡ 5
distance-5 = refl
not-symmetric : distance orange violet ≢ distance violet orange
not-symmetric ()

p1 p2 p3 p4 p5 : Program
p1 = red ∷⁺ (orange ∷ yellow ∷ green ∷ blue ∷ violet ∷ [])
p2 = violet ∷⁺ (blue ∷ green ∷ yellow ∷ orange ∷ red ∷ [])
p3 = violet ∷⁺ (violet ∷ violet ∷ violet ∷ violet ∷ violet ∷ [])
p4 = red ∷⁺ (yellow ∷ blue ∷ red ∷ yellow ∷ blue ∷ [])
p5 = violet ∷⁺ (red ∷ violet ∷ blue ∷ violet ∷ green ∷ [])

parse-1 : parse "roygbv" ≡ just p1
parse-1 = refl
parse-2 : parse "vbgyor" ≡ just p2
parse-2 = refl
parse-3 : parse "vvvvvv" ≡ just p3
parse-3 = refl
parse-4 : parse "rybryb" ≡ just p4
parse-4 = refl
parse-5 : parse "vrvbvg" ≡ just p5
parse-5 = refl

total-1 : totalDistance red (toList p1) ≡ 11
total-1 = refl
total-2 : totalDistance red (toList p2) ≡ 30
total-2 = refl
total-3 : totalDistance red (toList p3) ≡ 35
total-3 = refl
walk-example : solve "obbvb" ≡ just (16 , 25)
walk-example = refl

rearrange-4 : optimalRearrange (toList p4) ≡
  red ∷ red ∷ blue ∷ blue ∷ yellow ∷ yellow ∷ []
rearrange-4 = refl
rearrange-5 : optimalRearrange (toList p5) ≡
  red ∷ violet ∷ violet ∷ violet ∷ blue ∷ green ∷ []
rearrange-5 = refl

solve-1 : solve "roygbv" ≡ just (11 , 31)
solve-1 = refl
solve-2 : solve "vbgyor" ≡ just (30 , 31)
solve-2 = refl
solve-3 : solve "vvvvvv" ≡ just (35 , 35)
solve-3 = refl

part2-4 : solve2 p4 ≡ 32
part2-4 = refl
part2-5 : solve2 p5 ≡ 33
part2-5 = refl
part2-6 : solve "groovyyoyo" ≡ just (37 , 55)
part2-6 = refl
part2-7 : solve "roygbvroygbvroygbv" ≡ just (23 , 103)
part2-7 = refl

reject-empty : parse "" ≡ nothing
reject-empty = refl
reject-invalid : parse "royx" ≡ nothing
reject-invalid = refl
reject-trailing-input : parse "roygbv " ≡ nothing
reject-trailing-input = refl
reject-newline : parse "r\n" ≡ nothing
reject-newline = refl

singleton : solve "o" ≡ just (1 , 1)
singleton = refl
all-red : solve "rrr" ≡ just (18 , 18)
all-red = refl
