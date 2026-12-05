{-# OPTIONS --safe #-}

module Day2.Parser where

open import Day2
open import Data.Char.Base using (Char)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_)
open import Data.String.Base using (String) renaming (toList to characters)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

decode : Char → Maybe Colour
decode 'r' = just red
decode 'o' = just orange
decode 'y' = just yellow
decode 'g' = just green
decode 'b' = just blue
decode 'v' = just violet
decode _ = nothing

encode : Colour → Char
encode red = 'r'
encode orange = 'o'
encode yellow = 'y'
encode green = 'g'
encode blue = 'b'
encode violet = 'v'

decode-encode : ∀ c → decode (encode c) ≡ just c
decode-encode red = refl
decode-encode orange = refl
decode-encode yellow = refl
decode-encode green = refl
decode-encode blue = refl
decode-encode violet = refl

parseColours : List Char → Maybe (List Colour)
parseColours [] = just []
parseColours (c ∷ cs) with decode c | parseColours cs
... | just x | just xs = just (x ∷ xs)
... | _ | _ = nothing

renderColours : List Colour → List Char
renderColours [] = []
renderColours (x ∷ xs) = encode x ∷ renderColours xs

colours-roundtrip : ∀ xs → parseColours (renderColours xs) ≡ just xs
colours-roundtrip [] = refl
colours-roundtrip (x ∷ xs)
  rewrite decode-encode x | colours-roundtrip xs = refl

nonempty : List Colour → Maybe Program
nonempty [] = nothing
nonempty (x ∷ xs) = just (x ∷⁺ xs)

parseChars : List Char → Maybe Program
parseChars cs with parseColours cs
... | nothing = nothing
... | just xs = nonempty xs

-- Like the Haskell parser, consumes all characters and rejects whitespace,
-- invalid characters, and the empty program.
parse : String → Maybe Program
parse s = parseChars (characters s)

render : Program → List Char
render p = renderColours (toList p)

parse-render : ∀ p → parseChars (render p) ≡ just p
parse-render (x ∷⁺ xs) rewrite colours-roundtrip (x ∷ xs) = refl

empty-rejected : parseChars [] ≡ nothing
empty-rejected = refl

solve : String → Maybe (ℕ × ℕ)
solve s with parse s
... | nothing = nothing
... | just p = just (solve1 p , solve2Fast p)
