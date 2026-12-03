{-# OPTIONS --guardedness #-}

module Day1 where

open import Agda.Builtin.String using (String)
open import Data.Unit.Polymorphic.Base using (⊤)
open import IO using (IO; putStrLn)
open import Level using (0ℓ)

data Greeting : Set where
  hello : Greeting

greet : Greeting
greet = hello

name : Greeting -> String
name _ = "hello, Agda"

program : IO {0ℓ} ⊤
program = putStrLn (name greet)
