{-# OPTIONS --safe #-}

module Day2 where

open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _∸_; _⊓_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties
open import Data.Product using (_×_; _,_)
open import Data.Unit using (tt)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (True; toWitness; _→?_)
open import Relation.Binary.PropositionalEquality as Eq
  using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst)
open import Data.List.Relation.Binary.Permutation.Propositional as Perm
  using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (↭-length)

data Colour : Set where
  red orange yellow green blue violet : Colour

-- Coordinates relative to the starting waypoint. Red means the NEXT red.
rank : Colour → ℕ
rank red = 6
rank orange = 1
rank yellow = 2
rank green = 3
rank blue = 4
rank violet = 5

-- The coordinate encoding is injective, so equality of ranks really is
-- equality of colours (used by the operational FirstHit specification).
colourAt : ℕ → Colour
colourAt 1 = orange
colourAt 2 = yellow
colourAt 3 = green
colourAt 4 = blue
colourAt 5 = violet
colourAt _ = red

colourAt-rank : ∀ c → colourAt (rank c) ≡ c
colourAt-rank red = refl
colourAt-rank orange = refl
colourAt-rank yellow = refl
colourAt-rank green = refl
colourAt-rank blue = refl
colourAt-rank violet = refl

rank-injective : ∀ {a b} → rank a ≡ rank b → a ≡ b
rank-injective {a} {b} p =
  trans (sym (colourAt-rank a)) (trans (cong colourAt p) (colourAt-rank b))

next : Colour → Colour
next red = orange
next orange = yellow
next yellow = green
next green = blue
next blue = violet
next violet = red

distance : Colour → Colour → ℕ
distance a b with rank a <? rank b
... | yes _ = rank b ∸ rank a
... | no  _ = (6 + rank b) ∸ rank a

-- Exhaustive, constructive decision over the SIX colours, not a test over
-- bounded programs. The theorems about programs below use induction.
allColours? : (P : Colour → Set) → ((c : Colour) → Dec (P c)) →
              Dec ((c : Colour) → P c)
allColours? P decide with decide red | decide orange | decide yellow |
                         decide green | decide blue | decide violet
... | yes r | yes o | yes y | yes g | yes b | yes v =
  yes λ { red → r; orange → o; yellow → y; green → g; blue → b; violet → v }
... | no p | _ | _ | _ | _ | _ = no λ f → p (f red)
... | _ | no p | _ | _ | _ | _ = no λ f → p (f orange)
... | _ | _ | no p | _ | _ | _ = no λ f → p (f yellow)
... | _ | _ | _ | no p | _ | _ = no λ f → p (f green)
... | _ | _ | _ | _ | no p | _ = no λ f → p (f blue)
... | _ | _ | _ | _ | _ | no p = no λ f → p (f violet)

pairs? : (P : Colour → Colour → Set) →
         ((a b : Colour) → Dec (P a b)) → Dec ((a b : Colour) → P a b)
pairs? P decide = allColours? _ λ a → allColours? (P a) (decide a)

rank≤6 : ∀ c → rank c ≤ 6
rank≤6 = toWitness {a? = allColours? _ (λ c → rank c ≤? 6)} tt

distance-positive : ∀ a b → 1 ≤ distance a b
distance-positive = toWitness {a? = pairs? _ (λ a b → 1 ≤? distance a b)} tt

distance≤6 : ∀ a b → distance a b ≤ 6
distance≤6 = toWitness {a? = pairs? _ (λ a b → distance a b ≤? 6)} tt

edge-bound : ∀ a b → rank a + distance a b ≤ 6 + rank b
edge-bound = toWitness
  {a? = pairs? _ (λ a b → (rank a + distance a b) ≤? (6 + rank b))} tt

descending-edge : ∀ a b → rank b ≤ rank a →
                  rank a + distance a b ≡ 6 + rank b
descending-edge = toWitness
  {a? = pairs? _ (λ a b → (rank b ≤? rank a) →?
                        ((rank a + distance a b) ≟ (6 + rank b)))} tt

same-colour : ∀ c → distance c c ≡ 6
same-colour = toWitness {a? = allColours? _ (λ c → distance c c ≟ 6)} tt

-- An independent operational specification: take one step at a time,
-- stopping at the FIRST waypoint with the requested colour.
data FirstHit (a b : Colour) : ℕ → Set where
  hit  : rank (next a) ≡ rank b → FirstHit a b 1
  pass : ∀ {n} → rank (next a) ≢ rank b →
         FirstHit (next a) b (suc n) → FirstHit a b (suc (suc n))

firstHit? : ∀ a b n → Dec (FirstHit a b n)
firstHit? a b zero = no λ ()
firstHit? a b (suc zero) with rank (next a) ≟ rank b
... | yes p = yes (hit p)
... | no p = no λ { (hit q) → p q }
firstHit? a b (suc (suc n)) with rank (next a) ≟ rank b
... | yes p = no λ { (pass q _) → q p }
... | no p with firstHit? (next a) b (suc n)
...   | yes q = yes (pass p q)
...   | no q = no λ { (pass _ r) → q r }

distance-first-hit : ∀ a b → FirstHit a b (distance a b)
distance-first-hit =
  toWitness {a? = pairs? _ (λ a b → firstHit? a b (distance a b))} tt

totalDistance : Colour → List Colour → ℕ
totalDistance a [] = 0
totalDistance a (b ∷ bs) = distance a b + totalDistance b bs

-- A six-step budget per instruction, and the smallest relative coordinate.
-- The empty minimum is 6; the core deliberately handles empty lists too.
budget : List Colour → ℕ
budget xs = length xs * 6

minimum : List Colour → ℕ
minimum [] = 6
minimum (c ∷ cs) = rank c ⊓ minimum cs

minimum≤6 : ∀ xs → minimum xs ≤ 6
minimum≤6 [] = ≤-refl
minimum≤6 (c ∷ cs) = ≤-trans (m⊓n≤m (rank c) (minimum cs)) (rank≤6 c)

total≤budget : ∀ a xs → totalDistance a xs ≤ budget xs
total≤budget a [] = z≤n
total≤budget a (b ∷ bs) = +-mono-≤ (distance≤6 a b) (total≤budget b bs)

length≤total : ∀ a xs → length xs ≤ totalDistance a xs
length≤total a [] = z≤n
length≤total a (b ∷ bs) = +-mono-≤ (distance-positive a b) (length≤total b bs)

-- Key invariant. Unlike an optimality claim, this holds for EVERY ordering
-- and EVERY starting colour. Taking a = red yields the sharp upper bound.
upper-bound : ∀ a xs →
  rank a + totalDistance a xs ≤ budget xs + (rank a ⊓ minimum xs)
upper-bound a []
  rewrite +-identityʳ (rank a) | m≤n⇒m⊓n≡m (rank≤6 a) = ≤-refl
upper-bound a (b ∷ bs) =
  subst (rank a + totalDistance a (b ∷ bs) ≤_) (sym (+-distribˡ-⊓ (budget (b ∷ bs)) (rank a)
                                (rank b ⊓ minimum bs)))
    (⊓-glb first second)
  where
  open ≤-Reasoning
  first : rank a + totalDistance a (b ∷ bs) ≤ budget (b ∷ bs) + rank a
  first = begin
    rank a + totalDistance a (b ∷ bs)
      ≤⟨ +-monoʳ-≤ (rank a) (total≤budget a (b ∷ bs)) ⟩
    rank a + budget (b ∷ bs)
      ≡⟨ +-comm (rank a) (budget (b ∷ bs)) ⟩
    budget (b ∷ bs) + rank a ∎
  second : rank a + totalDistance a (b ∷ bs) ≤
           budget (b ∷ bs) + (rank b ⊓ minimum bs)
  second = begin
    rank a + (distance a b + totalDistance b bs)
      ≡⟨ sym (+-assoc (rank a) (distance a b) (totalDistance b bs)) ⟩
    (rank a + distance a b) + totalDistance b bs
      ≤⟨ +-monoˡ-≤ (totalDistance b bs) (edge-bound a b) ⟩
    (6 + rank b) + totalDistance b bs
      ≡⟨ +-assoc 6 (rank b) (totalDistance b bs) ⟩
    6 + (rank b + totalDistance b bs)
      ≤⟨ +-monoʳ-≤ 6 (upper-bound b bs) ⟩
    6 + (budget bs + (rank b ⊓ minimum bs))
      ≡⟨ sym (+-assoc 6 (budget bs) (rank b ⊓ minimum bs)) ⟩
    budget (b ∷ bs) + (rank b ⊓ minimum bs) ∎

data DescendingFrom (a : Colour) : List Colour → Set where
  done : DescendingFrom a []
  step : ∀ {b bs} → rank b ≤ rank a →
         DescendingFrom b bs → DescendingFrom a (b ∷ bs)

-- A descending program attains that same bound exactly.
attains-bound : ∀ a xs → DescendingFrom a xs →
  rank a + totalDistance a xs ≡ budget xs + (rank a ⊓ minimum xs)
attains-bound a [] done
  rewrite +-identityʳ (rank a) | m≤n⇒m⊓n≡m (rank≤6 a) = refl
attains-bound a (b ∷ bs) (step b≤a descending) = begin
  rank a + (distance a b + totalDistance b bs)
    ≡⟨ sym (+-assoc (rank a) (distance a b) (totalDistance b bs)) ⟩
  (rank a + distance a b) + totalDistance b bs
    ≡⟨ cong (_+ totalDistance b bs) (descending-edge a b b≤a) ⟩
  (6 + rank b) + totalDistance b bs
    ≡⟨ +-assoc 6 (rank b) (totalDistance b bs) ⟩
  6 + (rank b + totalDistance b bs)
    ≡⟨ cong (6 +_) (attains-bound b bs descending) ⟩
  6 + (budget bs + (rank b ⊓ minimum bs))
    ≡⟨ sym (+-assoc 6 (budget bs) (rank b ⊓ minimum bs)) ⟩
  budget (b ∷ bs) + (rank b ⊓ minimum bs)
    ≡⟨ cong (budget (b ∷ bs) +_)
         (sym (m≥n⇒m⊓n≡n (≤-trans (m⊓n≤m (rank b) (minimum bs)) b≤a))) ⟩
  budget (b ∷ bs) + (rank a ⊓ minimum (b ∷ bs)) ∎
  where open Eq.≡-Reasoning

-- Small transparent sorting algorithm, chosen to keep its proof readable.
insert : Colour → List Colour → List Colour
insert x [] = x ∷ []
insert x (y ∷ ys) with rank y ≤? rank x
... | yes _ = x ∷ y ∷ ys
... | no  _ = y ∷ insert x ys

optimalRearrange : List Colour → List Colour
optimalRearrange [] = []
optimalRearrange (x ∷ xs) = insert x (optimalRearrange xs)

insert-descending : ∀ {a} x xs → rank x ≤ rank a →
  DescendingFrom a xs → DescendingFrom a (insert x xs)
insert-descending x [] x≤a done = step x≤a done
insert-descending x (y ∷ ys) x≤a (step y≤a tail) with rank y ≤? rank x
... | yes y≤x = step x≤a (step y≤x tail)
... | no y≰x = step y≤a (insert-descending x ys (≰⇒≥ y≰x) tail)

sort-descending : ∀ xs → DescendingFrom red (optimalRearrange xs)
sort-descending [] = done
sort-descending (x ∷ xs) =
  insert-descending x (optimalRearrange xs) (rank≤6 x) (sort-descending xs)

insert-permutation : ∀ x xs → insert x xs ↭ (x ∷ xs)
insert-permutation x [] = Perm.refl
insert-permutation x (y ∷ ys) with rank y ≤? rank x
... | yes _ = Perm.refl
... | no  _ = Perm.trans (Perm.prep y (insert-permutation x ys))
                        (Perm.swap y x Perm.refl)

sort-permutation : ∀ xs → optimalRearrange xs ↭ xs
sort-permutation [] = Perm.refl
sort-permutation (x ∷ xs) =
  Perm.trans (insert-permutation x (optimalRearrange xs))
             (Perm.prep x (sort-permutation xs))

minimum-swap : ∀ a b m → a ⊓ (b ⊓ m) ≡ b ⊓ (a ⊓ m)
minimum-swap a b m = trans (sym (⊓-assoc a b m))
  (trans (cong (_⊓ m) (⊓-comm a b)) (⊓-assoc b a m))

permutation-minimum : ∀ {xs ys} → xs ↭ ys → minimum xs ≡ minimum ys
permutation-minimum Perm.refl = refl
permutation-minimum (Perm.prep x p) = cong (rank x ⊓_) (permutation-minimum p)
permutation-minimum (Perm.swap {xs = xs} x y p) =
  trans (minimum-swap (rank x) (rank y) (minimum xs))
        (cong (λ m → rank y ⊓ (rank x ⊓ m)) (permutation-minimum p))
permutation-minimum (Perm.trans p q) =
  trans (permutation-minimum p) (permutation-minimum q)

permutation-bound : ∀ {xs ys} → xs ↭ ys →
  budget xs + (6 ⊓ minimum xs) ≡ budget ys + (6 ⊓ minimum ys)
permutation-bound p =
  cong₂ (λ n m → n * 6 + (6 ⊓ m)) (↭-length p) (permutation-minimum p)

-- The actual optimality theorem quantifies over ALL permutations,
-- including arbitrarily long programs and repeated instructions.
maximal : ∀ xs ys → ys ↭ xs →
  totalDistance red ys ≤ totalDistance red (optimalRearrange xs)
maximal xs ys permutation = +-cancelˡ-≤ 6 _ _ (begin
  6 + totalDistance red ys
    ≤⟨ upper-bound red ys ⟩
  budget ys + (6 ⊓ minimum ys)
    ≡⟨ permutation-bound permutation ⟩
  budget xs + (6 ⊓ minimum xs)
    ≡⟨ sym (permutation-bound (sort-permutation xs)) ⟩
  budget (optimalRearrange xs) + (6 ⊓ minimum (optimalRearrange xs))
    ≡⟨ sym (attains-bound red (optimalRearrange xs) (sort-descending xs)) ⟩
  6 + totalDistance red (optimalRearrange xs) ∎)
  where open ≤-Reasoning

record Optimal (input : List Colour) : Set where
  field
    instructions : List Colour
    preserves-instructions : instructions ↭ input
    globally-maximal : ∀ candidate → candidate ↭ input →
                      totalDistance red candidate ≤ totalDistance red instructions

optimise : (xs : List Colour) → Optimal xs
optimise xs = record
  { instructions = optimalRearrange xs
  ; preserves-instructions = sort-permutation xs
  ; globally-maximal = maximal xs
  }

-- The public puzzle input cannot be empty.
record Program : Set where
  constructor _∷⁺_
  field
    head : Colour
    tail : List Colour

toList : Program → List Colour
toList (x ∷⁺ xs) = x ∷ xs

solve1 solve2 : Program → ℕ
solve1 p = totalDistance red (toList p)
solve2 p = totalDistance red (optimalRearrange (toList p))

-- For n > 0, the exact maximum is 6 * (n - 1) + minimum input.
-- Stating it without truncated subtraction makes the boundary explicit.
closed-form : ∀ x xs → solve2 (x ∷⁺ xs) ≡ length xs * 6 + minimum (x ∷ xs)
closed-form x xs = +-cancelˡ-≡ 6 _ _ (begin
  6 + solve2 (x ∷⁺ xs)
    ≡⟨ attains-bound red (optimalRearrange (x ∷ xs)) (sort-descending (x ∷ xs)) ⟩
  budget (optimalRearrange (x ∷ xs)) + (6 ⊓ minimum (optimalRearrange (x ∷ xs)))
    ≡⟨ permutation-bound (sort-permutation (x ∷ xs)) ⟩
  (6 + budget xs) + (6 ⊓ minimum (x ∷ xs))
    ≡⟨ cong ((6 + budget xs) +_) (m≥n⇒m⊓n≡n (minimum≤6 (x ∷ xs))) ⟩
  (6 + budget xs) + minimum (x ∷ xs)
    ≡⟨ +-assoc 6 (budget xs) (minimum (x ∷ xs)) ⟩
  6 + (budget xs + minimum (x ∷ xs)) ∎)
  where open Eq.≡-Reasoning

-- Linear-time answer, justified by equality to the certified rearrangement.
solve2Fast : Program → ℕ
solve2Fast (x ∷⁺ xs) = length xs * 6 + minimum (x ∷ xs)

solve2Fast-correct : ∀ p → solve2Fast p ≡ solve2 p
solve2Fast-correct (x ∷⁺ xs) = sym (closed-form x xs)

-- Sorting is a normal form: sorting twice changes nothing.
insert-front : ∀ x xs → DescendingFrom x xs → insert x xs ≡ x ∷ xs
insert-front x [] done = refl
insert-front x (y ∷ ys) (step y≤x _) with rank y ≤? rank x
... | yes _ = refl
... | no y≰x = ⊥-elim (y≰x y≤x)

sort-fixed : ∀ a xs → DescendingFrom a xs → optimalRearrange xs ≡ xs
sort-fixed a [] done = refl
sort-fixed a (x ∷ xs) (step _ descending)
  rewrite sort-fixed x xs descending = insert-front x xs descending

sort-idempotent : ∀ xs →
  optimalRearrange (optimalRearrange xs) ≡ optimalRearrange xs
sort-idempotent xs = sort-fixed red (optimalRearrange xs) (sort-descending xs)

sort-length : ∀ xs → length (optimalRearrange xs) ≡ length xs
sort-length xs = ↭-length (sort-permutation xs)

-- No other first-hit execution can assign a different distance.
first-hit-unique : ∀ {a b m n} → FirstHit a b m → FirstHit a b n → m ≡ n
first-hit-unique (hit p) (hit q) = refl
first-hit-unique (hit p) (pass q _) = ⊥-elim (q p)
first-hit-unique (pass p _) (hit q) = ⊥-elim (p q)
first-hit-unique (pass _ p) (pass _ q) = cong suc (first-hit-unique p q)

-- Permutation preserves each multiplicity, not merely length or membership.
occurs : Colour → Colour → ℕ
occurs target c with rank target ≟ rank c
... | yes _ = 1
... | no  _ = 0

count : Colour → List Colour → ℕ
count target [] = 0
count target (c ∷ cs) = occurs target c + count target cs

sum-swap : ∀ a b m → a + (b + m) ≡ b + (a + m)
sum-swap a b m = trans (sym (+-assoc a b m))
  (trans (cong (_+ m) (+-comm a b)) (+-assoc b a m))

permutation-count : ∀ c {xs ys} → xs ↭ ys → count c xs ≡ count c ys
permutation-count c Perm.refl = refl
permutation-count c (Perm.prep x p) = cong (occurs c x +_) (permutation-count c p)
permutation-count c (Perm.swap {xs = xs} x y p) =
  trans (sum-swap (occurs c x) (occurs c y) (count c xs))
        (cong (λ m → occurs c y + (occurs c x + m)) (permutation-count c p))
permutation-count c (Perm.trans p q) =
  trans (permutation-count c p) (permutation-count c q)

sort-count : ∀ c xs → count c (optimalRearrange xs) ≡ count c xs
sort-count c xs = permutation-count c (sort-permutation xs)
