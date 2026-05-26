module Cubical.Categories.SmallCategory where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category

open Category

module _ (ℓ ℓ' : Level) where
  SmallCategory : Type (ℓ-max (ℓ-suc ℓ) (ℓ-suc ℓ'))
  SmallCategory = Σ[ C ∈ Category ℓ ℓ' ] isSet (C .ob)
