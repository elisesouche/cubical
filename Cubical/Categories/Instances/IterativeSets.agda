module Cubical.Categories.Instances.IterativeSets where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function
open import Cubical.Data.IterativeSets.Base
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation

open import Cubical.Data.Sigma.Base
open import Cubical.Data.Sigma.Properties

open Category

module _ (ℓV : Level) where

  VCat : Category (ℓ-suc ℓV) ℓV
  VCat .ob = V⁰ {ℓ = ℓV}
  VCat .Hom[_,_] x y = El⁰ x → El⁰ y
  VCat .id a = a
  VCat ._⋆_ f g x = g (f x)
  VCat .⋆IdL _ = refl
  VCat .⋆IdR _ = refl
  VCat .⋆Assoc _ _ _ = refl
  VCat .isSetHom {_} {y} = isSetΠ (λ _ → isSetEl⁰ y)
