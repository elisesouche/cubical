module Cubical.Categories.Instances.SmallCategories where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Cubical.Categories.SmallCategory
open import Cubical.Categories.Functor

open Category

module _ (ℓ ℓ' : Level) where

  SmallCatCat : Category (ℓ-max (ℓ-suc ℓ) (ℓ-suc ℓ')) (ℓ-max ℓ ℓ')
  SmallCatCat .Category.ob = SmallCategory ℓ ℓ'
  SmallCatCat .Category.Hom[_,_] C D = Functor (C .fst) (D .fst)
  SmallCatCat .Category.id = Id
  SmallCatCat .Category._⋆_ F G = G ∘F F
  SmallCatCat .Category.⋆IdL _ = F-lUnit
  SmallCatCat .Category.⋆IdR _ = F-rUnit
  SmallCatCat .Category.⋆Assoc _ _ _ = F-assoc
  SmallCatCat .Category.isSetHom {C} {D} = isSetFunctor (D .snd)
