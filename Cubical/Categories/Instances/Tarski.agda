module Cubical.Categories.Instances.Tarski where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv

open import Cubical.Categories.Category
open import Cubical.Categories.Limits.Terminal

private
  variable ℓ ℓ' ℓ'' ℓ''' : Level

record Universe (ℓ ℓ' : Level) : Type (ℓ-max (ℓ-suc ℓ) (ℓ-suc ℓ')) where
  field
    U : Type ℓ
    isSetU : isSet U
    El : U → Type ℓ'
    isSetEl : (a : U) → isSet (El a)
    Unit : U
    isContrUnit : isContr (El Unit)
    Sig : (a : U) → (El a → U) → U
    SigIso : (a : U) (b : El a → U) → El (Sig a b) ≃ (Σ[ x ∈ El a ] El (b x))
  UCat : Category ℓ ℓ'
  UCat .Category.ob = U
  UCat .Category.Hom[_,_] x y = El x → El y
  UCat .Category.id x = x
  UCat .Category._⋆_ f g x = g (f x)
  UCat .Category.⋆IdL _ = refl
  UCat .Category.⋆IdR _ = refl
  UCat .Category.⋆Assoc _ _ _ = refl
  UCat .Category.isSetHom = isSet→ (isSetEl _)

  UTerm : Terminal UCat
  UTerm .fst = Unit
  UTerm .snd Γ .fst _ = isContrUnit .fst
  UTerm .snd Γ .snd σ = funExt λ x → isContrUnit .snd (σ x)
