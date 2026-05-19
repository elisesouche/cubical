module Cubical.Categories.Instances.IterativePresheafElements where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.IterativeSets
open import Cubical.Categories.IterativePresheaf
open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.Sigma.Properties
open import Cubical.Functions.Embedding
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels


open Category
open Functor

module _ {ℓ ℓ' ℓV : Level} (C : Category ℓ ℓ') (F : Presheaf C ℓV) where

  ∫ob : Type (ℓ-max ℓ ℓV)
  ∫ob = Σ[ c ∈ C .ob ] (El⁰ (F ⟅ c ⟆))

  ∫Hom[_,_] : ∫ob → ∫ob → Type (ℓ-max ℓ' ℓV)
  ∫Hom[_,_] (c , x) (d , y) = Σ[ f ∈ C [ c , d ] ] (F ⟪ f ⟫) y ≡ x

  _∫⋆_ : {x y z : ∫ob} → ∫Hom[ x , y ] → ∫Hom[ y , z ] → ∫Hom[ x , z ]
  _∫⋆_ f g .fst = (f .fst) ⋆⟨ C ⟩ (g .fst)
  _∫⋆_ {_} {_} {z} (f , p) (g , q) .snd =
    funExt⁻ (F-seq F g f) (z .snd) ∙ (cong (F ⟪ f ⟫) q) ∙ p

  private
    ∫Hom≡ : {x y : ∫ob} {f g : ∫Hom[ x , y ]} → f .fst ≡ g .fst → f ≡ g
    ∫Hom≡ {x} {y} {f = (f , p)} {g = (g , q)} eq =
        ΣPathP (
        eq ,
        isProp→PathP
            (λ i → isSetEl⁰ (F ⟅ x .fst ⟆) _ _)
            p q)

  ∫ : Category _ _
  ∫ .ob = ∫ob
  ∫ .Hom[_,_] = ∫Hom[_,_]
  ∫ .id .fst = C .id
  ∫ .id {x} .snd = funExt⁻ (F-id F) (x .snd)
  ∫ ._⋆_ = _∫⋆_
  ∫ .⋆IdL {x} {y} f = ∫Hom≡ (C .⋆IdL (f .fst))
  ∫ .⋆IdR {x} {y} f = ∫Hom≡ (C .⋆IdR (f .fst))
  ∫ .⋆Assoc f g h = ∫Hom≡ (C .⋆Assoc (f .fst) (g .fst) (h .fst))
  ∫ .isSetHom {a} {b} = isSetΣSndProp (C .isSetHom) λ f → isSetEl⁰ (F ⟅ a .fst ⟆) _ _
