module Cubical.Categories.WithFamilies.FromTarski where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Functions.Embedding

open import Cubical.Data.Unit
open import Cubical.Data.Sigma.Properties

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Limits.Terminal

open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.Unit
open import Cubical.Data.IterativeSets.Empty
open import Cubical.Data.IterativeSets.Sigma
open import Cubical.Categories.IterativePresheaf
open import Cubical.Categories.Instances.IterativePresheafElements

open import Cubical.Categories.Instances.Sets

import Cubical.Categories.Instances.Elements as Els
open Els.Contravariant

open import Cubical.Categories.WithFamilies.Base

private
  variable ℓ ℓ' ℓ'' ℓ''' : Level

open Functor

record Tarski {ℓ ℓ' ℓ'' : Level} : Type (ℓ-max (ℓ-max (ℓ-suc ℓ) (ℓ-suc ℓ')) (ℓ-suc ℓ'')) where
  no-eta-equality
  open Category
  field
    U : Category ℓ ℓ'
    El : Functor U (SET ℓ'')
  El-ob : U .ob → Type ℓ''
  El-ob x = El .F-ob x .fst
  field
    isSetU : isSet (U .ob)
    UnitU : Terminal U
    Sig : (a : U .ob) → (El-ob a → U .ob) → U .ob
    SigIso : (a : U .ob) (b : El-ob a → U .ob) → (El .F-ob (Sig a b) .fst) ≃ (Σ[ x ∈ El-ob a ] El .F-ob (b x) .fst)

module FromTarski {ℓ ℓ' : Level} (Universe : Tarski {ℓ = ℓ} {ℓ' = ℓ'}) where
  open Tarski Universe
  ob = U .Category.ob

  U-CwF : CwF U ℓ ℓ
  U-CwF .CwF.emptyContext = UnitU

  U-CwF .CwF.tyPresheaf .F-ob x .fst = El-ob x → ob
  U-CwF .CwF.tyPresheaf .F-ob x .snd = isSet→ isSetU
  U-CwF .CwF.tyPresheaf .F-hom f a v = a (El .F-hom f v)
  U-CwF .CwF.tyPresheaf .F-id = funExt λ a → funExt λ v → cong a (funExt⁻ (El .F-id) v)
  U-CwF .CwF.tyPresheaf .F-seq f g = funExt λ a → funExt λ v → cong a (funExt⁻ (El .F-seq _ _) v)

  U-CwF .CwF.tmPresheaf .F-ob (Γ , σ) .fst = (x : El-ob Γ) → El-ob (σ x)
  U-CwF .CwF.tmPresheaf .F-ob (Γ , σ) .snd = isSetΠ (λ x → El .F-ob (σ x) .snd)
  U-CwF .CwF.tmPresheaf .F-hom {Γ , A} {Σ , B} (f , p) x y = subst El-ob (funExt⁻ p y) (x (El .F-hom f y))
  U-CwF .CwF.tmPresheaf .F-id = funExt λ x → funExt λ y → fromPathP (cong x (funExt⁻ (El .F-id) y))
  U-CwF .CwF.tmPresheaf .F-seq {Γ , σ} (f , p) (g , q) = funExt λ x → funExt λ y →
    {!!}
    -- {!let
    --   funEq :
    --     (funExt⁻ (seq' (∫ U-CwF .CwF.tyPresheaf) (g , q) (f , p) .snd) y) ≡
    --   !}
    -- ∙
    -- substComposite El-ob (funExt⁻ p (El .F-hom g y)) (funExt⁻ q y) (x (El .F-hom f (El .F-hom g y)))


  U-CwF .CwF.ctxExtFunctor .F-ob (Γ , σ) = Sig Γ σ
  U-CwF .CwF.ctxExtFunctor .F-hom {Γ , A} {Δ , B} (f , p) = {!!}
    where
      _ : {!!}
      _ = {!invEq (SigIso Δ B)!}
  U-CwF .CwF.ctxExtFunctor .F-id = {!!}
  U-CwF .CwF.ctxExtFunctor .F-seq = {!!}
  U-CwF .CwF.ctxExtEquiv = {!!}

  U-CwF .CwF.special-ty-rev-assoc-proof = {!!}

  U-CwF .CwF.ctxExtEquivNat = {!!}

module PresheafCwF {ℓ ℓ' ℓV : Level} (C : Category ℓ ℓ') (isSetC : isSet (C .Category.ob)) where
  T : Tarski
  T .Tarski.U = PresheafCategory C ℓV
  T .Tarski.El .F-ob Γ .fst = ∫ob C Γ
  T .Tarski.El .F-ob Γ .snd = isSetΣ isSetC λ x → isSetEl⁰ (Γ .F-ob x)
  T .Tarski.El .F-hom η (c , x) = c , η .NatTrans.N-ob c x
  T .Tarski.El .F-id = refl
  T .Tarski.El .F-seq f g = refl
  T .Tarski.isSetU = isSetFunctor isSetV⁰
  T .Tarski.UnitU .fst .F-ob x = unit⁰
  T .Tarski.UnitU .fst .F-hom f _tt = _tt
  T .Tarski.UnitU .fst .F-id = refl
  T .Tarski.UnitU .fst .F-seq f g = refl
  T .Tarski.UnitU .snd y .fst .NatTrans.N-ob _ _ = tt*
  T .Tarski.UnitU .snd y .fst .NatTrans.N-hom f = refl
  T .Tarski.UnitU .snd y .snd η = refl
  -- TODO
  T .Tarski.Sig Γ σ .F-ob x = Σ⁰ (Γ .F-ob x) (λ y → σ (x , y) .F-ob x)
  T .Tarski.Sig Γ σ .F-hom {I} {J} u x =  {!x'!}
    -- transport
    --   (sym (El⁰Σ⁰IsΣ {x = Γ .F-ob b} {y = λ y → (σ (b , y) .F-ob b)}))
    --   (Γ .F-hom f (x' .fst) , σ (b , Γ .F-hom f (x' .fst)) .F-hom f {!x' .snd!})
    where
      x' : Σ (El⁰ (Γ .F-ob I)) (λ y → El⁰ (σ (I , y) .F-ob I))
      x' = transport (El⁰Σ⁰IsΣ {x = Γ .F-ob I} {y = λ y → (σ (I , y) .F-ob I)}) x
  T .Tarski.Sig Γ σ .F-id = {!!}
  T .Tarski.Sig Γ σ .F-seq = {!!}
  T .Tarski.SigIso Γ σ .fst (c , x)= {!!}
  T .Tarski.SigIso Γ σ .snd = {!!}


  -- TODO there seems to be a level mismatch but idk where it comes from
  -- module A = FromTarski T
  --
