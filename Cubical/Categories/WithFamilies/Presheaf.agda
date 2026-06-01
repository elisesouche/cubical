module Cubical.Categories.WithFamilies.Presheaf where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport
-- open import Cubical.Foundations.Function
-- open import Cubical.Foundations.GroupoidLaws

-- open import Cubical.Data.Unit
open import Cubical.Data.Sigma.Properties

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Limits.Terminal

open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Functors

import Cubical.Categories.Instances.Elements as Els
open Els.Contravariant

open import Cubical.Categories.WithFamilies.Base
open import Cubical.Categories.Instances.Tarski

open Functor

private
  variable ℓ ℓ' ℓ'' ℓ''' : Level

module Elem {ℓ ℓ' ℓ'' ℓV : Level} {C : Category ℓ ℓ'} {Univ : Universe ℓ'' ℓV} where
  open Category
  open Universe Univ

  module ElemBase (F : Functor (C ^op) (Universe.UCat Univ)) where

    ∫ob : Type (ℓ-max ℓ ℓV)
    ∫ob = Σ[ c ∈ C .ob ] (El (F ⟅ c ⟆))

    private
      ∫Hom[_,_] : ∫ob → ∫ob → Type (ℓ-max ℓ' ℓV)
      ∫Hom[_,_] (c , x) (d , y) = Σ[ f ∈ C [ d , c ] ] (F ⟪ f ⟫) x ≡ y

      _∫⋆_ : {x y z : ∫ob} → ∫Hom[ x , y ] → ∫Hom[ y , z ] → ∫Hom[ x , z ]
      _∫⋆_ f g .fst = (g .fst) ⋆⟨ C ⟩ (f .fst)
      _∫⋆_ {x} {y} {z} (f , p) (g , q) .snd =
        funExt⁻ (F-seq F f g) (x .snd) ∙ cong (F .F-hom g) p ∙ q

      ∫Hom≡ : {x y : ∫ob} {f g : ∫Hom[ x , y ]} → f .fst ≡ g .fst → f ≡ g
      ∫Hom≡ {x} {y} {f = (f , p)} {g = (g , q)} eq =
        ΣPathP (eq , (isProp→PathP (λ i → isSetEl (F-ob F (y .fst)) _ _) p q))

    ∫U : Category _ _
    ∫U .ob = ∫ob
    ∫U .Hom[_,_] = ∫Hom[_,_]
    ∫U .id .fst = C .id
    ∫U .id {x} .snd = funExt⁻ (F-id F) (x .snd)
    ∫U ._⋆_ = _∫⋆_
    ∫U .⋆IdL {x} {y} f = ∫Hom≡ (C .⋆IdR (f .fst))
    ∫U .⋆IdR {x} {y} f = ∫Hom≡ (C .⋆IdL (f .fst))
    ∫U .⋆Assoc f g h =
      ∫Hom≡ ((C ^op) .⋆Assoc (f .fst) (g .fst) (h .fst))
    ∫U .isSetHom {a} {b} =
      isSetΣSndProp (C .isSetHom) λ f → isSetEl (F-ob F (b .fst)) _ _

  open ElemBase

  module ElemProp where
    private
      Psh = Functor (C ^op) UCat
      PSH = FUNCTOR (C ^op) UCat

    ∫-hom : {Γ Δ : Psh} → NatTrans Δ Γ → Functor (∫U Δ) (∫U Γ)
    ∫-hom {Γ} {Δ} η .F-ob (I , x) = I , η . NatTrans.N-ob I x
    ∫-hom {Γ} {Δ} η .F-hom {I , x} {J , y} (f , p) = f , proof
      where
        proof : (Γ ⟪ f ⟫) (NatTrans.N-ob η I x) ≡ NatTrans.N-ob η J y
        proof =
              (Γ ⟪ f ⟫) (NatTrans.N-ob η I x)
            ≡⟨ funExt⁻ (sym (η .NatTrans.N-hom f)) x ⟩
              η .NatTrans.N-ob J (Δ .F-hom f x)
            ≡⟨ cong _ p ⟩
              η .NatTrans.N-ob J y
            ∎
    ∫-hom {Γ} {Δ} η .F-id = ΣPathP ( refl , isSetEl _ _ _ _ _)
    ∫-hom {Γ} {Δ} η .F-seq f g = ΣPathP ( refl , isSetEl _ _ _ _ _)

    -- TODO: generalize this style of proof of equality in Functor (∫U Δ) (∫U Γ)?
    ∫-id : {Γ : Psh} → ∫-hom (idTrans Γ) ≡ Id
    ∫-id {Γ} = Functor≡
      (λ _ → refl)
      (λ (f , p) → ΣPathP (refl , isSetEl _ _ _ _ _))

    ∫-seq : {Γ Δ Ε : Psh } {f : NatTrans Γ Δ} {g : NatTrans Δ Ε}
      → ∫-hom (f ⋆⟨ PSH ⟩ g) ≡ (∫-hom g) ∘F (∫-hom f)
    ∫-seq = Functor≡
      (λ _ → refl)
      λ (f , p) → ΣPathP (refl , isSetEl _ _ _ _ _)

open import Cubical.Categories.SmallCategory
open import Cubical.Categories.Instances.SmallCategories
open import Cubical.Categories.Functors.Op
module _ {ℓ ℓ' ℓ'' ℓV : Level} {C : SmallCategory ℓ ℓ'} {Univ : Universe ℓ'' ℓV} where
  open Universe Univ
  ∫-Functor : Functor (FUNCTOR (C .fst ^op) UCat) (SmallCatCat (ℓ-max ℓ ℓV) (ℓ-max ℓ' ℓV))
  ∫-Functor .F-ob F .fst = Elem.ElemBase.∫U F
  ∫-Functor .F-ob F .snd = isSetΣ (C .snd) λ x → isSetEl _
  ∫-Functor .F-hom = Elem.ElemProp.∫-hom
  ∫-Functor .F-id = Elem.ElemProp.∫-id
  ∫-Functor .F-seq _ _ = Elem.ElemProp.∫-seq

open Elem
open ElemBase
open ElemProp

module Internal
    (Univ : Universe ℓ ℓ')
    (C : Category ℓ'' ℓ''')
  where

  open Universe Univ

  PSH : Category (ℓ-max (ℓ-max (ℓ-max ℓ ℓ') ℓ'') ℓ''') (ℓ-max (ℓ-max ℓ' ℓ'') ℓ''')
  PSH = FUNCTOR (C ^op) UCat

  Psh = PSH .Category.ob

  PSH-TerminalObject : Psh
  PSH-TerminalObject .F-ob x = Unit
  PSH-TerminalObject .F-hom _ x = x
  PSH-TerminalObject .F-id = refl
  PSH-TerminalObject .F-seq _ _ = refl

  PSH-Terminal : Terminal PSH
  PSH-Terminal .fst = PSH-TerminalObject
  PSH-Terminal .snd _ .fst .NatTrans.N-ob _ _ = isContrUnit .fst
  PSH-Terminal .snd _ .fst .NatTrans.N-hom _ = refl
  PSH-Terminal .snd _ .snd η = makeNatTransPath (funExt (λ I → funExt λ x → isContrUnit .snd (η .NatTrans.N-ob I x)))


  -- morally, Ty = Cat[- , UCat] ∘ ∫, but we can't express that because Cat is a
  -- wild category.
  Ty : Functor (PSH ^op) (SET (ℓ-max (ℓ-max (ℓ-max ℓ ℓ') ℓ'') ℓ'''))
  Ty .F-ob Γ .fst = Functor (∫U Γ) UCat
  Ty .F-ob Γ .snd = isSetFunctor isSetU
  Ty .F-hom {Γ} {Δ} η σ = σ ∘F (∫-hom η)
  Ty .F-id {Γ} = funExt goal
    where
      goal : (σ : Functor (∫U Γ) UCat) → (σ ∘F ∫-hom (Category.id PSH) ≡ σ)
      goal σ =
          σ ∘F ∫-hom (Category.id PSH)
        ≡⟨ cong (λ F → σ ∘F F) ∫-id ⟩
          σ ∘F Id
        ≡⟨ F-lUnit ⟩
          σ
        ∎
  Ty .F-seq {Γ} {Δ} {Ε} f g = funExt goal
    where
      goal : (σ : Functor (∫U Γ) UCat) → σ ∘F ∫-hom (g ⋆⟨ PSH ⟩ f) ≡  (σ ∘F ∫-hom f) ∘F ∫-hom g
      goal σ =
           σ ∘F ∫-hom (g ⋆⟨ PSH ⟩ f)
        ≡⟨ cong (λ F → σ ∘F F) ∫-seq ⟩
          σ ∘F ((∫-hom f) ∘F (∫-hom g))
        ≡⟨ F-assoc ⟩
          (σ ∘F ∫-hom f) ∘F ∫-hom g
        ∎

  module _ (Γ : Psh) (σ : Ty .F-ob Γ .fst) where
    preTm : Type (ℓ-max ℓ' ℓ'')
    preTm = (I : C .Category.ob) (x : El (Γ ⟅ I ⟆)) → El (σ ⟅ I , x ⟆)
    isTm : preTm → Type (ℓ-max (ℓ-max ℓ' ℓ'') ℓ''')
    isTm M = {I J : C .Category.ob} {x : El (Γ ⟅ I ⟆)} {y : El (Γ ⟅ J ⟆)}
        → (u : (∫U Γ) [ (J , y) , (I , x) ])
        → σ .F-hom u (M J y) ≡ M I x
    Tm : Type (ℓ-max (ℓ-max ℓ' ℓ'') ℓ''')
    Tm = Σ preTm isTm
    isProp-isTm : (M : preTm) → isProp (isTm M)
    isProp-isTm M p1 p2 i {I} {J} {x} {y} u = isSetEl _ _ _ (p1 u) (p2 u) i
    isSetTm : isSet Tm
    isSetTm = isSetΣSndProp (isSetΠ λ I → isSetΠ λ x → isSetEl _) isProp-isTm

  -- TODO this is a functor between two categories where objects are either
  -- packed or unpacked Sig. packing Sig is a monad, liftEl is the
  -- functoriality:
  -- - on object Σ[a ∈ El A] El (B a) is El (Sig A B)
  -- - on morphisms= liftEl
  -- - pure = SigIso
  -- - (x : El (Sig A B) >>= (f : Σ[a ∈ El A] El (B a) → El (Sig C D)) = f ∘ inv SigIso
  liftEl : ∀ {A B C D} →
    ((Σ[ x ∈ El A ] El (B x)) → (Σ[ x ∈ El C ] El (D x)))
    → El (Sig A B) → El (Sig C D)
  liftEl f x = invEq (SigIso _ _) (f (SigIso _ _ .fst x))

  liftEl-id : ∀ {A B x} → liftEl {A} {B} {A} {B} (λ x → x) x ≡ x
  liftEl-id {A} {B} {x} = retEq (SigIso _ _) x

  liftEl-seq : ∀ {A B C D C' D'} f g {x} → liftEl {C} {D} {C'} {D'} f (liftEl g x) ≡ liftEl {A} {B} {C'} {D'} (λ x → f (g x)) x
  liftEl-seq f g {x} =
    cong (λ a → invEq (SigIso _ _) (f a)) (secEq (SigIso _ _) _)

  module SigIsoMonad where
    open import Cubical.Categories.Instances.FullSubcategory
    record IsSig (X : hSet ℓ') : Type (ℓ-max ℓ (ℓ-suc ℓ')) where
      field
        A : U
        B : El A → U
        eq : X .fst ≡ El (Sig A B)
    SigCategory : Category (ℓ-max ℓ (ℓ-suc ℓ')) ℓ'
    SigCategory = FullSubcategory (SET ℓ') IsSig

  _⋅_ : (Γ : Psh) → (σ : Ty .F-ob Γ .fst) → Psh
  (Γ ⋅ σ) .F-ob I = Sig (Γ .F-ob I) (λ x → σ .F-ob (I , x))
  (Γ ⋅ σ) .F-hom f = liftEl λ x →
    (Γ .F-hom f (x .fst)) , (σ .F-hom (f , refl) (x .snd))
  (Γ ⋅ σ) .F-id {I} = funExt λ x → {!!}
  (Γ ⋅ σ) .F-seq = {!!}

  -⋅--hom : ∀ {ty1 ty2} (f : (∫ Ty) [ ty1 , ty2 ]) → PSH [ (ty1 .fst) ⋅ (ty1 .snd)  , (ty2 .fst) ⋅ (ty2 .snd)]
  -⋅--hom {Γ , σ} {Δ , τ} (f , p) .NatTrans.N-ob I = liftEl λ x →
      f .NatTrans.N-ob I (x .fst)
    , subst El (funExt⁻ (cong F-ob (sym p)) (I , x .fst)) (x .snd)
  -⋅--hom {Γ , σ} {Δ , τ} (f , p) .NatTrans.N-hom sub = {!!}

  proj : ∀ Γ σ → NatTrans (Γ ⋅ σ) Γ
  proj Γ σ .NatTrans.N-ob I x = SigIso _ _ .fst x .fst
  proj Γ σ .NatTrans.N-hom {I} {J} f = funExt λ x →
    cong (λ a → a .fst)
      (secEq (SigIso _ _)
        ((Γ .F-hom f (SigIso _ _ .fst x .fst))
        , (σ .F-hom (f , refl) (SigIso _ _ .fst x .snd))))

  retractC : ∀ {ℓ ℓ'} {C : Category ℓ ℓ'} {x} {y} → (f : C [ x , y ]) → Type ℓ'
  retractC {ℓ} {ℓ'} {C} {x} {y} f = Σ[ inv ∈ C [ y , x ] ] inv ⋆⟨ C ⟩ f ≡ C .Category.id

  module _ where
    open NatTrans

    Tm' : ∀ Γ σ → Type (ℓ-max (ℓ-max ℓ' ℓ'') ℓ''')
    Tm' Γ σ = retractC {C = PSH} (proj Γ σ)
    isSetTm' : ∀ Γ σ → isSet (Tm' Γ σ)
    isSetTm' Γ σ = isSetΣSndProp (Category.isSetHom PSH) λ M → Category.isSetHom PSH _ _

    Tm≃Tm' : ∀ Γ σ → Tm' Γ σ ≃ Tm Γ σ

    getPreTm : ∀ {Γ} {σ} → Tm' Γ σ → ∀ I → El (Γ .F-ob I) → El ((Γ ⋅ σ) .F-ob I)
    getPreTm M = M .fst .N-ob

    TmPathP : ∀ {Γ} {σ} {M M' : Tm' Γ σ} → M .fst ≡ M' .fst → M ≡ M'
    TmPathP = Σ≡Prop λ pre → Category.isSetHom PSH _ _

    Tm≡ : ∀ {Γ} {σ} {M M' : Tm' Γ σ} → getPreTm M ≡ getPreTm M' → M ≡ M'
    Tm≡ eq = TmPathP (makeNatTransPath eq)

    Tm-ext : ∀ {Γ} {σ} {M M' : Tm' Γ σ} → (∀ I x → getPreTm M I x ≡ getPreTm M' I x) → M ≡ M'
    Tm-ext eq = Tm≡ (funExt λ I → funExt λ x → eq _ _)

    Tm-fst : ∀ {Γ} {σ} (M : Tm' Γ σ) I x → SigIso _ _ .fst (M .fst .N-ob I x) .fst ≡ x
    Tm-fst {Γ} {σ} M I x i =  M .snd i .N-ob I x

    SigIso-inj : ∀ {A} {B} {x y : El (Sig A B)} → SigIso _ _ .fst x ≡ SigIso _ _ .fst y → x ≡ y
    SigIso-inj {A} {B} {x} {y} p = isoFunInjective (equivToIso (SigIso _ _)) x y p
    SigPathP : ∀ {A} {B} {x y : El (Sig A B)} →
      let x' = SigIso _ _ .fst x
          y' = SigIso _ _ .fst y
      in
      (fst≡ : x' .fst ≡ y' .fst)
      → PathP (λ i → El (B (fst≡ i))) (x' .snd) (y' .snd)
      → x ≡ y
    SigPathP {A} {B} {x} {y} fst≡ snd≡ = SigIso-inj (ΣPathP (fst≡ , snd≡))

    Tm'-hom : ∀ {x} {y} (f : (∫ Ty) [ y , x ]) → Tm' (x .fst) (x .snd) → Tm' (y .fst) (y .snd)
    Tm'-hom {Γ , σ} {Δ , τ} (η , p) M .fst .NatTrans.N-ob I x =
      -- we can't use liftEl: if you do `call f x = f x` then do `call (λ x →
      -- BODY) a`, you don't have x = a in BODY. But here we need that.
      invEq (SigIso _ _) (x , subst El (q₁ ∙ q₂) (x' .snd))
      where
        Mx = M .fst .N-ob I (η .N-ob I x)
        x' = SigIso _ _ .fst Mx
        q₁ = cong (λ z → σ .F-ob (I , z)) (Tm-fst M I _)
        q₂ = funExt⁻ (cong F-ob p) (I , x)

    Tm'-hom {Γ , σ} {Δ , τ} (η , p) M .fst .NatTrans.N-hom {I} {J} f i x = SigPathP fst≡ snd≡ i
      where
        A : U
        A = Δ .F-ob J
        B : El A → U
        B v = τ .F-ob (J , v)
        uΔ : (∫U Δ) [ (I , x) , (J , Δ .F-hom f x) ]
        uΔ = f , refl
        -- `q₂` is the object-level component of the path of functors `p`.
        q₂I : (σ ∘F ∫-hom η) .F-ob (I , x) ≡ τ .F-ob (I , x)
        q₂I = funExt⁻ (cong F-ob p) (I , x)
        q₂J : (σ ∘F ∫-hom η) .F-ob (J , Δ .F-hom f x) ≡ τ .F-ob (J , Δ .F-hom f x)
        q₂J = funExt⁻ (cong F-ob p) (J , Δ .F-hom f x)
        -- Unpacked description of the two sides.
        leftΣ : Σ[ v ∈ El A ] El (B v)
        leftΣ = SigIso _ _ .fst (Tm'-hom {Γ , σ} {Δ , τ} (η , p) M .fst .NatTrans.N-ob J (Δ .F-hom f x))
        rightΣ : Σ[ v ∈ El A ] El (B v)
        rightΣ = SigIso _ _ .fst (((Δ ⋅ τ) .F-hom f) (Tm'-hom {Γ , σ} {Δ , τ} (η , p) M .fst .NatTrans.N-ob I x))
        fst≡ : leftΣ .fst ≡ rightΣ .fst
        fst≡ =
          leftΣ .fst                                  ≡⟨ cong fst (secEq (SigIso _ _) _) ⟩
          Δ .F-hom f x                                ≡⟨ cong (Δ .F-hom f) (sym (cong fst (secEq (SigIso _ _) _))) ⟩
          Δ .F-hom f (SigIso _ _ .fst
            (N-ob (Tm'-hom (η , p) M .fst) I x) .fst) ≡⟨ sym (cong fst (secEq (SigIso _ _) _)) ⟩
          rightΣ .fst                                 ∎
        snd≡ : PathP (λ i₁ → El (τ .F-ob (J , fst≡ i₁)))
                (SigIso A (λ x₁ → τ .F-ob (J , x₁)) .fst
                 (N-ob (Tm'-hom (η , p) M .fst) J (Δ .F-hom f x)) .snd)
                (SigIso A (λ x₁ → τ .F-ob (J , x₁)) .fst
                 ((Δ ⋅ τ) .F-hom f (N-ob (Tm'-hom (η , p) M .fst) I x)) .snd)
        snd≡ = Cubical.Foundations.Prelude.J
          (λ y eq → PathP (λ i → El (τ .F-ob (J , eq i)))
            (SigIso _ _ .fst (Tm'-hom (η , p) M .fst .N-ob J (Δ .F-hom f x)) .snd)
            (SigIso _ _ .fst {!(Δ ⋅ τ) .F-hom f !} .snd) )
          {!!}
          fst≡

    Tm'-hom {Γ , σ} {Δ , τ} (η , p) M .snd = makeNatTransPath (funExt λ I → funExt λ x →
      -- TODO isn't this the proof that proj is natural?
      cong fst (secEq (SigIso _ _) (x , _)))

    Tm'-hom-N-ob-β : ∀ {Γ σ Δ τ}
      (f@(η , p) : (∫ Ty) [ (Δ , τ) , (Γ , σ) ])
      (M : Tm' Γ σ)
      (I : C .Category.ob)
      (x : El (Δ ⟅ I ⟆)) →
      SigIso _ _ .fst (Tm'-hom f M .fst .NatTrans.N-ob I x)
      ≡
      let
        Mx  = M .fst .NatTrans.N-ob I (η .NatTrans.N-ob I x)
        x'  = SigIso _ _ .fst Mx
        q₁  = cong (λ z → σ .F-ob (I , z)) (Tm-fst M I (η .NatTrans.N-ob I x))
        q₂  = funExt⁻ (cong F-ob (p)) (I , x)
      in
      x , subst El (q₁ ∙ q₂) (x' .snd)
    Tm'-hom-N-ob-β _ _ _ _ = secEq (SigIso _ _) _

    Tm-id : ∀ {Γ} {σ} (M : Tm' Γ σ) I x →
        Tm'-hom ((∫ Ty) .Category.id) M .fst .N-ob I x
      ≡
        M .fst .N-ob I x
    Tm-id {Γ} {σ} M I x = SigIso-inj ((Tm'-hom-N-ob-β (Category.id (∫ Ty)) M I x) ∙ ΣPathP ((sym (Tm-fst M I x)) , real-goal))
      where
        -- morally this seems trivial... the left member has a `(N-ob
        -- (Category.id (∫ Ty) {Γ , σ}.fst) I x)` instead of an `x`. The rest is
        -- just substitutions to make that work.
        --
        -- But it is exactly the kind of horror I have struggled with in the
        -- past. I fear it won't actually be easy.
        real-goal : PathP (λ i → El (σ .F-ob (I , Tm-fst M I x (~ i))))
                     (subst El
                      (cong (λ z → σ .F-ob (I , z))
                       (Tm-fst M I (N-ob (Category.id (∫ Ty) {Γ , σ} .fst) I x))
                       ∙ funExt⁻ (cong (λ r → F-ob r) (Category.id (∫ Ty) {Γ , σ} .snd)) (I , x))
                      (SigIso (Γ .F-ob I) (λ x₁ → σ .F-ob (I , x₁)) .fst
                       (N-ob (M .fst) I (N-ob (Category.id (∫ Ty) {Γ , σ}.fst) I x)) .snd))
                     (SigIso (Γ .F-ob I) (λ z → σ .F-ob (I , z)) .fst
                      (N-ob (M .fst) I x) .snd)
        real-goal = {!!}

    Tm'-F : Functor (∫ Ty ^op) (SET {!!})
    Tm'-F .F-ob (Γ , σ) .fst = Tm' Γ σ
    Tm'-F .F-ob (Γ , σ) .snd = isSetTm' _ _
    Tm'-F .F-hom f = Tm'-hom f
    Tm'-F .F-id {Γ , σ} = funExt λ M → Tm-ext (Tm-id M)
    Tm'-F .F-seq = {!!}

  Cat-CwF : CwF PSH (ℓ-max (ℓ-max (ℓ-max ℓ ℓ') ℓ'') ℓ''') (ℓ-max (ℓ-max ℓ' ℓ'') ℓ''')
  Cat-CwF .CwF.emptyContext = PSH-Terminal
  Cat-CwF .CwF.tyPresheaf = Ty

  Cat-CwF .CwF.tmPresheaf .F-ob (Γ , σ) = (Tm Γ σ , isSetTm Γ σ)
  Cat-CwF .CwF.tmPresheaf .F-hom (f , p) (M , _) .fst I x =
    subst El (funExt⁻ (cong F-ob p) (I , x)) (M I (f .NatTrans.N-ob I x))
  Cat-CwF .CwF.tmPresheaf .F-hom {Γ , σ} {Δ , τ} (f , p) (M , isTmM) .snd {I} {J} {x} {y} (g , q) =
      τ .F-hom (g , q)
        (subst El
          (funExt⁻ (λ i → F-ob (p i)) (J , y))
          (M J (NatTrans.N-ob f J y)))
    ≡⟨ {!!} ⟩
      subst El
        (funExt⁻ (λ i → F-ob (p i)) (I , x))
        (M I (NatTrans.N-ob f I x))
    ∎
  Cat-CwF .CwF.tmPresheaf .F-id {Γ , σ} i (M , isTmM) .fst I x = (goal ∙ fabian) i
    where
      idcomp : σ ≡ funcComp σ (∫-hom (Category.id (∫ Ty) {Γ , σ} .fst))
      idcomp = sym (cong (λ a → σ ∘F a) ∫-id ∙ F-lUnit)
      fabian :
          subst El
            (funExt⁻ (λ _ → F-ob σ) (I , x))
            (M I x)
        ≡
          M I x
      ass : Category.id (∫ Ty) {Γ , σ} .snd ≡ sym idcomp
      ass = isSetFunctor isSetU (Ty .F-hom (Category.id (∫ Ty) {Γ , σ} .fst) σ) σ (Category.id (∫ Ty) .snd) (sym idcomp)
      fabian = substRefl {B = El} (M I x)
      fneq' :
          (funExt⁻ (λ i → F-ob (Category.id (∫ Ty) {Γ , σ} .snd i)) (I , x))
        ≡
          (funExt⁻ (λ i → F-ob (sym idcomp i)) (I , x))

      fneq' = cong (λ a → funExt⁻ (λ i → F-ob (a i)) (I , x)) ass
      filler : ∀ i → sym idcomp i ≡ σ
      filler i j = sym idcomp (i ∨ j)
      filler' : cong F-ob (sym idcomp) ≡ refl
      filler' = isSet→ isSetU (F-ob (funcComp σ (∫-hom (Category.id (∫ Ty) {Γ , σ} .fst)))) (F-ob σ) (cong (λ r → F-ob r) (sym idcomp)) refl
      fneq :
          (funExt⁻ (λ i → F-ob (sym idcomp i)) (I , x))
        ≡
          (funExt⁻ (λ _ → F-ob σ) (I , x))
      fneq = cong (λ a → funExt⁻ a (I , x)) filler'
      f = fneq' ∙ fneq
      goal :
          subst El
            (funExt⁻ (λ i₁ → F-ob (Category.id (∫ Ty) {Γ , σ} .snd i₁)) (I , x))
            (M I ((∫ Ty) .Category.id {Γ , σ} .fst .NatTrans.N-ob I x))
        ≡
          subst El
            (funExt⁻ (λ _ → F-ob σ) (I , x))
            (M I x)
      goal = cong (λ a → subst El a (M I x)) f
      -- goal =
      --     subst El
      --       (funExt⁻ (λ i₁ → F-ob (Category.id (∫ Ty) {Γ , σ} .snd i₁)) (I , x))
      --       (M I (NatTrans.N-ob ((∫ Ty) .Category.id {Γ , σ} .fst) I x))
      --   ≡⟨ refl ⟩
      --     subst El
      --       (funExt⁻ (λ i₁ → F-ob (Category.id (∫ Ty) {Γ , σ} .snd i₁)) (I , x))
      --       (M I x)
      --   -- ≡⟨ congP (λ i (path : σ ≡ idcomp i) → subst El
      --   --     (funExt⁻ (λ i₁ → F-ob (path i₁)) (I , x))
      --   --     (M I x)) {!(Ty .F-ob Γ .snd  σ σ {!(Category.id (∫ Ty) {Γ , σ} .snd)!} refl)!} ⟩
      --   ≡⟨ (congP
      --     (λ i (path : σ ≡ idcomp i) → subst El (funExt⁻ (λ i → path i .F-ob) (I , x)) (M I x))
      --     (isSet→SquareP ? ? ? ? ?)
      --   ) ⟩
      --     subst El
      --       (funExt⁻ (λ i₁ → F-ob (refl {x = σ} i₁)) (I , x))
      --       (M I x)
      --   ≡⟨ refl ⟩
      --     subst El
      --       (funExt⁻ (λ _ → F-ob σ) (I , x))
      --       (M I x)
      --   ≡⟨ substRefl {B = El} (M I x) ⟩
      --     M I x
      --   ∎
  Cat-CwF .CwF.tmPresheaf .F-id i (M , isTmM) .snd = {!!}
  Cat-CwF .CwF.tmPresheaf .F-seq = {!!}

  Cat-CwF .CwF.ctxExtFunctor .F-ob (Γ , σ) .F-ob I = Sig (Γ .F-ob I) (λ x → σ .F-ob (I , x))
  Cat-CwF .CwF.ctxExtFunctor .F-ob (Γ , σ) .F-hom {I} {J} f = liftEl λ x →
    (Γ .F-hom f (x .fst)) , (σ .F-hom (f , refl) (x .snd))
  Cat-CwF .CwF.ctxExtFunctor .F-ob (Γ , σ) .F-id {I} = funExt λ x →
      liftEl
        (λ x₁ →
           Γ .F-hom (Category.id C) (x₁ .fst) ,
           σ .F-hom (C .Category.id , refl) (x₁ .snd))
      x
    ≡⟨ {!!} ⟩
      liftEl
        (λ x₁ →
           (x₁ .fst) ,
           (x₁ .snd))
      x
    ≡⟨ liftEl-id ⟩
      x
    ∎
  Cat-CwF .CwF.ctxExtFunctor .F-ob (Γ , σ) .F-seq = {!!}
  Cat-CwF .CwF.ctxExtFunctor .F-hom {Γ , σ} {Δ , τ} (f , p) .NatTrans.N-ob I = liftEl λ x →
      f .NatTrans.N-ob I (x .fst)
    , subst El (funExt⁻ (cong F-ob (sym p)) (I , x .fst)) (x .snd)

  Cat-CwF .CwF.ctxExtFunctor .F-hom {Γ , σ} {Δ , τ} (η , p) .NatTrans.N-hom {I} {J} f = funExt λ x →
      (
        (liftEl (λ x₁ →
          Γ .F-hom f (x₁ .fst) ,
          σ .F-hom (f , (λ _ → F-hom Γ f (x₁ .fst))) (x₁ .snd)))
      ⋆⟨ UCat ⟩
        (liftEl (λ x₁ →
          NatTrans.N-ob η J (x₁ .fst) ,
          subst El (funExt⁻ (λ i → F-ob (p (~ i))) (J , x₁ .fst)) (x₁ .snd))))
      x
    ≡⟨ sym (liftEl-seq ((λ x₁ →
                            Γ .F-hom f (x₁ .fst) ,
                            σ .F-hom (f , (λ _ → F-hom Γ f (x₁ .fst))) (x₁ .snd))
                         {!!}) (λ x₁ →
          NatTrans.N-ob η J (x₁ .fst) ,
          subst El (funExt⁻ (λ i → F-ob (p (~ i))) (J , x₁ .fst)) (x₁ .snd))) ⟩
      (liftEl (λ x₁ →
        ((λ x₁ →
          Γ .F-hom f (x₁ .fst) ,
          σ .F-hom (f , (λ _ → F-hom Γ f (x₁ .fst))) (x₁ .snd))
        (
          NatTrans.N-ob η J (x₁ .fst) ,
          subst El (funExt⁻ (λ i → F-ob (p (~ i))) (J , x₁ .fst)) (x₁ .snd)))))
      x
    ≡⟨ {!!} ⟩
      (
        (liftEl (λ x₁ →
          NatTrans.N-ob η I (x₁ .fst) ,
          subst El (funExt⁻ (λ i → F-ob (p (~ i))) (I , x₁ .fst)) (x₁ .snd)))
      ⋆⟨ UCat ⟩
        (liftEl (λ x₁ →
          Δ .F-hom f (x₁ .fst) ,
          τ .F-hom (f , (λ _ → F-hom Δ f (x₁ .fst))) (x₁ .snd))))
      x
    ∎
  Cat-CwF .CwF.ctxExtFunctor .F-id = {!!}
  Cat-CwF .CwF.ctxExtFunctor .F-seq = {!!}

  Cat-CwF .CwF.ctxExtEquiv Γ Δ A = {!!}

  Cat-CwF .CwF.special-ty-rev-assoc-proof Γ Γ' Δ A σ τ M = {!!}

  Cat-CwF .CwF.ctxExtEquivNat = {!!}
