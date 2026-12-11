module

public import E11Paper1.QuadraticUnitCechNerve

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

/-- Base change of a finite sheet presentation whose maps to Y are identities.
This helper is used for the double and the triple overlap, with the actual
coproduct universal properties supplied by their proved isomorphisms. -/
theorem finiteSheetPullback_isPullback {I : Type} [Finite I] {Y R Z : Scheme}
    (p : Z ⟶ Y) (s : I → (Y ⟶ R)) (hs : IsColimit (Cofan.mk R s))
    (r : R ⟶ Y) (hr : ∀ i, s i ≫ r = 𝟙 Y) :
    IsPullback (Sigma.desc fun _ : I => 𝟙 Z)
      (Sigma.desc fun i : I => p ≫ s i) p r := by
  have hu := FinitaryPreExtensive.isUniversal_finiteCoproducts hs
  convert hu.isPullback_of_isColimit_left (fun _ => 𝟙 Y) r p
    (fun _ => 𝟙 Z) (fun _ => p) (fun _ => IsPullback.of_horiz_isIso ⟨by simp⟩)
    (coproductIsCoproduct (fun _ : I => Z)) hr using 1 <;> try rfl
  all_goals
    apply Sigma.hom_ext
    intro i
    simp [Sigma.desc]

variable {B : Type} [CommRing B] (u : Bˣ)
  (K : Type) [CommRing K] (φ : E11EvenBaseAlgebra K →+* B)

def e11UnitSheetIso (b : Bool) :
    e11UnitTwistedExceptionalModel K φ u ≅ e11UnitTwistedExceptionalModel K φ u :=
  if b then e11UnitTwistedExceptionalDeckIso u K φ else Iso.refl _

theorem e11UnitSheetIso_comp (b c : Bool) :
    (e11UnitSheetIso u K φ b).hom ≫ (e11UnitSheetIso u K φ c).hom =
      (e11UnitSheetIso u K φ (b.xor c)).hom := by
  cases b <;> cases c <;>
    simp [e11UnitSheetIso, e11UnitTwistedExceptionalDeckIso,
      e11UnitTwistedExceptionalDeck_sq]

@[reassoc (attr := simp)]
theorem e11UnitSheetIso_over_cover (b : Bool) :
    (e11UnitSheetIso u K φ b).hom ≫ e11UnitTwistedExceptionalCoverProjection u K φ =
      e11UnitTwistedExceptionalCoverProjection u K φ ≫ quadraticUnitSheetAction u b := by
  cases b <;> simp [e11UnitSheetIso, quadraticUnitSheetAction,
    e11UnitTwistedExceptionalDeckIso, e11UnitTwistedExceptionalDeck_over_cover]

@[reassoc (attr := simp)]
theorem e11UnitSheetIso_over_twisted (b : Bool) :
    (e11UnitSheetIso u K φ b).hom ≫ e11UnitTwistedExceptionalMap K φ u =
      e11UnitTwistedExceptionalMap K φ u := by
  cases b <;> simp [e11UnitSheetIso, e11UnitTwistedExceptionalDeckIso,
    e11UnitTwistedExceptionalDeck_over_twisted]

abbrev E11CechSource := pullback (e11UnitTwistedExceptionalCoverProjection u K φ)
  (pullback.fst (quadraticUnitCoverMap u) (quadraticUnitCoverMap u))

abbrev E11CechTarget := pullback (e11UnitTwistedExceptionalCoverProjection u K φ)
  (pullback.snd (quadraticUnitCoverMap u) (quadraticUnitCoverMap u))

variable [Invertible (2 : B)]

def e11CechSourceIso :
    (∐ fun _ : Bool => e11UnitTwistedExceptionalModel K φ u) ≅ E11CechSource u K φ :=
  (finiteSheetPullback_isPullback (e11UnitTwistedExceptionalCoverProjection u K φ)
    (quadraticUnitCechSheet u) (quadraticUnitCechDoubleIsColimit u)
    (pullback.fst _ _) (quadraticUnitCechSheet_fst u)).isoPullback

def e11CechSourceSheet (b : Bool) :
    e11UnitTwistedExceptionalModel K φ u ⟶ E11CechSource u K φ :=
  Sigma.ι (fun _ : Bool => e11UnitTwistedExceptionalModel K φ u) b ≫
    (e11CechSourceIso u K φ).hom

@[reassoc (attr := simp)]
theorem e11CechSourceSheet_fst (b : Bool) :
    e11CechSourceSheet u K φ b ≫ pullback.fst _ _ = 𝟙 _ := by
  simp [e11CechSourceSheet, e11CechSourceIso, IsPullback.isoPullback_hom_fst]

@[reassoc (attr := simp)]
theorem e11CechSourceSheet_snd (b : Bool) :
    e11CechSourceSheet u K φ b ≫ pullback.snd _ _ =
      e11UnitTwistedExceptionalCoverProjection u K φ ≫ quadraticUnitCechSheet u b := by
  simp [e11CechSourceSheet, e11CechSourceIso, IsPullback.isoPullback_hom_snd]

theorem e11CechSource_hom_ext {W : Scheme} (f g : E11CechSource u K φ ⟶ W)
    (h : ∀ b, e11CechSourceSheet u K φ b ≫ f = e11CechSourceSheet u K φ b ≫ g) : f = g := by
  apply (cancel_epi (e11CechSourceIso u K φ).hom).mp
  apply Sigma.hom_ext
  intro b
  simpa only [e11CechSourceSheet, Category.assoc] using h b

/-- Transport from the first to the second point of the actual cover relation. -/
def e11CechAction : E11CechSource u K φ ⟶ e11UnitTwistedExceptionalModel K φ u :=
  (e11CechSourceIso u K φ).inv ≫ Sigma.desc (fun b => (e11UnitSheetIso u K φ b).hom)

@[reassoc (attr := simp)]
theorem e11CechSourceSheet_action (b : Bool) :
    e11CechSourceSheet u K φ b ≫ e11CechAction u K φ = (e11UnitSheetIso u K φ b).hom := by
  simp [e11CechSourceSheet, e11CechAction]

@[reassoc (attr := simp)]
theorem e11CechAction_over_cover :
    e11CechAction u K φ ≫ e11UnitTwistedExceptionalCoverProjection u K φ =
      pullback.snd _ _ ≫ pullback.snd _ _ := by
  apply e11CechSource_hom_ext u K φ
  intro b
  simp

@[reassoc (attr := simp)]
theorem e11CechAction_over_twisted :
    e11CechAction u K φ ≫ e11UnitTwistedExceptionalMap K φ u =
      pullback.fst _ _ ≫ e11UnitTwistedExceptionalMap K φ u := by
  apply e11CechSource_hom_ext u K φ
  intro b
  simp

theorem e11CechTarget_isPullback :
    IsPullback (Sigma.desc fun b => (e11UnitSheetIso u K φ b).hom)
      (Sigma.desc fun b => e11UnitTwistedExceptionalCoverProjection u K φ ≫
        quadraticUnitCechSheet u b)
      (e11UnitTwistedExceptionalCoverProjection u K φ)
      (pullback.snd (quadraticUnitCoverMap u) (quadraticUnitCoverMap u)) := by
  have hu := FinitaryPreExtensive.isUniversal_finiteCoproducts
    (quadraticUnitCechDoubleIsColimit u)
  have hb (b : Bool) : IsPullback (e11UnitSheetIso u K φ b).hom
      (e11UnitTwistedExceptionalCoverProjection u K φ)
      (e11UnitTwistedExceptionalCoverProjection u K φ) (quadraticUnitSheetAction u b) := by
    have : IsIso (quadraticUnitSheetAction u b) := by
      cases b <;> dsimp [quadraticUnitSheetAction] <;> infer_instance
    exact IsPullback.of_horiz_isIso ⟨e11UnitSheetIso_over_cover u K φ b⟩
  convert hu.isPullback_of_isColimit_left (quadraticUnitSheetAction u) (pullback.snd _ _)
    (e11UnitTwistedExceptionalCoverProjection u K φ)
    (fun b => (e11UnitSheetIso u K φ b).hom)
    (fun _ => e11UnitTwistedExceptionalCoverProjection u K φ) hb
    (coproductIsCoproduct (fun _ : Bool => e11UnitTwistedExceptionalModel K φ u))
    (quadraticUnitCechSheet_snd u) using 1 <;> try rfl
  all_goals
    apply Sigma.hom_ext
    intro i
    simp [Sigma.desc]

def e11CechTargetIso :
    (∐ fun _ : Bool => e11UnitTwistedExceptionalModel K φ u) ≅ E11CechTarget u K φ :=
  (e11CechTarget_isPullback u K φ).isoPullback

/-- An actual isomorphism between the two pullbacks of the specialized model.
Its cocycle will be checked on the actual triple overlap below. -/
def e11CechDescentIso : E11CechSource u K φ ≅ E11CechTarget u K φ :=
  (e11CechSourceIso u K φ).symm ≪≫ e11CechTargetIso u K φ

@[reassoc (attr := simp)]
theorem e11CechDescentIso_fst :
    (e11CechDescentIso u K φ).hom ≫ pullback.fst _ _ = e11CechAction u K φ := by
  simp [e11CechDescentIso, e11CechTargetIso, e11CechAction,
    IsPullback.isoPullback_hom_fst]

@[reassoc (attr := simp)]
theorem e11CechDescentIso_snd :
    (e11CechDescentIso u K φ).hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  apply e11CechSource_hom_ext u K φ
  intro b
  simp [e11CechDescentIso, e11CechSourceSheet, e11CechTargetIso,
    IsPullback.isoPullback_hom_snd]
  simpa only [e11CechSourceSheet, Category.assoc] using
    (e11CechSourceSheet_snd u K φ b).symm

abbrev E11CechTripleSource :=
  pullback (e11UnitTwistedExceptionalCoverProjection u K φ)
    (pullback.fst
      (pullback.snd (quadraticUnitCoverMap u) (quadraticUnitCoverMap u))
      (pullback.fst (quadraticUnitCoverMap u) (quadraticUnitCoverMap u)) ≫
        pullback.fst (quadraticUnitCoverMap u) (quadraticUnitCoverMap u))

def e11CechTripleSourceIso :
    (∐ fun _ : Bool × Bool => e11UnitTwistedExceptionalModel K φ u) ≅
      E11CechTripleSource u K φ := by
  have hc : IsColimit (Cofan.mk _ (fun p : Bool × Bool => quadraticUnitCechTripleSheet u p.1 p.2)) :=
    IsColimit.ofIsoColimit (coproductIsCoproduct _) <|
      Cofan.ext (quadraticUnitCechTripleIso u) (fun _ => rfl)
  exact (finiteSheetPullback_isPullback (e11UnitTwistedExceptionalCoverProjection u K φ)
    _ hc _ (fun _ => by simp)).isoPullback

def e11CechTripleSourceSheet (b c : Bool) :
    e11UnitTwistedExceptionalModel K φ u ⟶ E11CechTripleSource u K φ :=
  Sigma.ι (fun _ : Bool × Bool => e11UnitTwistedExceptionalModel K φ u) (b, c) ≫
    (e11CechTripleSourceIso u K φ).hom

@[reassoc (attr := simp)]
theorem e11CechTripleSourceSheet_fst (b c : Bool) :
    e11CechTripleSourceSheet u K φ b c ≫ pullback.fst _ _ = 𝟙 _ := by
  simp [e11CechTripleSourceSheet, e11CechTripleSourceIso, IsPullback.isoPullback_hom_fst]

@[reassoc (attr := simp)]
theorem e11CechTripleSourceSheet_snd (b c : Bool) :
    e11CechTripleSourceSheet u K φ b c ≫ pullback.snd _ _ =
      e11UnitTwistedExceptionalCoverProjection u K φ ≫ quadraticUnitCechTripleSheet u b c := by
  simp [e11CechTripleSourceSheet, e11CechTripleSourceIso, IsPullback.isoPullback_hom_snd]

/-- The first leg of transport, using the first pair of the triple. -/
def e11CechFirstPair : E11CechTripleSource u K φ ⟶ E11CechSource u K φ :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _) (by
    simpa only [Category.assoc] using
      (pullback.condition (f := e11UnitTwistedExceptionalCoverProjection u K φ)
        (g := pullback.fst _ _ ≫ pullback.fst _ _)))

/-- Direct transport from the first to the third point. -/
def e11CechOuterPair : E11CechTripleSource u K φ ⟶ E11CechSource u K φ :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ quadraticUnitCechCompose u) (by
    rw [Category.assoc, quadraticUnitCechCompose_fst]
    exact pullback.condition)

/-- The second leg starts at the already transported model point. -/
def e11CechSecondPair : E11CechTripleSource u K φ ⟶ E11CechSource u K φ :=
  pullback.lift (e11CechFirstPair u K φ ≫ e11CechAction u K φ)
    (pullback.snd _ _ ≫ pullback.snd _ _) (by
      simp only [Category.assoc, e11CechAction_over_cover]
      simp only [e11CechFirstPair, pullback.lift_snd_assoc, Category.assoc]
      rw [pullback.condition])

@[reassoc (attr := simp)]
theorem e11CechTripleSourceSheet_firstPair (b c : Bool) :
    e11CechTripleSourceSheet u K φ b c ≫ e11CechFirstPair u K φ =
      e11CechSourceSheet u K φ b := by
  apply pullback.hom_ext <;> simp [e11CechFirstPair]

@[reassoc (attr := simp)]
theorem e11CechTripleSourceSheet_outerPair (b c : Bool) :
    e11CechTripleSourceSheet u K φ b c ≫ e11CechOuterPair u K φ =
      e11CechSourceSheet u K φ (b.xor c) := by
  apply pullback.hom_ext <;> simp [e11CechOuterPair]

@[reassoc (attr := simp)]
theorem e11CechTripleSourceSheet_secondPair (b c : Bool) :
    e11CechTripleSourceSheet u K φ b c ≫ e11CechSecondPair u K φ =
      (e11UnitSheetIso u K φ b).hom ≫ e11CechSourceSheet u K φ c := by
  apply pullback.hom_ext <;> simp [e11CechSecondPair]

/-- Cech cocycle on the actual triple pullback, after pulling back the model.
This is an equality of scheme morphisms, not only four Boolean identities. -/
theorem e11CechAction_cocycle :
    e11CechSecondPair u K φ ≫ e11CechAction u K φ =
      e11CechOuterPair u K φ ≫ e11CechAction u K φ := by
  apply (cancel_epi (e11CechTripleSourceIso u K φ).hom).mp
  apply Sigma.hom_ext
  intro bc
  change e11CechTripleSourceSheet u K φ bc.1 bc.2 ≫
      (e11CechSecondPair u K φ ≫ e11CechAction u K φ) =
    e11CechTripleSourceSheet u K φ bc.1 bc.2 ≫
      (e11CechOuterPair u K φ ≫ e11CechAction u K φ)
  simp [e11UnitSheetIso_comp]

abbrev E11CechTripleTarget :=
  pullback (e11UnitTwistedExceptionalCoverProjection u K φ)
    (pullback.snd
      (pullback.snd (quadraticUnitCoverMap u) (quadraticUnitCoverMap u))
      (pullback.fst (quadraticUnitCoverMap u) (quadraticUnitCoverMap u)) ≫
        pullback.snd (quadraticUnitCoverMap u) (quadraticUnitCoverMap u))

/-- Two successive transports, retaining the triple-overlap coordinate. -/
def e11CechCompositeTransport : E11CechTripleSource u K φ ⟶ E11CechTripleTarget u K φ :=
  pullback.lift (e11CechSecondPair u K φ ≫ e11CechAction u K φ) (pullback.snd _ _) (by
    simp [e11CechSecondPair])

/-- Direct transport, with the same triple-overlap coordinate. -/
def e11CechDirectTransport : E11CechTripleSource u K φ ⟶ E11CechTripleTarget u K φ :=
  pullback.lift (e11CechOuterPair u K φ ≫ e11CechAction u K φ) (pullback.snd _ _) (by
    simp [e11CechOuterPair])

/-- Full equality over the triple overlap, including the structural map.
The two morphisms expand the successive and direct base-changed transports. -/
theorem e11CechDescentIso_cocycle :
    e11CechCompositeTransport u K φ = e11CechDirectTransport u K φ := by
  apply pullback.hom_ext
  · simpa [e11CechCompositeTransport, e11CechDirectTransport] using e11CechAction_cocycle u K φ
  · simp [e11CechCompositeTransport, e11CechDirectTransport]

theorem e11CechDescentIso_over_twisted :
    (e11CechDescentIso u K φ).hom ≫ pullback.fst _ _ ≫ e11UnitTwistedExceptionalMap K φ u =
      pullback.fst _ _ ≫ e11UnitTwistedExceptionalMap K φ u := by
  simp

/-- The identity sheet is exactly the diagonal of the cover relation. -/
theorem quadraticUnitCechSheet_false_eq_diagonal :
    quadraticUnitCechSheet u false = pullback.lift (𝟙 _) (𝟙 _) (by simp) := by
  apply pullback.hom_ext <;> simp [quadraticUnitSheetAction]

/-- Pulling transport back along the actual diagonal gives the identity. -/
theorem e11CechAction_unit :
    pullback.lift (𝟙 (e11UnitTwistedExceptionalModel K φ u))
      (e11UnitTwistedExceptionalCoverProjection u K φ ≫
        pullback.lift (𝟙 _) (𝟙 _) (by simp)) (by simp) ≫ e11CechAction u K φ = 𝟙 _ := by
  have h : pullback.lift (𝟙 (e11UnitTwistedExceptionalModel K φ u))
      (e11UnitTwistedExceptionalCoverProjection u K φ ≫
        pullback.lift (𝟙 _) (𝟙 _) (by simp)) (by simp) = e11CechSourceSheet u K φ false := by
    apply pullback.hom_ext <;>
      simp [quadraticUnitCechSheet_false_eq_diagonal]
  rw [h, e11CechSourceSheet_action]
  rfl

end
end E11Paper1
