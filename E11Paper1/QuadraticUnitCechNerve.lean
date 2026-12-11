module

public import E11Paper1.QuadraticUnitDoubleOverlap
public import E11Paper1.E11SpecializedDeckInvolution

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

/-- The Boolean-indexed coproduct, with false the first sheet. -/
def twoSheetCoproductIso (Y : Scheme) : (∐ fun _ : Bool => Y) ≅ Y ⨿ Y where
  hom := Sigma.desc fun b => if b then coprod.inr else coprod.inl
  inv := coprod.desc (Sigma.ι (fun _ : Bool => Y) false)
    (Sigma.ι (fun _ : Bool => Y) true)
  hom_inv_id := by
    apply Sigma.hom_ext
    intro b
    cases b <;> simp
  inv_hom_id := by
    apply coprod.hom_ext <;> simp

variable {B : Type} [CommRing B] (u : Bˣ) [Invertible (2 : B)]

/-- Two copies of the cover map isomorphically onto its actual self-pullback. -/
def quadraticUnitCechDoubleIso :
    (∐ fun _ : Bool => Spec (CommRingCat.of (QuadraticUnitCover u))) ≅
      pullback (quadraticUnitCoverMap u) (quadraticUnitCoverMap u) :=
  twoSheetCoproductIso _ ≪≫ asIso (coprodSpec (QuadraticUnitCover u) (QuadraticUnitCover u)) ≪≫
    (quadraticUnitDoubleOverlapIso u).symm

def quadraticUnitCechSheet (b : Bool) :
    Spec (CommRingCat.of (QuadraticUnitCover u)) ⟶
      pullback (quadraticUnitCoverMap u) (quadraticUnitCoverMap u) :=
  Sigma.ι (fun _ : Bool => Spec (CommRingCat.of (QuadraticUnitCover u))) b ≫
    (quadraticUnitCechDoubleIso u).hom

def quadraticUnitSheetAction (b : Bool) :
    Spec (CommRingCat.of (QuadraticUnitCover u)) ⟶
      Spec (CommRingCat.of (QuadraticUnitCover u)) :=
  if b then (quadraticUnitDeckIso u).hom else 𝟙 _

@[reassoc (attr := simp)]
theorem quadraticUnitCechSheet_fst (b : Bool) :
    quadraticUnitCechSheet u b ≫ pullback.fst _ _ = 𝟙 _ := by
  cases b <;>
    simp only [quadraticUnitCechSheet, quadraticUnitCechDoubleIso, twoSheetCoproductIso,
      Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc, Sigma.ι_desc_assoc,
      Bool.false_eq_true, ↓reduceIte, quadraticUnitDoubleOverlapIso_inv_fst,
      coprodSpec_inl_assoc, coprodSpec_inr_assoc] <;>
    rw [← Spec.map_comp, ← Spec.map_id] <;> rfl

@[reassoc (attr := simp)]
theorem quadraticUnitCechSheet_snd (b : Bool) :
    quadraticUnitCechSheet u b ≫ pullback.snd _ _ = quadraticUnitSheetAction u b := by
  cases b <;>
    simp only [quadraticUnitCechSheet, quadraticUnitCechDoubleIso, twoSheetCoproductIso,
      Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc, Sigma.ι_desc_assoc,
      Bool.false_eq_true, ↓reduceIte, quadraticUnitDoubleOverlapIso_inv_snd,
      coprodSpec_inl_assoc, coprodSpec_inr_assoc, quadraticUnitSheetAction,
      quadraticUnitDeckIso] <;>
    rw [← Spec.map_comp]
  · rw [← Spec.map_id]
    rfl
  · rfl

omit [Invertible (2 : B)] in
theorem quadraticUnitDeckIso_sq :
    (quadraticUnitDeckIso u).hom ≫ (quadraticUnitDeckIso u).hom = 𝟙 _ := by
  change Spec.map (CommRingCat.ofHom (quadraticUnitDeckEquiv u).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (quadraticUnitDeckEquiv u).toRingHom) = _
  rw [← Spec.map_comp, ← Spec.map_id, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact quadraticUnitDeckEquiv_involutive u

omit [Invertible (2 : B)] in
theorem quadraticUnitSheetAction_comp (b c : Bool) :
    quadraticUnitSheetAction u b ≫ quadraticUnitSheetAction u c =
      quadraticUnitSheetAction u (b.xor c) := by
  cases b <;> cases c <;>
    simp [quadraticUnitSheetAction, quadraticUnitDeckIso_sq]

def quadraticUnitCechDoubleIsColimit :
    IsColimit (Cofan.mk _ (quadraticUnitCechSheet u)) :=
  IsColimit.ofIsoColimit (coproductIsCoproduct _) <|
    Cofan.ext (quadraticUnitCechDoubleIso u) (fun _ => rfl)

/-- Composable pairs in the actual Cech relation. -/
abbrev QuadraticUnitCechTriple :=
  pullback
    (pullback.snd (quadraticUnitCoverMap u) (quadraticUnitCoverMap u))
    (pullback.fst (quadraticUnitCoverMap u) (quadraticUnitCoverMap u))

/-- The four-sheet presentation is a pullback square, not only a list of
four formal sign cases. Its second pair starts at the intermediate point. -/
theorem quadraticUnitCechTriple_isPullback :
    IsPullback
      (Sigma.desc fun p : Bool × Bool => quadraticUnitCechSheet u p.1)
      (Sigma.desc fun p : Bool × Bool =>
        quadraticUnitSheetAction u p.1 ≫ quadraticUnitCechSheet u p.2)
      (pullback.snd (quadraticUnitCoverMap u) (quadraticUnitCoverMap u))
      (pullback.fst (quadraticUnitCoverMap u) (quadraticUnitCoverMap u)) := by
  have hu := FinitaryPreExtensive.isUniversal_finiteCoproducts
    (quadraticUnitCechDoubleIsColimit u)
  have h := IsUniversalColimit.isPullback_prod_of_isColimit hu hu
    (quadraticUnitSheetAction u) (fun _ : Bool => 𝟙 _)
    (pullback.snd (quadraticUnitCoverMap u) (quadraticUnitCoverMap u))
    (pullback.fst (quadraticUnitCoverMap u) (quadraticUnitCoverMap u))
    (P := fun _ : Bool × Bool => Spec (CommRingCat.of (QuadraticUnitCover u)))
    (q₁ := fun _ _ => 𝟙 _) (q₂ := fun b _ => quadraticUnitSheetAction u b)
    (fun b _ => IsPullback.of_horiz_isIso ⟨by simp⟩)
    (Cofan.mk _ (Sigma.ι (fun _ : Bool × Bool =>
      Spec (CommRingCat.of (QuadraticUnitCover u))))) (coproductIsCoproduct _)
    (fun b => quadraticUnitCechSheet_snd u b)
    (fun b => quadraticUnitCechSheet_fst u b)
  convert h using 1 <;> try rfl
  all_goals
    apply Sigma.hom_ext
    intro p
    simp [Sigma.desc]

def quadraticUnitCechTripleIso :
    (∐ fun _ : Bool × Bool => Spec (CommRingCat.of (QuadraticUnitCover u))) ≅
      QuadraticUnitCechTriple u :=
  (quadraticUnitCechTriple_isPullback u).isoPullback

def quadraticUnitCechTripleSheet (b c : Bool) :
    Spec (CommRingCat.of (QuadraticUnitCover u)) ⟶ QuadraticUnitCechTriple u :=
  Sigma.ι (fun _ : Bool × Bool => Spec (CommRingCat.of (QuadraticUnitCover u))) (b, c) ≫
    (quadraticUnitCechTripleIso u).hom

@[reassoc (attr := simp)]
theorem quadraticUnitCechTripleSheet_fst (b c : Bool) :
    quadraticUnitCechTripleSheet u b c ≫ pullback.fst _ _ = quadraticUnitCechSheet u b := by
  simp [quadraticUnitCechTripleSheet, quadraticUnitCechTripleIso,
    IsPullback.isoPullback_hom_fst]

@[reassoc (attr := simp)]
theorem quadraticUnitCechTripleSheet_snd (b c : Bool) :
    quadraticUnitCechTripleSheet u b c ≫ pullback.snd _ _ =
      quadraticUnitSheetAction u b ≫ quadraticUnitCechSheet u c := by
  simp [quadraticUnitCechTripleSheet, quadraticUnitCechTripleIso,
    IsPullback.isoPullback_hom_snd]

/-- Composition of the two pairs (y0,y1) and (y1,y2), forgetting y1. -/
def quadraticUnitCechCompose : QuadraticUnitCechTriple u ⟶
    pullback (quadraticUnitCoverMap u) (quadraticUnitCoverMap u) :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _)
    (pullback.snd _ _ ≫ pullback.snd _ _) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc,
        pullback.condition, Category.assoc, pullback.condition, Category.assoc])

omit [Invertible (2 : B)] in
@[reassoc (attr := simp)]
theorem quadraticUnitCechCompose_fst :
    quadraticUnitCechCompose u ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.fst _ _ := pullback.lift_fst _ _ _

omit [Invertible (2 : B)] in
@[reassoc (attr := simp)]
theorem quadraticUnitCechCompose_snd :
    quadraticUnitCechCompose u ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ pullback.snd _ _ := pullback.lift_snd _ _ _

/-- The third pair projection on the literal triple pullback is the XOR
sheet. Together with the first two projection lemmas, this identifies all
three faces of the Cech triangle. -/
@[reassoc (attr := simp)]
theorem quadraticUnitCechTripleSheet_compose (b c : Bool) :
    quadraticUnitCechTripleSheet u b c ≫ quadraticUnitCechCompose u =
      quadraticUnitCechSheet u (b.xor c) := by
  apply pullback.hom_ext
  · simp
  · simp [quadraticUnitSheetAction_comp]

end
end E11Paper1
