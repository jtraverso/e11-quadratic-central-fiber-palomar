module

public import E11Paper1.QuadraticFixedRingDescent

@[expose] public section

namespace E11Paper1

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable {A B : Type} [CommRing A] [CommRing B]
  (δ : A ≃+* A) (hδ : Function.Involutive δ)
  (f : B →+* A) (hf : ∀ b, δ (f b) = f b)
  (u : Bˣ) (w : Aˣ) (hw : δ (w : A) = -(w : A))
  (hroot : (w : A) ^ 2 = f (u : B))

/-- The descended coefficient map lands in the literal fixed subring. -/
def quadraticFixedBaseHom : B →+* quadraticFixedSubring δ :=
  f.codRestrict _ hf

/-- The original affine chart's morphism to the unit-root cover. -/
def quadraticAffineCoverHom : QuadraticUnitCover u →+* A :=
  AdjoinRoot.lift f (w : A) (by
    simp only [quadraticUnitPolynomial, eval₂_sub, eval₂_pow, eval₂_X,
      eval₂_C, hroot, sub_self])

@[simp] theorem quadraticAffineCoverHom_of (b : B) :
    quadraticAffineCoverHom f u w hroot (AdjoinRoot.of _ b) = f b := by
  simp [quadraticAffineCoverHom]

@[simp] theorem quadraticAffineCoverHom_root :
    quadraticAffineCoverHom f u w hroot (AdjoinRoot.root _) = (w : A) := by
  simp [quadraticAffineCoverHom]

variable [Invertible (2 : A)]

/-- Affine effectivity on coordinate rings; its coefficient map is specified. -/
def quadraticAffineDescentEquiv :
    QuadraticEquationAlgebra (quadraticFixedBaseHom δ f hf (u : B)) ≃+* A :=
  quadraticFixedReconstructionEquiv δ hδ w hw _ hroot

@[simp] theorem quadraticAffineDescentEquiv_of (a : quadraticFixedSubring δ) :
    quadraticAffineDescentEquiv δ hδ f hf u w hw hroot (AdjoinRoot.of _ a) = (a : A) :=
  quadraticFixedReconstructionHom_of δ w (quadraticFixedBaseHom δ f hf (u : B)) hroot a

@[simp] theorem quadraticAffineDescentEquiv_root :
    quadraticAffineDescentEquiv δ hδ f hf u w hw hroot (AdjoinRoot.root _) = (w : A) :=
  quadraticFixedReconstructionHom_root δ w (quadraticFixedBaseHom δ f hf (u : B)) hroot

theorem quadraticAffineDescentEquiv_over_cover :
    (quadraticAffineDescentEquiv δ hδ f hf u w hw hroot).toRingHom.comp
      (quadraticEquationBaseChangeHom (quadraticFixedBaseHom δ f hf) (u : B)) =
        quadraticAffineCoverHom f u w hroot := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro b
    change quadraticAffineDescentEquiv δ hδ f hf u w hw hroot
      (quadraticEquationBaseChangeHom _ _ (AdjoinRoot.of _ b)) =
        quadraticAffineCoverHom f u w hroot (AdjoinRoot.of (quadraticUnitPolynomial u) b)
    rw [quadraticEquationBaseChangeHom_of, quadraticAffineDescentEquiv_of,
      quadraticAffineCoverHom_of]
    rfl
  · change quadraticAffineDescentEquiv δ hδ f hf u w hw hroot
      (quadraticEquationBaseChangeHom _ _ (AdjoinRoot.root _)) = _
    rw [quadraticEquationBaseChangeHom_root, quadraticAffineDescentEquiv_root]
    exact (quadraticAffineCoverHom_root f u w hroot).symm

def quadraticAffineDescentSpecIso :
    Spec (CommRingCat.of A) ≅ Spec (CommRingCat.of
      (QuadraticEquationAlgebra (quadraticFixedBaseHom δ f hf (u : B)))) :=
  Scheme.Spec.mapIso (quadraticAffineDescentEquiv δ hδ f hf u w hw hroot).toCommRingCatIso.op

theorem quadraticAffineDescentSpecIso_fst :
    (quadraticAffineDescentSpecIso δ hδ f hf u w hw hroot).hom ≫
      Spec.map (CommRingCat.ofHom (AdjoinRoot.of
        (X ^ 2 - C (quadraticFixedBaseHom δ f hf (u : B))))) =
      Spec.map (CommRingCat.ofHom (quadraticFixedSubring δ).subtype) := by
  change Spec.map (CommRingCat.ofHom
    (quadraticAffineDescentEquiv δ hδ f hf u w hw hroot).toRingHom) ≫ _ = _
  rw [← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact quadraticAffineDescentEquiv_of δ hδ f hf u w hw hroot

theorem quadraticAffineDescentSpecIso_snd :
    (quadraticAffineDescentSpecIso δ hδ f hf u w hw hroot).hom ≫
      Spec.map (CommRingCat.ofHom (quadraticEquationBaseChangeHom
        (quadraticFixedBaseHom δ f hf) (u : B))) =
      Spec.map (CommRingCat.ofHom (quadraticAffineCoverHom f u w hroot)) := by
  change Spec.map (CommRingCat.ofHom
    (quadraticAffineDescentEquiv δ hδ f hf u w hw hroot).toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  apply congrArg (fun g => Spec.map g)
  exact CommRingCat.hom_ext (quadraticAffineDescentEquiv_over_cover δ hδ f hf u w hw hroot)

include hδ hw in
/-- Effective affine descent: the original affine chart is the categorical
base change of Spec of its fixed ring along the original unit-root cover.
Both structural maps are the stated maps, not just abstract isomorphic objects. -/
theorem quadraticAffineEffectiveDescent_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (quadraticFixedSubring δ).subtype))
      (Spec.map (CommRingCat.ofHom (quadraticAffineCoverHom f u w hroot)))
      (Spec.map (CommRingCat.ofHom (quadraticFixedBaseHom δ f hf)))
      (quadraticUnitCoverMap u) := by
  apply (quadraticEquation_isPullback (quadraticFixedBaseHom δ f hf) (u : B)).of_iso'
    (quadraticAffineDescentSpecIso δ hδ f hf u w hw hroot)
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simpa using quadraticAffineDescentSpecIso_fst δ hδ f hf u w hw hroot
  · exact (quadraticAffineDescentSpecIso_snd δ hδ f hf u w hw hroot).trans
      (Category.comp_id _).symm
  · simp
  · rfl

/-- The comparison recovers the given involution, not an arbitrary action
on the same affine scheme. On the reconstructed ring it is the root sign. -/
theorem quadraticAffineDescentEquiv_deck :
    δ.toRingHom.comp (quadraticAffineDescentEquiv δ hδ f hf u w hw hroot).toRingHom =
      (quadraticAffineDescentEquiv δ hδ f hf u w hw hroot).toRingHom.comp
        (quadraticEquationScaleEquiv (-1 : (quadraticFixedSubring δ)ˣ)
          (quadraticFixedBaseHom δ f hf (u : B))
          (quadraticFixedBaseHom δ f hf (u : B)) (by simp)).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    change δ (quadraticAffineDescentEquiv δ hδ f hf u w hw hroot (AdjoinRoot.of _ a)) =
      quadraticAffineDescentEquiv δ hδ f hf u w hw hroot
        (quadraticEquationScaleEquiv _ _ _ _ (AdjoinRoot.of _ a))
    rw [quadraticAffineDescentEquiv_of,
      show quadraticEquationScaleEquiv (-1 : (quadraticFixedSubring δ)ˣ) _ _ (by simp)
        (AdjoinRoot.of _ a) = AdjoinRoot.of _ a from
          (quadraticEquationScaleEquiv (-1 : (quadraticFixedSubring δ)ˣ) _ _ (by simp)).commutes a,
      quadraticAffineDescentEquiv_of]
    exact a.property
  · change δ (quadraticAffineDescentEquiv δ hδ f hf u w hw hroot (AdjoinRoot.root _)) =
      quadraticAffineDescentEquiv δ hδ f hf u w hw hroot
        (quadraticEquationScaleEquiv _ _ _ _ (AdjoinRoot.root _))
    rw [quadraticAffineDescentEquiv_root, hw, quadraticEquationScaleEquiv_root]
    simp

end
end E11Paper1
