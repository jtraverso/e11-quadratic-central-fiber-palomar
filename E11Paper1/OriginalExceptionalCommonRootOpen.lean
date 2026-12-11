module

public import E11Paper1.OriginalExceptionalCommonPrincipalOpen

@[expose] public section

/-! The actual common unit-root cover is the base change of the fixed
exceptional root cover to its principal coefficient open. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace QuadraticUnitCoefficientChange
variable {R S : Type} [CommRing R] [CommRing S]
  (ρ : R →+* S) (u : Rˣ) (v : Sˣ) (h : u.map ρ.toMonoidHom = v)

def hom : QuadraticUnitCover u →+* QuadraticUnitCover v := by
  cases h
  exact quadraticEquationBaseChangeHom ρ (u : R)

theorem coefficient (a : R) : hom ρ u v h (algebraMap R _ a) = algebraMap S _ (ρ a) := by
  cases h
  exact quadraticEquationBaseChangeHom_of ρ (u : R) a

theorem root : hom ρ u v h (AdjoinRoot.root (quadraticUnitPolynomial u)) =
    AdjoinRoot.root (quadraticUnitPolynomial v) := by
  cases h
  exact quadraticEquationBaseChangeHom_root ρ (u : R)

theorem isPullback : IsPullback (quadraticUnitCoverMap v)
    (Spec.map (CommRingCat.ofHom (hom ρ u v h)))
    (Spec.map (CommRingCat.ofHom ρ)) (quadraticUnitCoverMap u) := by
  cases h
  exact quadraticEquation_isPullback ρ (u : R)

theorem deck : (hom ρ u v h).comp (quadraticUnitDeckEquiv u).toRingHom =
    (quadraticUnitDeckEquiv v).toRingHom.comp (hom ρ u v h) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    change hom ρ u v h (quadraticUnitDeckEquiv u (algebraMap R _ a)) =
      quadraticUnitDeckEquiv v (hom ρ u v h (algebraMap R _ a))
    rw [AlgEquiv.commutes, coefficient, AlgEquiv.commutes]
  · change hom ρ u v h (quadraticUnitDeckEquiv u (AdjoinRoot.root _)) =
      quadraticUnitDeckEquiv v (hom ρ u v h (AdjoinRoot.root _))
    rw [quadraticUnitDeckEquiv_root, map_neg, root, quadraticUnitDeckEquiv_root]

end QuadraticUnitCoefficientChange
namespace OriginalExceptionalCommonRootOpen
open OriginalExceptionalCommonRoot OriginalExceptionalCommonPrincipalOpen

def coverHom (k : Fin 4) : QuadraticUnitCover (originalPencilQuadraticUnit 0) →+*
    QuadraticUnitCover (leftUnit k) :=
  QuadraticUnitCoefficientChange.hom (leftHom k) _ _ (leftUnit_original k)

def coverMap (k : Fin 4) : Spec (CommRingCat.of (QuadraticUnitCover (leftUnit k))) ⟶
    Spec (CommRingCat.of (QuadraticUnitCover (originalPencilQuadraticUnit 0))) :=
  Spec.map (CommRingCat.ofHom (coverHom k))

theorem actual_isPullback (k : Fin 4) : IsPullback (quadraticUnitCoverMap (leftUnit k))
    (coverMap k) (toBase k) (quadraticUnitCoverMap (originalPencilQuadraticUnit 0)) :=
  QuadraticUnitCoefficientChange.isPullback (leftHom k) _ _ (leftUnit_original k)

instance (k : Fin 4) : IsOpenImmersion (coverMap k) :=
  MorphismProperty.of_isPullback (actual_isPullback k) inferInstance

def actualCoverIso (k : Fin 4) : Spec (CommRingCat.of (QuadraticUnitCover (leftUnit k))) ≅
    pullback (toBase k) (quadraticUnitCoverMap (originalPencilQuadraticUnit 0)) :=
  (actual_isPullback k).isoPullback

@[reassoc]
theorem actualCoverIso_fst (k : Fin 4) : (actualCoverIso k).hom ≫ pullback.fst _ _ =
    quadraticUnitCoverMap (leftUnit k) := (actual_isPullback k).isoPullback_hom_fst
@[reassoc]
theorem actualCoverIso_snd (k : Fin 4) : (actualCoverIso k).hom ≫ pullback.snd _ _ =
    coverMap k := (actual_isPullback k).isoPullback_hom_snd

theorem whole_cover_range (k : Fin 4) : Set.range (coverMap k) =
    (quadraticUnitCoverMap (originalPencilQuadraticUnit 0)) ⁻¹'
      (PrimeSpectrum.basicOpen (gammaBase k) : Set (PrimeSpectrum B)) := by
  rw [schemePullback_range_snd (actual_isPullback k), base_range]

theorem coverHom_root (k : Fin 4) : coverHom k (AdjoinRoot.root (quadraticUnitPolynomial (originalPencilQuadraticUnit 0))) =
    AdjoinRoot.root (quadraticUnitPolynomial (leftUnit k)) :=
  QuadraticUnitCoefficientChange.root (leftHom k) _ _ (leftUnit_original k)

theorem coverHom_deck (k : Fin 4) : (coverHom k).comp (quadraticUnitDeckEquiv (originalPencilQuadraticUnit 0)).toRingHom =
    (quadraticUnitDeckEquiv (leftUnit k)).toRingHom.comp (coverHom k) :=
  QuadraticUnitCoefficientChange.deck (leftHom k) _ _ (leftUnit_original k)

end OriginalExceptionalCommonRootOpen
end
end E11Paper1
