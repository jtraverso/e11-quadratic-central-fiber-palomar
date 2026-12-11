module

public import E11Paper1.OriginalCrossedSmoothPairSpecialization

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 30000
set_option maxRecDepth 10000

namespace OriginalCrossedSmoothPairSwap
open OriginalCrossedFaceIntersections OriginalSmoothFaceNormalization
open OriginalCrossedSmoothPairSpecialization OriginalCrossedCoveredIntersectionComparison
open OriginalCrossedIntersectionUnitNormalization (normalizedIdeal normalizedRelation)
open OriginalCrossedCoveredSpanIdentification OriginalCrossedRawSpanAgreement

abbrev swap (k f g : Fin 4) := OriginalCrossedSmoothAmbientBranches.swapRing k f g

theorem swap_relation (k f g j : Fin 4) :
    swap k f g (normalizedRelation k g f j) = normalizedRelation k f g j := by
  unfold normalizedRelation
  rw [map_sub]
  change AddMonoidAlgebra.mapDomain (swapSparse g f)
      (AddMonoidAlgebra.single (generators g f j) (1 : D k)) -
    AddMonoidAlgebra.mapDomain (swapSparse g f)
      (AddMonoidAlgebra.single 0 (OriginalSmoothActualCoefficientBase.polynomialHom k (MvPolynomial.X j))) = _
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single]
  have h : swapSparse g f (generators g f j) = generators f g j := Subtype.ext rfl
  rw [h, map_zero]
  rfl

def swapQuotient (k f g : Fin 4) : Ring k g f →+* Ring k f g :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (normalizedIdeal k f g)).comp (swap k f g)) (by
    change normalizedIdeal k g f ≤ RingHom.ker _
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change Ideal.Quotient.mk (normalizedIdeal k f g) (swap k f g (normalizedRelation k g f j)) = 0
    rw [swap_relation]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j,rfl⟩))

def flipPair (k f g : Fin 4) : PairSpec k f g ⟶ PairSpec k g f :=
  Spec.map (CommRingCat.ofHom (swapQuotient k f g))

def toIntrinsic (k f g : Fin 4) : PairSpec k f g ⟶ ExceptionalCoveredPair k f g :=
  (pairIso k f g).hom ≫ (pairComparison k f g).inv

theorem swapQuotient_raw (k f g : Fin 4) :
    (swapQuotient k f g).comp (fromRaw k g f) =
    (fromRaw k f g).comp (AddMonoidAlgebra.mapDomainRingHom ℂ (swapSparse g f).toAddMonoidHom) := by
  have h (m : SparsePair g f) (a : ℂ) :
      swapQuotient k f g (fromRaw k g f (AddMonoidAlgebra.single m a)) =
      fromRaw k f g (AddMonoidAlgebra.mapDomain (swapSparse g f) (AddMonoidAlgebra.single m a)) := by
    change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _
      (AddMonoidAlgebra.mapRingHom _ (algebraMap ℂ (D k)) (AddMonoidAlgebra.single m a))) = _
    rw [Ideal.Quotient.lift_mk]
    change Ideal.Quotient.mk _ (AddMonoidAlgebra.mapDomain (swapSparse g f)
      (AddMonoidAlgebra.mapRingHom _ (algebraMap ℂ (D k)) (AddMonoidAlgebra.single m a))) =
      Ideal.Quotient.mk _ (AddMonoidAlgebra.mapRingHom _ (algebraMap ℂ (D k))
        (AddMonoidAlgebra.mapDomain (swapSparse g f) (AddMonoidAlgebra.single m a)))
    simp only [AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.mapDomain_single]
  apply AddMonoidAlgebra.ringHom_ext
  · intro a; exact h 0 a
  · intro m; exact h m 1

theorem swapQuotient_coefficient (k f g : Fin 4) :
    (swapQuotient k f g).comp (coefficient k g f) = coefficient k f g := by
  apply RingHom.ext
  intro a
  unfold swapQuotient coefficient MonoidPolynomialCoefficientBaseChange.scalar
  change Ideal.Quotient.mk _ (AddMonoidAlgebra.mapDomain (swapSparse g f) (AddMonoidAlgebra.single 0 a)) =
    Ideal.Quotient.mk _ (AddMonoidAlgebra.single 0 a)
  rw [AddMonoidAlgebra.mapDomain_single, map_zero]

theorem toIntrinsic_raw (k f g : Fin 4) :
    toIntrinsic k f g ≫ pullback.fst _ _ =
    Spec.map (CommRingCat.ofHom (fromRaw k f g)) ≫ (pairSchemeIso k f g).hom := by
  have h : (pairComparison k f g).inv ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (pairSchemeIso k f g).hom := by
    apply (cancel_epi (pairComparison k f g).hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, pairComparison_raw, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  rw [toIntrinsic, Category.assoc, h, ← Category.assoc, pairIso_raw] <;> rfl

theorem toIntrinsic_coefficient (k f g : Fin 4) :
    toIntrinsic k f g ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom (coefficient k f g)) := by
  have h : (pairComparison k f g).inv ≫ pullback.snd _ _ = pullback.snd _ _ := by
    apply (cancel_epi (pairComparison k f g).hom).mp
    rw [Iso.hom_inv_id_assoc, pairComparison_coefficient]
  rw [toIntrinsic, Category.assoc, h, pairIso_coefficient]

theorem swap_raw (k f g : Fin 4) :
    flipPair k f g ≫ toIntrinsic k g f ≫ pullback.fst _ _ =
      toIntrinsic k f g ≫ pullback.fst _ _ ≫
        Spec.map (CommRingCat.ofHom (OriginalCrossedAtlasFaceMaps.swapRing k f g)) := by
  rw [toIntrinsic_raw, ← Category.assoc (toIntrinsic k f g), toIntrinsic_raw]
  have hm : (AddMonoidAlgebra.mapDomainRingHom ℂ (swapSparse g f).toAddMonoidHom).comp
      (pairRingIso ℂ k g f).toRingHom =
      (pairRingIso ℂ k f g).toRingHom.comp (OriginalCrossedAtlasFaceMaps.swapRing k f g) := by
    change (AddMonoidAlgebra.mapDomainRingHom ℂ (swapSparse g f).toAddMonoidHom).comp
      (AddMonoidAlgebra.mapDomainRingHom ℂ (pairEquiv k g f).toAddMonoidHom) =
      (AddMonoidAlgebra.mapDomainRingHom ℂ (pairEquiv k f g).toAddMonoidHom).comp
        (AddMonoidAlgebra.mapDomainRingHom ℂ (swapExceptional k g f).toAddMonoidHom)
    rw [← AddMonoidAlgebra.mapDomainRingHom_comp, ← AddMonoidAlgebra.mapDomainRingHom_comp]
    congr 1
  change Spec.map (CommRingCat.ofHom (swapQuotient k f g)) ≫
      Spec.map (CommRingCat.ofHom (fromRaw k g f)) ≫ Spec.map (CommRingCat.ofHom (pairRingIso ℂ k g f).toRingHom) =
    (Spec.map (CommRingCat.ofHom (fromRaw k f g)) ≫ Spec.map (CommRingCat.ofHom (pairRingIso ℂ k f g).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (OriginalCrossedAtlasFaceMaps.swapRing k f g))
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom (((swapQuotient k f g).comp (fromRaw k g f)).comp
    (pairRingIso ℂ k g f).toRingHom)) =
    Spec.map (CommRingCat.ofHom (((fromRaw k f g).comp (pairRingIso ℂ k f g).toRingHom).comp
      (OriginalCrossedAtlasFaceMaps.swapRing k f g)))
  let A := (pairRingIso ℂ k g f).toRingHom
  let B := (pairRingIso ℂ k f g).toRingHom
  let S := OriginalCrossedAtlasFaceMaps.swapRing k f g
  let n := fromRaw k f g
  let s := swapQuotient k f g
  let m := fromRaw k g f
  let r := AddMonoidAlgebra.mapDomainRingHom ℂ (swapSparse g f).toAddMonoidHom
  have h : (s.comp m).comp A = (n.comp B).comp S :=
    (congrArg (fun t => t.comp A) (swapQuotient_raw k f g)).trans
      ((RingHom.comp_assoc A r n).trans
        ((congrArg n.comp hm).trans (RingHom.comp_assoc S B n).symm))
  exact congrArg (fun t : AddMonoidAlgebra ℂ (ExceptionalPair k g f) →+* Ring k f g =>
    Spec.map (CommRingCat.ofHom (R := AddMonoidAlgebra ℂ (ExceptionalPair k g f))
      (S := Ring k f g) t)) h

theorem swap_face (k f g : Fin 4) :
    flipPair k f g ≫ toIntrinsic k g f ≫ toExceptionalFace k g f =
      toIntrinsic k f g ≫ toSecondFace k f g := by
  apply (OriginalCommonFaceCoefficientSquares.exceptional_isPullback k g).hom_ext
  · apply (cancel_mono (OriginalExceptionalActualFace.actualSchemeIso k g).hom).mp
    simp only [Category.assoc]
    change flipPair k f g ≫ toIntrinsic k g f ≫ toExceptionalFace k g f ≫ actualRawProjection k g =
      toIntrinsic k f g ≫ toSecondFace k f g ≫ actualRawProjection k g
    rw [(intrinsicFirst_isPullback k g f).w, toSecondFace_raw]
    have hr : rawSecond k f g =
        Spec.map (CommRingCat.ofHom (OriginalCrossedAtlasFaceMaps.swapRing k f g)) ≫ rawFirst k g f := by
      unfold rawSecond rawFirst
      erw [OriginalCrossedAtlasFaceMaps.rightHom_eq k f g OriginalExceptionalActualFace.boundaryFace
        Finset.inter_subset_left, CommRingCat.ofHom_comp, Spec.map_comp]
    rw [hr]
    simp only [← Category.assoc]
    exact congrArg (fun m => m ≫ rawFirst k g f) (by
      simpa only [Category.assoc] using swap_raw k f g)
  · simp only [Category.assoc, toExceptionalFace_coefficient, toSecondFace_coefficient, toIntrinsic_coefficient]
    erw [flipPair, ← Spec.map_comp, ← CommRingCat.ofHom_comp, swapQuotient_coefficient k f g] <;> rfl

theorem swapped_branch (k f g : Fin 4) :
    (swapQuotient k f g).comp ((Ideal.Quotient.mk (normalizedIdeal k g f)).comp
      (OriginalCrossedSmoothAmbientBranches.branch k g f)) =
    (Ideal.Quotient.mk (normalizedIdeal k f g)).comp (OriginalCrossedSmoothAmbientBranches.otherBranch k f g) := by
  rw [← RingHom.comp_assoc, swapQuotient, Ideal.Quotient.lift_comp_mk, RingHom.comp_assoc]
  rfl

/-- The ambient overlap imposes exactly the same conditions on the three
boundary rays as the sparse common face. -/
theorem lifted_ray_mem_iff (f g : Fin 4) (l : Fin 3) :
    OriginalCrossedSmoothAmbientBranches.rayLift (OriginalExceptionalFaceLattice.sparseRay f l) ∈
      UniversalSectorFan.rays (OriginalCrossedSmoothAmbientBranches.selected g) ↔
    OriginalExceptionalFaceLattice.sparseRay f l ∈ sparseRays g := by
  fin_cases f <;> fin_cases g <;> fin_cases l <;> decide +kernel

theorem separator_pairing (f g : Fin 4) (l : Fin 3) :
    spPair (OriginalCrossedSmoothAmbientBranches.exponent (UniversalSectorFan.separator
      (OriginalCrossedSmoothAmbientBranches.selected f)
      (UniversalSectorFan.weight (OriginalCrossedSmoothAmbientBranches.selected f)
        (OriginalCrossedSmoothAmbientBranches.selected g)))) (OriginalExceptionalFaceLattice.sparseRay f l) =
      spPair (OriginalCrossedIntersectionLocalizations.denominatorVector f g)
        (OriginalExceptionalFaceLattice.sparseRay f l) := by
  fin_cases f <;> fin_cases g <;> fin_cases l <;> decide +kernel

end OriginalCrossedSmoothPairSwap
end
end E11Paper1
