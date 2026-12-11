module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesSectorFourGluing
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso

@[expose] public section

/-! The complete independent retained SPQR Rees source of sector 4. -/
namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 40000
namespace RetainedReesSectorFour

def reesToGraph : SPQRRees.Model ⟶ OriginalSectorGlued.Model 3 := SPQRRees.phi.inv ≫ toGraph

instance : IsOpenImmersion reesToGraph := by unfold reesToGraph; infer_instance

@[reassoc]
theorem rees_S : SPQRRees.inclS ≫ reesToGraph = RetainedReesSparse.sparseReesToGraph := by
  apply (cancel_epi bZeroSpPhiS.hom).mp
  rw [← Category.assoc, ← SPQRRees.phi_S, Category.assoc, reesToGraph,
    Iso.hom_inv_id_assoc, toGraph_S, RetainedReesSparse.sparseReesToGraph, Iso.hom_inv_id_assoc]

@[reassoc]
theorem rees_P : SPQRRees.inclP ≫ reesToGraph = RetainedReesP.reesToGraph := by
  apply (cancel_epi pirPhi.hom).mp
  rw [← Category.assoc, ← SPQRRees.phi_P, Category.assoc, reesToGraph,
    Iso.hom_inv_id_assoc, toGraph_P, RetainedReesP.reesToGraph, Iso.hom_inv_id_assoc]

@[reassoc]
theorem rees_Q : SPQRRees.inclQ ≫ reesToGraph = RetainedReesQ.toGraph := by
  rw [← SPQRRees.phi_Q, reesToGraph, Category.assoc, Iso.hom_inv_id_assoc, toGraph_Q]

@[reassoc]
theorem rees_R : SPQRRees.inclR ≫ reesToGraph = RetainedReesR.reesToGraph := by
  apply (cancel_epi bZeroReesPhi.hom).mp
  rw [← Category.assoc, ← SPQRRees.phi_R, Category.assoc, reesToGraph,
    Iso.hom_inv_id_assoc, toGraph_R, RetainedReesR.reesToGraph, Iso.hom_inv_id_assoc]

theorem reesToGraph_surjective : Function.Surjective reesToGraph := by
  intro z
  rcases RetainedReesCover.jointly_surjective z with ⟨s, hs⟩ | ⟨p, hp⟩ | ⟨q, hq⟩ | ⟨r, hr⟩
  · refine ⟨SPQRRees.inclS s, ?_⟩
    change (SPQRRees.inclS ≫ reesToGraph) s = z
    rw [rees_S]
    exact hs
  · refine ⟨SPQRRees.inclP p, ?_⟩
    change (SPQRRees.inclP ≫ reesToGraph) p = z
    rw [rees_P]
    exact hp
  · refine ⟨SPQRRees.inclQ q, ?_⟩
    change (SPQRRees.inclQ ≫ reesToGraph) q = z
    rw [rees_Q]
    exact hq
  · refine ⟨SPQRRees.inclR r, ?_⟩
    change (SPQRRees.inclR ≫ reesToGraph) r = z
    rw [rees_R]
    exact hr

instance : Surjective reesToGraph := ⟨reesToGraph_surjective⟩

instance : IsIso reesToGraph :=
  (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩

/-- Whole schemes, including the exceptional locus and s=0. -/
def modelIso : OriginalSectorGlued.Model 3 ≅ SPQRRees.Model := (asIso reesToGraph).symm

theorem modelIso_inv : modelIso.inv = reesToGraph := rfl

theorem modelIso_hom_inv : modelIso.hom ≫ reesToGraph = 𝟙 _ := modelIso.hom_inv_id

theorem modelIso_inv_hom : reesToGraph ≫ modelIso.hom = 𝟙 _ := modelIso.inv_hom_id

/-- The four independent Rees components detect morphisms on the complete source. -/
theorem rees_hom_ext {T : Scheme} (f g : SPQRRees.Model ⟶ T)
    (hS : SPQRRees.inclS ≫ f = SPQRRees.inclS ≫ g)
    (hP : SPQRRees.inclP ≫ f = SPQRRees.inclP ≫ g)
    (hQ : SPQRRees.inclQ ≫ f = SPQRRees.inclQ ≫ g)
    (hR : SPQRRees.inclR ≫ f = SPQRRees.inclR ≫ g) : f = g := by
  apply span_hom_ext SPQRRees.spqrLeft SPQRRees.spqrRight
  · exact hS
  · apply span_hom_ext SPQRRees.pqrLeft SPQRRees.pqrRight
    · simpa only [SPQRRees.inclP, Category.assoc] using hP
    · apply span_hom_ext bZeroQuadQRInclQ SPQRRees.qrRight
      · simpa only [SPQRRees.inclQ, Category.assoc] using hQ
      · simpa only [SPQRRees.inclR, Category.assoc] using hR


theorem inclP_toQuad : SPQRRees.inclP ≫ SPQRRees.toQuad = pirModToQuadFamily := by
  rw [SPQRRees.inclP, Category.assoc, SPQRRees.inclPQR_toQuad, SPQRRees.pqrP_toQuad]

theorem inclQ_toQuad : SPQRRees.inclQ ≫ SPQRRees.toQuad = bZeroChart1QuadChartι .thirdX2 := by
  rw [SPQRRees.inclQ, Category.assoc, Category.assoc, SPQRRees.inclPQR_toQuad,
    SPQRRees.pqrQR_toQuad, SPQRRees.qrQ_toQuad]

theorem inclR_toQuad : SPQRRees.inclR ≫ SPQRRees.toQuad = bZeroReesToQuadFamily := by
  rw [SPQRRees.inclR, Category.assoc, Category.assoc, SPQRRees.inclPQR_toQuad,
    SPQRRees.pqrQR_toQuad, SPQRRees.qrR_toQuad]

@[reassoc]
theorem reesToGraph_parameter : reesToGraph ≫ OriginalSectorGlued.parameter 3 = SPQRRees.parameter := by
  have hS : SPQRRees.inclS ≫ SPQRRees.parameter = bZeroSpReesParameter := by
    rw [SPQRRees.parameter, ← Category.assoc, SPQRRees.inclS_toQuad]
    rfl
  have hP : SPQRRees.inclP ≫ SPQRRees.parameter = pirModParameter := by
    rw [SPQRRees.parameter, ← Category.assoc, inclP_toQuad]
    rfl
  have hQ : SPQRRees.inclQ ≫ SPQRRees.parameter =
      bZeroChart1QuadChartι .thirdX2 ≫ bZeroChart1QuadParameter := by
    rw [SPQRRees.parameter, ← Category.assoc, inclQ_toQuad]
  have hR : SPQRRees.inclR ≫ SPQRRees.parameter = bZeroReesParameter := by
    rw [SPQRRees.parameter, ← Category.assoc, inclR_toQuad]
    rfl
  apply rees_hom_ext
  · rw [rees_S_assoc, hS]
    exact RetainedReesSparse.sparseReesToGraph_parameter
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ OriginalSectorGlued.parameter 3) rees_P).trans
        (RetainedReesP.reesToGraph_parameter.trans hP.symm))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ OriginalSectorGlued.parameter 3) rees_Q).trans
        (RetainedReesQ.toGraph_parameter.trans hQ.symm))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ OriginalSectorGlued.parameter 3) rees_R).trans
        (RetainedReesR.reesToGraph_parameter.trans hR.symm))

@[reassoc]
theorem modelIso_parameter : modelIso.hom ≫ SPQRRees.parameter = OriginalSectorGlued.parameter 3 := by
  rw [← reesToGraph_parameter]
  change modelIso.hom ≫ modelIso.inv ≫ OriginalSectorGlued.parameter 3 = _
  exact modelIso.hom_inv_id_assoc _

/-- Literal base change at s=0; no inverse of s occurs in the construction. -/
def zeroToGraph : pullback SPQRRees.parameter (polynomialZeroLocusι ℂ) ⟶
    pullback (OriginalSectorGlued.parameter 3) (polynomialZeroLocusι ℂ) :=
  pullback.map _ _ _ _ reesToGraph
    (𝟙 (Spec (CommRingCat.of (Polynomial ℂ ⧸ Ideal.span {(Polynomial.X : Polynomial ℂ)}))))
    (𝟙 (Spec (CommRingCat.of (Polynomial ℂ))))
    ((Category.comp_id _).trans reesToGraph_parameter.symm)
    ((Category.comp_id (polynomialZeroLocusι ℂ)).trans (Category.id_comp (polynomialZeroLocusι ℂ)).symm)

instance : IsIso zeroToGraph := by unfold zeroToGraph; infer_instance

def literalZeroIso : pullback (OriginalSectorGlued.parameter 3) (polynomialZeroLocusι ℂ) ≅
    pullback SPQRRees.parameter (polynomialZeroLocusι ℂ) := (asIso zeroToGraph).symm

end RetainedReesSectorFour
end
end E11Paper1.Chart4
