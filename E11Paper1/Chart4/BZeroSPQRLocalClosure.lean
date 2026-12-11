module

public import E11Paper1.Chart4.BZeroSPQRAbsoluteNormalization
public import E11Paper1.Chart4.BZeroSPQRIncidenceCoverage

@[expose] public section

/-! The verified absolute intermediate and the independent Rees refinement
belong to the SAME local modification, with the ORIGINAL incidence target.
No global coverage or global T1 consumer is asserted. -/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 50000
namespace SPQRRees

def toNormalized : Model ⟶ NormalizedQuadraticFamily :=
  phi.inv ≫ bZeroResolvedSPQRToNormalized

@[reassoc]
theorem toNormalized_factorization : toNormalized ≫ normalizedQuadraticFamilyToQuad =
    toQuad := by
  rw [toNormalized, Category.assoc, bZeroResolvedSPQRToNormalized_factorization,
    phi_inv_toQuad]

@[reassoc]
theorem phi_toNormalized : phi.hom ≫ toNormalized = bZeroResolvedSPQRToNormalized := by
  rw [toNormalized, Iso.hom_inv_id_assoc]

@[reassoc]
theorem toNormalized_parameter : toNormalized ≫ normalizedQuadraticFamilyParameter =
    parameter := by
  rw [normalizedQuadraticFamilyParameter, ← Category.assoc, toNormalized_factorization]
  rfl

@[reassoc]
theorem toNormalized_global : toNormalized ≫ normalizedQuadraticFamilyToGlobal =
    toGlobal := by
  rw [normalizedQuadraticFamilyToGlobal, ← Category.assoc, toNormalized_factorization]
  rfl

instance : Surjective toNormalized := by
  have h : toNormalized = toQuad ≫ inv normalizedQuadraticFamilyToQuad := by
    rw [← toNormalized_factorization, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [h]
  infer_instance

theorem toQuad_not_isIso : ¬ IsIso toQuad := by
  intro h
  letI := h
  have hc : IsIso (phi.hom ≫ toQuad) := inferInstance
  rw [phi_toQuad] at hc
  exact bZeroResolvedSPQRToQuadFamily_not_isIso hc

theorem toNormalized_not_isIso : ¬ IsIso toNormalized := by
  intro h
  letI := h
  have hc : IsIso (toNormalized ≫ normalizedQuadraticFamilyToQuad) := inferInstance
  rw [toNormalized_factorization] at hc
  exact toQuad_not_isIso hc

/-- Local normalized-and-refined modification consumer, with no missing
geometric inputs supplied by the caller. NOT the global T1-F statement. -/
theorem local_modification_complete :
    (∀ c, IsIntegrallyClosedIn (BZeroChart1QuadChartRing c) (BZeroQuadTotalQuotient c)) ∧
    IsIso bZeroSPQRRelativeNormalizationToQuad ∧
    IsIntegralHom normalizedQuadraticFamilyToQuad ∧
    toNormalized ≫ normalizedQuadraticFamilyToQuad = toQuad ∧
    phi.hom ≫ toNormalized = bZeroResolvedSPQRToNormalized ∧
    toNormalized ≫ normalizedQuadraticFamilyParameter = parameter ∧
    toNormalized ≫ normalizedQuadraticFamilyToGlobal = toGlobal ∧
    Surjective toNormalized ∧ Smooth structureMap ∧
    AlgebraicGeometry.IsReduced ZeroFiber ∧
    (∀ c (p : Ideal (BZeroSPQRChartRing c)) [p.IsPrime],
      IsStrictNormalCrossingsAt (bZeroSPQRLabels c) (bZeroSPQRComponentEq c) p) ∧
    (∀ z : BZeroIncidenceGluedQuadraticFamily,
      ∃ c y, (chart c ≫ toIncidenceQuadratic) y = z) ∧
    (∀ z : BZeroIncidenceGluedZeroFiber,
      ∃ c y, (fiberChart c ≫ toOriginalIncidenceZeroFiber) y = z) ∧
    toGlobal ≫ originalPencilGlobalFamilyParameter = parameter ≫ bZeroIncidenceSquareParameter ∧
    ¬ IsIso toNormalized :=
  ⟨bZeroChart1QuadChart_isIntegrallyClosedIn, inferInstance,
    normalizedQuadraticFamilyToQuad_integral, toNormalized_factorization, phi_toNormalized,
    toNormalized_parameter, toNormalized_global, inferInstance, smooth, zeroFiber_reduced,
    fun c p _ => strictSNC c p, incidence_covered, original_incidence_zeroFiber_covered,
    literal_square, toNormalized_not_isIso⟩

end SPQRRees
end
end E11Paper1.Chart4
