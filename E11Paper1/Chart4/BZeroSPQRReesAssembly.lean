module

public import E11Paper1.Chart4.BZeroSpReesGate
public import E11Paper1.Chart4.PIteratedReesGate
public import E11Paper1.Chart4.BZeroReesBlowupGate
public import E11Paper1.Chart4.BZeroSPQRGlobalFiberProduct

@[expose] public section

/-! One genuine SPQR model assembled from the independent S and R Rees
Proj models, the independent three-step P Rees modification, and the
unchanged Q chart. The overlap domains are the existing WHOLE certified
preimages, not dense tori. All comparison hypotheses are discharged.
This does not identify an absolute normalization or the global T1 model. -/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

namespace SPQRRees

def qrRight : BZeroQuadraticQROverlap ⟶ BZeroReesBlowup :=
  bZeroQuadQRInclResolvedR ≫ bZeroReesPhi.hom

instance : IsOpenImmersion qrRight := by unfold qrRight; infer_instance

abbrev QR : Scheme := spanGlued bZeroQuadQRInclQ qrRight
abbrev qrQ : BZeroChart1QuadChart .thirdX2 ⟶ QR := spanι₁ _ _
abbrev qrR : BZeroReesBlowup ⟶ QR := spanι₂ _ _

def qrPhi : BZeroResolvedQRFamily ≅ QR :=
  spanIsoOfIso bZeroQuadQRInclQ bZeroQuadQRInclResolvedR
    bZeroQuadQRInclQ qrRight (Iso.refl _) (Iso.refl _) bZeroReesPhi
    (by simp) (by simp [qrRight])

@[reassoc]
theorem qrPhi_Q : bZeroResolvedQRInclQ ≫ qrPhi.hom = qrQ := by
  simp [qrPhi, bZeroResolvedQRInclQ, qrQ]

@[reassoc]
theorem qrPhi_R : bZeroResolvedQRInclR ≫ qrPhi.hom = bZeroReesPhi.hom ≫ qrR := by
  simp [qrPhi, bZeroResolvedQRInclR, qrR]

theorem qrCompatible : bZeroQuadQRInclQ ≫ bZeroChart1QuadChartι .thirdX2 =
    qrRight ≫ bZeroReesToQuadFamily := by
  rw [qrRight, Category.assoc, bZeroReesPhi_toQuadFamily]
  exact bZeroResolvedQR_maps_compatible

def qrToQuad : QR ⟶ BZeroChart1QuadraticFamily :=
  spanDesc _ _ (bZeroChart1QuadChartι .thirdX2) bZeroReesToQuadFamily qrCompatible

@[reassoc]
theorem qrQ_toQuad : qrQ ≫ qrToQuad = bZeroChart1QuadChartι .thirdX2 :=
  spanι₁_desc ..

@[reassoc]
theorem qrR_toQuad : qrR ≫ qrToQuad = bZeroReesToQuadFamily := spanι₂_desc ..

@[reassoc]
theorem qrPhi_toQuad : qrPhi.hom ≫ qrToQuad = bZeroResolvedQRToQuadFamily := by
  apply span_hom_ext bZeroQuadQRInclQ bZeroQuadQRInclResolvedR
  · rw [← Category.assoc, qrPhi_Q, qrQ_toQuad, bZeroResolvedQRInclQ_toQuad]
  · rw [← Category.assoc, qrPhi_R, Category.assoc, qrR_toQuad,
      bZeroReesPhi_toQuadFamily, bZeroResolvedQRInclR_toQuad]

def pqrLeft : BZeroPRWholeP ⟶ PIRMod := bZeroPRPreimageP.ι ≫ pirPhi.hom
def pqrRight : BZeroPRWholeP ⟶ QR :=
  bZeroPRIso.hom ≫ bZeroPRPreimageR.ι ≫ bZeroReesPhi.hom ≫ qrR

instance : IsOpenImmersion pqrLeft := by unfold pqrLeft; infer_instance
instance : IsOpenImmersion pqrRight := by unfold pqrRight; infer_instance

abbrev PQR : Scheme := spanGlued pqrLeft pqrRight
abbrev pqrP : PIRMod ⟶ PQR := spanι₁ _ _
abbrev pqrQR : QR ⟶ PQR := spanι₂ _ _

theorem pqrRight_comparison : bZeroPQRGlueToQR ≫ qrPhi.hom = pqrRight := by
  rw [bZeroPQRGlueToQR, Category.assoc, Category.assoc, qrPhi_R]
  rfl

def pqrPhi : BZeroResolvedPQRFamily ≅ PQR :=
  spanIsoOfIso bZeroPRPreimageP.ι bZeroPQRGlueToQR pqrLeft pqrRight
    (Iso.refl _) pirPhi qrPhi (by simp [pqrLeft])
    (by simpa using pqrRight_comparison)

@[reassoc]
theorem pqrPhi_P : bZeroResolvedPQRInclP ≫ pqrPhi.hom = pirPhi.hom ≫ pqrP := by
  simp [pqrPhi, bZeroResolvedPQRInclP, pqrP]

@[reassoc]
theorem pqrPhi_QR : bZeroResolvedPQRInclQR ≫ pqrPhi.hom = qrPhi.hom ≫ pqrQR := by
  simp [pqrPhi, bZeroResolvedPQRInclQR, pqrQR]

theorem pqrCompatible : pqrLeft ≫ pirModToQuadFamily = pqrRight ≫ qrToQuad := by
  rw [pqrLeft, Category.assoc, pirPhi_toQuadFamily, ← pqrRight_comparison,
    Category.assoc, qrPhi_toQuad]
  exact bZeroResolvedPQR_maps_compatible

def pqrToQuad : PQR ⟶ BZeroChart1QuadraticFamily :=
  spanDesc _ _ pirModToQuadFamily qrToQuad pqrCompatible

@[reassoc]
theorem pqrP_toQuad : pqrP ≫ pqrToQuad = pirModToQuadFamily := spanι₁_desc ..

@[reassoc]
theorem pqrQR_toQuad : pqrQR ≫ pqrToQuad = qrToQuad := spanι₂_desc ..

@[reassoc]
theorem pqrPhi_toQuad : pqrPhi.hom ≫ pqrToQuad = bZeroResolvedPQRToQuadFamily := by
  apply span_hom_ext bZeroPRPreimageP.ι bZeroPQRGlueToQR
  · rw [← Category.assoc, pqrPhi_P, Category.assoc, pqrP_toQuad,
      pirPhi_toQuadFamily, bZeroResolvedPQRInclP_toQuad]
  · rw [← Category.assoc, pqrPhi_QR, Category.assoc, pqrQR_toQuad,
      qrPhi_toQuad, bZeroResolvedPQRInclQR_toQuad]

def spqrLeft : BZeroSPWholeS ⟶ BZeroSpReesBlowup :=
  bZeroSPPreimageS.ι ≫ bZeroSpPhiS.hom

def spqrRight : BZeroSPWholeS ⟶ PQR :=
  bZeroSPIso.hom ≫ bZeroSPPreimageP.ι ≫ pirPhi.hom ≫ pqrP

instance : IsOpenImmersion spqrLeft := by unfold spqrLeft; infer_instance
instance : IsOpenImmersion spqrRight := by unfold spqrRight; infer_instance

/-- Constructed from genuine Rees models by three actual scheme gluings.
Not a definition alias of the existing resolved SPQR family. -/
abbrev Model : Scheme := spanGlued spqrLeft spqrRight
abbrev inclS : BZeroSpReesBlowup ⟶ Model := spanι₁ _ _
abbrev inclPQR : PQR ⟶ Model := spanι₂ _ _
abbrev inclP : PIRMod ⟶ Model := pqrP ≫ inclPQR
abbrev inclQ : BZeroChart1QuadChart .thirdX2 ⟶ Model := qrQ ≫ pqrQR ≫ inclPQR
abbrev inclR : BZeroReesBlowup ⟶ Model := qrR ≫ pqrQR ≫ inclPQR

theorem spqrRight_comparison : bZeroSPQRGlueToPQR ≫ pqrPhi.hom = spqrRight := by
  rw [bZeroSPQRGlueToPQR, Category.assoc, Category.assoc, pqrPhi_P]
  rfl

/-- A single concrete comparison of the WHOLE fifteen-chart family. -/
def phi : BZeroResolvedSPQRFamily ≅ Model :=
  spanIsoOfIso bZeroSPPreimageS.ι bZeroSPQRGlueToPQR spqrLeft spqrRight
    (Iso.refl _) bZeroSpPhiS pqrPhi (by simp [spqrLeft])
    (by simpa using spqrRight_comparison)

@[reassoc]
theorem phi_S : bZeroResolvedSPQRInclS ≫ phi.hom = bZeroSpPhiS.hom ≫ inclS := by
  simp [phi, bZeroResolvedSPQRInclS, inclS]

@[reassoc]
theorem phi_PQR : bZeroResolvedSPQRInclPQR ≫ phi.hom = pqrPhi.hom ≫ inclPQR := by
  simp [phi, bZeroResolvedSPQRInclPQR, inclPQR]

@[reassoc]
theorem phi_P : bZeroResolvedSPQRInclP ≫ phi.hom = pirPhi.hom ≫ inclP := by
  simp only [bZeroResolvedSPQRInclP, Category.assoc, phi_PQR,
    pqrPhi_P_assoc, inclP]

@[reassoc]
theorem phi_Q : bZeroResolvedSPQRInclQ ≫ phi.hom = inclQ := by
  simp only [bZeroResolvedSPQRInclQ, bZeroResolvedPQRInclQ, Category.assoc,
    phi_PQR, pqrPhi_QR_assoc, qrPhi_Q_assoc, inclQ]

@[reassoc]
theorem phi_R : bZeroResolvedSPQRInclR ≫ phi.hom = bZeroReesPhi.hom ≫ inclR := by
  simp only [bZeroResolvedSPQRInclR, bZeroResolvedPQRInclR, Category.assoc,
    phi_PQR, pqrPhi_QR_assoc, qrPhi_R_assoc, inclR]

theorem compatible : spqrLeft ≫ bZeroSpReesToQuadFamily = spqrRight ≫ pqrToQuad := by
  rw [spqrLeft, Category.assoc, bZeroSpPhiS_toQuadFamily, ← spqrRight_comparison,
    Category.assoc, pqrPhi_toQuad]
  exact bZeroResolvedSPQR_maps_compatible

/-- The base map is glued from the independent Rees structure maps;
it is NOT defined by composition with the inverse comparison. -/
def toQuad : Model ⟶ BZeroChart1QuadraticFamily :=
  spanDesc _ _ bZeroSpReesToQuadFamily pqrToQuad compatible

@[reassoc]
theorem inclS_toQuad : inclS ≫ toQuad = bZeroSpReesToQuadFamily := spanι₁_desc ..

@[reassoc]
theorem inclPQR_toQuad : inclPQR ≫ toQuad = pqrToQuad := spanι₂_desc ..

@[reassoc]
theorem phi_toQuad : phi.hom ≫ toQuad = bZeroResolvedSPQRToQuadFamily := by
  apply span_hom_ext bZeroSPPreimageS.ι bZeroSPQRGlueToPQR
  · rw [← Category.assoc, phi_S, Category.assoc, inclS_toQuad,
      bZeroSpPhiS_toQuadFamily, bZeroResolvedSPQRInclS_toQuad]
  · rw [← Category.assoc, phi_PQR, Category.assoc, inclPQR_toQuad,
      pqrPhi_toQuad, bZeroResolvedSPQRInclPQR_toQuad]

@[reassoc]
theorem phi_inv_toQuad : phi.inv ≫ bZeroResolvedSPQRToQuadFamily = toQuad := by
  rw [← phi_toQuad, Iso.inv_hom_id_assoc]

def parameter : Model ⟶ Spec (CommRingCat.of (Polynomial ℂ)) := toQuad ≫ bZeroChart1QuadParameter
def toGlobal : Model ⟶ OriginalPencilGlobalFamily := toQuad ≫ bZeroChart1QuadToGlobal
def structureMap : Model ⟶ Spec (CommRingCat.of ℂ) := toQuad ≫ bZeroChart1QuadStructureMap

@[reassoc]
theorem phi_parameter : phi.hom ≫ parameter = bZeroResolvedSPQRParameter := by
  rw [parameter, ← Category.assoc, phi_toQuad]; rfl

@[reassoc]
theorem phi_toGlobal : phi.hom ≫ toGlobal = bZeroResolvedSPQRToGlobal := by
  rw [toGlobal, ← Category.assoc, phi_toQuad]; rfl

theorem literal_square : toGlobal ≫ originalPencilGlobalFamilyParameter =
    parameter ≫ bZeroIncidenceSquareParameter := by
  rw [toGlobal, Category.assoc, bZeroChart1Quad_literal_square, parameter, Category.assoc]

end SPQRRees
end
end E11Paper1.Chart4
