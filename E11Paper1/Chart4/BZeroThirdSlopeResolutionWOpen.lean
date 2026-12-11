module

public import E11Paper1.Chart4.BZeroThirdSlopeResolutionGate

@[expose] public section

/-!
# The thirdSlope resolution is unchanged on its actual principal w-open

Actual localization isomorphisms, not completed or field-valued comparisons.
This supplies a genuine open chart for subsequent Q/R gluing. It does not
identify the entire inverse image of D(w), or glue all modified charts.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

abbrev BZeroResolvedWOpenRing :=
  Localization.Away (resX 2 : BZeroResChartRing .w)
abbrev BZeroRawWOpenRing := Localization.Away bZeroSubstW

theorem bZeroResToBlowupW_w_isUnit :
    IsUnit (bZeroResToBlowupW (resX 2)) := by
  rw [bZeroResToBlowupW_X]
  change IsUnit (algebraMap BZeroThirdSlopeSubstRing BZeroRawWOpenRing bZeroSubstW)
  exact IsLocalization.Away.algebraMap_isUnit _

def bZeroResWOpenForward : BZeroResolvedWOpenRing →+* BZeroRawWOpenRing :=
  IsLocalization.Away.lift (resX 2 : BZeroResChartRing .w)
    (g := bZeroResToBlowupW.toRingHom) bZeroResToBlowupW_w_isUnit

theorem bZeroResWOpenForward_map (y : BZeroResChartRing .w) :
    bZeroResWOpenForward (algebraMap _ BZeroResolvedWOpenRing y) =
      bZeroResToBlowupW y := by
  exact IsLocalization.Away.lift_eq _ _ y

theorem bZeroResWOpenForward_back :
    bZeroResWOpenForward.comp bZeroBlowupBackW = RingHom.id BZeroRawWOpenRing := by
  apply IsLocalization.ringHom_ext (Submonoid.powers bZeroSubstW)
  apply RingHom.ext
  intro y
  simp only [RingHom.comp_apply, RingHom.id_apply]
  rw [bZeroBlowupBackW_loc, bZeroResWOpenForward_map]
  exact congrArg (fun f => f y) bZeroResToBlowupW_comp

theorem bZeroResWOpenBack_forward :
    bZeroBlowupBackW.comp bZeroResWOpenForward = RingHom.id BZeroResolvedWOpenRing := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (resX 2 : BZeroResChartRing .w))
  apply RingHom.ext
  intro y
  simp only [RingHom.comp_apply, RingHom.id_apply]
  rw [bZeroResWOpenForward_map]
  exact congrArg (fun f => f y) bZeroBlowupBackW_comp

/-- The resolution chart restricted to w invertible is the actual original raw w-open. -/
def bZeroResWOpenEquiv : BZeroResolvedWOpenRing ≃+* BZeroRawWOpenRing :=
  RingEquiv.ofRingHom bZeroResWOpenForward bZeroBlowupBackW
    bZeroResWOpenForward_back bZeroResWOpenBack_forward

theorem bZeroResWOpenEquiv_fromRaw (y : BZeroThirdSlopeSubstRing) :
    bZeroResWOpenEquiv (algebraMap _ BZeroResolvedWOpenRing (bZeroResFromSubst .w y)) =
      algebraMap _ BZeroRawWOpenRing y := by
  change bZeroResWOpenForward _ = _
  rw [bZeroResWOpenForward_map]
  exact congrArg (fun f => f y) bZeroResToBlowupW_comp

theorem bZeroResWOpenEquiv_symm_map (y : BZeroThirdSlopeSubstRing) :
    bZeroResWOpenEquiv.symm (algebraMap _ BZeroRawWOpenRing y) =
      algebraMap _ BZeroResolvedWOpenRing (bZeroResFromSubst .w y) :=
  bZeroBlowupBackW_loc y

theorem bZeroResWOpenEquiv_complex (c : ℂ) :
    bZeroResWOpenEquiv (algebraMap ℂ BZeroResolvedWOpenRing c) =
      algebraMap ℂ BZeroRawWOpenRing c := by
  change bZeroResWOpenForward _ = _
  rw [IsScalarTower.algebraMap_apply ℂ (BZeroResChartRing .w) BZeroResolvedWOpenRing,
    bZeroResWOpenForward_map, AlgHom.commutes]

def bZeroResWOpenAlgEquiv : BZeroResolvedWOpenRing ≃ₐ[ℂ] BZeroRawWOpenRing where
  __ := bZeroResWOpenEquiv
  commutes' := bZeroResWOpenEquiv_complex

abbrev bZeroThirdSlopeQuadW : BZeroThirdSlopeQuadRing :=
  AdjoinRoot.of _ (chartX 2)
abbrev BZeroQuadWOpenRing := Localization.Away bZeroThirdSlopeQuadW

theorem bZeroThirdSlopeSubstEquiv_w :
    bZeroThirdSlopeSubstEquiv bZeroThirdSlopeQuadW = bZeroSubstW := by
  change bZeroQuadSubstEquiv (bZeroThirdRelations .slope)
    (AdjoinRoot.of _ (Ideal.Quotient.mk _ (MvPolynomial.X 2))) = _
  rw [bZeroQuadSubstEquiv_of]
  simp [BZeroSaturationTask.substVar, Function.update]

/-- Transport from the actual AdjoinRoot localization to its actual raw presentation. -/
def bZeroQuadWOpenToRawEquiv : BZeroQuadWOpenRing ≃ₐ[ℂ] BZeroRawWOpenRing :=
  IsLocalization.algEquivOfAlgEquiv
    (M := Submonoid.powers bZeroThirdSlopeQuadW) BZeroQuadWOpenRing
    (T := Submonoid.powers bZeroSubstW) BZeroRawWOpenRing bZeroThirdSlopeSubstEquiv (by
    rw [Submonoid.map_powers, bZeroThirdSlopeSubstEquiv_w])

theorem bZeroQuadWOpenToRawEquiv_map (y : BZeroThirdSlopeQuadRing) :
    bZeroQuadWOpenToRawEquiv (algebraMap _ BZeroQuadWOpenRing y) =
      algebraMap _ BZeroRawWOpenRing (bZeroThirdSlopeSubstEquiv y) :=
  IsLocalization.algEquivOfAlgEquiv_eq (h := bZeroThirdSlopeSubstEquiv)
    (S := BZeroQuadWOpenRing) (Q := BZeroRawWOpenRing) _ y

/-- The actual original quadratic principal w-open is the resolved chart's w-open. -/
def bZeroQuadWOpenResolutionEquiv : BZeroQuadWOpenRing ≃ₐ[ℂ] BZeroResolvedWOpenRing :=
  bZeroQuadWOpenToRawEquiv.trans bZeroResWOpenAlgEquiv.symm

theorem bZeroQuadWOpenResolutionEquiv_map (y : BZeroThirdSlopeQuadRing) :
    bZeroQuadWOpenResolutionEquiv (algebraMap _ BZeroQuadWOpenRing y) =
      algebraMap _ BZeroResolvedWOpenRing (bZeroResFromQuad .w y) := by
  rw [bZeroQuadWOpenResolutionEquiv, AlgEquiv.trans_apply,
    bZeroQuadWOpenToRawEquiv_map]
  exact bZeroResWOpenEquiv_symm_map _

theorem bZeroQuadWOpenResolutionEquiv_root :
    bZeroQuadWOpenResolutionEquiv (algebraMap BZeroThirdSlopeQuadRing BZeroQuadWOpenRing
      (AdjoinRoot.root _)) =
      algebraMap (BZeroResChartRing .w) BZeroResolvedWOpenRing (resX 2 * resX 3) := by
  rw [bZeroQuadWOpenResolutionEquiv_map, bZeroResFromQuad_root.1]

theorem bZeroQuadWOpenResolutionEquiv_originalCoords (k : Fin 6) :
    bZeroQuadWOpenResolutionEquiv (algebraMap BZeroThirdSlopeQuadRing BZeroQuadWOpenRing
      (AdjoinRoot.of _ (bZeroHomR (chartX k)))) =
      algebraMap _ BZeroResolvedWOpenRing (bZeroResOriginalHom .w (chartX k)) := by
  rw [bZeroQuadWOpenResolutionEquiv_map]
  rfl

def bZeroResolvedWOpenι :
    Spec (CommRingCat.of BZeroResolvedWOpenRing) ⟶ BZeroThirdSlopeResolved :=
  Spec.map (CommRingCat.ofHom (algebraMap (BZeroResChartRing .w) BZeroResolvedWOpenRing)) ≫
    bZeroResι .w

instance bZeroResolvedWOpenι_isOpenImmersion : IsOpenImmersion bZeroResolvedWOpenι := by
  unfold bZeroResolvedWOpenι
  infer_instance

def bZeroQuadWOpenι :
    Spec (CommRingCat.of BZeroQuadWOpenRing) ⟶ BZeroChart1QuadChart .thirdSlope :=
  Spec.map (CommRingCat.ofHom (algebraMap BZeroThirdSlopeQuadRing BZeroQuadWOpenRing))

instance bZeroQuadWOpenι_isOpenImmersion : IsOpenImmersion bZeroQuadWOpenι := by
  unfold bZeroQuadWOpenι
  infer_instance

def bZeroQuadWOpenResolutionIso :
    Spec (CommRingCat.of BZeroResolvedWOpenRing) ≅ Spec (CommRingCat.of BZeroQuadWOpenRing) :=
  haveI := isIso_spec_ringEquiv bZeroQuadWOpenResolutionEquiv.toRingEquiv
  asIso (Spec.map (CommRingCat.ofHom bZeroQuadWOpenResolutionEquiv.toRingEquiv.toRingHom))

theorem bZeroQuadWOpenResolutionIso_toQuad :
    bZeroQuadWOpenResolutionIso.hom ≫ bZeroQuadWOpenι =
      bZeroResolvedWOpenι ≫ bZeroResToQuadChart := by
  change Spec.map (CommRingCat.ofHom bZeroQuadWOpenResolutionEquiv.toRingEquiv.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap _ BZeroQuadWOpenRing)) =
    (Spec.map (CommRingCat.ofHom (algebraMap _ BZeroResolvedWOpenRing)) ≫ bZeroResι .w) ≫
      bZeroResToQuadChart
  rw [Category.assoc, bZeroResι_toQuadChart]
  rw [spec_map_comp_ofHom, spec_map_comp_ofHom]
  congr 2
  exact RingHom.ext bZeroQuadWOpenResolutionEquiv_map

end
end E11Paper1.Chart4
