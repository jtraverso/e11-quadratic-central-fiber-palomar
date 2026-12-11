module

public import E11Paper1.OriginalExceptionalFractionOpen
public import E11Paper1.OriginalFinalLaurentSections

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 70000
set_option synthInstance.maxHeartbeats 25000

namespace OriginalExceptionalFractionModel
open OriginalExceptionalFractionOpen (Target Common toCommon)
open OriginalExceptionalCommonPrincipalOpen (gammaBase toBase base_range)
open OriginalExceptionalCommonRoot (leftHom)
open OriginalExceptionalDescendedWholeFaceCover (commonOpen)
open OriginalExceptionalNeighborWholeFaceCover (base_identification)

abbrev Model := OriginalExceptionalFinal.Model
abbrev toTarget := OriginalExceptionalFinal.toQuadraticSpec
abbrev Coeff := Spec (CommRingCat.of (OriginalPencilOpenCoefficients 0))

def commonTarget (k : Fin 4) : Scheme := Spec (CommRingCat.of (Common k))

def inclusion (k : Fin 4) : commonTarget k ⟶ Spec (CommRingCat.of Target) :=
  Spec.map (CommRingCat.ofHom (toCommon k))

def coefficients : Spec (CommRingCat.of Target) ⟶ Coeff :=
  Spec.map (CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C (originalPencilOpenParameter 0))))

def commonCoefficients (k : Fin 4) : commonTarget k ⟶
    Spec (CommRingCat.of (OriginalExceptionalCommonRoot.Coefficients k)) :=
  Spec.map (CommRingCat.ofHom
    (AdjoinRoot.of (X ^ 2 - C (leftHom k (originalPencilOpenParameter 0)))))

theorem coefficient_square (k : Fin 4) :
    IsPullback (commonCoefficients k) (inclusion k) (toBase k) coefficients :=
  quadraticEquation_isPullback (leftHom k) (originalPencilOpenParameter 0)

private theorem commonOpen_preimage (k : Fin 4) :
    (commonOpen k : Set Model) = (toTarget ≫ coefficients) ⁻¹' Set.range (toBase k) := by
  let U : Coeff.Opens := PrimeSpectrum.basicOpen (gammaBase k)
  have e : toTarget ≫ coefficients = OriginalExceptionalDescendedWholeFaceCover.base :=
    base_identification
  calc
    (commonOpen k : Set Model) = (toTarget ≫ coefficients) ⁻¹' (U : Set Coeff) :=
      (congrArg (fun p : Model ⟶ Coeff => p ⁻¹' (U : Set Coeff)) e).symm
    _ = _ := congrArg (fun s : Set Coeff => (toTarget ≫ coefficients) ⁻¹' s) (base_range k).symm

theorem modelCoefficient_range (k : Fin 4) :
    Set.range ((commonOpen k).ι ≫ (toTarget ≫ coefficients)) ⊆ Set.range (toBase k) := by
  rintro _ ⟨x, rfl⟩
  have hx : (commonOpen k).ι x ∈ (commonOpen k : Set Model) := x.property
  change (commonOpen k).ι x ∈ (toTarget ≫ coefficients) ⁻¹' Set.range (toBase k)
  exact (commonOpen_preimage k) ▸ hx

def toCommonCoefficients (k : Fin 4) : (commonOpen k).toScheme ⟶
    Spec (CommRingCat.of (OriginalExceptionalCommonRoot.Coefficients k)) :=
  IsOpenImmersion.lift (toBase k) ((commonOpen k).ι ≫ (toTarget ≫ coefficients)) (modelCoefficient_range k)

theorem modelCoefficient_square (k : Fin 4) :
    IsPullback (toCommonCoefficients k) (commonOpen k).ι (toBase k) (toTarget ≫ coefficients) :=
  isPullback_opens_of_range (toTarget ≫ coefficients) (toBase k) (commonOpen k)
    (commonOpen_preimage k) (modelCoefficient_range k)

/-- The map from the actual descended exceptional open to the quadratic
localization of the original target. -/
def toCommonTarget (k : Fin 4) : (commonOpen k).toScheme ⟶ commonTarget k :=
  (coefficient_square k).lift (toCommonCoefficients k) ((commonOpen k).ι ≫ toTarget)
    ((modelCoefficient_square k).w.trans (Category.assoc _ _ _).symm)

/-- The full open in the descended exceptional atlas is the base change
of the principal quadratic localization. -/
theorem model_isPullback (k : Fin 4) :
    IsPullback (toCommonTarget k) (commonOpen k).ι (inclusion k) toTarget :=
  (modelCoefficient_square k).of_right' (coefficient_square k)

@[reassoc] theorem toCommonTarget_over_target (k : Fin 4) :
    toCommonTarget k ≫ inclusion k = (commonOpen k).ι ≫ toTarget :=
  (model_isPullback k).w

open OriginalFinalNormalizationCharts (chart specIso Source)
open OriginalFinalGlobalGlue (ι toGlobalQuadratic)

/-- The exceptional model is the restriction to the original quadratic
spectrum through its chosen chart map. -/
theorem target_isPullback :
    IsPullback (ι none) toTarget toGlobalQuadratic (chart none) := by
  refine OriginalFinalExceptionalRestriction.exceptional_chart_isPullback.of_iso'
    (Iso.refl _) (Iso.refl _) (specIso none) (Iso.refl _) ?_ ?_ ?_ ?_
  all_goals simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  all_goals rfl

/-- The same open is also the pullback from the original global pencil
along the projection of the glued final model. -/
theorem global_isPullback (k : Fin 4) :
    IsPullback (toCommonTarget k) ((commonOpen k).ι ≫ ι none) (inclusion k ≫ chart none)
      toGlobalQuadratic :=
  (model_isPullback k).paste_vert target_isPullback.flip

/-- Restriction from the actual exceptional normalization input sections
to one of the four opens of the descended exceptional model. -/
def sectionRestriction (k : Fin 4) : Source none ⟶ Γ((commonOpen k).toScheme, ⊤) :=
  (OriginalFinalLaurentSections.sectorSections none).hom ≫ (commonOpen k).ι.appTop


open OriginalFinalNormalizationCharts (targetOpen targetSections)
open OriginalFinalLaurentSections (sectorSections)

private theorem sectorRestriction_appLE :
    ∃ h : (⊤ : Model.Opens) ≤ ι none ⁻¹ᵁ (toGlobalQuadratic ⁻¹ᵁ targetOpen none),
      (sectorSections none).hom = (ι none).appLE _ ⊤ h := by
  unfold sectorSections
  rw [Iso.trans_hom, Scheme.Hom.appIso_hom']
  exact ⟨_, Scheme.Hom.map_appLE _ _ _⟩

private theorem congr_appLE {X Y : Scheme} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

private theorem restrict_base (k : Fin 4) :
    toGlobalQuadratic.app (targetOpen none) ≫ sectionRestriction k =
      ((chart none).appIso ⊤).hom ≫ (toCommonTarget k ≫ inclusion k).appTop := by
  let g := toGlobalQuadratic
  let U := targetOpen none
  let j := ι none
  let w := (commonOpen k).ι
  let c := chart none
  let p := toCommonTarget k ≫ inclusion k
  have e : (w ≫ j) ≫ g = p ≫ c :=
    (global_isPullback k).w.symm.trans (Category.assoc _ _ _).symm
  obtain ⟨hj, ej⟩ := sectorRestriction_appLE
  have hw : w.appTop = w.appLE ⊤ ⊤ le_rfl := Scheme.Hom.app_eq_appLE w
  have hp : p.appTop = p.appLE ⊤ ⊤ le_rfl := Scheme.Hom.app_eq_appLE p
  let hwTop : ⊤ ≤ w ⁻¹ᵁ ⊤ := le_rfl
  let hpTop : ⊤ ≤ p ⁻¹ᵁ ⊤ := le_rfl
  let hcTop := (Scheme.Hom.preimage_image_eq c ⊤).ge
  let hLeft : ⊤ ≤ (w ≫ j) ⁻¹ᵁ (g ⁻¹ᵁ U) :=
    hwTop.trans ((TopologicalSpace.Opens.map w.base).map (homOfLE hj)).le
  let hRight : ⊤ ≤ (p ≫ c) ⁻¹ᵁ U :=
    hpTop.trans ((TopologicalSpace.Opens.map p.base).map (homOfLE hcTop)).le
  change g.app U ≫ (sectorSections none).hom ≫ w.appTop = (c.appIso ⊤).hom ≫ p.appTop
  calc
    _ = g.app U ≫ j.appLE (g ⁻¹ᵁ U) ⊤ hj ≫ w.appLE ⊤ ⊤ hwTop :=
      congrArg₂ (fun m n => g.app U ≫ m ≫ n) ej hw
    _ = g.app U ≫ (w ≫ j).appLE (g ⁻¹ᵁ U) ⊤ hLeft :=
      congrArg (fun m => g.app U ≫ m) (Scheme.Hom.appLE_comp_appLE w j _ ⊤ ⊤ hj hwTop)
    _ = ((w ≫ j) ≫ g).appLE U ⊤ hLeft := (Scheme.Hom.comp_appLE (w ≫ j) g U ⊤ hLeft).symm
    _ = (p ≫ c).appLE U ⊤ hRight := congr_appLE e U ⊤ hLeft hRight
    _ = c.appLE U ⊤ hcTop ≫ p.appLE ⊤ ⊤ hpTop := (Scheme.Hom.appLE_comp_appLE p c U ⊤ ⊤ hcTop hpTop).symm
    _ = _ := congrArg₂ (· ≫ ·) (Scheme.Hom.appIso_hom' c ⊤).symm hp.symm

/-- Restriction of the exceptional input sections is compatible with the
map from the original quadratic target into its principal localization. -/
theorem sectionRestriction_over_target (k : Fin 4) :
    (targetSections none).hom ≫ toGlobalQuadratic.app (targetOpen none) ≫ sectionRestriction k =
      CommRingCat.ofHom (toCommon k) ≫ (Scheme.ΓSpecIso (CommRingCat.of (Common k))).inv ≫
        (toCommonTarget k).appTop := by
  rw [restrict_base]
  simp only [targetSections, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Scheme.Hom.comp_appTop]
  let e := (chart none).appIso ⊤
  let sourceSections := (Scheme.ΓSpecIso (CommRingCat.of Target)).inv
  let rest := (inclusion k).appTop ≫ (toCommonTarget k).appTop
  exact (congrArg (fun m => sourceSections ≫ m) (e.inv_hom_id_assoc rest)).trans
    (Scheme.ΓSpecIso_inv_naturality_assoc (CommRingCat.ofHom (toCommon k)) (toCommonTarget k).appTop).symm

end OriginalExceptionalFractionModel
end
end E11Paper1
