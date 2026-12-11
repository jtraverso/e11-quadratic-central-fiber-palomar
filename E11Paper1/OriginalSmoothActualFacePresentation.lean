module

public import E11Paper1.RelativePolynomialBaseChange
public import E11Paper1.OriginalSmoothActualCoefficientBase

@[expose] public section

/-! An explicit presentation of the ACTUAL smooth chart after the common
coefficient/root-cover change, including the original coefficient and root maps. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalSmoothActualFacePresentation
open OriginalSmoothActualCoefficientBase OriginalSmoothFaceNormalization

abbrev originalIndex (k : Fin 4) := originalExceptionalNeighbor k
abbrev selectedChart (f : Fin 4) : OriginalSectorCharts.Index :=
  .inl (OriginalExceptionalFaceLattice.sparseChart f)
abbrev F (k f : Fin 4) := OriginalSectorCharts.relation (originalIndex k) (selectedChart f)
abbrev coordinates (f : Fin 4) := OriginalSectorCharts.coordinates (selectedChart f)
abbrev Presentation (k f : Fin 4) :=
  RelativePolynomialBaseChange.Target (F k f) (coordinates f) (polynomialHom k)

def actualBase (k f : Fin 4) : MvPolynomial (Fin 4) ℂ →+*
    OriginalSectorCharts.Ring (originalIndex k) (selectedChart f) :=
  (OriginalSectorCharts.rawPencilHom (originalIndex k) (selectedChart f)).comp
    ((Ideal.Quotient.mk _).comp Polynomial.C)

theorem actualBase_eq (k f : Fin 4) : actualBase k f =
    RelativePolynomialBaseChange.sourceBase (F k f) (coordinates f) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [actualBase, OriginalSectorCharts.rawPencilHom, opIncPencilHom_coefficient,
      RelativePolynomialBaseChange.sourceBase]
    rfl
  · intro j
    simp [actualBase, OriginalSectorCharts.rawPencilHom, opIncPencilHom_coefficient,
      RelativePolynomialBaseChange.sourceBase, OriginalSectorCharts.x, coordinates]

def fromOriginal (k f : Fin 4) : OriginalSectorCharts.Ring (originalIndex k) (selectedChart f) →+*
    Presentation k f := RelativePolynomialBaseChange.fromSource (F k f) (coordinates f) (polynomialHom k)
def coefficient (k f : Fin 4) : D k →+* Presentation k f :=
  RelativePolynomialBaseChange.scalar (F k f) (coordinates f) (polynomialHom k)

theorem actual_isPullback (k f : Fin 4) : IsPullback
    (Spec.map (CommRingCat.ofHom (fromOriginal k f)))
    (Spec.map (CommRingCat.ofHom (coefficient k f)))
    (Spec.map (CommRingCat.ofHom (actualBase k f)))
    (Spec.map (CommRingCat.ofHom (polynomialHom k).toRingHom)) := by
  rw [actualBase_eq]
  exact RelativePolynomialBaseChange.isPullback (F k f) (coordinates f) (polynomialHom k)

def actualIso (k f : Fin 4) : Spec (CommRingCat.of (Presentation k f)) ≅
    pullback (Spec.map (CommRingCat.ofHom (actualBase k f)))
      (Spec.map (CommRingCat.ofHom (polynomialHom k).toRingHom)) := (actual_isPullback k f).isoPullback

@[reassoc]
theorem actualIso_original (k f : Fin 4) : (actualIso k f).hom ≫ pullback.fst _ _ =
    Spec.map (CommRingCat.ofHom (fromOriginal k f)) := (actual_isPullback k f).isoPullback_hom_fst
@[reassoc]
theorem actualIso_coefficient (k f : Fin 4) : (actualIso k f).hom ≫ pullback.snd _ _ =
    Spec.map (CommRingCat.ofHom (coefficient k f)) := (actual_isPullback k f).isoPullback_hom_snd

def x (k f : Fin 4) (j : Fin 4) : Presentation k f :=
  fromOriginal k f (OriginalSectorCharts.x (originalIndex k) (selectedChart f) j)
def s (k f : Fin 4) : Presentation k f :=
  fromOriginal k f (OriginalSectorCharts.s (originalIndex k) (selectedChart f))

theorem coordinate_value (k f : Fin 4) (j : Fin 4) :
    x k f j = coefficient k f (polynomialHom k (MvPolynomial.X j)) := by
  have h := RingHom.congr_fun
    (RelativePolynomialBaseChange.coefficient_square (F k f) (coordinates f) (polynomialHom k)) (MvPolynomial.X j)
  simp only [RelativePolynomialBaseChange.sourceBase, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X] at h
  exact h

theorem d_unit (k f : Fin 4) : IsUnit (x k f 3) := by
  rw [coordinate_value, polynomialHom_X_three]
  exact (coordinateUnit k).isUnit.map (coefficient k f)

theorem sparse_value (k f : Fin 4) :
    fromOriginal k f (opIncSparse (originalIndex k)
      (OriginalSectorCharts.x (originalIndex k) (selectedChart f))) =
      coefficient k f (bUnit k : D k) := by
  have h := RingHom.congr_fun
    (RelativePolynomialBaseChange.coefficient_square (F k f) (coordinates f) (polynomialHom k))
      (originalPencilSmoothSparsePolynomial (originalIndex k))
  have hb : RelativePolynomialBaseChange.sourceBase (F k f) (coordinates f)
      (originalPencilSmoothSparsePolynomial (originalIndex k)) =
      opIncSparse (originalIndex k) (OriginalSectorCharts.x (originalIndex k) (selectedChart f)) := by
    rw [← actualBase_eq]
    exact opIncPencilHom_coefficient (originalIndex k)
      (OriginalSectorCharts.x (originalIndex k) (selectedChart f))
      ((OriginalSectorCharts.s (originalIndex k) (selectedChart f))^2)
      (OriginalSectorCharts.literal_equation (originalIndex k) (selectedChart f)) _
  change fromOriginal k f (RelativePolynomialBaseChange.sourceBase (F k f) (coordinates f)
    (originalPencilSmoothSparsePolynomial (originalIndex k))) =
      coefficient k f (polynomialHom k (originalPencilSmoothSparsePolynomial (originalIndex k))) at h
  rw [hb, polynomialHom_sparse] at h
  exact h

theorem literal_s (k f : Fin 4) :
    Spec.map (CommRingCat.ofHom (fromOriginal k f)) ≫
      OriginalSectorCharts.parameter (originalIndex k) (selectedChart f) =
    Spec.map (CommRingCat.ofHom (principalParameterHom (s k f))) := by
  rw [OriginalSectorCharts.parameter, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, principalParameterHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    change RelativePolynomialBaseChange.fromSource (F k f) (coordinates f) (polynomialHom k)
      (Ideal.Quotient.mk _ (MvPolynomial.C c)) =
      Ideal.Quotient.mk _ (MvPolynomial.C (algebraMap ℂ (D k) c))
    rw [RelativePolynomialBaseChange.fromSource_mk, MvPolynomial.map_C]
  · simp [principalParameterHom, s]

end OriginalSmoothActualFacePresentation
end
end E11Paper1
