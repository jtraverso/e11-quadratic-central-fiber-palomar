module

public import E11Paper1.OriginalSmoothFourVariablePresentation

@[expose] public section

/-! The four selected sparse faces as intrinsic monoid algebras, with the
literal polynomial localization map and its inverse. -/
namespace E11Paper1
noncomputable section
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalSmoothIntrinsicFaceCoordinates
open OriginalExceptionalFaceLattice OriginalSmoothFaceNormalization

def matrix (f : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => spRayVec (spChartRay (sparseChart f) j) i

theorem matrix_det (f : Fin 4) : IsUnit (matrix f).det := by
  fin_cases f <;> decide +kernel

def pairing (f : Fin 4) : (Fin 4 → ℤ) ≃+ (Fin 4 → ℤ) :=
  unimodularLatticeAddEquiv (matrix f).transpose (Matrix.isUnit_det_transpose _ (matrix_det f))

theorem pairing_apply (f : Fin 4) (m : Fin 4 → ℤ) (l : Fin 4) :
    pairing f m l = spPair m (spRayVec (spChartRay (sparseChart f) l)) := by
  rw [pairing, unimodularLatticeAddEquiv_apply]
  simp only [matrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply, spPair]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

def face (f : Fin 4) : Finset (Fin 4) := Finset.univ.image (sparsePosition f)

def coordinatesEquiv (f : Fin 4) : sparseDual f ≃+ faceIntegralOrthant (face f) where
  toFun m := ⟨pairing f m.val, by
    intro j hj
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hj
    rw [pairing_apply]
    exact m.property l⟩
  invFun z := ⟨(pairing f).symm z.val, fun l => by
    have h := z.property (sparsePosition f l) (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩)
    rw [← AddEquiv.apply_symm_apply (pairing f) z.val] at h
    rw [pairing_apply] at h
    exact h⟩
  left_inv m := Subtype.ext ((pairing f).symm_apply_apply m.val)
  right_inv z := Subtype.ext ((pairing f).apply_symm_apply z.val)
  map_add' m n := Subtype.ext (map_add (pairing f) m.val n.val)

def generator (f : Fin 4) (l : Fin 4) : sparseDual f :=
  ⟨spDual (sparseChart f) l, fun j => by
    change 0 ≤ spPair (spDual (sparseChart f) l) (spRayVec (spChartRay (sparseChart f) (sparsePosition f j)))
    rw [spDual_pairing]
    split_ifs <;> norm_num⟩

theorem generator_coordinates (f l : Fin 4) : coordinatesEquiv f (generator f l) =
    faceIntegralOrthantGenerator (face f) l := by
  apply Subtype.ext
  funext j
  change pairing f (spDual (sparseChart f) l) j = (Pi.single l (1 : ℤ) : Fin 4 → ℤ) j
  rw [pairing_apply]
  rw [spDual_pairing]
  simp only [Pi.single_apply]
  split_ifs <;> simp_all

def polynomialHom (R : Type) [CommRing R] (f : Fin 4) :
    MvPolynomial (Fin 4) R →ₐ[R] AddMonoidAlgebra R (sparseDual f) :=
  MvPolynomial.aeval (fun l => AddMonoidAlgebra.single (generator f l) 1)

theorem generator_sum (f : Fin 4) (v : Fin 5) :
    ∑ l : Fin 4, spToricExp (sparseChart f) (character v) l • generator f l = faceCharacter f v := by
  apply Subtype.ext
  change (∑ l : Fin 4, spToricExp (sparseChart f) (character v) l • spDual (sparseChart f) l) = character v
  fin_cases f <;> fin_cases v <;> decide +kernel

theorem polynomialHom_mon (k f : Fin 4) (v : Fin 5) :
    polynomialHom (D k) f (OriginalSmoothFourVariable.mon k f v) = monomial k f v := by
  simp only [OriginalSmoothFourVariable.mon, polynomialHom, map_prod, map_pow, MvPolynomial.aeval_X,
    AddMonoidAlgebra.single_pow, one_pow]
  rw [AddMonoidAlgebra.prod_single]
  simp only [Finset.prod_const_one, generator_sum, monomial]

def localizationIso (R : Type) [CommRing R] (f : Fin 4) :
    Localization.Away (faceComplementPolynomial R (face f)) ≃+* AddMonoidAlgebra R (sparseDual f) :=
  (faceLocalizationPartialOrthantRingEquiv R (face f)).trans
    (AddMonoidAlgebra.mapDomainRingEquiv R (coordinatesEquiv f).symm)

theorem localizationIso_polynomial (R : Type) [CommRing R] (f : Fin 4) :
    (localizationIso R f).toRingHom.comp (algebraMap (MvPolynomial (Fin 4) R) _) =
      (polynomialHom R f).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change localizationIso R f (algebraMap _ _ (MvPolynomial.C c)) = polynomialHom R f (MvPolynomial.C c)
    rw [localizationIso, RingEquiv.trans_apply]
    change AddMonoidAlgebra.mapDomain (coordinatesEquiv f).symm
      (faceLocalizationToPartialOrthantAlgebra R (face f) (algebraMap _ _ (MvPolynomial.C c))) = _
    rw [faceLocalizationToPartialOrthantAlgebra, IsLocalization.Away.lift_eq]
    change AddMonoidAlgebra.mapDomain (coordinatesEquiv f).symm
      (AddMonoidAlgebra.mapDomain (finsuppNatToFaceIntegralOrthant (face f))
        (AddMonoidAlgebra.single 0 c)) = _
    rw [AddMonoidAlgebra.mapDomain_single, map_zero, AddMonoidAlgebra.mapDomain_single, map_zero]
    change AddMonoidAlgebra.single 0 c =
      MvPolynomial.aeval (fun l => AddMonoidAlgebra.single (generator f l) (1 : R)) (MvPolynomial.C c)
    rw [MvPolynomial.aeval_C]
    rfl
  · intro l
    change localizationIso R f (algebraMap _ _ (MvPolynomial.X l)) = _
    rw [localizationIso, RingEquiv.trans_apply]
    change AddMonoidAlgebra.mapDomain (coordinatesEquiv f).symm
      (faceLocalizationToPartialOrthantAlgebra R (face f) (algebraMap _ _ (MvPolynomial.X l))) = _
    rw [faceLocalizationToPartialOrthantAlgebra, IsLocalization.Away.lift_eq,
      polynomialToFaceIntegralOrthantAlgebra_X, AddMonoidAlgebra.mapDomain_single]
    rw [← generator_coordinates, AddEquiv.symm_apply_apply]
    simp [polynomialHom]

end OriginalSmoothIntrinsicFaceCoordinates
end
end E11Paper1
