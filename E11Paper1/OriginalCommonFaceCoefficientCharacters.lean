module

public import E11Paper1.OriginalExceptionalCoefficientPullback
public import E11Paper1.OriginalSmoothNormalizedCoefficientPullback

@[expose] public section

/-! Extend the ACTUAL exceptional coefficient character map to the WHOLE
original common face monoid. Negative Cartier exponents are retained. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalCommonFaceCoefficientCharacters
open OriginalExceptionalFaceLattice OriginalExceptionalCartier
  OriginalExceptionalActualCartierUnit OriginalExceptionalFaceCoefficients
abbrev CommonMonoid (k : Fin 4) := originalPencilRayDualMonoid (originalPencilCommonRays 0 (neighbor k))
abbrev CommonRing (k : Fin 4) := OriginalPencilCommonFaceAlgebra 0 (neighbor k)
def localizationData (k : Fin 4) := originalPencilRayFaceLocalizationData 0
  (originalPencilCommonRays 0 (neighbor k)) Finset.inter_subset_left

def pairHom (k f : Fin 4) (l : Fin 3) : GlobalLatticePoint →+ ℤ where
  toFun m := spPair (exceptionalCoefficientMatrix.mulVec m) (exceptionalRay k f l)
  map_zero' := by simp [spPair]
  map_add' m n := by simp [Matrix.mulVec_add, spPair, add_mul, Finset.sum_add_distrib]

theorem denominator_zero (k f : Fin 4) (l : Fin 3) :
    pairHom k f l (localizationData k).denominator.val = 0 := by
  fin_cases k <;> fin_cases f <;> fin_cases l <;> decide +kernel

theorem common_nonnegative (k f : Fin 4) (m : CommonMonoid k) (l : Fin 3) :
    0 ≤ spPair (exceptionalCoefficientMatrix.mulVec m.val) (exceptionalRay k f l) := by
  obtain ⟨n,hn⟩ := (localizationData k).clearing m
  have hp := (restrictedCharacter k f ⟨m.val + n • (localizationData k).denominator.val,hn⟩).property l
  rw [restrictedCharacter_value, actualCharacter_value] at hp
  change 0 ≤ pairHom k f l (m.val + n • (localizationData k).denominator.val) at hp
  change 0 ≤ pairHom k f l m.val
  simpa only [map_add, map_nsmul, denominator_zero, nsmul_zero, add_zero] using hp

def exceptionalCharacter (k f : Fin 4) : CommonMonoid k →+ exceptionalDual k f where
  toFun m := ⟨exceptionalCoefficientMatrix.mulVec m.val,common_nonnegative k f m⟩
  map_zero' := by
    apply Subtype.ext
    simpa only [AddSubmonoid.coe_zero] using Matrix.mulVec_zero exceptionalCoefficientMatrix
  map_add' m n := by
    apply Subtype.ext
    simpa only [AddSubmonoid.coe_add] using Matrix.mulVec_add exceptionalCoefficientMatrix m.val n.val

def smoothCharacter (k f : Fin 4) : CommonMonoid k →+ sparseDual f :=
  (faceEquiv k f).toAddMonoidHom.comp (exceptionalCharacter k f)

theorem smoothCharacter_value (k f : Fin 4) (m : CommonMonoid k) :
    (smoothCharacter k f m).val = sparseCoefficientMatrix.mulVec
      (originalPencilSmoothPairingEquiv (originalExceptionalNeighbor k) m.val) := by
  change characterEquiv k (exceptionalCoefficientMatrix.mulVec m.val) = _
  rw [characterEquiv_apply, Matrix.mulVec_mulVec, original_coefficient_matrix,
    ← Matrix.mulVec_mulVec, originalPencilSmoothPairingEquiv_apply]
  rfl

def exceptionalHom (k f : Fin 4) : CommonRing k →+* FaceRing k f :=
  AddMonoidAlgebra.mapDomainRingHom ℂ (exceptionalCharacter k f)
def smoothHom (k f : Fin 4) : CommonRing k →+* AddMonoidAlgebra ℂ (sparseDual f) :=
  AddMonoidAlgebra.mapDomainRingHom ℂ (smoothCharacter k f)

theorem exceptionalHom_single (k f : Fin 4) (m : CommonMonoid k) (c : ℂ) :
    exceptionalHom k f (AddMonoidAlgebra.single m c) = AddMonoidAlgebra.single (exceptionalCharacter k f m) c :=
  AddMonoidAlgebra.mapDomain_single

theorem smoothHom_single (k f : Fin 4) (m : CommonMonoid k) (c : ℂ) :
    smoothHom k f (AddMonoidAlgebra.single m c) = AddMonoidAlgebra.single (smoothCharacter k f m) c :=
  AddMonoidAlgebra.mapDomain_single

/-- Exact compatibility for ALL common-face polynomials, including negative
Cartier exponents; not merely on the original positive cone. -/
theorem cross_coefficient (k f : Fin 4) : (faceRingIso k f).toRingHom.comp (exceptionalHom k f) = smoothHom k f := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, exceptionalHom_single, smoothHom_single]
    change faceRingIso k f (AddMonoidAlgebra.single _ c) = _
    rw [faceRingIso_single]
    rfl
  · intro m
    simp only [RingHom.comp_apply, exceptionalHom_single, smoothHom_single]
    change faceRingIso k f (AddMonoidAlgebra.single _ 1) = _
    rw [faceRingIso_single]
    rfl

theorem original_left_square (k f : Fin 4) : (exceptionalHom k f).comp
    (originalPencilCommonFaceLeft 0 (neighbor k)) = toricCoefficient k f := by
  have h (m : OriginalPencilConeMonoid 0) (c : ℂ) :
      ((exceptionalHom k f).comp (originalPencilCommonFaceLeft 0 (neighbor k))) (AddMonoidAlgebra.single m c) =
        toricCoefficient k f (AddMonoidAlgebra.single m c) := by
    change exceptionalHom k f
      (originalPencilRayFaceRestriction 0 (originalPencilCommonRays 0 (neighbor k))
        Finset.inter_subset_left (AddMonoidAlgebra.single m c)) = _
    have he := originalPencilRayFaceRestriction_single 0
      (originalPencilCommonRays 0 (neighbor k)) Finset.inter_subset_left m c
    refine (congrArg (exceptionalHom k f) he).trans
      ((exceptionalHom_single k f _ c).trans (?_ : _ = _))
    rw [toricCoefficient_single]
    congr 1
    apply Subtype.ext
    change exceptionalCoefficientMatrix.mulVec m.val = (restrictedCharacter k f m).val
    rw [restrictedCharacter_value, actualCharacter_value]
  exact AddMonoidAlgebra.ringHom_ext (h 0) (fun m => h m 1)

end OriginalCommonFaceCoefficientCharacters
end
end E11Paper1
