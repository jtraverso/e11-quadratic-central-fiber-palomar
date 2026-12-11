module

public import E11Paper1.OriginalExceptionalCartierRoot
public import E11Paper1.E11ExceptionalCharacterBridge
public import E11Paper1.BZeroSparseResolutionCharts

@[expose] public section

/-! Exact normalized toric face comparisons. These are intrinsic monoid
algebra isomorphisms for the actual listed boundary rays. Identification with
the coefficient-specialized, descended final-source opens remains separate. -/
namespace E11Paper1
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace OriginalExceptionalFaceLattice

def characterMatrix : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ :=
 ![!![-1,1,1,0;0,0,-1,2;-1,2,0,-1;-1,2,0,0],
   !![0,0,1,0;1,-1,-1,2;1,0,0,-1;1,0,0,0],
   !![0,1,0,0;1,-1,-1,2;1,0,0,-1;1,0,0,0],
   !![0,1,0,0;0,0,1,0;1,0,0,-1;1,0,0,0]]

theorem characterMatrix_unimodular (k : Fin 4) : IsUnit (characterMatrix k).det := by
  fin_cases k <;> decide +kernel

def characterEquiv (k : Fin 4) : (Fin 4 → ℤ) ≃+ (Fin 4 → ℤ) :=
  unimodularLatticeAddEquiv (characterMatrix k) (characterMatrix_unimodular k)

theorem characterEquiv_apply (k : Fin 4) (m : Fin 4 → ℤ) :
    characterEquiv k m = (characterMatrix k).mulVec m :=
  unimodularLatticeAddEquiv_apply _ _ _

def exceptionalCoefficientMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2,0,0,0;2,1,0,0;2,0,1,0;2,1,1,1]
def sparseCoefficientMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,1,0,0;1,0,1,0;1,0,0,1;2,0,0,0]

theorem original_coefficient_matrix (k : Fin 4) :
    characterMatrix k * exceptionalCoefficientMatrix =
      sparseCoefficientMatrix * (globalConeMatrix
        (originalPencilCone (OriginalExceptionalCartier.neighbor k))).transpose := by
  fin_cases k <;> decide +kernel

theorem height_character (k : Fin 4) :
    characterEquiv k (fun _ => 1) = spCharS - spCharD := by
  rw [characterEquiv_apply]
  fin_cases k <;> decide +kernel

theorem cartier_character (k : Fin 4) :
    characterEquiv k (exceptionalCoefficientMatrix.mulVec (originalPencilDualGenerator 0 k).val) =
      -spCharD := by
  rw [characterEquiv_apply]
  fin_cases k <;> decide +kernel

def exceptionalIndex : Fin 4 → Fin 4 → Fin 16 :=
  ![![5,8,11,15], ![2,7,10,14], ![1,4,9,13], ![0,3,6,12]]
def exceptionalCell (k f : Fin 4) : Cell :=
  localCells[(exceptionalIndex k f).val]'(by rw [localCells_length]; exact (exceptionalIndex k f).isLt)
def exceptionalRay (k f : Fin 4) (l : Fin 3) : Fin 4 → ℤ :=
  e11RelativeRayCoord (exceptionalCell k f l.castSucc)
def sparseChart : Fin 4 → BZeroSpChart := ![.cA,.cB,.cC,.m4]
def sparsePosition (f : Fin 4) : Fin 3 → Fin 4 :=
  if f = 3 then ![0,3,2] else fun l => l.castSucc
def sparseRay (f : Fin 4) (l : Fin 3) : Fin 4 → ℤ :=
  spRayVec (spChartRay (sparseChart f) (sparsePosition f l))

theorem ray_transport (k f : Fin 4) (l : Fin 3) :
    (characterMatrix k).transpose.mulVec (sparseRay f l) = exceptionalRay k f l := by
  fin_cases k <;> fin_cases f <;> fin_cases l <;> decide +kernel

theorem sparse_face_coordinate (f : Fin 4) (l : Fin 3) :
    spPair spCharD (sparseRay f l) = 0 := by
  fin_cases f <;> fin_cases l <;> decide +kernel

theorem pairing_transport (k f : Fin 4) (m : Fin 4 → ℤ) (l : Fin 3) :
    spPair (characterEquiv k m) (sparseRay f l) = spPair m (exceptionalRay k f l) := by
  rw [characterEquiv_apply, ← ray_transport]
  simp only [spPair, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def exceptionalDual (k f : Fin 4) : AddSubmonoid (Fin 4 → ℤ) where
  carrier := {m | ∀ l : Fin 3, 0 ≤ spPair m (exceptionalRay k f l)}
  zero_mem' := by intro l; simp [spPair]
  add_mem' := by
    intro a b ha hb l
    simpa only [spPair, Pi.add_apply, add_mul, Finset.sum_add_distrib] using add_nonneg (ha l) (hb l)

def sparseDual (f : Fin 4) : AddSubmonoid (Fin 4 → ℤ) where
  carrier := {m | ∀ l : Fin 3, 0 ≤ spPair m (sparseRay f l)}
  zero_mem' := by intro l; simp [spPair]
  add_mem' := by
    intro a b ha hb l
    simpa only [spPair, Pi.add_apply, add_mul, Finset.sum_add_distrib] using add_nonneg (ha l) (hb l)

def faceEquiv (k f : Fin 4) : exceptionalDual k f ≃+ sparseDual f where
  toFun m := ⟨characterEquiv k m.val, fun l => by rw [pairing_transport]; exact m.property l⟩
  invFun m := ⟨(characterEquiv k).symm m.val, fun l => by
    rw [← pairing_transport, AddEquiv.apply_symm_apply]; exact m.property l⟩
  left_inv m := Subtype.ext ((characterEquiv k).symm_apply_apply m.val)
  right_inv m := Subtype.ext ((characterEquiv k).apply_symm_apply m.val)
  map_add' m n := Subtype.ext ((characterEquiv k).map_add m.val n.val)

/-- Genuine monoid algebra isomorphisms on the four three-dimensional faces of each neighbor. -/
def faceRingIso (k f : Fin 4) :
    AddMonoidAlgebra ℂ (exceptionalDual k f) ≃ₐ[ℂ] AddMonoidAlgebra ℂ (sparseDual f) :=
  AddMonoidAlgebra.domCongr ℂ ℂ (faceEquiv k f)

theorem faceRingIso_single (k f : Fin 4) (m : exceptionalDual k f) (a : ℂ) :
    faceRingIso k f (AddMonoidAlgebra.single m a) =
      AddMonoidAlgebra.single (faceEquiv k f m) a :=
  AddMonoidAlgebra.domCongr_single (faceEquiv k f) m a

def faceSchemeIso (k f : Fin 4) :
    Spec (CommRingCat.of (AddMonoidAlgebra ℂ (sparseDual f))) ≅
      Spec (CommRingCat.of (AddMonoidAlgebra ℂ (exceptionalDual k f))) :=
  Scheme.Spec.mapIso (faceRingIso k f).toRingEquiv.toCommRingCatIso.op

end OriginalExceptionalFaceLattice
end
end E11Paper1
