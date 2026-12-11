module

public import E11Paper1.OriginalSectorFaceCompatibility
public import E11Paper1.OriginalSectorGluedModels
public import E11Paper1.MonoidCharacterTwist

@[expose] public section

/-! Signed global characters of the actual original pencil. The ambient
coordinate -x3 requires the B-character sign. The same original s is fixed.
Laurent identities here are inputs to identities in full face rings; these
identities do not replace the original face by a dense torus. -/

namespace E11Paper1
noncomputable section
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace OriginalSectorSigned
open OriginalSectorFaces
abbrev L := UniversalSectorFan.Lattice
abbrev K := UniversalSectorFan.K

def extend : GlobalLatticePoint →+ L where
  toFun m v := if h : v.val < 4 then m ⟨v.val, h⟩ else 0
  map_zero' := by ext v; simp
  map_add' m n := by ext v; simp; split <;> rfl

def xCharacter (k : Fin 4) : L := UniversalSectorFan.character (Fin.castLE (by decide) k)

theorem character_extend (i : Fin 10) (m : GlobalLatticePoint) :
    characterEquiv i (extend m) = ∑ k : Fin 4,
      ((globalConeMatrix (originalPencilCone i.succ)).transpose.mulVec m k) • xCharacter k := by
  rw [characterEquiv, unimodularLatticeAddEquiv_apply]
  funext l
  fin_cases l <;>
    simp [extend, latticeMatrix, xCharacter, UniversalSectorFan.character,
      Matrix.mulVec, Matrix.transpose_apply, globalConeMatrix, dotProduct,
      Fin.sum_univ_five, Fin.sum_univ_four, Finset.sum_apply,
      zsmul_eq_mul] <;> ring

def shift (i : Fin 10) : L := extend (originalPencilCartierShift i.succ)

theorem character_shift (i : Fin 10) : characterEquiv i (shift i) =
    2 • UniversalSectorFan.character 4 + UniversalSectorFan.character 5 := by
  rw [shift, character_extend]
  simp only [originalPencilCartierShift_pairing, one_smul]
  exact (by decide +kernel : (∑ k : Fin 4, xCharacter k) =
    2 • UniversalSectorFan.character 4 + UniversalSectorFan.character 5)

theorem inverse_B (i : Fin 10) : (characterEquiv i).symm (UniversalSectorFan.character 5) =
    shift i - 2 • globalRoot := by
  apply (characterEquiv i).injective
  simp only [AddEquiv.apply_symm_apply, map_sub, map_nsmul, character_shift, characterEquiv_root]
  abel

def Bdegree : L →+ ℤ where
  toFun m := m 4
  map_zero' := rfl
  map_add' _ _ := rfl

def toGlobal (i : Fin 10) : K ≃ₐ[ℂ] K :=
  (gradedMonoidTwist Bdegree (-1 : ℂˣ)).trans
    (AddMonoidAlgebra.domCongr ℂ ℂ (characterEquiv i).symm)

theorem toGlobal_single (i : Fin 10) (m : L) (a : ℂ) :
    toGlobal i (AddMonoidAlgebra.single m a) =
      AddMonoidAlgebra.single ((characterEquiv i).symm m) (a * ((-1 : ℂˣ) ^ m 4 : ℂˣ)) := by
  simp only [toGlobal, AlgEquiv.trans_apply, gradedMonoidTwist_single,
    AddMonoidAlgebra.domCongr_single, Bdegree]
  rfl

def globalX (i : Fin 10) (k : Fin 4) : L := (characterEquiv i).symm (xCharacter k)

def ambientAlg (i : Fin 10) : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] K :=
  (toGlobal i).toAlgHom.comp UniversalSectorFan.commonAlg

theorem ambient_original (i : Fin 10) (k : Fin 4) :
    ambientAlg i (OriginalSectorGlued.ambientCoordinates k) =
      AddMonoidAlgebra.single (globalX i k) 1 := by
  fin_cases k <;>
    simp [ambientAlg, OriginalSectorGlued.ambientCoordinates, UniversalSectorFan.commonAlg,
      toGlobal_single, globalX, xCharacter, UniversalSectorFan.character]

theorem ambient_root (i : Fin 10) : ambientAlg i (MvPolynomial.X 4) =
    AddMonoidAlgebra.single globalRoot 1 := by
  simp only [ambientAlg, AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe,
    UniversalSectorFan.commonAlg, MvPolynomial.aeval_X]
  change toGlobal i (AddMonoidAlgebra.single (UniversalSectorFan.character 4) 1) = _
  rw [toGlobal_single]
  have h := (characterEquiv i).symm_apply_apply globalRoot
  rw [characterEquiv_root] at h
  simpa [UniversalSectorFan.character] using congrArg (fun m : L => AddMonoidAlgebra.single m (1 : ℂ)) h

theorem ambient_B (i : Fin 10) : ambientAlg i (MvPolynomial.X 5) =
    -AddMonoidAlgebra.single (shift i - 2 • globalRoot) 1 := by
  simp only [ambientAlg, AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe,
    UniversalSectorFan.commonAlg, MvPolynomial.aeval_X]
  change toGlobal i (AddMonoidAlgebra.single (UniversalSectorFan.character 5) 1) = _
  rw [toGlobal_single, inverse_B]
  simp [UniversalSectorFan.character, ← AddMonoidAlgebra.single_neg]

theorem original_exponent (i : Fin 10) (m : OriginalPencilConeMonoid i.succ) :
    (∑ k : Fin 4, (originalPencilSmoothExponentEquiv i m k) • globalX i k) = extend m.val := by
  apply (characterEquiv i).injective
  rw [map_sum, character_extend]
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_nsmul, globalX, AddEquiv.apply_symm_apply]
  rw [← originalPencilSmoothExponentEquiv_apply i m k, natCast_zsmul]

theorem eval_monomial (i : Fin 10) (a : Fin 4 →₀ ℕ) :
    MvPolynomial.eval₂ (algebraMap ℂ K) (fun k => AddMonoidAlgebra.single (globalX i k) 1)
      (MvPolynomial.monomial a 1) =
        AddMonoidAlgebra.single (∑ k : Fin 4, a k • globalX i k) 1 := by
  rw [MvPolynomial.eval₂_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [AddMonoidAlgebra.single_pow, one_pow]
  simpa only [Finset.prod_const_one] using
    AddMonoidAlgebra.prod_single Finset.univ (fun k : Fin 4 => a k • globalX i k) (fun _ => (1 : ℂ))

def sparse : K := ∑ v : DeltaVertex, AddMonoidAlgebra.single (extend (deltaVertexCoord v)) 1

theorem original_sparse (i : Fin 10) :
    opIncSparse i (fun k => AddMonoidAlgebra.single (globalX i k) 1) =
      AddMonoidAlgebra.single (shift i) 1 * sparse := by
  simp only [opIncSparse, originalPencilSmoothSparsePolynomial, MvPolynomial.eval₂_sum]
  rw [sparse, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [eval_monomial, original_exponent, AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  change extend (deltaVertexCoord v + originalPencilCartierShift i.succ) = _
  rw [map_add]
  exact add_comm _ _

def commonGraph : K := -AddMonoidAlgebra.single (-(2 • globalRoot)) 1 - sparse

theorem graph_image (i : Fin 10) : ambientAlg i (OriginalSectorGlued.graphPolynomial i) =
    AddMonoidAlgebra.single (shift i) 1 * commonGraph := by
  rw [OriginalSectorGlued.graphPolynomial, map_sub, ambient_B,
    opIncSparse_map i (ambientAlg i)]
  have hx : (fun k => ambientAlg i (OriginalSectorGlued.ambientCoordinates k)) =
      (fun k => AddMonoidAlgebra.single (globalX i k) 1) := funext (ambient_original i)
  rw [hx, original_sparse, commonGraph, mul_sub, mul_neg,
    AddMonoidAlgebra.single_mul_single, one_mul, sub_eq_add_neg]
  simp only [sub_eq_add_neg]

/-- The same original root character is fixed by the signed embedding. -/
theorem root_fixed (i : Fin 10) :
    toGlobal i (AddMonoidAlgebra.single (UniversalSectorFan.character 4) 1) =
      AddMonoidAlgebra.single globalRoot 1 := by
  have h := ambient_root i
  simp only [ambientAlg, AlgHom.comp_apply, UniversalSectorFan.commonAlg,
    MvPolynomial.aeval_X] at h
  exact h

end OriginalSectorSigned
end
end E11Paper1
