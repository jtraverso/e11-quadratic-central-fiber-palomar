module

public import E11Paper1.UnimodularConeSemigroup
public import E11Paper1.D1AffinePencilOpen

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial
open scoped BigOperators
set_option synthInstance.maxHeartbeats 200000

/-! Actual affine rings and pencil equations for all eleven ORIGINAL cones.
The common-torus identities below are NOT gluing on common faces.
No global toric scheme, cover, properness or global pencil is assumed. -/

def originalPencilCone (i : Fin 11) : GlobalCone :=
  globalMaximalCones[i.val]'(by rw [globalMaximalCones_length]; exact i.isLt)

def originalPencilCartierVertex : Fin 11 → DeltaVertex :=
  ![0, 3, 3, 3, 4, 4, 2, 2, 5, 5, 1]

def originalPencilCartierShift (i : Fin 11) : GlobalLatticePoint :=
  -deltaVertexCoord (originalPencilCartierVertex i)

theorem originalPencilCone_zero : originalPencilCone 0 = sigmaE := rfl

theorem originalPencilCone_mem (i : Fin 11) :
    originalPencilCone i ∈ globalMaximalCones :=
  List.getElem_mem _

theorem originalPencilCartierShift_pairing (i : Fin 11) (j : Fin 4) :
    Matrix.mulVec (globalConeMatrix (originalPencilCone i)).transpose
      (originalPencilCartierShift i) j = 1 := by
  fin_cases i <;> fin_cases j <;> decide

theorem originalPencilSparseExponent_nonnegative
    (i : Fin 11) (v : DeltaVertex) (j : Fin 4) :
    0 ≤ Matrix.mulVec (globalConeMatrix (originalPencilCone i)).transpose
      (deltaVertexCoord v + originalPencilCartierShift i) j := by
  fin_cases i <;> fin_cases v <;> fin_cases j <;> decide

abbrev OriginalPencilConeMonoid (i : Fin 11) :=
  integralDualConeSemigroup (globalConeMatrix (originalPencilCone i))

def originalPencilCentralExponent (i : Fin 11) : OriginalPencilConeMonoid i :=
  ⟨originalPencilCartierShift i, fun j => by
    rw [originalPencilCartierShift_pairing]; decide⟩

def originalPencilSparseExponent (i : Fin 11) (v : DeltaVertex) :
    OriginalPencilConeMonoid i :=
  ⟨deltaVertexCoord v + originalPencilCartierShift i,
    originalPencilSparseExponent_nonnegative i v⟩

abbrev OriginalPencilConeAlgebra (i : Fin 11) :=
  AddMonoidAlgebra ℂ (OriginalPencilConeMonoid i)

def originalPencilCentralSection (i : Fin 11) : OriginalPencilConeAlgebra i :=
  AddMonoidAlgebra.single (originalPencilCentralExponent i) 1

def originalPencilSparseSection (i : Fin 11) : OriginalPencilConeAlgebra i :=
  ∑ v : DeltaVertex, AddMonoidAlgebra.single (originalPencilSparseExponent i v) 1

abbrev OriginalPencilChartAlgebra (i : Fin 11) :=
  RawAffinePencilAlgebra (originalPencilCentralSection i) (originalPencilSparseSection i)

def originalPencilChartParameter (i : Fin 11) : OriginalPencilChartAlgebra i :=
  Ideal.Quotient.mk _ X

theorem originalPencilChart_equation (i : Fin 11) :
    Ideal.Quotient.mk _ (C (originalPencilCentralSection i)) +
      originalPencilChartParameter i *
        Ideal.Quotient.mk _ (C (originalPencilSparseSection i)) = 0 := by
  have h : Ideal.Quotient.mk
      (Ideal.span (Set.singleton (rawAffinePencilPolynomial (originalPencilCentralSection i)
        (originalPencilSparseSection i))))
      (rawAffinePencilPolynomial (originalPencilCentralSection i)
        (originalPencilSparseSection i)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let f := Ideal.Quotient.mk (Ideal.span (Set.singleton (rawAffinePencilPolynomial
    (originalPencilCentralSection i) (originalPencilSparseSection i))))
  let a := C (originalPencilCentralSection i)
  let b := C (originalPencilSparseSection i)
  calc
    _ = f a + f (X * b) := congrArg (fun x => f a + x) (map_mul f X b).symm
    _ = f (a + X * b) := (map_add f a (X * b)).symm
    _ = 0 := h

def originalPencilToTorus (i : Fin 11) :
    OriginalPencilConeAlgebra i →ₐ[ℂ] E11AnticanonicalLaurentPolynomial :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (OriginalPencilConeMonoid i).subtype

theorem originalPencilToTorus_single (i : Fin 11)
    (m : OriginalPencilConeMonoid i) (c : ℂ) :
    originalPencilToTorus i (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single m.val c := by
  simp [originalPencilToTorus, AddMonoidAlgebra.mapDomainAlgHom,
    AddMonoidAlgebra.mapDomainRingHom]

theorem e11SparseAnticanonicalSection_eq_sum :
    e11SparseAnticanonicalSection =
      ∑ v : DeltaVertex, AddMonoidAlgebra.single (deltaVertexCoord v) 1 := by
  classical
  ext m
  change (if m ∈ e11SparseAnticanonicalSupport then (1 : ℂ) else 0) =
    (∑ v : DeltaVertex, (Finsupp.single (deltaVertexCoord v) 1 :
      GlobalLatticePoint →₀ ℂ)) m
  simp only [Finsupp.finset_sum_apply, Finsupp.single_apply]
  by_cases hm : m ∈ e11SparseAnticanonicalSupport
  · obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hm
    subst m
    simp [hm, deltaVertexCoord_injective.eq_iff]
  · have hne : ∀ v : DeltaVertex, deltaVertexCoord v ≠ m := by
      intro v hv
      exact hm (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, hv⟩)
    simp [hm, hne]

theorem originalPencilToTorus_central (i : Fin 11) :
    originalPencilToTorus i (originalPencilCentralSection i) =
      AddMonoidAlgebra.single (originalPencilCartierShift i) 1 := by
  exact originalPencilToTorus_single i _ _

theorem originalPencilToTorus_sparse (i : Fin 11) :
    originalPencilToTorus i (originalPencilSparseSection i) =
      AddMonoidAlgebra.single (originalPencilCartierShift i) 1 *
        e11SparseAnticanonicalSection := by
  rw [e11SparseAnticanonicalSection_eq_sum, Finset.mul_sum]
  simp only [originalPencilSparseSection, map_sum, originalPencilToTorus_single,
    AddMonoidAlgebra.single_mul_single, mul_one]
  apply Finset.sum_congr rfl
  intro v _
  change AddMonoidAlgebra.single (deltaVertexCoord v + originalPencilCartierShift i) 1 =
    AddMonoidAlgebra.single (originalPencilCartierShift i + deltaVertexCoord v) 1
  rw [add_comm]

def originalPencilTorusTransitionUnit (i j : Fin 11) :
    E11AnticanonicalLaurentPolynomialˣ where
  val := AddMonoidAlgebra.single
    (originalPencilCartierShift i - originalPencilCartierShift j) 1
  inv := AddMonoidAlgebra.single
    (originalPencilCartierShift j - originalPencilCartierShift i) 1
  val_inv := by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  inv_val := by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]

theorem originalPencilTorusTransition_central (i j : Fin 11) :
    originalPencilToTorus i (originalPencilCentralSection i) =
      (originalPencilTorusTransitionUnit i j : E11AnticanonicalLaurentPolynomial) *
        originalPencilToTorus j (originalPencilCentralSection j) := by
  simp [originalPencilToTorus_central, originalPencilTorusTransitionUnit,
    AddMonoidAlgebra.single_mul_single]

theorem originalPencilTorusTransition_sparse (i j : Fin 11) :
    originalPencilToTorus i (originalPencilSparseSection i) =
      (originalPencilTorusTransitionUnit i j : E11AnticanonicalLaurentPolynomial) *
        originalPencilToTorus j (originalPencilSparseSection j) := by
  rw [originalPencilToTorus_sparse, originalPencilToTorus_sparse, ← mul_assoc]
  congr 1
  simp [originalPencilTorusTransitionUnit, AddMonoidAlgebra.single_mul_single]

def originalPencilTorusPolynomial (i : Fin 11) :
    Polynomial E11AnticanonicalLaurentPolynomial :=
  rawAffinePencilPolynomial
    (originalPencilToTorus i (originalPencilCentralSection i))
    (originalPencilToTorus i (originalPencilSparseSection i))

theorem originalPencilTorusPolynomial_transition (i j : Fin 11) :
    originalPencilTorusPolynomial i =
      C (originalPencilTorusTransitionUnit i j : E11AnticanonicalLaurentPolynomial) *
        originalPencilTorusPolynomial j := by
  unfold originalPencilTorusPolynomial rawAffinePencilPolynomial
  rw [originalPencilTorusTransition_central i j, originalPencilTorusTransition_sparse i j]
  simp only [map_mul]
  ring

theorem originalPencilTorusIdeal_eq (i j : Fin 11) :
    Ideal.span {originalPencilTorusPolynomial i} =
      Ideal.span {originalPencilTorusPolynomial j} := by
  rw [originalPencilTorusPolynomial_transition i j]
  exact Ideal.span_singleton_mul_left_unit
    ((originalPencilTorusTransitionUnit i j).isUnit.map C) _

end
end E11Paper1
