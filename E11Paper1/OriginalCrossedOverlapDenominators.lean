module

public import E11Paper1.OriginalCrossedSmoothPairSwap

@[expose] public section

namespace E11Paper1
noncomputable section
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 10000

namespace OriginalCrossedOverlapDenominators
open OriginalCrossedFaceIntersections OriginalExceptionalFaceLattice
open OriginalCrossedIntersectionLocalizations OriginalCrossedSmoothAmbientBranches
open OriginalSmoothFaceNormalization

theorem pair_sub (m n r : Fin 4 → ℤ) : spPair (m - n) r = spPair m r - spPair n r := by
  simp only [spPair, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- On the first entire sparse face, the smooth chart separator differs from
the intrinsic localization denominator by a unit. -/
theorem separator_associated (k f g : Fin 4) :
    ∃ u : (Common k f f)ˣ,
      branch k f f (UniversalSectorFan.input.g (selected f) (selected g)) =
        AddMonoidAlgebra.single (sparseRestriction f f (sparseDenominator f g)) 1 *
          (u : Common k f f) := by
  let m := UniversalSectorFan.denominator (selected f) (UniversalSectorFan.weight (selected f) (selected g))
  let p := pairExponent f f m
  let q := sparseRestriction f f (sparseDenominator f g)
  let d : Fin 4 → ℤ := p.val - q.val
  have hp (r : Fin 4 → ℤ) (hr : r ∈ sparseCommon f f) : spPair d r = 0 := by
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hr).1
    rw [show d = p.val - q.val from rfl, pair_sub]
    exact sub_eq_zero.mpr (OriginalCrossedSmoothPairSwap.separator_pairing f g l)
  let a : SparsePair f f := ⟨d, fun r hr => le_of_eq (hp r hr).symm⟩
  let b : SparsePair f f := ⟨-d, by
    intro r hr
    have hn : spPair (-d) r = -spPair d r := by simp [spPair, Finset.sum_neg_distrib]
    rw [hn, hp r hr, neg_zero]⟩
  let v := unitCharacter k (Multiplicative.ofAdd m.val)
  have hab : a+b = 0 := Subtype.ext (add_neg_cancel d)
  have hba : b+a = 0 := Subtype.ext (neg_add_cancel d)
  have hqa : q + a = p := by
    apply Subtype.ext
    change q.val + (p.val - q.val) = p.val
    abel
  refine ⟨⟨AddMonoidAlgebra.single a (v : D k), AddMonoidAlgebra.single b (↑v⁻¹ : D k), ?_, ?_⟩, ?_⟩
  · rw [AddMonoidAlgebra.single_mul_single, hab, Units.mul_inv, ← AddMonoidAlgebra.one_def]
  · rw [AddMonoidAlgebra.single_mul_single, hba, Units.inv_mul, ← AddMonoidAlgebra.one_def]
  · change branch k f f (AddMonoidAlgebra.single m 1) =
      AddMonoidAlgebra.single q 1 * AddMonoidAlgebra.single a (v : D k)
    rw [branch_single, map_one, one_mul, AddMonoidAlgebra.single_mul_single, one_mul, hqa]
end OriginalCrossedOverlapDenominators
end
end E11Paper1
