module

public import E11Paper1.OriginalCrossedActualFinalIntersections

@[expose] public section

/-! The intrinsic common-face monoids of R156 identify with coordinate
localizations in the actual exceptional atlas, on the full common ray set. -/
namespace E11Paper1
noncomputable section
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 30000
namespace OriginalCrossedRawCommonFaceCharts
open OriginalCrossedFaceIntersections OriginalExceptionalFaceLattice OriginalExceptionalActualFace

def position (k f g : Fin 4) := boundaryFace ∩ e11AffineChartOverlapFace (atlasIndex k f) (atlasIndex k g)

/-- Boundary positions are common exactly when the actual listed ray is common. -/
theorem common_position (k f g : Fin 4) (l : Fin 3) : l.castSucc ∈ position k f g ↔
    exceptionalRay k f l ∈ exceptionalRays k g := by
  fin_cases k <;> fin_cases f <;> fin_cases g <;> fin_cases l <;> decide +kernel

/-- The literal global refined rays of the two actual boundary-face opens. -/
theorem position_image (k f g : Fin 4) :
    (position k f g).image (e11AffineChartGlobalCell (atlasIndex k f)) =
      boundaryFace.image (e11AffineChartGlobalCell (atlasIndex k f)) ∩
        boundaryFace.image (e11AffineChartGlobalCell (atlasIndex k g)) := by
  fin_cases k <;> fin_cases f <;> fin_cases g <;> decide +kernel

theorem position_self (k f : Fin 4) : position k f f = boundaryFace := by
  rw [position, e11AffineChartOverlapFace_self, Finset.inter_univ]

def globalPairEquiv (k f g : Fin 4) : ExceptionalPair k f g ≃+
    e11AffineChartFaceDualSemigroup (atlasIndex k f) (position k f g) where
  toFun m := ⟨e11LocalToGlobalCharacter m.val, by
    rw [mem_e11AffineChartFaceDualSemigroup_iff_chartMatrix]
    intro l hl
    let p : Fin 3 := ⟨l.val,face_lt_three l (Finset.mem_inter.mp hl).1⟩
    have hp : p.castSucc = l := Fin.ext rfl
    have hg : exceptionalRay k f p ∈ exceptionalRays k g := (common_position k f g p).mp (hp.symm ▸ hl)
    have h : 0 ≤ e11AffineChartPairingEquiv (atlasIndex k f)
        (e11LocalToGlobalCharacter m.val) p.castSucc := by
      rw [local_global_pairing]
      exact m.property _ (Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,hg⟩)
    rw [e11AffineChartPairingEquiv_apply] at h
    exact hp ▸ h⟩
  invFun m := ⟨e11LocalToGlobalCharacter.symm m.val, by
    intro r hr
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hr).1
    have hl : l.castSucc ∈ position k f g := (common_position k f g l).mpr (Finset.mem_inter.mp hr).2
    have h := (mem_e11AffineChartFaceDualSemigroup_iff_chartMatrix
      (atlasIndex k f) (position k f g) m.val).mp m.property l.castSucc hl
    rw [← local_global_pairing, AddEquiv.apply_symm_apply, e11AffineChartPairingEquiv_apply]
    exact h⟩
  left_inv m := Subtype.ext (e11LocalToGlobalCharacter.symm_apply_apply m.val)
  right_inv m := Subtype.ext (e11LocalToGlobalCharacter.apply_symm_apply m.val)
  map_add' m n := Subtype.ext (e11LocalToGlobalCharacter.map_add m.val n.val)

/-- The algebra is the actual coordinate-face localization of the fixed chart. -/
def actualRingIso (R : Type) [CommRing R] (k f g : Fin 4) :
    E11AffineChartFaceLocalizationRing R (atlasIndex k f) (position k f g) ≃+*
      AddMonoidAlgebra R (ExceptionalPair k f g) :=
  (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R (atlasIndex k f) (position k f g)).trans
    (AddMonoidAlgebra.domCongr R R (globalPairEquiv k f g).symm).toRingEquiv

def actualSchemeIso (R : Type) [CommRing R] (k f g : Fin 4) :
    Spec (CommRingCat.of (AddMonoidAlgebra R (ExceptionalPair k f g))) ≅
      E11AffineChartFaceOpen R (atlasIndex k f) (position k f g) :=
  Scheme.Spec.mapIso (actualRingIso R k f g).toCommRingCatIso.op

def globalRestriction (k f g : Fin 4) :
    e11AffineChartFaceDualSemigroup (atlasIndex k f) boundaryFace →+
      e11AffineChartFaceDualSemigroup (atlasIndex k f) (position k f g) where
  toFun m := ⟨m.val, fun r hr => m.property r
    ((Finset.image_subset_image (show position k f g ⊆ boundaryFace from Finset.inter_subset_left)) hr)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Restriction has the actual global character of the fixed atlas. -/
theorem global_character_square (k f g : Fin 4) (m : exceptionalDual k f) :
    globalPairEquiv k f g (exceptionalRestriction k f g m) =
      globalRestriction k f g (OriginalExceptionalActualFace.globalFaceEquiv k f m) := by
  apply Subtype.ext
  rfl

end OriginalCrossedRawCommonFaceCharts
end
end E11Paper1
