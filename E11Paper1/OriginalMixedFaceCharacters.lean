module

public import E11Paper1.OriginalMixedRawFace
public import E11Paper1.OriginalMixedSignedCharacters
public import E11Paper1.OriginalExceptionalActualCartierUnit

@[expose] public section

namespace E11Paper1
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 350000

namespace OriginalMixedFaceCharacters
open OriginalExceptionalFaceLattice OriginalExceptionalActualFace
open OriginalMixedSignedCharacters (gammaCharacter rawCharacter rootPower raw_character_global)
open OriginalCrossedSmoothAmbientBranches (L localExponent selected)
open OriginalMixedRawFace (rays RingOf left_subset right_subset)

theorem gamma_zero (k f : Fin 4) (l : Fin 3) :
    spPair (gammaCharacter k) (exceptionalRay k f l) = 0 := by
  have h := OriginalExceptionalActualCartierUnit.gamma_pairing_zero k f l
  rwa [OriginalExceptionalActualCartierUnit.restrictedCharacter_value,
    OriginalExceptionalFaceCoefficients.actualCharacter_value] at h

def corrected (k f : Fin 4) (m : UniversalSectorFan.Cone (selected f)) : exceptionalDual k f :=
  ⟨rawCharacter k m.val, by
    intro l
    let p : exceptionalDual k f := (faceEquiv k f).symm (localExponent f m)
    have h : spPair (rootPower m.val • gammaCharacter k) (exceptionalRay k f l) = 0 := by
      have hz := gamma_zero k f l
      have hmul : spPair (rootPower m.val • gammaCharacter k) (exceptionalRay k f l) =
          rootPower m.val * spPair (gammaCharacter k) (exceptionalRay k f l) := by
        simp only [spPair, Pi.smul_apply, zsmul_eq_mul, mul_assoc, Finset.mul_sum]
        rfl
      rw [hmul, hz, mul_zero]
    change 0 ≤ spPair (p.val + rootPower m.val • gammaCharacter k) (exceptionalRay k f l)
    rw [spPair_add, h, add_zero]
    exact p.property l⟩

def restrictLeft (a f b g : Fin 4) (m : UniversalSectorFan.Cone (selected f)) :
    refinedFaceDualSemigroup (rays a f b g) :=
  OriginalMixedRawFace.inclusion (left_subset a f b g boundaryFace Finset.inter_subset_left)
    (globalFaceEquiv a f (corrected a f m))

def restrictRight (a f b g : Fin 4) (m : UniversalSectorFan.Cone (selected g)) :
    refinedFaceDualSemigroup (rays a f b g) :=
  OriginalMixedRawFace.inclusion (right_subset a f b g boundaryFace Finset.inter_subset_left)
    (globalFaceEquiv b g (corrected b g m))

/-- Both normalized exponents define the same regular character on the entire
intrinsic common face whenever the local chart characters represent the same
global character. -/
theorem character_agreement (a f b g : Fin 4) (z : L)
    (m : UniversalSectorFan.Cone (selected f)) (n : UniversalSectorFan.Cone (selected g))
    (hm : m.val = OriginalSectorFaces.characterEquiv (originalExceptionalNeighbor a) z)
    (hn : n.val = OriginalSectorFaces.characterEquiv (originalExceptionalNeighbor b) z) :
    restrictLeft a f b g m = restrictRight a f b g n := by
  apply Subtype.ext
  change e11LocalToGlobalCharacter (rawCharacter a m.val) =
    e11LocalToGlobalCharacter (rawCharacter b n.val)
  rw [hm, hn, raw_character_global, raw_character_global]

theorem monomial_agreement (a f b g : Fin 4) (z : L) (c : ℂ)
    (m : UniversalSectorFan.Cone (selected f)) (n : UniversalSectorFan.Cone (selected g))
    (hm : m.val = OriginalSectorFaces.characterEquiv (originalExceptionalNeighbor a) z)
    (hn : n.val = OriginalSectorFaces.characterEquiv (originalExceptionalNeighbor b) z) :
    (AddMonoidAlgebra.single (restrictLeft a f b g m) c : RingOf a f b g) =
      AddMonoidAlgebra.single (restrictRight a f b g n) c := by
  rw [character_agreement a f b g z m n hm hn]

end OriginalMixedFaceCharacters
end
end E11Paper1

