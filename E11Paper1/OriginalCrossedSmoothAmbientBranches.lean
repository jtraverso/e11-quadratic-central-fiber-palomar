module

public import E11Paper1.OriginalCrossedCoveredSpanIdentification
public import E11Paper1.OriginalSmoothCommonFourCover
public import E11Paper1.OriginalSectorWholeGraphComparisons

@[expose] public section

/-! The two normalized sparse branches have the same image in the ACTUAL
universal smooth ambient atlas on the whole common face. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 10000
namespace OriginalCrossedSmoothAmbientBranches
open OriginalExceptionalFaceLattice OriginalCrossedFaceIntersections OriginalSmoothFaceNormalization
abbrev L := UniversalSectorFan.Lattice
abbrev Common (k f g : Fin 4) := AddMonoidAlgebra (D k) (SparsePair f g)
abbrev Laurent (k : Fin 4) := AddMonoidAlgebra (D k) (Fin 4 → ℤ)
abbrev selected := OriginalSmoothCommonFourCover.selected

def exponent : L →+ (Fin 4 → ℤ) where
  toFun m := ![m 0 + m 1 + m 3, m 0 + m 2 + m 3, m 0 + m 3, 2*m 0 + m 3]
  map_zero' := by funext j; fin_cases j <;> rfl
  map_add' m n := by funext j; fin_cases j <;> simp [Pi.add_apply] <;> ring

def rayLift (r : Fin 4 → ℤ) : L :=
  ![r 0+r 1+r 2+2*r 3,r 0,r 1,r 0+r 1+r 2+r 3,0]

theorem pairing (m : L) (r : Fin 4 → ℤ) :
    spPair (exponent m) r = UniversalSectorFan.pair (rayLift r) m := by
  simp [spPair, UniversalSectorFan.pair, exponent, rayLift, Fin.sum_univ_four, Fin.sum_univ_five]
  ring

theorem lifted_ray (f : Fin 4) (l : Fin 3) :
    rayLift (sparseRay f l) ∈ UniversalSectorFan.rays (selected f) := by
  fin_cases f <;> fin_cases l <;> decide +kernel

def localExponent (f : Fin 4) : UniversalSectorFan.Cone (selected f) →+ sparseDual f where
  toFun m := ⟨exponent m.val, fun l => by rw [pairing]; exact m.property _ (lifted_ray f l)⟩
  map_zero' := Subtype.ext exponent.map_zero
  map_add' m n := Subtype.ext (exponent.map_add m.val n.val)

def pairExponent (f g : Fin 4) := (sparseRestriction f g).comp (localExponent f)

def lambda : L →+ ℤ where
  toFun m := m 0 + m 4
  map_zero' := by simp
  map_add' m n := by simp [Pi.add_apply]; ring

def degree (j : Fin 4) : L →+ ℤ where
  toFun m := exponent m j
  map_zero' := by simp
  map_add' m n := by simp

theorem selected_small (f : Fin 4) : (selected f).val < 8 := by fin_cases f <;> decide +kernel

theorem dual_character (f l : Fin 4) : exponent (UniversalSectorFan.dual (selected f) l.succ) =
    (OriginalSmoothIntrinsicFaceCoordinates.generator f l).val := by
  fin_cases f <;> fin_cases l <;> decide +kernel

theorem dual_lambda (f l : Fin 4) : lambda (UniversalSectorFan.dual (selected f) l.succ) = 0 := by
  fin_cases f <;> fin_cases l <;> decide +kernel

theorem dual_B (f : Fin 4) : exponent (UniversalSectorFan.dual (selected f) 0) = 0 ∧
    lambda (UniversalSectorFan.dual (selected f) 0) = 1 := by
  fin_cases f <;> decide +kernel

def unitCharacter (k : Fin 4) : Multiplicative L →* (D k)ˣ :=
  gradingUnitCharacter lambda (bUnit k) *
    (gradingUnitCharacter (degree 2) (-1) * gradingUnitCharacter (degree 3) (-(delta k)⁻¹))⁻¹

theorem unitCharacter_apply (k : Fin 4) (m : L) :
    unitCharacter k (Multiplicative.ofAdd m) = (bUnit k)^(m 0+m 4) * (scale k (exponent m))⁻¹ := rfl

def restrictedCharacter (k f : Fin 4) : Multiplicative (UniversalSectorFan.Cone (selected f)) →* (D k)ˣ where
  toFun m := unitCharacter k (Multiplicative.ofAdd m.toAdd.val)
  map_one' := (unitCharacter k).map_one
  map_mul' _ _ := (unitCharacter k).map_mul _ _

def commonMap (k : Fin 4) : UniversalSectorFan.K →+* Laurent k :=
  (AddMonoidAlgebra.mapDomainRingHom (D k) exponent).comp
    ((monoidCharacterTwist (unitCharacter k)).toRingHom.comp
      (AddMonoidAlgebra.mapRingHom L (algebraMap ℂ (D k))))

def branch (k f g : Fin 4) : UniversalSectorFan.A (selected f) →+* Common k f g :=
  (AddMonoidAlgebra.mapDomainRingHom (D k) (pairExponent f g)).comp
    ((monoidCharacterTwist (restrictedCharacter k f)).toRingHom.comp
      (AddMonoidAlgebra.mapRingHom _ (algebraMap ℂ (D k))))

def embed (k f g : Fin 4) : Common k f g →+* Laurent k :=
  AddMonoidAlgebra.mapDomainRingHom (D k) (SparsePair f g).subtype

theorem embed_injective (k f g : Fin 4) : Function.Injective (embed k f g) := by
  apply AddMonoidAlgebra.mapDomain_injective
  intro m n h
  exact Subtype.ext h

theorem commonMap_single (k : Fin 4) (m : L) (a : ℂ) :
    commonMap k (AddMonoidAlgebra.single m a) =
      AddMonoidAlgebra.single (exponent m) (algebraMap ℂ (D k) a * ↑(unitCharacter k (Multiplicative.ofAdd m))) := by
  simp only [commonMap, RingHom.comp_apply, AddMonoidAlgebra.mapRingHom_single]
  change AddMonoidAlgebra.mapDomain exponent
    (monoidCharacterTwist (unitCharacter k) (AddMonoidAlgebra.single m (algebraMap ℂ (D k) a))) = _
  rw [monoidCharacterTwist_single, AddMonoidAlgebra.mapDomain_single]

theorem branch_single (k f g : Fin 4) (m : UniversalSectorFan.Cone (selected f)) (a : ℂ) :
    branch k f g (AddMonoidAlgebra.single m a) =
      AddMonoidAlgebra.single (pairExponent f g m) (algebraMap ℂ (D k) a * ↑(unitCharacter k (Multiplicative.ofAdd m.val))) := by
  simp only [branch, RingHom.comp_apply, AddMonoidAlgebra.mapRingHom_single]
  change AddMonoidAlgebra.mapDomain (pairExponent f g)
    (monoidCharacterTwist (restrictedCharacter k f) (AddMonoidAlgebra.single m (algebraMap ℂ (D k) a))) = _
  rw [monoidCharacterTwist_single, AddMonoidAlgebra.mapDomain_single]
  rfl

theorem branch_common (k f g : Fin 4) : (embed k f g).comp (branch k f g) =
    (commonMap k).comp (UniversalSectorFan.embed (UniversalSectorFan.rays (selected f))) := by
  have h (m : UniversalSectorFan.Cone (selected f)) (a : ℂ) :
      embed k f g (branch k f g (AddMonoidAlgebra.single m a)) =
        commonMap k (UniversalSectorFan.embed _ (AddMonoidAlgebra.single m a)) := by
    rw [branch_single, UniversalSectorFan.embed_single, commonMap_single]
    exact AddMonoidAlgebra.mapDomain_single
  apply AddMonoidAlgebra.ringHom_ext
  · intro a; exact h 0 a
  · intro m; exact h m 1

def swapRing (k f g : Fin 4) : Common k g f →+* Common k f g :=
  AddMonoidAlgebra.mapDomainRingHom (D k) (swapSparse g f).toAddMonoidHom

def otherBranch (k f g : Fin 4) := (swapRing k f g).comp (branch k g f)

theorem other_common (k f g : Fin 4) : (embed k f g).comp (otherBranch k f g) =
    (commonMap k).comp (UniversalSectorFan.embed (UniversalSectorFan.rays (selected g))) := by
  have he : (embed k f g).comp (swapRing k f g) = embed k g f := by
    unfold embed swapRing
    rw [← AddMonoidAlgebra.mapDomainRingHom_comp]
    rfl
  rw [otherBranch, ← RingHom.comp_assoc, he, branch_common]

theorem separator_zero (f g : Fin 4) (r : Fin 4 → ℤ) (hr : r ∈ sparseRays f ∩ sparseRays g) :
    spPair (exponent (UniversalSectorFan.separator (selected f) (UniversalSectorFan.weight (selected f) (selected g)))) r = 0 := by
  have hf : rayLift r ∈ UniversalSectorFan.rays (selected f) := by
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hr).1
    exact lifted_ray f l
  have hg : rayLift r ∈ UniversalSectorFan.rays (selected g) := by
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hr).2
    exact lifted_ray g l
  rw [pairing]
  obtain ⟨l,_,hl⟩ := Finset.mem_image.mp hf
  rw [← hl, UniversalSectorFan.separator_pairing]
  have hz : UniversalSectorFan.weight (selected f) (selected g) l = 0 :=
    (UniversalSectorFan.weight_eq_zero _ _ _).mpr (hl.symm ▸ hg)
  rw [hz, Nat.cast_zero]

theorem branch_overlap_unit (k f g : Fin 4) :
    IsUnit (branch k f g (UniversalSectorFan.input.g (selected f) (selected g))) := by
  let m := UniversalSectorFan.denominator (selected f) (UniversalSectorFan.weight (selected f) (selected g))
  let q : SparsePair f g := pairExponent f g m
  let qinv : SparsePair f g := ⟨-q.val, by
    intro r hr
    change 0 ≤ spPair (-(exponent m.val)) r
    have hz := separator_zero f g r hr
    change spPair (exponent m.val) r = 0 at hz
    have hn : spPair (-(exponent m.val)) r = -spPair (exponent m.val) r := by
      simp [spPair, Finset.sum_neg_distrib]
    simp only [hn, hz, neg_zero, le_refl]⟩
  let u := unitCharacter k (Multiplicative.ofAdd m.val)
  have hq : q + qinv = 0 := Subtype.ext (add_neg_cancel q.val)
  have hqi : qinv + q = 0 := Subtype.ext (neg_add_cancel q.val)
  have hu : IsUnit (AddMonoidAlgebra.single q (u : D k)) := by
    refine ⟨⟨AddMonoidAlgebra.single q (u : D k), AddMonoidAlgebra.single qinv (↑u⁻¹ : D k), ?_, ?_⟩,rfl⟩
    · rw [AddMonoidAlgebra.single_mul_single, hq, Units.mul_inv, ← AddMonoidAlgebra.one_def]
    · rw [AddMonoidAlgebra.single_mul_single, hqi, Units.inv_mul, ← AddMonoidAlgebra.one_def]
  change IsUnit (branch k f g (AddMonoidAlgebra.single m 1))
  rw [branch_single, map_one, one_mul]
  exact hu

/-- Equality of ACTUAL ambient morphisms on the whole sparse common face,
without reducing, inverting s, or replacing the source by its dense torus. -/
theorem ambient_agreement (k f g : Fin 4) :
    Spec.map (CommRingCat.ofHom (branch k f g)) ≫ UniversalSectorFan.chart (selected f) =
      Spec.map (CommRingCat.ofHom (otherBranch k f g)) ≫ UniversalSectorFan.chart (selected g) :=
  UniversalSectorFan.input.spec_ι_eq_of_K (embed k f g) (embed_injective k f g)
    (commonMap k) (branch k f g) (otherBranch k f g) (branch_common k f g)
    (other_common k f g) (branch_overlap_unit k f g)
end OriginalCrossedSmoothAmbientBranches
end
end E11Paper1
