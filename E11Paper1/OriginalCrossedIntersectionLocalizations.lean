module

public import E11Paper1.OriginalCrossedFaceIntersections

@[expose] public section

/-! The common-face algebras are actual localizations of both adjacent face
algebras. Only rays absent from the intersection contribute denominators. -/
namespace E11Paper1
noncomputable section
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 30000
namespace OriginalCrossedIntersectionLocalizations
open OriginalExceptionalFaceLattice OriginalCrossedFaceIntersections

def denominatorVector (f g : Fin 4) : Lattice :=
  ∑ l : Fin 3, if sparseRay f l ∈ sparseRays g then 0 else
    spDual (sparseChart f) (sparsePosition f l)

theorem denominator_pairing (f g : Fin 4) (l : Fin 3) :
    spPair (denominatorVector f g) (sparseRay f l) =
      if sparseRay f l ∈ sparseRays g then 0 else 1 := by
  fin_cases f <;> fin_cases g <;> fin_cases l <;> decide +kernel

def sparseDenominator (f g : Fin 4) : sparseDual f :=
  ⟨denominatorVector f g, fun l => by rw [denominator_pairing]; split_ifs <;> norm_num⟩

theorem pairing_add (m n r : Lattice) : spPair (m+n) r = spPair m r + spPair n r := by
  simp only [spPair, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem pairing_nsmul (n : ℕ) (m r : Lattice) : spPair (n • m) r = (n : ℤ) * spPair m r := by
  simp only [spPair, Pi.smul_apply, nsmul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

def sparseData (f g : Fin 4) : AddSemigroupLocalizationData (sparseDual f) (SparsePair f g) where
  inclusion := fun _ h => (sparseRestriction f g ⟨_,h⟩).property
  denominator := sparseDenominator f g
  negative_mem := by
    intro r hr
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hr).1
    have hg := (Finset.mem_inter.mp hr).2
    change 0 ≤ spPair (-(denominatorVector f g)) (sparseRay f l)
    have hn : spPair (-(denominatorVector f g)) (sparseRay f l) =
        -spPair (denominatorVector f g) (sparseRay f l) := by simp [spPair, Finset.sum_neg_distrib]
    rw [hn, denominator_pairing, if_pos hg, neg_zero]
  clearing := by
    intro q
    let n := ∑ l : Fin 3, (spPair q.val (sparseRay f l)).natAbs
    refine ⟨n,?_⟩
    intro l
    rw [pairing_add, pairing_nsmul]
    change 0 ≤ spPair q.val (sparseRay f l) + (n : ℤ) * spPair (denominatorVector f g) (sparseRay f l)
    rw [denominator_pairing]
    by_cases h : sparseRay f l ∈ sparseRays g
    · rw [if_pos h, mul_zero, add_zero]
      exact q.property _ (Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩,h⟩)
    · rw [if_neg h, mul_one]
      have hb : (spPair q.val (sparseRay f l)).natAbs ≤ n :=
        Finset.single_le_sum (f := fun j : Fin 3 => (spPair q.val (sparseRay f j)).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      have hc : ((spPair q.val (sparseRay f l)).natAbs : ℤ) ≤ (n : ℤ) := by exact_mod_cast hb
      have ha : -((spPair q.val (sparseRay f l)).natAbs : ℤ) ≤ spPair q.val (sparseRay f l) := by
        rw [Int.natCast_natAbs]
        exact neg_abs_le _
      omega

theorem face_mem_iff (k f : Fin 4) (m : Lattice) : m ∈ exceptionalDual k f ↔
    characterEquiv k m ∈ sparseDual f := by
  constructor
  · intro h l; rw [pairing_transport]; exact h l
  · intro h l; rw [← pairing_transport]; exact h l

theorem pair_mem_iff (k f g : Fin 4) (m : Lattice) : m ∈ ExceptionalPair k f g ↔
    characterEquiv k m ∈ SparsePair f g := by
  constructor
  · intro h r hr
    rw [pair_transport]
    exact h _ (by rw [common_rays]; exact Finset.mem_image.mpr ⟨r,hr,rfl⟩)
  · intro h r hr
    rw [common_rays] at hr
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hr
    rw [← pair_transport]
    exact h s hs

def exceptionalDenominator (k f g : Fin 4) : exceptionalDual k f :=
  (faceEquiv k f).symm (sparseDenominator f g)

def exceptionalData (k f g : Fin 4) :
    AddSemigroupLocalizationData (exceptionalDual k f) (ExceptionalPair k f g) where
  inclusion := fun _ h => (exceptionalRestriction k f g ⟨_,h⟩).property
  denominator := exceptionalDenominator k f g
  negative_mem := by
    apply (pair_mem_iff k f g _).mpr
    change characterEquiv k (-((characterEquiv k).symm (denominatorVector f g))) ∈ SparsePair f g
    rw [map_neg, AddEquiv.apply_symm_apply]
    exact (sparseData f g).negative_mem
  clearing := by
    intro q
    obtain ⟨n,hn⟩ := (sparseData f g).clearing (pairEquiv k f g q)
    refine ⟨n,(face_mem_iff k f _).mpr ?_⟩
    change characterEquiv k (q.val + n • (characterEquiv k).symm (denominatorVector f g)) ∈ sparseDual f
    rw [map_add, map_nsmul, AddEquiv.apply_symm_apply]
    exact hn

/-- Full common face as a localization, retaining common zero coordinates. -/
def sparseLocalization (R : Type) [CommRing R] (f g : Fin 4) :=
  addSemigroupFaceLocalizationEquiv R (sparseData f g)
def exceptionalLocalization (R : Type) [CommRing R] (k f g : Fin 4) :=
  addSemigroupFaceLocalizationEquiv R (exceptionalData k f g)

theorem sparse_localization_square (R : Type) [CommRing R] (f g : Fin 4) :
    (sparseLocalization R f g).toRingHom.comp (algebraMap _ _) = sparseRingRestriction R f g :=
  addSemigroupFaceLocalizationEquiv_comp R (sparseData f g)
theorem exceptional_localization_square (R : Type) [CommRing R] (k f g : Fin 4) :
    (exceptionalLocalization R k f g).toRingHom.comp (algebraMap _ _) = exceptionalRingRestriction R k f g :=
  addSemigroupFaceLocalizationEquiv_comp R (exceptionalData k f g)

end OriginalCrossedIntersectionLocalizations
end
end E11Paper1
