module

public import E11Paper1.OriginalCrossedFixedFinalOpenComparison
public import E11Paper1.AddSemigroupFaceLocalization

@[expose] public section

/-! Character transport on the full common faces of all selected cones.
The defining inequalities retain every common boundary ray. -/
namespace E11Paper1
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 30000
namespace OriginalCrossedFaceIntersections
open OriginalExceptionalFaceLattice
abbrev Lattice := Fin 4 → ℤ

def sparseRays (f : Fin 4) : Finset Lattice := Finset.univ.image (sparseRay f)
def exceptionalRays (k f : Fin 4) : Finset Lattice := Finset.univ.image (exceptionalRay k f)
def sparseCommon (f g : Fin 4) := sparseRays f ∩ sparseRays g
def exceptionalCommon (k f g : Fin 4) := exceptionalRays k f ∩ exceptionalRays k g

def rayMap (k : Fin 4) (r : Lattice) := (characterMatrix k).transpose.mulVec r

/-- These are the actual intersections of the listed rays, not the torus. -/
theorem common_rays (k f g : Fin 4) : exceptionalCommon k f g =
    (sparseCommon f g).image (rayMap k) := by
  fin_cases k <;> fin_cases f <;> fin_cases g <;> decide +kernel

theorem pair_transport (k : Fin 4) (m r : Lattice) :
    spPair (characterEquiv k m) r = spPair m (rayMap k r) := by
  rw [characterEquiv_apply]
  simp only [spPair, rayMap, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Fin.sum_univ_four]
  ring

def dual (rays : Finset Lattice) : AddSubmonoid Lattice where
  carrier := {m | ∀ r ∈ rays, 0 ≤ spPair m r}
  zero_mem' := by intro r _; simp [spPair]
  add_mem' := by
    intro a b ha hb r hr
    simpa only [spPair, Pi.add_apply, add_mul, Finset.sum_add_distrib] using add_nonneg (ha r hr) (hb r hr)

abbrev SparsePair (f g : Fin 4) := dual (sparseCommon f g)
abbrev ExceptionalPair (k f g : Fin 4) := dual (exceptionalCommon k f g)

def pairEquiv (k f g : Fin 4) : ExceptionalPair k f g ≃+ SparsePair f g where
  toFun m := ⟨characterEquiv k m.val, fun r hr => by
    rw [pair_transport]
    exact m.property _ (by rw [common_rays]; exact Finset.mem_image.mpr ⟨r,hr,rfl⟩)⟩
  invFun m := ⟨(characterEquiv k).symm m.val, fun r hr => by
    rw [common_rays] at hr
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hr
    rw [← pair_transport, AddEquiv.apply_symm_apply]
    exact m.property s hs⟩
  left_inv m := Subtype.ext ((characterEquiv k).symm_apply_apply m.val)
  right_inv m := Subtype.ext ((characterEquiv k).apply_symm_apply m.val)
  map_add' m n := Subtype.ext ((characterEquiv k).map_add m.val n.val)

def sparseRestriction (f g : Fin 4) : sparseDual f →+ SparsePair f g where
  toFun m := ⟨m.val, fun r hr => by
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hr).1
    exact m.property l⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def exceptionalRestriction (k f g : Fin 4) : exceptionalDual k f →+ ExceptionalPair k f g where
  toFun m := ⟨m.val, fun r hr => by
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hr).1
    exact m.property l⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The same global lattice map restricts to every full face intersection. -/
theorem character_square (k f g : Fin 4) :
    (pairEquiv k f g).toAddMonoidHom.comp (exceptionalRestriction k f g) =
      (sparseRestriction f g).comp (faceEquiv k f).toAddMonoidHom := by
  ext m
  rfl

def pairRingIso (R : Type) [CommRing R] (k f g : Fin 4) :
    AddMonoidAlgebra R (ExceptionalPair k f g) ≃ₐ[R] AddMonoidAlgebra R (SparsePair f g) :=
  AddMonoidAlgebra.domCongr R R (pairEquiv k f g)

def faceRingIso (R : Type) [CommRing R] (k f : Fin 4) :=
  AddMonoidAlgebra.domCongr R R (faceEquiv k f)
def exceptionalRingRestriction (R : Type) [CommRing R] (k f g : Fin 4) :=
  AddMonoidAlgebra.mapDomainRingHom R (exceptionalRestriction k f g)
def sparseRingRestriction (R : Type) [CommRing R] (f g : Fin 4) :=
  AddMonoidAlgebra.mapDomainRingHom R (sparseRestriction f g)

theorem ring_square (R : Type) [CommRing R] (k f g : Fin 4) :
    (pairRingIso R k f g).toRingHom.comp (exceptionalRingRestriction R k f g) =
      (sparseRingRestriction R f g).comp (faceRingIso R k f).toRingHom := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro a
    change AddMonoidAlgebra.mapDomain (pairEquiv k f g)
      (AddMonoidAlgebra.mapDomain (exceptionalRestriction k f g) (AddMonoidAlgebra.single 0 a)) =
      AddMonoidAlgebra.mapDomain (sparseRestriction f g)
        (AddMonoidAlgebra.mapDomain (faceEquiv k f) (AddMonoidAlgebra.single 0 a))
    simp only [AddMonoidAlgebra.mapDomain_single, map_zero]
  · intro m
    change AddMonoidAlgebra.mapDomain (pairEquiv k f g)
      (AddMonoidAlgebra.mapDomain (exceptionalRestriction k f g) (AddMonoidAlgebra.single m 1)) =
      AddMonoidAlgebra.mapDomain (sparseRestriction f g)
        (AddMonoidAlgebra.mapDomain (faceEquiv k f) (AddMonoidAlgebra.single m 1))
    simp only [AddMonoidAlgebra.mapDomain_single]
    rfl

/-- Both branches use the same complete intersection, with its literal rays. -/
def swapSparse (f g : Fin 4) : SparsePair f g ≃+ SparsePair g f where
  toFun m := ⟨m.val, fun r hr => m.property r (Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp hr).2,(Finset.mem_inter.mp hr).1⟩)⟩
  invFun m := ⟨m.val, fun r hr => m.property r (Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp hr).2,(Finset.mem_inter.mp hr).1⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def swapExceptional (k f g : Fin 4) : ExceptionalPair k f g ≃+ ExceptionalPair k g f where
  toFun m := ⟨m.val, fun r hr => m.property r (Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp hr).2,(Finset.mem_inter.mp hr).1⟩)⟩
  invFun m := ⟨m.val, fun r hr => m.property r (Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp hr).2,(Finset.mem_inter.mp hr).1⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem pair_swap (k f g : Fin 4) (m : ExceptionalPair k f g) :
    swapSparse f g (pairEquiv k f g m) = pairEquiv k g f (swapExceptional k f g m) := by
  apply Subtype.ext
  rfl

end OriginalCrossedFaceIntersections
end
end E11Paper1
