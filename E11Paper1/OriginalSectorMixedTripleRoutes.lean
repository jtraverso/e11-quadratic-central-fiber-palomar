module

public import E11Paper1.OriginalCrossedWholeTriangles
public import E11Paper1.OriginalSectorTripleDomains

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

namespace OriginalSectorMixedTripleRoutes
open OriginalExceptionalDescendedWholeFaceCover (commonOpen)
open OriginalCrossedForwardGlue OriginalCrossedWholeTriangles
open OriginalSectorWholeGraph OriginalCrossedSmoothGraphBranches

def domain (a b : Fin 4) : OriginalExceptionalFinal.Model.Opens := commonOpen a ⊓ commonOpen b

theorem left_range (a b : Fin 4) : Set.range (domain a b).ι ⊆ commonOpen a := by
  rw [Scheme.Opens.range_ι]
  exact inf_le_left

theorem right_range (a b : Fin 4) : Set.range (domain a b).ι ⊆ commonOpen b := by
  rw [Scheme.Opens.range_ι]
  exact inf_le_right

def left (a b : Fin 4) := opensLift (commonOpen a) (domain a b).ι (left_range a b)
def right (a b : Fin 4) := opensLift (commonOpen b) (domain a b).ι (right_range a b)

theorem enters_pair (a b : Fin 4) :
    Set.range (left a b ≫ forward a) ⊆ originalW (i a) (i b) := by
  rintro _ ⟨x,rfl⟩
  apply (OriginalSectorTripleDomains.membership_iff (i a) (i b) _).mpr
  have h : (left a b ≫ forward a) ≫
      (OriginalSectorGlued.toOriginal (i a) ≫ originalPencilGlobalFamilyChart (i a).succ) =
        (domain a b).ι ≫ OriginalExceptionalFinal.toOriginal := by
    rw [Category.assoc, forward_original, ← Category.assoc, left, opensLift_ι]
  rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
  have hx : (domain a b).ι x ∈ commonOpen b := right_range a b ⟨x,rfl⟩
  rw [OriginalExceptionalNeighborWholeFaceCover.commonOpen_eq_neighbor] at hx
  exact hx

def first (a b : Fin 4) := opensLift (originalW (i a) (i b)) (left a b ≫ forward a) (enters_pair a b)

def viaSmooth (a b : Fin 4) : (domain a b).toScheme ⟶ OriginalSectorGlued.Model (i b) :=
  first a b ≫ (originalIso (i a) (i b)).hom ≫ (originalW (i b) (i a)).ι

def direct (a b : Fin 4) : (domain a b).toScheme ⟶ OriginalSectorGlued.Model (i b) :=
  right a b ≫ forward b

theorem direct_quadratic (a b : Fin 4) :
    direct a b ≫ OriginalSectorGlued.toGlobalQuadratic (i b) =
      (domain a b).ι ≫ OriginalExceptionalFinal.toGlobalQuadratic := by
  rw [direct, Category.assoc, forward_quadratic, ← Category.assoc, right, opensLift_ι]

theorem viaSmooth_quadratic (a b : Fin 4) :
    viaSmooth a b ≫ OriginalSectorGlued.toGlobalQuadratic (i b) =
      (domain a b).ι ≫ OriginalExceptionalFinal.toGlobalQuadratic := by
  simp only [viaSmooth, Category.assoc, OriginalSectorOriginalBase.originalIso_quadratic]
  rw [← Category.assoc, first, opensLift_ι, Category.assoc, forward_quadratic, ← Category.assoc,
    left, opensLift_ι]

end OriginalSectorMixedTripleRoutes
end
end E11Paper1
