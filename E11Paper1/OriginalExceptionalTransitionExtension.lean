module

public import E11Paper1.OriginalSectorMixedCocycle

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 650000

namespace OriginalExceptionalTransitionExtension
open OriginalSectorWholeGraph (originalW originalIso)
open OriginalSectorTripleDomains (tripleOpen first first_ι transition transition_ι membership_iff)
open OriginalSectorTripleRoutes (exchange exchange_ι direct viaMiddle)
open OriginalExceptionalDescendedWholeFaceCover (commonOpen)
open OriginalCrossedForwardGlue (forward)
open OriginalCrossedWholeTriangles (forward_original)
open OriginalCrossedSmoothGraphBranches (i)


/-- Pull back the already verified smooth cocycle along any map
which lands in the actual triple intersection. -/
theorem smooth_paths {X : Scheme} (j k l : Fin 10)
    (a : X ⟶ (originalW j k).toScheme) (b : X ⟶ (originalW j l).toScheme)
    (c : X ⟶ (originalW k l).toScheme)
    (hab : a ≫ (originalW j k).ι = b ≫ (originalW j l).ι)
    (hac : a ≫ (originalIso j k).hom ≫ (originalW k j).ι = c ≫ (originalW k l).ι) :
    b ≫ (originalIso j l).hom ≫ (originalW l j).ι =
      c ≫ (originalIso k l).hom ≫ (originalW l k).ι := by
  have hT : Set.range (a ≫ (originalW j k).ι) ⊆ tripleOpen j k l := by
    rintro _ ⟨x,rfl⟩
    constructor
    · exact (a x).property
    · rw [hab]
      exact (b x).property
  let p := opensLift (tripleOpen j k l) (a ≫ (originalW j k).ι) hT
  have hι : p ≫ (tripleOpen j k l).ι = a ≫ (originalW j k).ι :=
    opensLift_ι _ _ _
  have ha : p ≫ first j k l = a := by
    apply (cancel_mono (originalW j k).ι).mp
    rw [Category.assoc, first_ι, hι]
  have hb : (p ≫ (exchange j k l).hom) ≫ first j l k = b := by
    apply (cancel_mono (originalW j l).ι).mp
    simp only [Category.assoc, first_ι, exchange_ι, hι, hab]
  have hc : ((p ≫ transition j k l) ≫ (exchange k j l).hom) ≫ first k l j = c := by
    apply (cancel_mono (originalW k l).ι).mp
    simp only [Category.assoc, first_ι, exchange_ι, transition_ι]
    rw [← Category.assoc p, ha, hac]
  have h := congrArg (fun r => p ≫ r ≫ (tripleOpen l j k).ι)
    (OriginalSectorSmoothCocycle.cocycle j k l)
  change p ≫ (direct j k l ≫ (tripleOpen l j k).ι) =
    p ≫ (viaMiddle j k l ≫ (tripleOpen l j k).ι) at h
  simp only [direct, viaMiddle, Category.assoc, exchange_ι, transition_ι] at h
  simpa only [← Category.assoc, hb, hc] using h

abbrev excOpen := OriginalExceptionalNeighborReduction.smoothOpen

def patch (j : Fin 10) (a : Fin 4) : OriginalExceptionalFinal.Model.Opens :=
  excOpen j ⊓ commonOpen a

def toNeighbor (j : Fin 10) (a : Fin 4) : (patch j a).toScheme ⟶ (commonOpen a).toScheme :=
  opensLift (commonOpen a) (patch j a).ι (by rw [Scheme.Opens.range_ι]; exact inf_le_right)

theorem toNeighbor_ι (j : Fin 10) (a : Fin 4) :
    toNeighbor j a ≫ (commonOpen a).ι = (patch j a).ι :=
  opensLift_ι _ _ _

theorem enters (j : Fin 10) (a : Fin 4) :
    Set.range (toNeighbor j a ≫ forward a) ⊆ originalW (i a) j := by
  rintro _ ⟨x,rfl⟩
  apply (membership_iff (i a) j _).mpr
  have h : (toNeighbor j a ≫ forward a) ≫
      (OriginalSectorGlued.toOriginal (i a) ≫ originalPencilGlobalFamilyChart (i a).succ) =
      (patch j a).ι ≫ OriginalExceptionalFinal.toOriginal := by
    rw [Category.assoc, forward_original, ← Category.assoc, toNeighbor_ι]
  rw [← Scheme.Hom.comp_apply, h]
  exact x.property.1

def firstTo (j : Fin 10) (a : Fin 4) :=
  opensLift (originalW (i a) j) (toNeighbor j a ≫ forward a) (enters j a)

def comparison (j : Fin 10) (a : Fin 4) : (patch j a).toScheme ⟶ OriginalSectorGlued.Model j :=
  firstTo j a ≫ (originalIso (i a) j).hom ≫ (originalW j (i a)).ι

theorem comparison_overlap (j : Fin 10) (a b : Fin 4) {X : Scheme}
    (u : X ⟶ (patch j a).toScheme) (v : X ⟶ (patch j b).toScheme)
    (h : u ≫ (patch j a).ι = v ≫ (patch j b).ι) :
    u ≫ comparison j a = v ≫ comparison j b := by
  open OriginalSectorMixedTripleRoutes in
  let w := opensLift (domain a b) (u ≫ (patch j a).ι) (by
    rintro _ ⟨x,rfl⟩
    constructor
    · exact (u x).property.2
    · rw [h]
      exact (v x).property.2)
  have hl : w ≫ OriginalSectorMixedTripleRoutes.left a b = u ≫ toNeighbor j a := by
    apply (cancel_mono (commonOpen a).ι).mp
    simp only [Category.assoc, OriginalSectorMixedTripleRoutes.left, opensLift_ι, toNeighbor_ι, w]
    exact opensLift_ι _ _ _
  have hr : w ≫ OriginalSectorMixedTripleRoutes.right a b = v ≫ toNeighbor j b := by
    apply (cancel_mono (commonOpen b).ι).mp
    simp only [Category.assoc, OriginalSectorMixedTripleRoutes.right, opensLift_ι, toNeighbor_ι, w, h]
  have hab : (w ≫ OriginalSectorMixedTripleRoutes.first a b) ≫ (originalW (i a) (i b)).ι =
      (u ≫ firstTo j a) ≫ (originalW (i a) j).ι := by
    simp only [Category.assoc, OriginalSectorMixedTripleRoutes.first, firstTo, opensLift_ι]
    rw [← Category.assoc, hl, Category.assoc]
  have hac : (w ≫ OriginalSectorMixedTripleRoutes.first a b) ≫
      (originalIso (i a) (i b)).hom ≫ (originalW (i b) (i a)).ι =
      (v ≫ firstTo j b) ≫ (originalW (i b) j).ι := by
    have hh := congrArg (fun r => w ≫ r) (OriginalSectorMixedCocycle.cocycle a b)
    simp only [OriginalSectorMixedTripleRoutes.direct, OriginalSectorMixedTripleRoutes.viaSmooth] at hh
    simp only [Category.assoc, firstTo, opensLift_ι]
    rw [← hh, ← Category.assoc, hr, Category.assoc]
  simpa only [comparison, Category.assoc] using
    smooth_paths (i a) (i b) j (w ≫ OriginalSectorMixedTripleRoutes.first a b)
      (u ≫ firstTo j a) (v ≫ firstTo j b) hab hac

theorem patch_range (j : Fin 10) (a : Fin 4) : Set.range (patch j a).ι ⊆ excOpen j := by
  rw [Scheme.Opens.range_ι]
  exact inf_le_left

theorem patch_cover (j : Fin 10) (x : OriginalExceptionalFinal.Model) (hx : x ∈ excOpen j) :
    ∃ a : Fin 4, x ∈ Set.range (patch j a).ι := by
  obtain ⟨a, ha⟩ := OriginalExceptionalNeighborReduction.final_overlap_neighbor j x hx
  rw [← OriginalExceptionalNeighborWholeFaceCover.commonOpen_eq_neighbor a] at ha
  exact ⟨a, ⟨⟨x, hx, ha⟩, rfl⟩⟩

def toSmooth (j : Fin 10) : (excOpen j).toScheme ⟶ OriginalSectorGlued.Model j :=
  pieceGlue (excOpen j) (fun a : Fin 4 => (patch j a).ι) (patch_range j) (patch_cover j)
    (comparison j) (fun a b u v h => comparison_overlap j a b u v h)

@[reassoc] theorem toSmooth_patch (j : Fin 10) (a : Fin 4) :
    opensLift (excOpen j) (patch j a).ι (patch_range j a) ≫ toSmooth j = comparison j a :=
  pieceMap_pieceGlue (excOpen j) (fun b : Fin 4 => (patch j b).ι) (patch_range j) (patch_cover j)
    (comparison j) (fun b c u v h => comparison_overlap j b c u v h) a

theorem comparison_quadratic (j : Fin 10) (a : Fin 4) :
    comparison j a ≫ OriginalSectorGlued.toGlobalQuadratic j =
      (patch j a).ι ≫ OriginalExceptionalFinal.toGlobalQuadratic := by
  simp only [comparison, Category.assoc, OriginalSectorOriginalBase.originalIso_quadratic]
  rw [← Category.assoc (firstTo j a), firstTo, opensLift_ι, Category.assoc,
    OriginalCrossedWholeTriangles.forward_quadratic, ← Category.assoc, toNeighbor_ι]

theorem toSmooth_quadratic (j : Fin 10) :
    toSmooth j ≫ OriginalSectorGlued.toGlobalQuadratic j =
      (excOpen j).ι ≫ OriginalExceptionalFinal.toGlobalQuadratic := by
  apply pieceGlue_hom_ext (excOpen j) (fun b : Fin 4 => (patch j b).ι) (patch_range j) (patch_cover j)
  intro a
  rw [← Category.assoc, toSmooth_patch, comparison_quadratic, ← Category.assoc, opensLift_ι]

end OriginalExceptionalTransitionExtension
end
end E11Paper1


