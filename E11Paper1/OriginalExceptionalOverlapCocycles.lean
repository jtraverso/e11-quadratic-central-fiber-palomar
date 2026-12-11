module

public import E11Paper1.OriginalExceptionalTransitionExtension
public import E11Paper1.OriginalFinalTransitionCocycles

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 700000

namespace OriginalExceptionalOverlapCocycles
open OriginalExceptionalTransitionExtension
open OriginalSectorWholeGraph (originalW originalIso)
open OriginalExceptionalDescendedWholeFaceCover (commonOpen)
open OriginalCrossedSmoothGraphBranches (i)
open OriginalCrossedForwardGlue (forward)
open OriginalSectorTripleDomains (membership_iff)
open OriginalFinalSectorGraphTransport (modelIso)
open OriginalFinalTransitionCocycles (smoothOpen smoothOpenIso smoothPair smoothOpenIso_inv_ι)

abbrev graphBase (j : Fin 10) :=
  OriginalSectorGlued.toOriginal j ≫ originalPencilGlobalFamilyChart j.succ

theorem toSmooth_original (j : Fin 10) :
    toSmooth j ≫ graphBase j = (excOpen j).ι ≫ OriginalExceptionalFinal.toOriginal := by
  rw [graphBase, ← OriginalSectorOriginalBase.toGlobalQuadratic_projection, ← Category.assoc,
    toSmooth_quadratic, Category.assoc]
  rfl

local instance forward_open (a : Fin 4) : IsOpenImmersion (forward a) := by
  have h : (OriginalCrossedWholeGlue.wholeIso a).hom ≫ (OriginalCrossedWholeGlue.smoothUnion a).ι =
      forward a := opensLift_ι _ _ (OriginalCrossedWholeGlue.forward_range a)
  rw [← h]
  infer_instance

instance comparison_open (j : Fin 10) (a : Fin 4) : IsOpenImmersion (comparison j a) := by
  letI : IsOpenImmersion (toNeighbor j a) := by
    unfold toNeighbor
    infer_instance
  letI : IsOpenImmersion (toNeighbor j a ≫ forward a) :=
    IsOpenImmersion.comp (toNeighbor j a) (forward a)
  letI : IsOpenImmersion (firstTo j a) := by
    unfold firstTo
    infer_instance
  unfold comparison
  infer_instance

theorem toSmooth_injective (j : Fin 10) : Function.Injective (toSmooth j) := by
  intro x y h
  let e := (excOpen j).ι
  have hbase : OriginalExceptionalFinal.toOriginal (e x) = OriginalExceptionalFinal.toOriginal (e y) := by
    have hx := congrArg (fun m => m x) (toSmooth_original j)
    have hy := congrArg (fun m => m y) (toSmooth_original j)
    simp only [Scheme.Hom.comp_apply] at hx hy
    exact hx.symm.trans ((congrArg (graphBase j) h).trans hy)
  obtain ⟨a, ha⟩ := OriginalExceptionalNeighborReduction.final_overlap_neighbor j (e x) x.property
  have hb : e y ∈ OriginalExceptionalNeighborReduction.smoothOpen (i a) := by
    change OriginalExceptionalFinal.toOriginal (e y) ∈
      (originalPencilGlobalFamilyChart (i a).succ).opensRange
    rw [← hbase]
    exact ha
  rw [← OriginalExceptionalNeighborWholeFaceCover.commonOpen_eq_neighbor a] at ha hb
  let X : (patch j a).toScheme := ⟨e x, x.property, ha⟩
  let Y : (patch j a).toScheme := ⟨e y, y.property, hb⟩
  let s := opensLift (excOpen j) (patch j a).ι (patch_range j a)
  have hX : s X = x := by
    apply e.isOpenEmbedding.injective
    change (s ≫ e) X = e x
    rw [show s ≫ e = (patch j a).ι from opensLift_ι _ _ _]
    rfl
  have hY : s Y = y := by
    apply e.isOpenEmbedding.injective
    change (s ≫ e) Y = e y
    rw [show s ≫ e = (patch j a).ι from opensLift_ι _ _ _]
    rfl
  have he : comparison j a X = comparison j a Y := by
    rw [← toSmooth_patch j a]
    change toSmooth j (s X) = toSmooth j (s Y)
    rw [hX, hY, h]
  exact hX.symm.trans ((congrArg s ((comparison j a).isOpenEmbedding.injective he)).trans hY)

instance toSmooth_open (j : Fin 10) : IsOpenImmersion (toSmooth j) := by
  apply IsOpenImmersion.of_openCover_source (toSmooth j)
    (pieceOpenCover (excOpen j) (fun a : Fin 4 => (patch j a).ι) (patch_range j) (patch_cover j))
    (toSmooth_injective j)
  intro a
  let index : Fin 4 := a
  change IsOpenImmersion
    (opensLift (excOpen j) (patch j index).ι (patch_range j index) ≫ toSmooth j)
  exact (congrArg (fun m => IsOpenImmersion m) (toSmooth_patch j index)).mpr (comparison_open j index)

def allPair (j : Fin 10) : (excOpen j).toScheme ≅ (toSmooth j).opensRange.toScheme :=
  IsOpenImmersion.isoOfRangeEq (toSmooth j) (toSmooth j).opensRange.ι
    (by rw [Scheme.Opens.range_ι]; rfl)

theorem allPair_ι (j : Fin 10) :
    (allPair j).hom ≫ (toSmooth j).opensRange.ι = toSmooth j :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

def triple (j k : Fin 10) : OriginalExceptionalFinal.Model.Opens := excOpen j ⊓ excOpen k

theorem triple_range_left (j k : Fin 10) : Set.range (triple j k).ι ⊆ excOpen j := by
  rw [Scheme.Opens.range_ι]
  exact inf_le_left

theorem triple_range_right (j k : Fin 10) : Set.range (triple j k).ι ⊆ excOpen k := by
  rw [Scheme.Opens.range_ι]
  exact inf_le_right

def jLeg (j k : Fin 10) := opensLift (excOpen j) (triple j k).ι (triple_range_left j k)
def kLeg (j k : Fin 10) := opensLift (excOpen k) (triple j k).ι (triple_range_right j k)

theorem enters_pair (j k : Fin 10) : Set.range (jLeg j k ≫ toSmooth j) ⊆ originalW j k := by
  rintro _ ⟨x,rfl⟩
  apply (membership_iff j k _).mpr
  have h : (jLeg j k ≫ toSmooth j) ≫ graphBase j = (triple j k).ι ≫ OriginalExceptionalFinal.toOriginal := by
    rw [Category.assoc, toSmooth_original, ← Category.assoc, jLeg, opensLift_ι]
  rw [← Scheme.Hom.comp_apply, h]
  exact x.property.2

def enter (j k : Fin 10) := opensLift (originalW j k) (jLeg j k ≫ toSmooth j) (enters_pair j k)

def triplePatch (j k : Fin 10) (a : Fin 4) : OriginalExceptionalFinal.Model.Opens :=
  triple j k ⊓ commonOpen a

theorem triplePatch_range (j k : Fin 10) (a : Fin 4) : Set.range (triplePatch j k a).ι ⊆ triple j k := by
  rw [Scheme.Opens.range_ι]
  exact inf_le_left

theorem triplePatch_cover (j k : Fin 10) (x : OriginalExceptionalFinal.Model) (hx : x ∈ triple j k) :
    ∃ a : Fin 4, x ∈ Set.range (triplePatch j k a).ι := by
  obtain ⟨a, ha⟩ := OriginalExceptionalNeighborReduction.final_overlap_neighbor j x hx.1
  rw [← OriginalExceptionalNeighborWholeFaceCover.commonOpen_eq_neighbor a] at ha
  exact ⟨a, ⟨⟨x, hx, ha⟩, rfl⟩⟩

theorem cocycle (j k : Fin 10) :
    kLeg j k ≫ toSmooth k =
      enter j k ≫ (originalIso j k).hom ≫ (originalW k j).ι := by
  apply pieceGlue_hom_ext (triple j k) (fun a : Fin 4 => (triplePatch j k a).ι)
    (triplePatch_range j k) (triplePatch_cover j k)
  intro a
  let p := opensLift (triple j k) (triplePatch j k a).ι (triplePatch_range j k a)
  have hjRange : Set.range (triplePatch j k a).ι ⊆ patch j a := by
    rw [Scheme.Opens.range_ι]
    exact fun _ hx => ⟨hx.1.1, hx.2⟩
  have hkRange : Set.range (triplePatch j k a).ι ⊆ patch k a := by
    rw [Scheme.Opens.range_ι]
    exact fun _ hx => ⟨hx.1.2, hx.2⟩
  let pj := opensLift (patch j a) (triplePatch j k a).ι hjRange
  let pk := opensLift (patch k a) (triplePatch j k a).ι hkRange
  have hpl : p ≫ jLeg j k = pj ≫ opensLift (excOpen j) (patch j a).ι (patch_range j a) := by
    apply (cancel_mono (excOpen j).ι).mp
    simp only [Category.assoc, p, pj, jLeg, opensLift_ι]
  have hpr : p ≫ kLeg j k = pk ≫ opensLift (excOpen k) (patch k a).ι (patch_range k a) := by
    apply (cancel_mono (excOpen k).ι).mp
    simp only [Category.assoc, p, pk, kLeg, opensLift_ι]
  have hab : (pj ≫ firstTo j a) ≫ (originalW (i a) j).ι =
      (pk ≫ firstTo k a) ≫ (originalW (i a) k).ι := by
    have he : pj ≫ toNeighbor j a = pk ≫ toNeighbor k a := by
      apply (cancel_mono (commonOpen a).ι).mp
      simp only [Category.assoc, toNeighbor_ι, pj, pk, opensLift_ι]
    simp only [Category.assoc, firstTo, opensLift_ι]
    rw [← Category.assoc pj, he, Category.assoc]
  have hac : (pj ≫ firstTo j a) ≫ (originalIso (i a) j).hom ≫ (originalW j (i a)).ι =
      (p ≫ enter j k) ≫ (originalW j k).ι := by
    simp only [Category.assoc, enter, opensLift_ι]
    rw [← Category.assoc p, hpl, Category.assoc, toSmooth_patch]
    rfl
  have h := smooth_paths (i a) j k (pj ≫ firstTo j a) (pk ≫ firstTo k a) (p ≫ enter j k) hab hac
  change p ≫ (kLeg j k ≫ toSmooth k) =
    p ≫ (enter j k ≫ (originalIso j k).hom ≫ (originalW k j).ι)
  rw [← Category.assoc p (kLeg j k), hpr, Category.assoc, toSmooth_patch]
  simpa only [comparison, Category.assoc] using h

def finalPair (j : Fin 10) :
    (excOpen j).toScheme ≅ ((modelIso j).hom ⁻¹ᵁ (toSmooth j).opensRange).toScheme :=
  allPair j ≪≫ ((modelIso j).hom.preimageIso (toSmooth j).opensRange).symm

@[reassoc] theorem finalPair_leg (j : Fin 10) :
    (finalPair j).hom ≫ ((modelIso j).hom ⁻¹ᵁ (toSmooth j).opensRange).ι =
      toSmooth j ≫ (modelIso j).inv := by
  apply (cancel_mono (modelIso j).hom).mp
  simp only [finalPair, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Scheme.Hom.preimageIso_inv_ι, Iso.inv_hom_id, Category.comp_id, allPair_ι]

def finalFirst (j k : Fin 10) : (triple j k).toScheme ⟶ (smoothOpen j k).toScheme :=
  enter j k ≫ (smoothOpenIso j k).inv

theorem final_cocycle (j k : Fin 10) :
    kLeg j k ≫ (finalPair k).hom ≫ ((modelIso k).hom ⁻¹ᵁ (toSmooth k).opensRange).ι =
      finalFirst j k ≫ (smoothPair j k).hom ≫ (smoothOpen k j).ι := by
  have h := congrArg (fun r => r ≫ (modelIso k).inv) (cocycle j k)
  simpa only [finalPair_leg, finalFirst, smoothPair, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc, smoothOpenIso_inv_ι] using h

end OriginalExceptionalOverlapCocycles
end
end E11Paper1



