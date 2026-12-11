module

public import E11Paper1.OriginalFinalGluePairs

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace OriginalFinalGlueTriples
open OriginalFinalGluePairs (overlap Overlap leg pair)
open OriginalFinalSectors (Model)
open OriginalFinalTransitionCocycles
open OriginalExceptionalOverlapCocycles (finalPair)
open OriginalExceptionalTransitionExtension (excOpen)

def triple (i j k : OriginalReducedCoverIndex) : (Model i).Opens :=
  overlap i j ⊓ overlap i k

abbrev Triple (i j k : OriginalReducedCoverIndex) := (triple i j k).toScheme

def openIso {X : Scheme} {U V : X.Opens} (h : U = V) : U.toScheme ≅ V.toScheme :=
  eqToIso (congrArg (fun W : X.Opens => W.toScheme) h)

@[reassoc] theorem openIso_ι {X : Scheme} {U V : X.Opens} (h : U = V) :
    (openIso h).hom ≫ V.ι = U.ι := by
  subst V
  simp [openIso]

def first (i j k : OriginalReducedCoverIndex) : Triple i j k ⟶ Overlap i j :=
  opensLift (overlap i j) (triple i j k).ι (by rw [Scheme.Opens.range_ι]; exact inf_le_left)

def second (i j k : OriginalReducedCoverIndex) : Triple i j k ⟶ Overlap i k :=
  opensLift (overlap i k) (triple i j k).ι (by rw [Scheme.Opens.range_ι]; exact inf_le_right)

@[reassoc] theorem first_ι (i j k : OriginalReducedCoverIndex) :
    first i j k ≫ leg i j = (triple i j k).ι := opensLift_ι _ _ _

@[reassoc] theorem second_ι (i j k : OriginalReducedCoverIndex) :
    second i j k ≫ leg i k = (triple i j k).ι := opensLift_ι _ _ _

def smoothTripleDomain (i j k : Fin 10) :
    Triple (some i) (some j) (some k) ≅ (smoothTriple i j k).toScheme :=
  openIso (smoothTriple_eq i j k).symm

def mixedOrder (j k : Fin 10) :
    Triple (some j) (some k) none ≅ (OriginalFinalMixedTriple.smoothTripleOpen j k).toScheme :=
  openIso (inf_comm (smoothOpen j k) (OriginalFinalMixedTriple.crossedOpen j))

def topLeft (j : Fin 10) : Triple none none (some j) ≅ (excOpen j).toScheme :=
  openIso (top_inf_eq (excOpen j))

def topRight (j : Fin 10) : Triple none (some j) none ≅ (excOpen j).toScheme :=
  openIso (inf_top_eq (excOpen j))

def mixedDiagonal (j : Fin 10) : Triple (some j) none none ≅
    (OriginalFinalMixedTriple.crossedOpen j).toScheme :=
  openIso (inf_idem (OriginalFinalMixedTriple.crossedOpen j))

/-- Cyclic rotation of the actual triple open, in all cases of the reduced cover. -/
def turn : (i j k : OriginalReducedCoverIndex) → Triple i j k ≅ Triple j k i
  | none, none, none => Iso.refl _
  | none, none, some k => topLeft k ≪≫ (topRight k).symm
  | none, some j, none => topRight j ≪≫ finalPair j ≪≫ (mixedDiagonal j).symm
  | some i, none, none => mixedDiagonal i ≪≫ (finalPair i).symm ≪≫ (topLeft i).symm
  | none, some j, some k => OriginalFinalMixedTriple.tripleIso j k ≪≫ (mixedOrder j k).symm
  | some i, some j, none => mixedOrder i j ≪≫ OriginalFinalMixedTriple.smoothTransition i j
  | some i, none, some k => (OriginalFinalMixedTriple.tripleIso i k).symm ≪≫ OriginalFinalMixedTriple.swap i k
  | some i, some j, some k => smoothTripleDomain i j k ≪≫ smoothStep i j k ≪≫
      smoothSwap j i k ≪≫ (smoothTripleDomain j k i).symm

private theorem cycle_rotate {X Y Z : Scheme} (a : X ≅ Y) (b : Y ≅ Z) (c : Z ≅ X)
    (h : a.hom ≫ b.hom ≫ c.hom = 𝟙 X) : b.hom ≫ c.hom ≫ a.hom = 𝟙 Y := by
  apply (cancel_epi a.hom).mp
  simpa only [Category.assoc, Category.id_comp, Category.comp_id] using
    congrArg (fun t => t ≫ a.hom) h

private theorem smooth_cycle (i j k : Fin 10) :
    (smoothStep i j k).hom ≫ (smoothSwap j i k).hom ≫
      (smoothStep j k i).hom ≫ (smoothSwap k j i).hom ≫
        (smoothStep k i j).hom ≫ (smoothSwap i k j).hom = 𝟙 _ := by
  have h := congrArg (fun t => t ≫ (smoothStep k i j).hom ≫ (smoothSwap i k j).hom)
    (smooth_cocycle i j k)
  simp only [Category.assoc] at h
  rw [← h]
  simp only [smoothStep, smoothSwap, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  change (smoothTripleIso i j k).hom ≫ (OriginalSectorTripleRoutes.exchange i j k).hom ≫
    OriginalSectorTripleDomains.transition i k j ≫ OriginalSectorTripleDomains.transition k i j ≫
    (OriginalSectorTripleRoutes.exchange i k j).hom ≫ (smoothTripleIso i j k).inv = _
  rw [reassoc_of% OriginalSectorTripleDomains.transition_reverse i k j]
  have hex : (OriginalSectorTripleRoutes.exchange i j k).hom ≫
      (OriginalSectorTripleRoutes.exchange i k j).hom = 𝟙 _ := by
    apply (cancel_mono (OriginalSectorTripleDomains.tripleOpen i j k).ι).mp
    rw [Category.assoc, OriginalSectorTripleRoutes.exchange_ι,
      OriginalSectorTripleRoutes.exchange_ι, Category.id_comp]
  rw [reassoc_of% hex, Iso.hom_inv_id]

private theorem cycle_twoExceptional (j : Fin 10) :
    (turn none none (some j)).hom ≫ (turn none (some j) none).hom ≫
      (turn (some j) none none).hom = 𝟙 _ := by
  change ((topLeft j) ≪≫ (topRight j).symm).hom ≫
      (topRight j ≪≫ finalPair j ≪≫ (mixedDiagonal j).symm).hom ≫
      (mixedDiagonal j ≪≫ (finalPair j).symm ≪≫ (topLeft j).symm).hom = 𝟙 _
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  let comparison : (excOpen j).toScheme ≅ (OriginalFinalMixedTriple.crossedOpen j).toScheme :=
    finalPair j
  change (topLeft j).hom ≫ (comparison.hom ≫ (mixedDiagonal j).inv) ≫
      (mixedDiagonal j).hom ≫ (comparison.inv ≫ (topLeft j).inv) = 𝟙 _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]

private theorem cycle_oneExceptional (j k : Fin 10) :
    (turn none (some j) (some k)).hom ≫ (turn (some j) (some k) none).hom ≫
      (turn (some k) none (some j)).hom = 𝟙 _ := by
  have hs : (OriginalFinalMixedTriple.swap j k).hom ≫ (OriginalFinalMixedTriple.swap k j).hom =
      𝟙 (OriginalExceptionalOverlapCocycles.triple j k).toScheme := by
    apply (cancel_mono (OriginalExceptionalOverlapCocycles.triple j k).ι).mp
    rw [Category.assoc, OriginalFinalMixedTriple.swap_ι, OriginalFinalMixedTriple.swap_ι,
      Category.id_comp]
  change (OriginalFinalMixedTriple.tripleIso j k ≪≫ (mixedOrder j k).symm).hom ≫
      (mixedOrder j k ≪≫ (OriginalFinalMixedTriple.tripleIso j k).symm ≪≫
        OriginalFinalMixedTriple.swap j k ≪≫ OriginalFinalMixedTriple.tripleIso k j).hom ≫
      ((OriginalFinalMixedTriple.tripleIso k j).symm ≪≫ OriginalFinalMixedTriple.swap k j).hom = 𝟙 _
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id_assoc, hs]

theorem turn_cycle (i j k : OriginalReducedCoverIndex) :
    (turn i j k).hom ≫ (turn j k i).hom ≫ (turn k i j).hom = 𝟙 _ := by
  cases i <;> cases j <;> cases k
  · simp [turn]
  · exact cycle_twoExceptional _
  · exact cycle_rotate _ _ _ (cycle_twoExceptional _)
  · exact cycle_oneExceptional _ _
  · exact cycle_rotate _ _ _ (cycle_rotate _ _ _ (cycle_twoExceptional _))
  · exact cycle_rotate _ _ _ (cycle_rotate _ _ _ (cycle_oneExceptional _ _))
  · exact cycle_rotate _ _ _ (cycle_oneExceptional _ _)
  · simp only [turn, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% smooth_cycle _ _ _, Iso.hom_inv_id]

end OriginalFinalGlueTriples
end
end E11Paper1

