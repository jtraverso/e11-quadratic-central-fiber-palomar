module

public import E11Paper1.OriginalFinalGlueTriples

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace OriginalFinalGlueRestrictions
open OriginalFinalGluePairs (leg overlap)
open OriginalExceptionalTransitionExtension (excOpen)
open OriginalFinalGlueTriples
open OriginalFinalTransitionCocycles
open OriginalFinalSectorGraphTransport (modelIso)
open OriginalExceptionalOverlapCocycles (finalPair finalFirst)
open OriginalFinalMixedTriple (embed smoothTripleOpen)

@[reassoc] private theorem openIso_inv_ι {X : Scheme} {U V : X.Opens} (h : U = V) :
    (openIso h).inv ≫ U.ι = V.ι := by
  subst V
  simp [openIso]

@[reassoc] private theorem tripleIso_inv_ι (i j k : Fin 10) :
    (smoothTripleIso i j k).inv ≫ (smoothTriple i j k).ι =
      (OriginalSectorTripleDomains.tripleOpen i j k).ι ≫ (modelIso i).inv := by
  apply (cancel_mono (modelIso i).hom).mp
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact Scheme.Hom.preimageIso_inv_ι _ _

private theorem smooth_first (i j k : Fin 10) :
    first (some i) (some j) (some k) ≫ (smoothOpenIso i j).hom =
      (smoothTripleDomain i j k).hom ≫ (smoothTripleIso i j k).hom ≫
        OriginalSectorTripleDomains.first i j k := by
  apply (cancel_mono (OriginalSectorWholeGraph.originalW i j).ι).mp
  have h₁ : (smoothOpenIso i j).hom ≫ (OriginalSectorWholeGraph.originalW i j).ι =
      (smoothOpen i j).ι ≫ (modelIso i).hom := Scheme.Hom.preimageIso_hom_ι _ _
  have h₂ : (smoothTripleIso i j k).hom ≫ (OriginalSectorTripleDomains.tripleOpen i j k).ι =
      (smoothTriple i j k).ι ≫ (modelIso i).hom := Scheme.Hom.preimageIso_hom_ι _ _
  have hdom : (smoothTripleDomain i j k).hom ≫ (smoothTriple i j k).ι = (triple (some i) (some j) (some k)).ι :=
    openIso_ι _
  let f := first (some i) (some j) (some k)
  let g := (smoothTripleDomain i j k).hom
  let t := (modelIso i).hom
  calc
    _ = f ≫ (smoothOpen i j).ι ≫ t :=
      (Category.assoc _ _ _).trans (congrArg (fun m => f ≫ m) h₁)
    _ = (triple (some i) (some j) (some k)).ι ≫ t := first_ι_assoc _ _ _ _
    _ = g ≫ (smoothTriple i j k).ι ≫ t :=
      (congrArg (fun m => m ≫ t) hdom.symm).trans (Category.assoc _ _ _)
    _ = _ := by
      rw [← h₂, ← OriginalSectorTripleDomains.first_ι i j k]
      simp only [Category.assoc]
      rfl

private theorem smooth_target (i j k : Fin 10) :
    (turn (some i) (some j) (some k)).hom ≫ (triple (some j) (some k) (some i)).ι =
      first (some i) (some j) (some k) ≫ (OriginalFinalGluePairs.pair (some i) (some j)).hom ≫ leg (some j) (some i) := by
  simp only [turn, smoothStep, smoothSwap, OriginalFinalGluePairs.pair, smoothPair, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc, OriginalSectorTripleDomains.tripleIso, leg, overlap]
  rw [show (smoothTripleDomain j k i).inv ≫ (triple (some j) (some k) (some i)).ι =
    (smoothTriple j k i).ι from openIso_inv_ι _, tripleIso_inv_ι]
  let inverse := (modelIso j).inv
  let d := (smoothTripleDomain i j k).hom
  let t := (smoothTripleIso i j k).hom
  let a := OriginalSectorTripleDomains.first i j k
  let b := first (some i) (some j) (some k)
  let pairMap := (OriginalSectorWholeGraph.originalIso i j).hom
  let p := (smoothOpenIso i j).hom
  let q := (smoothOpenIso j i).inv
  let openInclusion := (smoothOpen j i).ι
  let graphInclusion := (OriginalSectorWholeGraph.originalW j i).ι
  let tail := pairMap ≫ graphInclusion ≫ inverse
  have hx := (Category.assoc (OriginalSectorTripleRoutes.exchange j i k).hom
    (OriginalSectorTripleDomains.tripleOpen j k i).ι inverse).symm.trans
    (congrArg (fun m => m ≫ inverse) (OriginalSectorTripleRoutes.exchange_ι j i k))
  have ht : OriginalSectorTripleDomains.transition i j k ≫
        (OriginalSectorTripleDomains.tripleOpen j i k).ι ≫ inverse = a ≫ tail :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ inverse) (OriginalSectorTripleDomains.transition_ι i j k)).trans
        ((Category.assoc a (pairMap ≫ graphInclusion) inverse).trans
          (congrArg (fun m => a ≫ m) (Category.assoc pairMap graphInclusion inverse))))
  have hl := congrArg (fun m => d ≫ t ≫ m)
    ((congrArg (fun m => OriginalSectorTripleDomains.transition i j k ≫ m) hx).trans ht)
  have hm : d ≫ t ≫ a ≫ tail = b ≫ p ≫ tail :=
    (congrArg (fun m => d ≫ m) (Category.assoc t a tail).symm).trans
      ((Category.assoc d (t ≫ a) tail).symm.trans
        ((congrArg (fun m => m ≫ tail) (smooth_first i j k).symm).trans (Category.assoc b p tail)))
  have hr : b ≫ p ≫ tail = b ≫ (p ≫ pairMap ≫ q) ≫ openInclusion :=
    (congrArg (fun m => b ≫ p ≫ pairMap ≫ m) (smoothOpenIso_inv_ι j i).symm).trans
      (congrArg (fun m => b ≫ m)
        ((congrArg (fun m => p ≫ m) (Category.assoc pairMap q openInclusion).symm).trans
          (Category.assoc p (pairMap ≫ q) openInclusion).symm))
  exact hl.trans (hm.trans hr)

private theorem finalFirst_ι (j k : Fin 10) :
    finalFirst j k ≫ (smoothOpen j k).ι = embed j k := by
  unfold finalFirst embed
  rw [Category.assoc, smoothOpenIso_inv_ι, ← Category.assoc]
  change (opensLift _ _ _ ≫ (OriginalSectorWholeGraph.originalW j k).ι) ≫ _ = _
  rw [opensLift_ι, Category.assoc]

theorem turn_target (i j k : OriginalReducedCoverIndex) :
    (turn i j k).hom ≫ (triple j k i).ι = first i j k ≫ (OriginalFinalGluePairs.pair i j).hom ≫ leg j i := by
  cases i with
  | none =>
    cases j with
    | none =>
      cases k with
      | none => simpa only [turn, OriginalFinalGluePairs.pair, Iso.refl_hom, Category.id_comp] using (first_ι none none none).symm
      | some k =>
        simp only [turn, OriginalFinalGluePairs.pair, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.id_comp, first_ι]
        rw [show (topRight k).inv ≫ (triple none (some k) none).ι = (excOpen k).ι
          from openIso_inv_ι _]
        exact openIso_ι _
    | some j =>
      cases k with
      | none =>
        have h : first none (some j) none = (topRight j).hom := by
          apply (cancel_mono (excOpen j).ι).mp
          exact (first_ι none (some j) none).trans (openIso_ι _).symm
        rw [h]
        simp only [turn, OriginalFinalGluePairs.pair, Iso.trans_hom, Iso.symm_hom, Category.assoc]
        let comparison : (excOpen j).toScheme ≅ (OriginalFinalMixedTriple.crossedOpen j).toScheme :=
          finalPair j
        change (topRight j).hom ≫ (comparison.hom ≫ (mixedDiagonal j).inv) ≫
            (triple (some j) none none).ι =
          (topRight j).hom ≫ comparison.hom ≫ (OriginalFinalMixedTriple.crossedOpen j).ι
        have hd : (mixedDiagonal j).inv ≫ (triple (some j) none none).ι =
            (OriginalFinalMixedTriple.crossedOpen j).ι := openIso_inv_ι _
        simp only [Category.assoc, hd]
      | some k =>
        change ((OriginalFinalMixedTriple.tripleIso j k) ≪≫ (mixedOrder j k).symm).hom ≫ _ =
          OriginalExceptionalOverlapCocycles.jLeg j k ≫ (finalPair j).hom ≫ _
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
        rw [show (mixedOrder j k).inv ≫ (triple (some j) (some k) none).ι =
          (smoothTripleOpen j k).ι from openIso_inv_ι _]
        exact OriginalFinalMixedTriple.exceptional_restriction j k
  | some i =>
    cases j with
    | none =>
      cases k with
      | none =>
        have h : first (some i) none none = (mixedDiagonal i).hom := by
          apply (cancel_mono (leg (some i) none)).mp
          exact (first_ι (some i) none none).trans (openIso_ι _).symm
        rw [h]
        simp only [turn, OriginalFinalGluePairs.pair, Iso.trans_hom, Iso.symm_hom, Category.assoc]
        let comparison : (excOpen i).toScheme ≅ (OriginalFinalMixedTriple.crossedOpen i).toScheme :=
          finalPair i
        change (mixedDiagonal i).hom ≫ (comparison.inv ≫ (topLeft i).inv) ≫
            (triple none none (some i)).ι =
          (mixedDiagonal i).hom ≫ comparison.inv ≫ (excOpen i).ι
        have hd : (topLeft i).inv ≫ (triple none none (some i)).ι = (excOpen i).ι :=
          openIso_inv_ι _
        simp only [Category.assoc, hd] <;> rfl
      | some k =>
        have h : (OriginalFinalMixedTriple.tripleIso i k).hom ≫ first (some i) none (some k) =
            OriginalExceptionalOverlapCocycles.jLeg i k ≫ (finalPair i).hom := by
          apply (cancel_mono (leg (some i) none)).mp
          calc
            _ = (OriginalFinalMixedTriple.tripleIso i k).hom ≫ (triple (some i) none (some k)).ι :=
              (Category.assoc _ _ _).trans (congrArg (fun m => (OriginalFinalMixedTriple.tripleIso i k).hom ≫ m)
                (first_ι (some i) none (some k)))
            _ = OriginalExceptionalOverlapCocycles.jLeg i k ≫ (finalPair i).hom ≫ leg (some i) none :=
              OriginalFinalMixedTriple.exceptional_restriction i k
            _ = _ := (Category.assoc _ _ _).symm
        simp only [turn, OriginalFinalGluePairs.pair, Iso.trans_hom, Iso.symm_hom, Category.assoc]
        apply (cancel_epi (OriginalFinalMixedTriple.tripleIso i k).hom).mp
        let comparison : (excOpen i).toScheme ≅ (OriginalFinalMixedTriple.crossedOpen i).toScheme :=
          finalPair i
        let e := OriginalFinalMixedTriple.tripleIso i k
        change e.hom ≫ (e.inv ≫ (OriginalFinalMixedTriple.swap i k).hom) ≫
            (OriginalExceptionalOverlapCocycles.triple k i).ι =
          e.hom ≫ first (some i) none (some k) ≫ comparison.inv ≫ (excOpen i).ι
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        let firstMap : (smoothTripleOpen i k).toScheme ⟶ (OriginalFinalMixedTriple.crossedOpen i).toScheme :=
          first (some i) none (some k)
        let left := OriginalExceptionalOverlapCocycles.jLeg i k
        let tail := comparison.inv ≫ (excOpen i).ι
        have hh : e.hom ≫ firstMap ≫ tail = left ≫ (excOpen i).ι :=
          (Category.assoc e.hom firstMap tail).symm.trans
            ((congrArg (fun m => m ≫ tail) h).trans
              ((Category.assoc left comparison.hom tail).trans
                (congrArg (fun m => left ≫ m) (comparison.hom_inv_id_assoc (excOpen i).ι))))
        exact ((OriginalFinalMixedTriple.swap_ι i k).trans (opensLift_ι _ _ _).symm).trans hh.symm
    | some j =>
      cases k with
      | some k => exact smooth_target i j k
      | none =>
        let q := (OriginalFinalMixedTriple.tripleIso i j).hom ≫ (mixedOrder i j).inv
        have hq : q ≫ first (some i) (some j) none = finalFirst i j := by
          apply (cancel_mono (leg (some i) (some j))).mp
          rw [Category.assoc, first_ι]
          change q ≫ (triple (some i) (some j) none).ι = finalFirst i j ≫ (smoothOpen i j).ι
          rw [finalFirst_ι]
          dsimp only [q]
          rw [Category.assoc, show (mixedOrder i j).inv ≫ (triple (some i) (some j) none).ι =
            (smoothTripleOpen i j).ι from openIso_inv_ι _, OriginalFinalMixedTriple.tripleIso_ι]
        let e := (OriginalFinalMixedTriple.tripleIso i j).hom
        let order := mixedOrder i j
        let s : (smoothTripleOpen i j).toScheme ≅ Triple (some j) none (some i) :=
          OriginalFinalMixedTriple.smoothTransition i j
        have hturn : (turn (some i) (some j) none).hom = order.hom ≫ s.hom := rfl
        have hc : q ≫ (turn (some i) (some j) none).hom = e ≫ s.hom :=
          (congrArg (fun m => q ≫ m) hturn).trans
            ((Category.assoc e order.inv (order.hom ≫ s.hom)).trans
              (congrArg (fun m => e ≫ m) (order.inv_hom_id_assoc s.hom)))
        apply (cancel_epi q).mp
        calc
          _ = (q ≫ (turn (some i) (some j) none).hom) ≫ (triple (some j) none (some i)).ι :=
            (Category.assoc _ _ _).symm
          _ = (e ≫ s.hom) ≫ (triple (some j) none (some i)).ι :=
            congrArg (fun m => m ≫ (triple (some j) none (some i)).ι) hc
          _ = finalFirst i j ≫ (smoothPair i j).hom ≫ (smoothOpen j i).ι :=
            (Category.assoc _ _ _).trans (OriginalFinalMixedTriple.smoothTransition_leg i j)
          _ = (q ≫ first (some i) (some j) none) ≫ (smoothPair i j).hom ≫ (smoothOpen j i).ι :=
            congrArg (fun m => m ≫ (smoothPair i j).hom ≫ (smoothOpen j i).ι) hq.symm
          _ = _ := Category.assoc _ _ _

theorem turn_fac (i j k : OriginalReducedCoverIndex) :
    (turn i j k).hom ≫ second j k i = first i j k ≫ (OriginalFinalGluePairs.pair i j).hom := by
  apply (cancel_mono (leg j i)).mp
  simpa only [Category.assoc, second_ι] using turn_target i j k

end OriginalFinalGlueRestrictions
end
end E11Paper1
