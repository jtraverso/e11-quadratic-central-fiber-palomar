module

public import E11Paper1.OriginalSectorMixedCocycle
public import E11Paper1.OriginalFinalSectorGraphTransport

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 650000

namespace OriginalFinalTransitionCocycles
open OriginalFinalSectors (Model)
open OriginalFinalSectorGraphTransport (modelIso modelIso_quadratic)
open OriginalSectorWholeGraph (originalW originalIso)
open OriginalSectorTripleDomains (tripleOpen tripleIso)
open OriginalCrossedSmoothGraphBranches (i)

def smoothOpen (j k : Fin 10) : (Model (some j)).Opens :=
  (modelIso j).hom ⁻¹ᵁ originalW j k

def smoothOpenIso (j k : Fin 10) : (smoothOpen j k).toScheme ≅ (originalW j k).toScheme :=
  (modelIso j).hom.preimageIso (originalW j k)

def smoothPair (j k : Fin 10) : (smoothOpen j k).toScheme ≅ (smoothOpen k j).toScheme :=
  smoothOpenIso j k ≪≫ originalIso j k ≪≫ (smoothOpenIso k j).symm

theorem smooth_reverse (j k : Fin 10) : (smoothPair j k).inv = (smoothPair k j).hom := by
  unfold smoothPair
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    OriginalSectorTripleDomains.reverse, Category.assoc]

theorem smooth_diagonal (j : Fin 10) : (smoothPair j j).hom = 𝟙 _ := by
  simp [smoothPair, OriginalSectorSmoothCocycle.diagonal]

@[reassoc] theorem smoothOpenIso_inv_ι (j k : Fin 10) :
    (smoothOpenIso j k).inv ≫ (smoothOpen j k).ι =
      (originalW j k).ι ≫ (modelIso j).inv := by
  apply (cancel_mono (modelIso j).hom).mp
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact Scheme.Hom.preimageIso_inv_ι _ _

def smoothTriple (j k l : Fin 10) : (Model (some j)).Opens :=
  (modelIso j).hom ⁻¹ᵁ tripleOpen j k l

theorem smoothTriple_eq (j k l : Fin 10) : smoothTriple j k l = smoothOpen j k ⊓ smoothOpen j l := by
  ext x
  rfl

def smoothTripleIso (j k l : Fin 10) : (smoothTriple j k l).toScheme ≅
    (tripleOpen j k l).toScheme := (modelIso j).hom.preimageIso (tripleOpen j k l)

def smoothStep (j k l : Fin 10) : (smoothTriple j k l).toScheme ≅ (smoothTriple k j l).toScheme :=
  smoothTripleIso j k l ≪≫ tripleIso j k l ≪≫ (smoothTripleIso k j l).symm

def smoothSwap (j k l : Fin 10) : (smoothTriple j k l).toScheme ≅ (smoothTriple j l k).toScheme :=
  smoothTripleIso j k l ≪≫ OriginalSectorTripleRoutes.exchange j k l ≪≫ (smoothTripleIso j l k).symm

theorem smooth_cocycle (j k l : Fin 10) :
    (smoothSwap j k l).hom ≫ (smoothStep j l k).hom =
      (smoothStep j k l).hom ≫ (smoothSwap k j l).hom ≫
        (smoothStep k l j).hom ≫ (smoothSwap l k j).hom := by
  have h := OriginalSectorSmoothCocycle.cocycle j k l
  have he := congrArg (fun r => (smoothTripleIso j k l).hom ≫ r ≫ (smoothTripleIso l j k).inv) h
  simpa only [smoothSwap, smoothStep, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc, OriginalSectorTripleRoutes.direct, OriginalSectorTripleRoutes.viaMiddle,
    OriginalSectorTripleDomains.tripleIso] using he

open OriginalCrossedWholeGlue (smoothUnion wholeIso)
open OriginalExceptionalDescendedWholeFaceCover (commonOpen)
open OriginalSectorMixedTripleRoutes (domain first direct viaSmooth left right)

def exceptionalSmoothOpen (a : Fin 4) : (Model (some (i a))).Opens :=
  (modelIso (i a)).hom ⁻¹ᵁ smoothUnion a

def exceptionalPair (a : Fin 4) : (commonOpen a).toScheme ≅ (exceptionalSmoothOpen a).toScheme :=
  wholeIso a ≪≫ ((modelIso (i a)).hom.preimageIso (smoothUnion a)).symm

@[reassoc] theorem exceptionalPair_leg (a : Fin 4) :
    (exceptionalPair a).hom ≫ (exceptionalSmoothOpen a).ι =
      OriginalCrossedForwardGlue.forward a ≫ (modelIso (i a)).inv := by
  apply (cancel_mono (modelIso (i a)).hom).mp
  simp only [exceptionalPair, exceptionalSmoothOpen, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Scheme.Hom.preimageIso_inv_ι, Iso.inv_hom_id, Category.comp_id]
  change (wholeIso a).hom ≫ (smoothUnion a).ι = _
  exact opensLift_ι _ _ (OriginalCrossedWholeGlue.forward_range a)

def mixedFirst (a b : Fin 4) : (domain a b).toScheme ⟶ (smoothOpen (i a) (i b)).toScheme :=
  first a b ≫ (smoothOpenIso (i a) (i b)).inv

theorem mixedFirst_leg (a b : Fin 4) :
    mixedFirst a b ≫ (smoothOpen (i a) (i b)).ι =
      left a b ≫ (exceptionalPair a).hom ≫ (exceptionalSmoothOpen a).ι := by
  rw [mixedFirst, Category.assoc, smoothOpenIso_inv_ι, exceptionalPair_leg]
  rw [← Category.assoc, first, opensLift_ι, Category.assoc]

theorem mixed_cocycle (a b : Fin 4) :
    right a b ≫ (exceptionalPair b).hom ≫ (exceptionalSmoothOpen b).ι =
      mixedFirst a b ≫ (smoothPair (i a) (i b)).hom ≫ (smoothOpen (i b) (i a)).ι := by
  have h := congrArg (fun r => r ≫ (modelIso (i b)).inv) (OriginalSectorMixedCocycle.cocycle a b)
  simpa only [exceptionalPair_leg, mixedFirst, smoothPair, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc, smoothOpenIso_inv_ι, direct, viaSmooth] using h

end OriginalFinalTransitionCocycles
end
end E11Paper1



