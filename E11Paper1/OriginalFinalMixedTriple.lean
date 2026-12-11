module

public import E11Paper1.OriginalExceptionalOverlapCocycles

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

namespace OriginalFinalMixedTriple
open OriginalFinalSectors (Model)
open OriginalExceptionalOverlapCocycles
open OriginalExceptionalTransitionExtension (excOpen toSmooth)
open OriginalFinalSectorGraphTransport (modelIso)
open OriginalFinalTransitionCocycles (smoothOpen smoothPair)
open OriginalSectorWholeGraph (originalW)

def crossedOpen (j : Fin 10) : (Model (some j)).Opens :=
  (modelIso j).hom ⁻¹ᵁ (toSmooth j).opensRange

def smoothTripleOpen (j k : Fin 10) : (Model (some j)).Opens :=
  crossedOpen j ⊓ smoothOpen j k

def embed (j k : Fin 10) : (triple j k).toScheme ⟶ Model (some j) :=
  jLeg j k ≫ toSmooth j ≫ (modelIso j).inv

instance embed_open (j k : Fin 10) : IsOpenImmersion (embed j k) := by
  unfold embed jLeg
  infer_instance

theorem embed_range (j k : Fin 10) :
    Set.range (embed j k) = (smoothTripleOpen j k : Set (Model (some j))) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    have h : (modelIso j).hom (embed j k x) = (jLeg j k ≫ toSmooth j) x := by
      simp only [← Scheme.Hom.comp_apply, embed, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change (modelIso j).hom (embed j k x) ∈ (toSmooth j).opensRange ∧
      (modelIso j).hom (embed j k x) ∈ originalW j k
    rw [h]
    exact ⟨⟨jLeg j k x, rfl⟩, enters_pair j k ⟨x,rfl⟩⟩
  · intro hy
    change (modelIso j).hom y ∈ (toSmooth j).opensRange ∧ (modelIso j).hom y ∈ originalW j k at hy
    obtain ⟨x,hx⟩ := hy.1
    have hk : (excOpen j).ι x ∈ excOpen k := by
      have h := congrArg (fun m => m x) (toSmooth_original j)
      have hh := hy.2
      rw [← hx] at hh
      have he := (OriginalSectorTripleDomains.membership_iff j k (toSmooth j x)).mp hh
      change (toSmooth j ≫ graphBase j) x ∈ _ at he
      change (toSmooth j ≫ graphBase j) x = ((excOpen j).ι ≫ OriginalExceptionalFinal.toOriginal) x at h
      rw [h] at he
      exact he
    let w : (triple j k).toScheme := ⟨(excOpen j).ι x, x.property, hk⟩
    have hw : jLeg j k w = x := by
      apply (excOpen j).ι.isOpenEmbedding.injective
      change (jLeg j k ≫ (excOpen j).ι) w = _
      rw [jLeg, opensLift_ι]
      rfl
    refine ⟨w, (modelIso j).hom.isOpenEmbedding.injective ?_⟩
    have he : embed j k ≫ (modelIso j).hom = jLeg j k ≫ toSmooth j := by
      simp only [embed, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply, hw, hx]

def tripleIso (j k : Fin 10) : (triple j k).toScheme ≅ (smoothTripleOpen j k).toScheme :=
  IsOpenImmersion.isoOfRangeEq (embed j k) (smoothTripleOpen j k).ι
    (by rw [Scheme.Opens.range_ι, embed_range])

theorem tripleIso_ι (j k : Fin 10) :
    (tripleIso j k).hom ≫ (smoothTripleOpen j k).ι = embed j k :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

private theorem eqLeg {X : Scheme} {U V : X.Opens} (h : U = V) :
    (eqToIso (congrArg (fun W : X.Opens => W.toScheme) h)).hom ≫ V.ι = U.ι := by
  subst V
  simp

def swap (j k : Fin 10) : (triple j k).toScheme ≅ (triple k j).toScheme :=
  eqToIso (congrArg (fun W : OriginalExceptionalFinal.Model.Opens => W.toScheme)
    (inf_comm (excOpen j) (excOpen k)))

theorem swap_ι (j k : Fin 10) : (swap j k).hom ≫ (triple k j).ι = (triple j k).ι :=
  eqLeg (inf_comm (excOpen j) (excOpen k))

def smoothTransition (j k : Fin 10) : (smoothTripleOpen j k).toScheme ≅ (smoothTripleOpen k j).toScheme :=
  (tripleIso j k).symm ≪≫ swap j k ≪≫ tripleIso k j

theorem swap_leg (j k : Fin 10) : (swap j k).hom ≫ jLeg k j = kLeg j k := by
  apply (cancel_mono (excOpen k).ι).mp
  simp only [Category.assoc, jLeg, kLeg, opensLift_ι, swap_ι]

/-- This is the restriction of the actual transported smooth pair map,
on the entire smooth-side mixed triple intersection. -/
theorem smoothTransition_leg (j k : Fin 10) :
    (tripleIso j k).hom ≫ (smoothTransition j k).hom ≫ (smoothTripleOpen k j).ι =
      finalFirst j k ≫ (smoothPair j k).hom ≫ (smoothOpen k j).ι := by
  simp only [smoothTransition, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    tripleIso_ι, embed, ← Category.assoc (swap j k).hom, swap_leg]
  rw [← final_cocycle, finalPair_leg]

theorem smoothTransition_inv (j k : Fin 10) :
    (smoothTransition j k).inv = (smoothTransition k j).hom := by
  have h : (swap j k).inv = (swap k j).hom := by
    apply (cancel_mono (triple j k).ι).mp
    apply (cancel_epi (swap j k).hom).mp
    simp only [Category.assoc, Iso.hom_inv_id_assoc, swap_ι]
  simp only [smoothTransition, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Category.assoc, h]

theorem exceptional_restriction (j k : Fin 10) :
    (tripleIso j k).hom ≫ (smoothTripleOpen j k).ι =
      jLeg j k ≫ (finalPair j).hom ≫ (crossedOpen j).ι := by
  rw [tripleIso_ι]
  change embed j k = jLeg j k ≫ (finalPair j).hom ≫ ((modelIso j).hom ⁻¹ᵁ (toSmooth j).opensRange).ι
  rw [finalPair_leg]
  rfl

theorem cocycle (j k : Fin 10) :
    (tripleIso j k).hom ≫ (smoothTransition j k).hom =
      (swap j k).hom ≫ (tripleIso k j).hom := by
  simp only [smoothTransition, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]

theorem cocycle_from_smooth (j k : Fin 10) :
    (smoothTransition j k).hom ≫ (tripleIso k j).inv =
      (tripleIso j k).inv ≫ (swap j k).hom := by
  simp only [smoothTransition, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end OriginalFinalMixedTriple
end
end E11Paper1




