module

public import E11Paper1.OriginalSectorWholeBaseTriangles

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

namespace OriginalSectorTripleDomains
open OriginalSectorWholeGraph OriginalSectorOriginalBase

def tripleOpen (i j k : Fin 10) : (OriginalSectorGlued.Model i).Opens :=
  originalW i j ⊓ originalW i k

abbrev Triple (i j k : Fin 10) := (tripleOpen i j k).toScheme

theorem membership_iff (i j : Fin 10) (x : OriginalSectorGlued.Model i) :
    x ∈ originalW i j ↔
      (OriginalSectorGlued.toOriginal i ≫ originalPencilGlobalFamilyChart i.succ) x ∈
        Set.range (originalPencilGlobalFamilyChart j.succ) := by
  change OriginalSectorGlued.toOriginal i x ∈ Set.range (originalPencilSchemeLeft i.succ j.succ) ↔ _
  constructor
  · rintro ⟨u,hu⟩
    have h := congrArg (fun m => m u)
      (originalPencil_glue_isPullback originalPencilGlobalCompleteGate.gluing i.succ j.succ).w
    refine ⟨originalPencilSchemeRight i.succ j.succ u, ?_⟩
    change originalPencilGlobalFamilyChart j.succ (originalPencilSchemeRight i.succ j.succ u) =
      originalPencilGlobalFamilyChart i.succ (OriginalSectorGlued.toOriginal i x)
    exact h.symm.trans (congrArg (originalPencilGlobalFamilyChart i.succ) hu)
  · rintro ⟨y,hy⟩
    obtain ⟨u,hu,-⟩ := Scheme.exists_preimage_of_isPullback
      (originalPencil_glue_isPullback originalPencilGlobalCompleteGate.gluing i.succ j.succ)
      (OriginalSectorGlued.toOriginal i x) y hy.symm
    exact ⟨u,hu⟩

theorem transition_preserves_membership (i j k : Fin 10) (x : (originalW i j).toScheme) :
    (originalW j i).ι ((originalIso i j).hom x) ∈ originalW j k ↔
      (originalW i j).ι x ∈ originalW i k := by
  rw [membership_iff, membership_iff]
  have h := congrArg (fun m => m x) (originalIso_base i j)
  simpa only [Scheme.Hom.comp_apply] using congrArg
    (fun z => z ∈ Set.range (originalPencilGlobalFamilyChart k.succ)) h |>.to_iff

theorem pair_range (i j k : Fin 10) : Set.range (tripleOpen i j k).ι ⊆ originalW i j := by
  rw [Scheme.Opens.range_ι]
  exact inf_le_left

def first (i j k : Fin 10) : Triple i j k ⟶ (originalW i j).toScheme :=
  opensLift (originalW i j) (tripleOpen i j k).ι (pair_range i j k)

theorem first_ι (i j k : Fin 10) : first i j k ≫ (originalW i j).ι = (tripleOpen i j k).ι :=
  opensLift_ι _ _ _

theorem transport_range (i j k : Fin 10) :
    Set.range (first i j k ≫ (originalIso i j).hom ≫ (originalW j i).ι) ⊆ tripleOpen j i k := by
  rintro _ ⟨x,rfl⟩
  have hx : (tripleOpen i j k).ι x ∈ tripleOpen i j k := by
    exact x.property
  change (tripleOpen i j k).ι x ∈ originalW i j ∧ (tripleOpen i j k).ι x ∈ originalW i k at hx
  change (originalW j i).ι ((originalIso i j).hom (first i j k x)) ∈ originalW j i ∧
    (originalW j i).ι ((originalIso i j).hom (first i j k x)) ∈ originalW j k
  constructor
  · exact ((originalIso i j).hom (first i j k x)).property
  · apply (transition_preserves_membership i j k (first i j k x)).mpr
    rw [← Scheme.Hom.comp_apply, first_ι]
    exact hx.2

def transition (i j k : Fin 10) : Triple i j k ⟶ Triple j i k :=
  opensLift (tripleOpen j i k) _ (transport_range i j k)

theorem transition_ι (i j k : Fin 10) :
    transition i j k ≫ (tripleOpen j i k).ι =
      first i j k ≫ (originalIso i j).hom ≫ (originalW j i).ι :=
  opensLift_ι _ _ _

private theorem transport_inv {A B C D : Scheme} (hA : A = C) (hB : B = D) (e : A ≅ B) :
    (eqToIso hA.symm ≪≫ e ≪≫ eqToIso hB).inv =
      (eqToIso hB.symm ≪≫ e.symm ≪≫ eqToIso hA).hom := by
  subst C
  subst D
  simp

theorem reverse (i j : Fin 10) : (originalIso i j).inv = (originalIso j i).hom := by
  exact transport_inv (congrArg (fun U : (OriginalSectorGlued.Model i).Opens => U.toScheme)
    (W_eq_originalW i j)) (congrArg (fun U : (OriginalSectorGlued.Model j).Opens => U.toScheme)
    (W_eq_originalW j i)) (iso i j)

theorem transition_first (i j k : Fin 10) :
    transition i j k ≫ first j i k = first i j k ≫ (originalIso i j).hom := by
  apply (cancel_mono (originalW j i).ι).mp
  rw [Category.assoc, first_ι, transition_ι, Category.assoc]

theorem transition_reverse (i j k : Fin 10) :
    transition i j k ≫ transition j i k = 𝟙 _ := by
  apply (cancel_mono (tripleOpen i j k).ι).mp
  rw [Category.assoc, transition_ι, ← Category.assoc, transition_first, Category.assoc,
    ← reverse i j, Iso.hom_inv_id_assoc, Category.id_comp, first_ι]

def tripleIso (i j k : Fin 10) : Triple i j k ≅ Triple j i k where
  hom := transition i j k
  inv := transition j i k
  hom_inv_id := transition_reverse i j k
  inv_hom_id := transition_reverse j i k

end OriginalSectorTripleDomains
end
end E11Paper1
