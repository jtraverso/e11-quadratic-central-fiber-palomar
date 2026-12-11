module

public import E11Paper1.OriginalSectorSmoothCocycle

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

namespace OriginalSectorSmoothCocycle
open OriginalSectorTripleDomains OriginalSectorTripleRoutes OriginalSectorWholeGraph

theorem diagonal_restriction (i : Fin 10) : transition i i i = 𝟙 _ := by
  have he : (exchange i i i).hom = 𝟙 _ := rfl
  have h := cocycle i i i
  simpa only [direct, viaMiddle, he, Category.id_comp, Category.comp_id,
    transition_reverse] using h

theorem diagonal (i : Fin 10) : (originalIso i i).hom = 𝟙 _ := by
  have he : tripleOpen i i i = originalW i i := inf_idem (originalW i i)
  have hf : first i i i =
      (eqToIso (congrArg (fun U : (OriginalSectorGlued.Model i).Opens => U.toScheme) he)).hom := by
    apply (cancel_mono (originalW i i).ι).mp
    rw [first_ι]
    have hι {X : Scheme} {U V : X.Opens} (h : U = V) :
        (eqToIso (congrArg (fun W : X.Opens => W.toScheme) h)).hom ≫ V.ι = U.ι := by
      subst V
      simp
    exact (hι he).symm
  letI : IsIso (first i i i) := by rw [hf]; infer_instance
  apply (cancel_epi (first i i i)).mp
  rw [Category.comp_id, ← transition_first, diagonal_restriction, Category.id_comp]

end OriginalSectorSmoothCocycle
end
end E11Paper1
