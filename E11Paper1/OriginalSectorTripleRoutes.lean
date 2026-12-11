module

public import E11Paper1.OriginalSectorTripleDomains

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

namespace OriginalSectorTripleRoutes
open OriginalSectorTripleDomains OriginalSectorWholeGraph OriginalSectorOriginalBase

def exchange (i j k : Fin 10) : Triple i j k ≅ Triple i k j :=
  eqToIso (congrArg (fun U : (OriginalSectorGlued.Model i).Opens => U.toScheme)
    (inf_comm (originalW i j) (originalW i k)))

theorem exchange_ι (i j k : Fin 10) :
    (exchange i j k).hom ≫ (tripleOpen i k j).ι = (tripleOpen i j k).ι := by
  have h {X : Scheme} {U V : X.Opens} (hv : U = V) :
      (eqToIso (congrArg (fun O : X.Opens => O.toScheme) hv)).hom ≫ V.ι = U.ι := by
    subst V
    simp
  exact h (inf_comm _ _)

@[reassoc] theorem transition_quadratic (i j k : Fin 10) :
    transition i j k ≫ (tripleOpen j i k).ι ≫ OriginalSectorGlued.toGlobalQuadratic j =
      (tripleOpen i j k).ι ≫ OriginalSectorGlued.toGlobalQuadratic i := by
  rw [← Category.assoc, transition_ι]
  simp only [Category.assoc, originalIso_quadratic]
  rw [← Category.assoc, first_ι]

def direct (i j k : Fin 10) : Triple i j k ⟶ Triple k i j :=
  (exchange i j k).hom ≫ transition i k j

def viaMiddle (i j k : Fin 10) : Triple i j k ⟶ Triple k i j :=
  transition i j k ≫ (exchange j i k).hom ≫ transition j k i ≫ (exchange k j i).hom

theorem direct_over_quadratic (i j k : Fin 10) :
    direct i j k ≫ (tripleOpen k i j).ι ≫ OriginalSectorGlued.toGlobalQuadratic k =
      (tripleOpen i j k).ι ≫ OriginalSectorGlued.toGlobalQuadratic i := by
  simp only [direct, Category.assoc, transition_quadratic]
  rw [← Category.assoc, exchange_ι]

theorem viaMiddle_over_quadratic (i j k : Fin 10) :
    viaMiddle i j k ≫ (tripleOpen k i j).ι ≫ OriginalSectorGlued.toGlobalQuadratic k =
      (tripleOpen i j k).ι ≫ OriginalSectorGlued.toGlobalQuadratic i := by
  unfold viaMiddle
  simp only [Category.assoc]
  rw [← Category.assoc ((exchange k j i).hom), exchange_ι, transition_quadratic,
    ← Category.assoc ((exchange j i k).hom), exchange_ι, transition_quadratic]

end OriginalSectorTripleRoutes
end
end E11Paper1
