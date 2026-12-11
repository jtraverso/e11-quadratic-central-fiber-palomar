module

public import E11Paper1.OriginalExceptionalSmoothSparseCover

@[expose] public section

/-! The ACTUAL exceptional/smooth correspondence is unchanged by restriction
of the smooth model to its eight S-chart open. This is a reduction of T1F-06,
not the unproved isomorphism between exceptional and smooth final models. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 40000
namespace OriginalExceptionalSparseRestriction
open OriginalExceptionalSmoothSparse

def sparseOpen (j : Fin 10) : (OriginalSectorGlued.Model j).Opens :=
  ⨆ k : Fin 8, (OriginalSectorGlued.chart j (OriginalSectorSparseLattice.index k)).opensRange

theorem smooth_range (j : Fin 10) : Set.range (smooth j) ⊆ sparseOpen j := by
  rintro _ ⟨z, rfl⟩
  obtain ⟨k, hk⟩ := overlap_sparse_cover j z
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hk⟩

def smoothSparse (j : Fin 10) : Overlap j ⟶ (sparseOpen j).toScheme :=
  opensLift (sparseOpen j) (smooth j) (smooth_range j)

@[reassoc]
theorem smoothSparse_fac (j : Fin 10) : smoothSparse j ≫ (sparseOpen j).ι = smooth j :=
  opensLift_ι _ _ _

theorem smooth_range_inclusion (j : Fin 10) :
    Set.range (smooth j) ⊆ Set.range (sparseOpen j).ι := by
  rintro _ ⟨z, rfl⟩
  exact ⟨smoothSparse j z, congrArg (fun f => f z) (smoothSparse_fac j)⟩

theorem restriction_isPullback (j : Fin 10) :
    IsPullback (smoothSparse j) (𝟙 (Overlap j)) (sparseOpen j).ι (smooth j) := by
  have h := IsOpenImmersion.isPullback_lift_id (smooth j) (sparseOpen j).ι
    (smooth_range_inclusion j)
  have he : smoothSparse j = IsOpenImmersion.lift (sparseOpen j).ι (smooth j)
      (smooth_range_inclusion j) :=
    IsOpenImmersion.lift_uniq _ _ _ _ (smoothSparse_fac j)
  rwa [← he] at h

abbrev RestrictedOverlap (j : Fin 10) := pullback (sparseOpen j).ι (smooth j)
def restrictionIso (j : Fin 10) : Overlap j ≅ RestrictedOverlap j :=
  (restriction_isPullback j).isoPullback

@[reassoc]
theorem restrictionIso_smooth (j : Fin 10) :
    (restrictionIso j).hom ≫ pullback.fst (sparseOpen j).ι (smooth j) = smoothSparse j :=
  (restriction_isPullback j).isoPullback_hom_fst

@[reassoc]
theorem restrictionIso_overlap (j : Fin 10) :
    (restrictionIso j).hom ≫ pullback.snd (sparseOpen j).ι (smooth j) = 𝟙 (Overlap j) :=
  (restriction_isPullback j).isoPullback_hom_snd

def parameter (j : Fin 10) := exceptional j ≫ OriginalExceptionalFinal.parameter

def restrictedParameter (j : Fin 10) :=
  pullback.snd (sparseOpen j).ι (smooth j) ≫ parameter j

@[reassoc]
theorem restrictionIso_parameter (j : Fin 10) :
    (restrictionIso j).hom ≫ restrictedParameter j = parameter j := by
  rw [restrictedParameter, ← Category.assoc, restrictionIso_overlap, Category.id_comp]

@[reassoc]
theorem smoothSparse_parameter (j : Fin 10) :
    smoothSparse j ≫ (sparseOpen j).ι ≫ OriginalSectorGlued.parameter j = parameter j := by
  rw [smoothSparse_fac_assoc]
  exact (parameter_triangle j).symm

/-- The same restriction on the literal s=0 fiber; no inverse of s. -/
def zeroMap (j : Fin 10) : pullback (parameter j) (polynomialZeroLocusι ℂ) ⟶
    pullback (restrictedParameter j) (polynomialZeroLocusι ℂ) :=
  pullback.map _ _ _ _ (restrictionIso j).hom
    (𝟙 (Spec (CommRingCat.of (Polynomial ℂ ⧸ Ideal.span {(Polynomial.X : Polynomial ℂ)}))))
    (𝟙 (Spec (CommRingCat.of (Polynomial ℂ))))
    ((Category.comp_id _).trans (restrictionIso_parameter j).symm)
    ((Category.comp_id (polynomialZeroLocusι ℂ)).trans (Category.id_comp (polynomialZeroLocusι ℂ)).symm)

instance (j : Fin 10) : IsIso (zeroMap j) := by unfold zeroMap; infer_instance

def literalZeroIso (j : Fin 10) : pullback (parameter j) (polynomialZeroLocusι ℂ) ≅
    pullback (restrictedParameter j) (polynomialZeroLocusι ℂ) := asIso (zeroMap j)

@[reassoc]
theorem literalZeroIso_fst (j : Fin 10) :
    (literalZeroIso j).hom ≫ pullback.fst (restrictedParameter j) (polynomialZeroLocusι ℂ) =
      pullback.fst (parameter j) (polynomialZeroLocusι ℂ) ≫ (restrictionIso j).hom := by
  simp only [literalZeroIso, asIso_hom, zeroMap, pullback.map, pullback.lift_fst]

end OriginalExceptionalSparseRestriction
end
end E11Paper1
