module

public import E11Paper1.OriginalFinalAtlas
public import E11Paper1.UniversalSectorFanCoverage

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

namespace OriginalSmoothAtlasCoverage

private abbrev P := MvPolynomial (Fin 4) ℂ
private abbrev R (i : Fin 10) := OriginalPencilSmoothChartAlgebra i
private abbrev mk (i : Fin 10) : P[X] →+* R i := Ideal.Quotient.mk _
private abbrev t (i : Fin 10) := mk i X
private abbrev Q (i : Fin 10) := QuadraticEquationAlgebra (t i)
private abbrev coeff (i : Fin 10) : R i →+* Q i := AdjoinRoot.of _
private abbrev root (i : Fin 10) : Q i := AdjoinRoot.root _

private theorem coeff_parameter (i : Fin 10) :
    polynomialParameterValueHom ((mk i).comp (Polynomial.C.comp MvPolynomial.C)) (t i) =
      originalPencilSmoothToParameterHom i := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [polynomialParameterValueHom, originalPencilSmoothToParameterHom]
  · simp [polynomialParameterValueHom, originalPencilSmoothToParameterHom]

private def rootHom (i : Fin 10) : ℂ[X] →+* Q i :=
  quadraticRootParameterHom ((mk i).comp (Polynomial.C.comp MvPolynomial.C)) (t i)

private theorem targetPullback (i : Fin 10) : IsPullback
    (Spec.map (CommRingCat.ofHom (coeff i)) ≫ (originalPencilSmoothSpecIso i).hom)
    (Spec.map (CommRingCat.ofHom (rootHom i)))
    (originalPencilChartToParameterSpec i.succ) bZeroIncidenceSquareParameter := by
  have h := quadraticParameterBaseChange_isPullback
    ((mk i).comp (Polynomial.C.comp MvPolynomial.C)) (t i)
  rw [coeff_parameter i] at h
  refine h.of_iso (Iso.refl _) (originalPencilSmoothSpecIso i) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp [rootHom]
  · simp [originalPencilSmoothSpecIso_over_complex_parameter]
  · simp [bZeroIncidenceSquareParameter]

private theorem lift_field (i : Fin 10) {F : Type} [Field F] (g : Q i →+* F) :
    ∃ c : Fin 15, ∃ l : OriginalSectorGlued.ChartRing i c →+* F,
      l.comp (OriginalSectorGlued.rawChartHom i c) = g.comp (coeff i) ∧
      l (OriginalSectorGlued.root i c) = g (root i) := by
  let e := g.comp (coeff i)
  let u := e.comp ((mk i).comp Polynomial.C)
  letI : Algebra ℂ F := (u.comp MvPolynomial.C).toAlgebra
  let x (k : Fin 4) := u (MvPolynomial.X k)
  let s := g (root i)
  have hu : u = MvPolynomial.eval₂Hom (algebraMap ℂ F) x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [MvPolynomial.eval₂Hom_C]
      rfl
    · intro k
      rw [MvPolynomial.eval₂Hom_X']
  have ht : e (t i) = s ^ 2 := by
    exact (congrArg g (quadraticEquation_root_sq (t i))).symm.trans (map_pow g _ _)
  have heq : x 0 * x 1 * x 2 * x 3 + s ^ 2 * opIncSparse i x = 0 := by
    have hzero : mk i (rawAffinePencilPolynomial (∏ k : Fin 4, MvPolynomial.X k)
        (originalPencilSmoothSparsePolynomial i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have hh := congrArg e hzero
    simp only [rawAffinePencilPolynomial, map_add, map_mul, map_zero] at hh
    change u (∏ k : Fin 4, MvPolynomial.X k) +
      e (t i) * u (originalPencilSmoothSparsePolynomial i) = 0 at hh
    rw [map_prod, Fin.prod_univ_four, ht] at hh
    change x 0 * x 1 * x 2 * x 3 + s ^ 2 * u (originalPencilSmoothSparsePolynomial i) = 0 at hh
    rwa [hu] at hh
  let a : Fin 6 → F := ![x 0, x 1, x 2, -x 3, s, opIncSparse i x]
  have ha : a 0 * a 1 * a 2 * a 3 = a 4 ^ 2 * a 5 := by
    change x 0 * x 1 * x 2 * (-x 3) = s ^ 2 * opIncSparse i x
    linear_combination -heq
  obtain ⟨c, f, hf⟩ := UniversalSectorFan.lift_binomial a ha
  have hx (k : Fin 4) : f (UniversalSectorFan.originalCoordinates c k) = x k := by
    fin_cases k
    · exact hf 0
    · exact hf 1
    · exact hf 2
    · change f (-UniversalSectorFan.charMonomial c 3) = x 3
      rw [map_neg, hf 3]
      exact neg_neg _
  have hz : f (OriginalSectorGlued.graphEquation i c) = 0 := by
    rw [OriginalSectorGlued.graphEquation_eq, map_sub, hf 5, opIncSparse_map, funext hx]
    exact sub_self _
  let l : OriginalSectorGlued.ChartRing i c →+* F :=
    Ideal.Quotient.lift _ f.toRingHom (fun r hr =>
      RingHom.mem_ker.mp ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (RingHom.mem_ker.mpr hz))) hr))
  have hl (v : UniversalSectorFan.A c) : l (Ideal.Quotient.mk _ v) = f v := rfl
  have hs : l (OriginalSectorGlued.root i c) = s := by
    exact (hl _).trans (hf 4)
  have hX (k : Fin 4) : l (OriginalSectorGlued.originalX i c k) = x k :=
    (hl _).trans (hx k)
  refine ⟨c, l, ?_, hs⟩
  apply opIncSmoothChart_hom_ext i
  · intro d
    change l ((OriginalSectorGlued.rawChartHom i c) (mk i (Polynomial.C (MvPolynomial.C d)))) =
      u (MvPolynomial.C d)
    rw [OriginalSectorGlued.rawChartHom, opIncPencilHom_coefficient, MvPolynomial.eval₂_C]
    exact f.commutes d
  · intro k
    change l ((OriginalSectorGlued.rawChartHom i c) (mk i (Polynomial.C (MvPolynomial.X k)))) = x k
    rw [OriginalSectorGlued.rawChartHom, opIncPencilHom_coefficient, MvPolynomial.eval₂_X]
    exact hX k
  · change l ((OriginalSectorGlued.rawChartHom i c) (t i)) = e (t i)
    rw [OriginalSectorGlued.rawChartHom, opIncPencilHom_parameter, map_pow, hs, ht]

/-- Every scheme point of each smooth-sector target lifts to the actual
fifteen-chart sector, including at B = 0 and s = 0. -/
theorem target_surjective (i : Fin 10) : Surjective (OriginalSectorGlued.toQuadraticChart i) := by
  constructor
  intro z
  let e := (targetPullback i).isoPullback
  let p : PrimeSpectrum (Q i) := e.inv z
  let F := p.asIdeal.ResidueField
  let g : Q i →+* F := algebraMap _ _
  obtain ⟨c, l, hcoeff, hroot⟩ := lift_field i g
  let w := Spec.map (CommRingCat.ofHom l)
  let v := Spec.map (CommRingCat.ofHom g)
  let point : PrimeSpectrum F := ⟨⊥, Ideal.isPrime_bot⟩
  have hv : v point = p := by
    apply PrimeSpectrum.ext
    change RingHom.ker g = p.asIdeal
    exact Ideal.ker_algebraMap_residueField _
  have hmap : (w ≫ OriginalSectorGlued.chart i c) ≫ OriginalSectorGlued.toQuadraticChart i =
      v ≫ e.hom := by
    apply pullback.hom_ext
    · simp only [Category.assoc, OriginalSectorGlued.toQuadraticChart_fst,
        OriginalSectorGlued.toOriginal, OriginalSectorGlued.chart_toRawOriginal_assoc]
      rw [(targetPullback i).isoPullback_hom_fst, ← Category.assoc v, ← Spec.map_comp,
        ← Category.assoc w]
      change (Spec.map (CommRingCat.ofHom l) ≫ Spec.map (CommRingCat.ofHom
        (OriginalSectorGlued.rawChartHom i c))) ≫ _ = _
      rw [← Spec.map_comp]
      exact congrArg (fun k => Spec.map (CommRingCat.ofHom k) ≫ (originalPencilSmoothSpecIso i).hom) hcoeff
    · simp only [Category.assoc, OriginalSectorGlued.toQuadraticChart_snd]
      rw [OriginalSectorGlued.chart_parameter, (targetPullback i).isoPullback_hom_snd]
      change Spec.map (CommRingCat.ofHom l) ≫ Spec.map (CommRingCat.ofHom
        (principalParameterHom (OriginalSectorGlued.root i c))) =
        Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom (rootHom i))
      rw [← Spec.map_comp, ← Spec.map_comp]
      apply congrArg (fun k : ℂ[X] →+* F => Spec.map (CommRingCat.ofHom k))
      apply Polynomial.ringHom_ext
      · intro d
        change l (principalParameterHom (OriginalSectorGlued.root i c) (C d)) =
          g (rootHom i (C d))
        simpa [rootHom, quadraticRootParameterHom, principalParameterHom, RingHom.comp_apply,
          RingHom.algebraMap_toAlgebra, OriginalSectorGlued.rawChartHom, opIncPencilHom_coefficient,
          MvPolynomial.eval₂_C] using RingHom.congr_fun hcoeff (mk i (Polynomial.C (MvPolynomial.C d)))
      · change l (principalParameterHom (OriginalSectorGlued.root i c) X) = g (rootHom i X)
        simpa [rootHom, quadraticRootParameterHom, principalParameterHom] using hroot
  refine ⟨(w ≫ OriginalSectorGlued.chart i c) point, ?_⟩
  have h := congrArg (fun f : Spec (CommRingCat.of F) ⟶ OriginalPencilGlobalQuadraticChart i.succ =>
    f point) hmap
  change OriginalSectorGlued.toQuadraticChart i ((w ≫ OriginalSectorGlued.chart i c) point) =
    e.hom (v point) at h
  exact h.trans ((congrArg (fun p => e.hom p) hv).trans
    (congrArg (fun f : OriginalPencilGlobalQuadraticChart i.succ ⟶
      OriginalPencilGlobalQuadraticChart i.succ => f z) e.inv_hom_id))

open OriginalFinalAtlas (Index inclusion target_from_sector)
open OriginalFinalGlobalGlue (toGlobalQuadratic)

private theorem generic_target_surjective (j : Fin 10) :
    Surjective (OriginalFinalSectors.generic j).toTarget := by
  letI := OriginalSmoothAtlasCoverage.target_surjective j
  exact inferInstanceAs (Surjective
    (OriginalSectorFinal.toQuadraticChart j ≫ (originalReducedQuadraticSmoothIso j).inv))

/-- Surjectivity on all ten smooth-sector targets, with the actual Rees maps
in sectors 1 and 4. -/
theorem smooth_target_surjective (j : Fin 10) :
    Surjective (OriginalFinalSectors.member (some j)).toTarget := by
  obtain h | h | ⟨k, rfl⟩ := OriginalSectorFinal.additionalSector_exhaustive j
  · subst j
    exact OriginalFinalAtlas.first_target_surjective
  · subst j
    exact OriginalFinalAtlas.fourth_target_surjective
  · have h : OriginalFinalSectors.member (some (OriginalSectorFinal.additionalSector k)) =
        OriginalFinalSectors.generic (OriginalSectorFinal.additionalSector k) := by
      fin_cases k <;> rfl
    rw [h]
    exact generic_target_surjective _

/-- Every point over B = 0 on the original exceptional chart is in the image
of an affine chart of the actual global modified family. -/
theorem exceptional_BZero_covered (z : OriginalPencilGlobalQuadraticFamily)
    (p : PrimeSpectrum (OriginalPencilChartAlgebra 0))
    (hp : originalPencilGlobalFamilyChart 0 p = originalPencilGlobalQuadraticProjection z)
    (hB : originalExceptionalSparseValue ∈ p.asIdeal) :
    ∃ a : Index, ∃ y, (inclusion a ≫ toGlobalQuadratic) y = z := by
  obtain ⟨j, y, hy⟩ := OriginalFinalAtlas.exceptional_BZero_in_smooth z p hp hB
  simpa only [hy] using target_from_sector (some j) (smooth_target_surjective j) y

end OriginalSmoothAtlasCoverage
end
end E11Paper1
