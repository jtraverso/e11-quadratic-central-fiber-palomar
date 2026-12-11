module

public import E11Paper1.OriginalFinalAtlas
public import E11Paper1.E11EvenFrobenius

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open scoped BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 180000

namespace OriginalExceptionalAtlasOrigin

private abbrev A := AddMonoidAlgebra ℂ E11OriginalLocalDualSemigroup
private abbrev E := E11EvenBaseAlgebra ℂ
abbrev Q := QuadraticEquationAlgebra (e11BaseQuarticMonomial ℂ)

private theorem exponent_ne_zero (i : Fin 16) {m : E11OriginalLocalDualSemigroup} (hm : m ≠ 0) :
    e11ExceptionalCharacterExponentHom i m ≠ 0 := by
  intro he
  apply hm
  apply Subtype.ext
  apply e11LocalToGlobalCharacter.injective
  apply (e11AffineChartPairingEquiv (e11ExceptionalChartIndex i)).injective
  change (e11AffineChartPairingEquiv (e11ExceptionalChartIndex i))
    (e11LocalToGlobalCharacter m.val) = (e11AffineChartPairingEquiv (e11ExceptionalChartIndex i))
      (e11LocalToGlobalCharacter 0)
  rw [map_zero, map_zero]
  funext k
  have h := congrArg (fun z : Fin 4 →₀ ℕ => (z k : ℤ)) he
  change ((((e11AffineChartPairingEquiv (e11ExceptionalChartIndex i))
    (e11LocalToGlobalCharacter m.val) k).toNat : ℕ) : ℤ) = 0 at h
  rwa [Int.toNat_of_nonneg (e11ExceptionalCharacter_pairing_nonneg i m k)] at h

private theorem toric_origin_lifts (p : PrimeSpectrum A)
    (hp : ∀ m : E11OriginalLocalDualSemigroup, m ≠ 0 →
      AddMonoidAlgebra.single m (1 : ℂ) ∈ p.asIdeal) :
    ∃ z, e11ExceptionalSubdivisionMap ℂ z = p := by
  let F := p.asIdeal.ResidueField
  let g : A →+* F := algebraMap _ _
  let e := unimodularAffineToricCoordinateRingEquiv ℂ
    (e11AffineChartMatrix (e11ExceptionalChartIndex 0))
    (e11AffineChartMatrix_det_isUnit (e11ExceptionalChartIndex 0))
  let h := (MvPolynomial.eval₂Hom (g.comp (algebraMap ℂ A)) (fun _ => (0 : F))).comp e.toRingEquiv.toRingHom
  have hsing (m : E11OriginalLocalDualSemigroup) (r : ℂ) :
      h (e11ExceptionalSubdivisionCoordinateHom ℂ 0 (AddMonoidAlgebra.single m r)) =
        (g.comp (algebraMap ℂ A)) (if m = 0 then r else 0) := by
    classical
    rw [e11ExceptionalSubdivisionCoordinateHom_single]
    change MvPolynomial.eval₂Hom _ _ (e (e.symm _)) = _
    rw [AlgEquiv.apply_symm_apply, MvPolynomial.eval₂Hom_zero'_apply,
      MvPolynomial.constantCoeff_monomial]
    by_cases hm : m = 0
    · simp [hm]
    · rw [if_neg hm, if_neg (exponent_ne_zero _ hm)]
  have hcomp : h.comp (e11ExceptionalSubdivisionCoordinateHom ℂ 0) = g := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, hsing]
      rfl
    · intro m
      rw [RingHom.comp_apply, hsing]
      by_cases hm : m = 0
      · subst m
        simp
      · rw [if_neg hm, map_zero]
        exact (Ideal.algebraMap_residueField_eq_zero.mpr (hp m hm)).symm
  let v := Spec.map (CommRingCat.ofHom h)
  let point : PrimeSpectrum F := ⟨⊥, Ideal.isPrime_bot⟩
  let c := (e11ExceptionalSchemeGlueData ℂ).ι (0 : Fin 16)
  let f := e11ExceptionalSubdivisionMap ℂ
  let a := CommRingCat.ofHom (e11ExceptionalSubdivisionCoordinateHom ℂ 0)
  let b := CommRingCat.ofHom h
  have hv : (v ≫ c) ≫ f = Spec.map (CommRingCat.ofHom g) := by
    calc
      _ = v ≫ c ≫ f := Category.assoc v c f
      _ = Spec.map b ≫ Spec.map a :=
        congrArg (fun j => v ≫ j) (e11ExceptionalSubdivisionMap_chart ℂ 0)
      _ = Spec.map (CommRingCat.ofHom g) :=
        (Spec.map_comp a b).symm.trans (congrArg (fun j => Spec.map (CommRingCat.ofHom j)) hcomp)
  refine ⟨(v ≫ c) point, ?_⟩
  have hp' : (Spec.map (CommRingCat.ofHom g)) point = p :=
    PrimeSpectrum.ext (Ideal.ker_algebraMap_residueField _)
  exact (congrArg (fun j : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of A) => j point) hv).trans hp'

abbrev squareExp (k : Fin 4) := e11EvenSquareEmbedding (Pi.single k 1)

private theorem even_origin {F : Type*} [Field F] (g : E →+* F)
    (hg : ∀ k, g (AddMonoidAlgebra.single (squareExp k) (1 : ℂ)) = 0)
    {a : e11EvenExponentSubmonoid} (ha : a ≠ 0) :
    g (AddMonoidAlgebra.single a (1 : ℂ)) = 0 := by
  have hn : ∃ k, a.val k ≠ 0 := by
    by_contra! h
    exact ha (Subtype.ext (funext h))
  obtain ⟨k, hk⟩ := hn
  have hs : e11EvenSquareEmbedding a.val = 2 • a := by
    apply Subtype.ext
    funext j
    simp [e11EvenSquareEmbedding, two_nsmul, two_mul]
  have hp : (AddMonoidAlgebra.single a (1 : ℂ) : E) ^ 2 =
      ∏ j : Fin 4, AddMonoidAlgebra.single (squareExp j) (1 : ℂ) ^ a.val j := by
    simp only [AddMonoidAlgebra.single_pow, one_pow]
    rw [← hs]
    have hsum : (∑ j : Fin 4, a.val j • squareExp j) = e11EvenSquareEmbedding a.val := by
      apply Subtype.ext
      funext j
      simp [squareExp, e11EvenSquareEmbedding, Finset.sum_apply, Pi.single_apply, eq_comm, mul_comm]
    rw [← hsum]
    simp only [Fin.sum_univ_four, Fin.prod_univ_four, AddMonoidAlgebra.single_mul_single, one_mul]
  let m : e11EvenExponentSubmonoid → E := fun j => AddMonoidAlgebra.single j (1 : ℂ)
  have h : g (m a) ^ 2 = ∏ j : Fin 4, g (m (squareExp j)) ^ a.val j := by
    calc
      _ = g (m a ^ 2) := (map_pow g _ _).symm
      _ = g (∏ j : Fin 4, m (squareExp j) ^ a.val j) := congrArg g hp
      _ = _ := (map_prod g _ _).trans (Finset.prod_congr rfl (fun j _ => map_pow g _ _))
  exact eq_zero_of_pow_eq_zero (h.trans
    (Finset.prod_eq_zero (Finset.mem_univ k) ((congrArg (· ^ a.val k) (hg k)).trans (zero_pow hk))))

private def evenOfCharacter (m : E11OriginalLocalDualSemigroup) : e11EvenExponentSubmonoid :=
  ⟨e11OriginalCharacterExponent m, by
    have h := (e11OriginalCharacterExponent_invariant m).1
    change e11ExponentSum (e11OriginalCharacterExponent m) % 2 = 0
    omega⟩

private theorem evenOfCharacter_ne_zero {m : E11OriginalLocalDualSemigroup} (hm : m ≠ 0) :
    evenOfCharacter m ≠ 0 := by
  intro h
  apply hm
  apply e11OriginalLocalDualInvariantEquiv.injective
  rw [map_zero]
  apply Subtype.ext
  change e11OriginalCharacterExponent m = (0 : Fin 4 → ℕ)
  exact congrArg (fun a : e11EvenExponentSubmonoid => a.val) h

private theorem symm_trans_apply {S A B C : Type*} [CommSemiring S]
    [Semiring A] [Semiring B] [Semiring C] [Algebra S A] [Algebra S B] [Algebra S C]
    (f : A ≃ₐ[S] B) (g : B ≃ₐ[S] C) (c : C) :
    (f.trans g).symm c = f.symm (g.symm c) := rfl

private theorem square_character (m : E11OriginalLocalDualSemigroup) :
    (e11OriginalLocalConeEquationEquiv ℂ (AddMonoidAlgebra.single m 1)) ^ 2 =
      AdjoinRoot.of _ (AddMonoidAlgebra.single (evenOfCharacter m) 1) := by
  let e := e11OriginalLocalConeEquationEquiv ℂ
  let u : A := AddMonoidAlgebra.single m (1 : ℂ)
  apply e.symm.injective
  have h : e.symm (e u ^ 2) = u ^ 2 :=
    (map_pow e.symm (e u) 2).trans (congrArg (· ^ 2) (e.symm_apply_apply u))
  change e.symm (e u ^ 2) = _
  refine h.trans ?_
  change (AddMonoidAlgebra.single m (1 : ℂ) : A) ^ 2 =
    e11QuadraticCoefficientToConeHom ℂ (AddMonoidAlgebra.single (evenOfCharacter m) 1)
  rw [e11QuadraticCoefficientToConeHom_single, AddMonoidAlgebra.single_pow, one_pow]
  apply (e11OriginalLocalConeAlgebraEquiv ℂ).injective
  rw [e11OriginalLocalConeBinomialAlgebraEquiv, symm_trans_apply, AlgEquiv.symm_symm,
    AlgEquiv.apply_symm_apply, e11QuadraticBinomialQuotientEquiv_mk]
  change AddMonoidAlgebra.mapDomain e11OriginalLocalDualInvariantEquiv
      (AddMonoidAlgebra.single (2 • m) (1 : ℂ)) =
    AddMonoidAlgebra.mapDomain e11FreeInvariantExponentHom
      (AddMonoidAlgebra.single (evenOfCharacter m, 0) (1 : ℂ))
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single]
  congr 1
  rw [map_nsmul]
  apply Subtype.ext
  funext k
  change _ = _
  simp [evenOfCharacter, e11OriginalLocalDualInvariantEquiv,
    e11FreeInvariantExponentHom, e11InvariantExponentNormalFormAddEquiv,
    e11InvariantExponentNormalFormHom, e11InvariantExponentOfNormalForm,
    e11NormalFormExponent, e11FreeNormalFormHom, e11FreeNormalForm, two_nsmul, two_mul]
  change e11OriginalCharacterExponent m k + e11OriginalCharacterExponent m k =
    2 * e11OriginalCharacterExponent m k + 0
  omega

/-- The closed orbit of the untwisted exceptional cone is hit by the actual
sixteen-chart subdivision. -/
theorem equation_origin_lifts (p : PrimeSpectrum Q)
    (hp : ∀ k, AdjoinRoot.of _ (AddMonoidAlgebra.single (squareExp k) (1 : ℂ)) ∈ p.asIdeal) :
    ∃ z, e11ExceptionalEquationSubdivisionMap ℂ z = p := by
  let e := Scheme.Spec.mapIso (e11OriginalLocalConeEquationEquiv ℂ).toRingEquiv.toCommRingCatIso.op
  let q : PrimeSpectrum A := e.hom p
  have hq (m : E11OriginalLocalDualSemigroup) (hm : m ≠ 0) :
      AddMonoidAlgebra.single m (1 : ℂ) ∈ q.asIdeal := by
    change e11OriginalLocalConeEquationEquiv ℂ (AddMonoidAlgebra.single m 1) ∈ p.asIdeal
    let g : Q →+* p.asIdeal.ResidueField := algebraMap _ _
    let h := g.comp (AdjoinRoot.of (X ^ 2 - C (e11BaseQuarticMonomial ℂ)))
    have hh (k : Fin 4) : h (AddMonoidAlgebra.single (squareExp k) (1 : ℂ)) = 0 :=
      Ideal.algebraMap_residueField_eq_zero.mpr (hp k)
    have ht := even_origin h hh (evenOfCharacter_ne_zero hm)
    apply Ideal.algebraMap_residueField_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := 2)
    let u : Q := e11OriginalLocalConeEquationEquiv ℂ (AddMonoidAlgebra.single m 1)
    change g u ^ 2 = 0
    exact (map_pow g u 2).symm.trans
      ((congrArg g (square_character m)).trans ht)
  obtain ⟨y, hy⟩ := toric_origin_lifts q hq
  refine ⟨y, ?_⟩
  rw [e11ExceptionalEquationSubdivisionMap_eq_cone, Scheme.Hom.comp_apply, hy]
  change (e.hom ≫ e.inv) p = p
  rw [Iso.hom_inv_id]
  rfl

open OriginalExceptionalFinal (Coefficients coefficientHom unit q targetIso)

abbrev Twisted := QuadraticEquationAlgebra q
private abbrev U := QuadraticUnitCover unit
private abbrev N := OriginalExceptionalActualCommonBase.EquationCover
private abbrev trivialize := quadraticUnitTrivializedFamilyMap unit (coefficientHom (e11BaseQuarticMonomial ℂ))
private abbrev untwist := e11UnitUntwistedCoverMap ℂ coefficientHom unit

private theorem cover_coefficients :
    untwist ≫ Spec.map (CommRingCat.ofHom (algebraMap E Q)) =
      trivialize ≫ Spec.map (CommRingCat.ofHom (algebraMap Coefficients Twisted)) ≫
        Spec.map (CommRingCat.ofHom coefficientHom) := by
  rw [← Category.assoc trivialize, OriginalExceptionalNeighborWholeFaceCover.normalized_family_base]
  have h := (quadraticEquation_isPullback ((algebraMap Coefficients U).comp coefficientHom)
    (e11BaseQuarticMonomial ℂ)).w.symm
  change untwist ≫ Spec.map (CommRingCat.ofHom (algebraMap E Q)) =
    (Spec.map (CommRingCat.ofHom (algebraMap U N)) ≫
      quadraticUnitCoverMap unit) ≫ Spec.map (CommRingCat.ofHom coefficientHom)
  rw [Category.assoc, quadraticUnitCoverMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact h

private theorem lifted_twisted_origin (z : PrimeSpectrum Twisted)
    (hz : ∀ k, algebraMap Coefficients Twisted
      (coefficientHom (AddMonoidAlgebra.single (squareExp k) (1 : ℂ))) ∈ z.asIdeal) :
    ∃ x, e11UnitDescendedExceptionalFamilyMap ℂ unit coefficientHom x = z := by
  letI : Surjective (quadraticUnitCoveredFamilyMap unit (coefficientHom (e11BaseQuarticMonomial ℂ))) :=
    MorphismProperty.of_isPullback (quadraticEquation_isPullback (algebraMap Coefficients U) q)
      (quadraticUnitCoverMap_surjective_general unit)
  letI : Surjective trivialize := inferInstanceAs (Surjective
    ((quadraticUnitBaseChangeSpecIso unit (coefficientHom (e11BaseQuarticMonomial ℂ))).hom ≫
      quadraticUnitCoveredFamilyMap unit (coefficientHom (e11BaseQuarticMonomial ℂ))))
  obtain ⟨v, hv⟩ := trivialize.surjective z
  have hbase : (Spec.map (CommRingCat.ofHom (algebraMap E Q))) (untwist v) =
      (Spec.map (CommRingCat.ofHom coefficientHom))
        ((Spec.map (CommRingCat.ofHom (algebraMap Coefficients Twisted))) z) := by
    have h := congrArg (fun f => f v) cover_coefficients
    let π := Spec.map (CommRingCat.ofHom (algebraMap Coefficients Twisted))
    let b := Spec.map (CommRingCat.ofHom coefficientHom)
    change (Spec.map (CommRingCat.ofHom (algebraMap E Q))) (untwist v) =
      b (π (trivialize v)) at h
    exact h.trans (congrArg (fun x => b (π x)) hv)
  have hq (k : Fin 4) :
      AdjoinRoot.of _ (AddMonoidAlgebra.single (squareExp k) (1 : ℂ)) ∈
        (show PrimeSpectrum Q from untwist v).asIdeal := by
    change AddMonoidAlgebra.single (squareExp k) (1 : ℂ) ∈
      (show PrimeSpectrum E from (Spec.map (CommRingCat.ofHom (algebraMap E Q))) (untwist v)).asIdeal
    rw [hbase]
    exact hz k
  obtain ⟨y, hy⟩ := equation_origin_lifts _ hq
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback y v hy
  let d := e11UnitExceptionalGlobalDescentMap ℂ unit coefficientHom
  refine ⟨d w, ?_⟩
  have h := congrArg
    (fun f : e11UnitTwistedExceptionalModel ℂ coefficientHom unit ⟶
      Spec (CommRingCat.of Twisted) => f w)
    (e11UnitExceptionalGlobalDescentMap_over_family ℂ unit coefficientHom)
  change e11UnitDescendedExceptionalFamilyMap ℂ unit coefficientHom (d w) =
    trivialize (pullback.snd (e11ExceptionalEquationSubdivisionMap ℂ) untwist w) at h
  exact h.trans ((congrArg (fun t => trivialize t) hw).trans hv)

private theorem squareExp_original (k : Fin 4) :
    originalE11ConeEvenEquiv (originalPencilDualGenerator 0 k) = squareExp k := by
  fin_cases k <;> decide

private theorem graph_square (k : Fin 4) :
    originalPencilOpenGraphHom 0 (originalPencilChartCoordinate 0 k) =
      coefficientHom (AddMonoidAlgebra.single (squareExp k) (1 : ℂ)) := by
  rw [originalPencilChartCoordinate, originalPencilOpenGraphHom_mk]
  simp only [Polynomial.map_C, Polynomial.eval_C]
  change algebraMap (OriginalPencilConeAlgebra 0) Coefficients
    (AddMonoidAlgebra.single (originalPencilDualGenerator 0 k) 1) =
      algebraMap (OriginalPencilConeAlgebra 0) Coefficients
        (originalE11ConeAlgebraEquiv.symm (AddMonoidAlgebra.single (squareExp k) 1))
  rw [← squareExp_original]
  congr 1
  apply originalE11ConeAlgebraEquiv.injective
  exact (AddMonoidAlgebra.domCongr_single _ _ _).trans
    (originalE11ConeAlgebraEquiv.apply_symm_apply _).symm

theorem target_base :
    targetIso.hom ≫ originalReducedExceptionalQuadraticIso.hom ≫
      pullback.fst (originalReducedCoverι none) originalPencilGlobalQuadraticProjection =
        Spec.map (CommRingCat.ofHom (algebraMap Coefficients Twisted)) := by
  have h : originalReducedExceptionalQuadraticIso.hom ≫
      pullback.fst (originalReducedCoverι none) originalPencilGlobalQuadraticProjection =
        Spec.map (CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C (originalPencilOpenParameter 0)))) := by
    let i : OriginalReducedCoverIndex := none
    let g := originalReducedCoverι i
    let f := originalPencilGlobalQuadraticProjection
    let e := originalReducedExceptionalQuadraticIso.hom
    let a := Spec.map (CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C (originalPencilOpenParameter 0))))
    change e ≫ pullback.fst g f = a
    apply (cancel_mono g).mp
    calc
      _ = e ≫ pullback.fst g f ≫ g := Category.assoc _ _ _
      _ = e ≫ pullback.snd g f ≫ f := congrArg (fun j => e ≫ j) pullback.condition
      _ = a ≫ g := OriginalExceptionalLaurentLocalization.exceptional_projection
  exact (congrArg (fun f => targetIso.hom ≫ f) h).trans
    OriginalExceptionalNeighborWholeFaceCover.target_coefficient

private theorem inv_hom_apply {X Y : Scheme} (e : X ≅ Y) (y : Y) : e.hom (e.inv y) = y := by
  exact congrArg (fun f : Y ⟶ Y => f y) e.inv_hom_id

private theorem source_projection_apply (x : OriginalExceptionalFinal.Model) :
    OriginalExceptionalFinal.toReducedTarget x =
      originalReducedExceptionalQuadraticIso.hom
        (targetIso.hom (e11UnitDescendedExceptionalFamilyMap ℂ unit coefficientHom x)) := by
  simp only [OriginalExceptionalFinal.toReducedTarget, OriginalExceptionalFinal.toQuadraticSpec,
    Scheme.Hom.comp_apply]
  rfl

/-- The actual descended exceptional model covers the target over its deepest
stratum, where all four original doubled coordinates vanish. -/
theorem deepest_covered (y : OriginalReducedQuadraticChart none)
    (hy : ∀ k, originalPencilChartCoordinate 0 k ∈
      (originalPencilOpenGraphSpec 0
        (pullback.fst (originalReducedCoverι none) originalPencilGlobalQuadraticProjection y)).asIdeal) :
    ∃ x : OriginalExceptionalFinal.Model, OriginalExceptionalFinal.toReducedTarget x = y := by
  let p := originalReducedExceptionalQuadraticIso.inv y
  let z : PrimeSpectrum Twisted := targetIso.inv p
  have hp : originalReducedExceptionalQuadraticIso.hom p = y :=
    inv_hom_apply originalReducedExceptionalQuadraticIso y
  have hz₀ : targetIso.hom z = p := inv_hom_apply targetIso p
  have hbase : (Spec.map (CommRingCat.ofHom (algebraMap Coefficients Twisted))) z =
      (pullback.fst (originalReducedCoverι none) originalPencilGlobalQuadraticProjection) y := by
    let f := pullback.fst (originalReducedCoverι none) originalPencilGlobalQuadraticProjection
    have hpoint := congrArg (fun m : Spec (CommRingCat.of Twisted) ⟶
      OriginalReducedCoverChart none => m z) target_base
    change f (originalReducedExceptionalQuadraticIso.hom (targetIso.hom z)) = _ at hpoint
    exact hpoint.symm.trans (congrArg (fun x => f (originalReducedExceptionalQuadraticIso.hom x)) hz₀
      |>.trans (congrArg (fun x => f x) hp))
  have hz (k : Fin 4) : algebraMap Coefficients Twisted
      (coefficientHom (AddMonoidAlgebra.single (squareExp k) (1 : ℂ))) ∈ z.asIdeal := by
    change coefficientHom (AddMonoidAlgebra.single (squareExp k) (1 : ℂ)) ∈
      (show PrimeSpectrum Coefficients from
        (Spec.map (CommRingCat.ofHom (algebraMap Coefficients Twisted))) z).asIdeal
    rw [hbase, ← graph_square k]
    exact hy k
  obtain ⟨x, hx⟩ := lifted_twisted_origin z hz
  refine ⟨x, ?_⟩
  rw [source_projection_apply, hx, hz₀, hp]

end OriginalExceptionalAtlasOrigin
end
end E11Paper1
