module

public import E11Paper1.SmoothPatternGlueData
public import E11Paper1.MonoidCharacterTwist

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

/-!
# Semilinear lattice-character maps on smooth charts and face localizations

For a coefficient ring map `φ : R →+* R'` and a multiplicative lattice
character `χ : M → R'ˣ` (with `M = ℤ⁴` the intrinsic character lattice), the
chart variable `X_j` of the smooth cell `c` (whose intrinsic character is the
dual basis vector `m_j`) is sent to `χ(m_j) X_j`, coefficients through `φ`.
The same recipe on every intrinsic face semigroup algebra gives the face
localization maps.  Because the common-face transitions are the identity on
intrinsic characters, these maps commute with the supplied transitions.
-/

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

/-- Intrinsic lattice character of the chart variable `X_j` of the cell `c`. -/
def smoothCellChartCharacter (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) (j : Fin 4) : Fin 4 → ℤ :=
  (smoothCellPairingEquiv c hc).symm (Pi.single j 1)

/-- Every exponent vector expands in the chart characters. -/
theorem smoothCellPairingEquiv_symm_eq_sum (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) (a : Fin 4 → ℤ) :
    (smoothCellPairingEquiv c hc).symm a =
      ∑ j : Fin 4, a j • smoothCellChartCharacter c hc j := by
  conv_lhs => rw [← Finset.univ_sum_single a]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smoothCellChartCharacter, ← map_zsmul]
  congr 1
  ext k
  by_cases h : k = j
  · subst h; simp
  · simp [h]

/-! ## Chart maps -/

/-- The semilinear character map of the polynomial chart of `c`. -/
def smoothCellCharacterChartHom (φ : R →+* R')
    (χ : Multiplicative (Fin 4 → ℤ) →* R'ˣ) (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) :
    MvPolynomial (Fin 4) R →+* MvPolynomial (Fin 4) R' :=
  MvPolynomial.eval₂Hom ((MvPolynomial.C : R' →+* _).comp φ)
    (fun j => MvPolynomial.C
      ((χ (Multiplicative.ofAdd (smoothCellChartCharacter c hc j)) : R')) *
        MvPolynomial.X j)

@[simp] theorem smoothCellCharacterChartHom_C (φ : R →+* R')
    (χ : Multiplicative (Fin 4 → ℤ) →* R'ˣ) (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) (r : R) :
    smoothCellCharacterChartHom φ χ c hc (MvPolynomial.C r) = MvPolynomial.C (φ r) := by
  simp [smoothCellCharacterChartHom]

@[simp] theorem smoothCellCharacterChartHom_X (φ : R →+* R')
    (χ : Multiplicative (Fin 4 → ℤ) →* R'ˣ) (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) (j : Fin 4) :
    smoothCellCharacterChartHom φ χ c hc (MvPolynomial.X j) =
      MvPolynomial.C ((χ (Multiplicative.ofAdd (smoothCellChartCharacter c hc j)) : R')) *
        MvPolynomial.X j := by
  simp [smoothCellCharacterChartHom]

/-- Monomial formula: the monomial `X^a` is multiplied by `χ` of its
intrinsic character. -/
theorem smoothCellCharacterChartHom_monomial (φ : R →+* R')
    (χ : Multiplicative (Fin 4 → ℤ) →* R'ˣ) (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) (a : Fin 4 →₀ ℕ) (r : R) :
    smoothCellCharacterChartHom φ χ c hc (MvPolynomial.monomial a r) =
      MvPolynomial.monomial a (φ r * (χ (Multiplicative.ofAdd
        ((smoothCellPairingEquiv c hc).symm (fun j => (a j : ℤ))))  : R')) := by
  have hχ : ((χ (Multiplicative.ofAdd
      ((smoothCellPairingEquiv c hc).symm (fun j => (a j : ℤ)))) : R')) =
      ∏ j : Fin 4, ((χ (Multiplicative.ofAdd (smoothCellChartCharacter c hc j)) : R')) ^ a j := by
    rw [smoothCellPairingEquiv_symm_eq_sum, ofAdd_sum, map_prod, Units.coe_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [ofAdd_zsmul, map_zpow, zpow_natCast, Units.val_pow_eq_pow_val]
  rw [hχ, MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ (by simp), map_mul, smoothCellCharacterChartHom_C, map_prod,
    map_mul, map_prod]
  simp only [map_pow, smoothCellCharacterChartHom_X, mul_pow, Finset.prod_mul_distrib]
  rw [Finsupp.prod_fintype _ _ (by simp)]
  ring

theorem smoothCellCharacterChartHom_comp (φ : R →+* R') (φ' : R' →+* R'')
    (χ : Multiplicative (Fin 4 → ℤ) →* R'ˣ) (χ' : Multiplicative (Fin 4 → ℤ) →* R''ˣ)
    (c : SmoothCell) (hc : IsUnit (smoothRelativeCellMatrix c).det) :
    (smoothCellCharacterChartHom φ' χ' c hc).comp (smoothCellCharacterChartHom φ χ c hc) =
      smoothCellCharacterChartHom (φ'.comp φ)
        (χ' * (Units.map φ'.toMonoidHom).comp χ) c hc := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro j
    simp only [RingHom.coe_comp, Function.comp_apply, smoothCellCharacterChartHom_X,
      map_mul, smoothCellCharacterChartHom_C, MonoidHom.mul_apply, MonoidHom.coe_comp,
      Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    ring

theorem smoothCellCharacterChartHom_id (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) :
    smoothCellCharacterChartHom (RingHom.id R) 1 c hc = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro j; simp

/-! ## Character maps of intrinsic semigroup algebras -/

/-- `single m r ↦ single m (φ r * χ m)` on the algebra of any sub-semigroup
of the character lattice. -/
def latticeCharacterAlgebraMap (φ : R →+* R')
    (χ : Multiplicative (Fin 4 → ℤ) →* R'ˣ) (S : AddSubmonoid (Fin 4 → ℤ)) :
    AddMonoidAlgebra R S →+* AddMonoidAlgebra R' S :=
  AddMonoidAlgebra.liftNCRingHom (AddMonoidAlgebra.singleZeroRingHom.comp φ)
    { toFun := fun m => AddMonoidAlgebra.single m.toAdd
        ((χ (Multiplicative.ofAdd (m.toAdd : Fin 4 → ℤ)) : R'))
      map_one' := by
        rw [AddMonoidAlgebra.one_def]
        simp
      map_mul' := by
        intro m n
        rw [AddMonoidAlgebra.single_mul_single]
        simp [ofAdd_add] }
    (fun _ _ => Commute.all _ _)

@[simp] theorem latticeCharacterAlgebraMap_single (φ : R →+* R')
    (χ : Multiplicative (Fin 4 → ℤ) →* R'ˣ) (S : AddSubmonoid (Fin 4 → ℤ))
    (m : S) (r : R) :
    latticeCharacterAlgebraMap φ χ S (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single m (φ r * (χ (Multiplicative.ofAdd (m : Fin 4 → ℤ)) : R')) := by
  simp [latticeCharacterAlgebraMap, AddMonoidAlgebra.liftNCRingHom,
    AddMonoidAlgebra.liftNC_single, AddMonoidAlgebra.single_mul_single]

theorem latticeCharacterAlgebraMap_comp (φ : R →+* R') (φ' : R' →+* R'')
    (χ : Multiplicative (Fin 4 → ℤ) →* R'ˣ) (χ' : Multiplicative (Fin 4 → ℤ) →* R''ˣ)
    (S : AddSubmonoid (Fin 4 → ℤ)) :
    (latticeCharacterAlgebraMap φ' χ' S).comp (latticeCharacterAlgebraMap φ χ S) =
      latticeCharacterAlgebraMap (φ'.comp φ) (χ' * (Units.map φ'.toMonoidHom).comp χ) S := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    simp
  · intro m
    simp only [RingHom.coe_comp, Function.comp_apply, latticeCharacterAlgebraMap_single,
      map_mul, MonoidHom.mul_apply, MonoidHom.coe_comp, Units.val_mul, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    congr 1
    simp only [map_one, one_mul]
    ring

theorem latticeCharacterAlgebraMap_id (S : AddSubmonoid (Fin 4 → ℤ)) :
    latticeCharacterAlgebraMap (RingHom.id R) 1 S = RingHom.id _ := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    simp
  · intro m
    simp

/-- Exponent maps which do not change the underlying lattice character commute
with every character map. -/
theorem latticeCharacterAlgebraMap_mapDomain (φ : R →+* R')
    (χ : Multiplicative (Fin 4 → ℤ) →* R'ˣ) {S T : AddSubmonoid (Fin 4 → ℤ)}
    (f : S →+ T) (hf : ∀ m, (f m : Fin 4 → ℤ) = m) (x : AddMonoidAlgebra R S) :
    latticeCharacterAlgebraMap φ χ T (AddMonoidAlgebra.mapDomainRingHom R f x) =
      AddMonoidAlgebra.mapDomainRingHom R' f (latticeCharacterAlgebraMap φ χ S x) := by
  have h : (latticeCharacterAlgebraMap φ χ T).comp (AddMonoidAlgebra.mapDomainRingHom R f) =
      (AddMonoidAlgebra.mapDomainRingHom R' f).comp (latticeCharacterAlgebraMap φ χ S) := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro r
      simp [AddMonoidAlgebra.mapDomainRingHom_apply]
    · intro m
      simp [AddMonoidAlgebra.mapDomainRingHom_apply, hf]
  exact RingHom.congr_fun h x

/-! ## Face localization maps -/

/-- The character map transported to the localization at a face of `c`. -/
def smoothCellFaceCharacterMap (φ : R →+* R')
    (χ : Multiplicative (Fin 4 → ℤ) →* R'ˣ) (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) (face : Finset (Fin 4)) :
    Localization.Away (faceComplementPolynomial R face) →+*
      Localization.Away (faceComplementPolynomial R' face) :=
  (smoothCellFaceLocalizationEquiv R' c hc face).symm.toRingHom.comp
    ((latticeCharacterAlgebraMap φ χ (smoothCellFaceDualSemigroup c face)).comp
      (smoothCellFaceLocalizationEquiv R c hc face).toRingHom)

theorem smoothCellFaceCharacterMap_apply (φ : R →+* R')
    (χ : Multiplicative (Fin 4 → ℤ) →* R'ˣ) (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) (face : Finset (Fin 4))
    (x : Localization.Away (faceComplementPolynomial R face)) :
    smoothCellFaceCharacterMap φ χ c hc face x =
      (smoothCellFaceLocalizationEquiv R' c hc face).symm
        (latticeCharacterAlgebraMap φ χ _ (smoothCellFaceLocalizationEquiv R c hc face x)) :=
  rfl

/-- The face map lifts the chart map. -/
theorem smoothCellFaceCharacterMap_lift (φ : R →+* R')
    (χ : Multiplicative (Fin 4 → ℤ) →* R'ˣ) (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) (face : Finset (Fin 4)) :
    (smoothCellFaceCharacterMap φ χ c hc face).comp (algebraMap _ _) =
      (algebraMap _ _).comp (smoothCellCharacterChartHom φ χ c hc) := by
  have key : (latticeCharacterAlgebraMap φ χ (smoothCellFaceDualSemigroup c face)).comp
      ((smoothCellFaceLocalizationEquiv R c hc face).toRingHom.comp
        (algebraMap (MvPolynomial (Fin 4) R)
          (Localization.Away (faceComplementPolynomial R face)))) =
      ((smoothCellFaceLocalizationEquiv R' c hc face).toRingHom.comp
        (algebraMap (MvPolynomial (Fin 4) R')
          (Localization.Away (faceComplementPolynomial R' face)))).comp
        (smoothCellCharacterChartHom φ χ c hc) := by
    rw [smoothCellFaceLocalizationEquiv_comp_polynomial,
      smoothCellFaceLocalizationEquiv_comp_polynomial]
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, smoothCellCharacterChartHom_C]
      rw [← MvPolynomial.monomial_zero', ← MvPolynomial.monomial_zero']
      change latticeCharacterAlgebraMap φ χ _ (AddMonoidAlgebra.mapDomain _
        (AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single 0 r))) =
        AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.mapDomain _
          (AddMonoidAlgebra.single 0 (φ r)))
      simp only [AddMonoidAlgebra.mapDomain_single, map_zero,
        latticeCharacterAlgebraMap_single]
      simp
    · intro k
      simp only [RingHom.coe_comp, Function.comp_apply, smoothCellCharacterChartHom_X,
        map_mul, polynomialToFaceIntegralOrthantAlgebra_X]
      rw [← MvPolynomial.monomial_zero']
      change latticeCharacterAlgebraMap φ χ _ (AddMonoidAlgebra.mapDomain _
          (AddMonoidAlgebra.single _ 1)) =
        AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.mapDomain _
          (AddMonoidAlgebra.single 0 _)) *
        AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ 1)
      simp only [AddMonoidAlgebra.mapDomain_single, map_zero,
        latticeCharacterAlgebraMap_single, AddMonoidAlgebra.single_mul_single, zero_add,
        mul_one]
      rw [map_one, one_mul]
      rfl
  apply RingHom.ext
  intro p
  apply (smoothCellFaceLocalizationEquiv R' c hc face).injective
  have := RingHom.congr_fun key p
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe] at this
  rw [RingHom.comp_apply, RingHom.comp_apply, smoothCellFaceCharacterMap_apply,
    RingEquiv.apply_symm_apply]
  exact this

/-- The face maps commute with the supplied common-face transitions. -/
theorem smoothCellFaceCharacterMap_transition (φ : R →+* R')
    (χ : Multiplicative (Fin 4 → ℤ) →* R'ˣ) (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) (d : SmoothCell)
    (hd : IsUnit (smoothRelativeCellMatrix d).det)
    (x : Localization.Away (faceComplementPolynomial R (smoothCellCommonRayFace c d))) :
    smoothCellCommonFaceTransition R' c hc d hd
        (smoothCellFaceCharacterMap φ χ c hc _ x) =
      smoothCellFaceCharacterMap φ χ d hd _
        (smoothCellCommonFaceTransition R c hc d hd x) := by
  simp only [smoothCellCommonFaceTransition, RingEquiv.trans_apply,
    smoothCellFaceCharacterMap_apply, RingEquiv.apply_symm_apply]
  congr 1
  exact (latticeCharacterAlgebraMap_mapDomain φ χ
    (smoothCellCommonFaceDualEquiv c d).toAddMonoidHom (fun _ => rfl) _).symm

theorem smoothCellFaceCharacterMap_comp (φ : R →+* R') (φ' : R' →+* R'')
    (χ : Multiplicative (Fin 4 → ℤ) →* R'ˣ) (χ' : Multiplicative (Fin 4 → ℤ) →* R''ˣ)
    (c : SmoothCell) (hc : IsUnit (smoothRelativeCellMatrix c).det) (face : Finset (Fin 4))
    (x : Localization.Away (faceComplementPolynomial R face)) :
    smoothCellFaceCharacterMap φ' χ' c hc face (smoothCellFaceCharacterMap φ χ c hc face x) =
      smoothCellFaceCharacterMap (φ'.comp φ) (χ' * (Units.map φ'.toMonoidHom).comp χ)
        c hc face x := by
  simp only [smoothCellFaceCharacterMap_apply, RingEquiv.apply_symm_apply]
  rw [← latticeCharacterAlgebraMap_comp]
  rfl

theorem smoothCellFaceCharacterMap_id (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) (face : Finset (Fin 4))
    (x : Localization.Away (faceComplementPolynomial R face)) :
    smoothCellFaceCharacterMap (RingHom.id R) 1 c hc face x = x := by
  simp [smoothCellFaceCharacterMap_apply, latticeCharacterAlgebraMap_id]

/-- Coefficients pass through the face localization trivialization. -/
theorem smoothCellFaceLocalizationEquiv_C (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) (face : Finset (Fin 4)) (r : R) :
    smoothCellFaceLocalizationEquiv R c hc face
        (algebraMap (MvPolynomial (Fin 4) R) (Localization.Away (faceComplementPolynomial R face))
          (MvPolynomial.C r)) = AddMonoidAlgebra.single 0 r := by
  have h := RingHom.congr_fun (smoothCellFaceLocalizationEquiv_comp_polynomial R c hc face)
    (MvPolynomial.C r)
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe] at h
  rw [h, ← MvPolynomial.monomial_zero']
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.mapDomain _
    (AddMonoidAlgebra.single 0 r)) = _
  simp

/-- The common-face transitions are linear over the coefficient ring. -/
theorem smoothCellCommonFaceTransition_C (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) (d : SmoothCell)
    (hd : IsUnit (smoothRelativeCellMatrix d).det) (r : R) :
    smoothCellCommonFaceTransition R c hc d hd
        (algebraMap (MvPolynomial (Fin 4) R) _ (MvPolynomial.C r)) =
      algebraMap (MvPolynomial (Fin 4) R) _ (MvPolynomial.C r) := by
  apply (smoothCellFaceLocalizationEquiv R d hd _).injective
  simp only [smoothCellCommonFaceTransition, RingEquiv.trans_apply,
    RingEquiv.apply_symm_apply, smoothCellFaceLocalizationEquiv_C]
  simp

end

end E11Paper1
