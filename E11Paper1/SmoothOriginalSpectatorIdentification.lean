module

public import E11Paper1.SmoothSpectatorLocalization
public import E11Paper1.LocalizationQuotientCommutation
public import E11Paper1.SmoothConeRefinementMaps
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace E11Paper1

noncomputable section

/-! Literal original four-coordinate equation on every active/spectator split.
The source is the localization of the ORIGINAL quotient. No gluing/descent
assumption and no extra active variables are introduced. -/

def smoothOriginalVariableSplitEquiv {r q : ℕ} (e : Fin 4 ≃ Fin r ⊕ Fin q) :
    Option (Fin 4) ≃ Option (Fin r) ⊕ Fin q where
  toFun
    | none => Sum.inl none
    | some i => Sum.map some id (e i)
  invFun
    | Sum.inl none => none
    | Sum.inl (some i) => some (e.symm (Sum.inl i))
    | Sum.inr j => some (e.symm (Sum.inr j))
  left_inv := by
    rintro (_ | i)
    · rfl
    · cases h : e i with
      | inl j =>
        simp only [h, Sum.map_inl]
        rw [← h, e.symm_apply_apply]
      | inr j =>
        simp only [h, Sum.map_inr, id_eq]
        rw [← h, e.symm_apply_apply]
  right_inv := by
    rintro (( _ | i) | j) <;> simp

@[simp] theorem smoothOriginalVariableSplitEquiv_none {r q : ℕ}
    (e : Fin 4 ≃ Fin r ⊕ Fin q) :
    smoothOriginalVariableSplitEquiv e none = Sum.inl none := rfl

@[simp] theorem smoothOriginalVariableSplitEquiv_some {r q : ℕ}
    (e : Fin 4 ≃ Fin r ⊕ Fin q) (i : Fin 4) :
    smoothOriginalVariableSplitEquiv e (some i) = Sum.map some id (e i) := rfl

@[simp] theorem smoothOriginalVariableSplitEquiv_active {r q : ℕ}
    (e : Fin 4 ≃ Fin r ⊕ Fin q) (i : Fin r) :
    smoothOriginalVariableSplitEquiv e (some (e.symm (Sum.inl i))) =
      Sum.inl (some i) := by
  rw [smoothOriginalVariableSplitEquiv_some, e.apply_symm_apply]
  rfl

@[simp] theorem smoothOriginalVariableSplitEquiv_spectator {r q : ℕ}
    (e : Fin 4 ≃ Fin r ⊕ Fin q) (j : Fin q) :
    smoothOriginalVariableSplitEquiv e (some (e.symm (Sum.inr j))) =
      Sum.inr j := by
  rw [smoothOriginalVariableSplitEquiv_some, e.apply_symm_apply]
  rfl

variable (R : Type) [CommRing R] {r q : ℕ} (e : Fin 4 ≃ Fin r ⊕ Fin q)

def smoothOriginalSpectatorPolynomial : MvPolynomial (Option (Fin 4)) R :=
  ∏ j : Fin q, MvPolynomial.X (some (e.symm (Sum.inr j)))

def smoothOriginalSpectatorElement : SmoothFourEquationRing R :=
  Ideal.Quotient.mk _ (smoothOriginalSpectatorPolynomial R e)

abbrev SmoothOriginalSpectatorOpenRing :=
  Localization.Away (smoothOriginalSpectatorElement R e)

theorem smoothOriginalSpectatorElement_product :
    smoothOriginalSpectatorElement R e =
      ∏ j : Fin q, smoothFourEquationX R (e.symm (Sum.inr j)) := by
  simp [smoothOriginalSpectatorElement, smoothOriginalSpectatorPolynomial,
    smoothFourEquationX, map_prod]

theorem smoothOriginalSplit_equation :
    MvPolynomial.renameEquiv R (smoothOriginalVariableSplitEquiv e)
      (smoothChartEquationPolynomial R 4) = smoothSplitEquationPolynomial R r q := by
  have hp : (∏ i : Fin 4,
      (MvPolynomial.X (Sum.map some id (e i)) :
        MvPolynomial (Option (Fin r) ⊕ Fin q) R)) =
      (∏ i : Fin r, MvPolynomial.X (Sum.inl (some i))) *
        ∏ j : Fin q, MvPolynomial.X (Sum.inr j) := by
    rw [e.prod_comp (fun v => MvPolynomial.X (Sum.map some id v)), Fintype.prod_sum_type]
    rfl
  simp only [smoothChartEquationPolynomial, smoothSplitEquationPolynomial,
    smoothSplitSpectatorProduct, MvPolynomial.renameEquiv_apply,
    map_sub, map_pow, map_prod, MvPolynomial.rename_X,
    smoothOriginalVariableSplitEquiv_none, smoothOriginalVariableSplitEquiv_some]
  rw [hp]

theorem smoothOriginalSplit_spectator :
    MvPolynomial.renameEquiv R (smoothOriginalVariableSplitEquiv e)
      (smoothOriginalSpectatorPolynomial R e) = smoothSplitSpectatorProduct R r q := by
  simp [smoothOriginalSpectatorPolynomial, smoothSplitSpectatorProduct,
    MvPolynomial.renameEquiv_apply, map_prod]

def smoothOriginalSpectatorAmbientEquiv :
    Localization.Away (smoothOriginalSpectatorPolynomial R e) ≃ₐ[R]
      SmoothSpectatorAmbient R r q :=
  IsLocalization.algEquivOfAlgEquiv
    (M := Submonoid.powers (smoothOriginalSpectatorPolynomial R e))
    (T := Submonoid.powers (smoothSplitSpectatorProduct R r q))
    (Localization.Away (smoothOriginalSpectatorPolynomial R e))
    (SmoothSpectatorAmbient R r q)
    (MvPolynomial.renameEquiv R (smoothOriginalVariableSplitEquiv e))
    (by rw [Submonoid.map_powers, smoothOriginalSplit_spectator])

theorem smoothOriginalSpectatorAmbientEquiv_map
    (p : MvPolynomial (Option (Fin 4)) R) :
    smoothOriginalSpectatorAmbientEquiv R e
      (algebraMap _ (Localization.Away (smoothOriginalSpectatorPolynomial R e)) p) =
      algebraMap _ (SmoothSpectatorAmbient R r q)
        (MvPolynomial.renameEquiv R (smoothOriginalVariableSplitEquiv e) p) := by
  unfold smoothOriginalSpectatorAmbientEquiv
  apply IsLocalization.algEquivOfAlgEquiv_eq

theorem smoothOriginalSpectatorAmbientIdeal_map :
    smoothSpectatorLocalizedEquationIdeal R r q =
      ((smoothChartEquationIdeal R 4).map
        (algebraMap _ (Localization.Away (smoothOriginalSpectatorPolynomial R e)))).map
          (smoothOriginalSpectatorAmbientEquiv R e).toRingHom := by
  rw [smoothSpectatorLocalizedEquationIdeal, smoothChartEquationIdeal,
    Ideal.map_span, Ideal.map_span]
  let a := smoothChartEquationPolynomial R 4
  let f := algebraMap (MvPolynomial (Option (Fin 4)) R)
    (Localization.Away (smoothOriginalSpectatorPolynomial R e))
  let g := (smoothOriginalSpectatorAmbientEquiv R e).toRingHom
  have hg : g (f a) = algebraMap _ (SmoothSpectatorAmbient R r q)
      (smoothSplitEquationPolynomial R r q) := by
    change smoothOriginalSpectatorAmbientEquiv R e (f a) = _
    dsimp only [f, a]
    rw [smoothOriginalSpectatorAmbientEquiv_map, smoothOriginalSplit_equation]
  apply congrArg Ideal.span
  calc
    _ = {g (f a)} := congrArg Set.singleton hg.symm
    _ = Set.image g {f a} := Set.image_singleton.symm
    _ = Set.image g (Set.image f {a}) := congrArg (Set.image g) Set.image_singleton.symm

def smoothOriginalSpectatorRingEquiv :
    SmoothOriginalSpectatorOpenRing R e ≃+*
      SmoothUnitEquationRing (SmoothSpectatorCoefficients R q) r
        (smoothSpectatorUnit R q) :=
  (localizationQuotientRingEquiv _ (smoothChartEquationIdeal R 4)
    (smoothOriginalSpectatorPolynomial R e)).trans
      ((Ideal.quotientEquivAlg _ _ (smoothOriginalSpectatorAmbientEquiv R e)
        (smoothOriginalSpectatorAmbientIdeal_map R e)).toRingEquiv.trans
          (smoothSpectatorLocalizedEquationEquiv R r q).toRingEquiv)

theorem smoothOriginalSpectatorRingEquiv_mk
    (p : MvPolynomial (Option (Fin 4)) R) :
    smoothOriginalSpectatorRingEquiv R e
      (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
        (Ideal.Quotient.mk _ p)) =
    smoothSpectatorLocalizedEquationEquiv R r q
      (Ideal.Quotient.mk _ (algebraMap _ (SmoothSpectatorAmbient R r q)
        (MvPolynomial.renameEquiv R (smoothOriginalVariableSplitEquiv e) p))) := by
  unfold smoothOriginalSpectatorRingEquiv
  have h := localizationQuotientRingEquiv_mk (MvPolynomial (Option (Fin 4)) R)
    (smoothChartEquationIdeal R 4) (smoothOriginalSpectatorPolynomial R e) p
  dsimp only [SmoothFourEquationRing, SmoothOriginalSpectatorOpenRing,
    smoothOriginalSpectatorElement] at h ⊢
  change smoothSpectatorLocalizedEquationEquiv R r q
    (Ideal.quotientEquivAlg _ _ (smoothOriginalSpectatorAmbientEquiv R e)
      (smoothOriginalSpectatorAmbientIdeal_map R e)
      (localizationQuotientRingEquiv _ (smoothChartEquationIdeal R 4)
        (smoothOriginalSpectatorPolynomial R e)
        (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
          (Ideal.Quotient.mk _ p)))) = _
  exact (congrArg (fun a => smoothSpectatorLocalizedEquationEquiv R r q
    (Ideal.quotientEquivAlg _ _ (smoothOriginalSpectatorAmbientEquiv R e)
      (smoothOriginalSpectatorAmbientIdeal_map R e) a)) h).trans (by
    apply congrArg (fun z => smoothSpectatorLocalizedEquationEquiv R r q z)
    exact (Ideal.quotientEquivAlg_mk _ (smoothOriginalSpectatorAmbientEquiv R e)
      (smoothOriginalSpectatorAmbientIdeal_map R e) _).trans
        (congrArg (Ideal.Quotient.mk _) (smoothOriginalSpectatorAmbientEquiv_map R e p)))

def smoothOriginalSpectatorAlgEquiv :
    SmoothOriginalSpectatorOpenRing R e ≃ₐ[R]
      SmoothUnitEquationRing (SmoothSpectatorCoefficients R q) r
        (smoothSpectatorUnit R q) where
  __ := smoothOriginalSpectatorRingEquiv R e
  commutes' a := by
    change smoothOriginalSpectatorRingEquiv R e
      (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
        (Ideal.Quotient.mk _ (MvPolynomial.C a))) = _
    rw [smoothOriginalSpectatorRingEquiv_mk, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_C]
    exact (smoothSpectatorLocalizedEquationEquiv R r q).commutes a

theorem smoothOriginalSpectatorAlgEquiv_s :
    smoothOriginalSpectatorAlgEquiv R e
      (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
        (smoothFourEquationS R)) =
      smoothUnitEquationS (SmoothSpectatorCoefficients R q) r
        (smoothSpectatorUnit R q) := by
  change smoothOriginalSpectatorRingEquiv R e
    (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
      (Ideal.Quotient.mk _ (MvPolynomial.X none))) = _
  rw [smoothOriginalSpectatorRingEquiv_mk, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X]
  exact smoothSpectatorLocalizedEquationEquiv_s R r q

theorem smoothOriginalSpectatorAlgEquiv_active (i : Fin r) :
    smoothOriginalSpectatorAlgEquiv R e
      (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
        (smoothFourEquationX R (e.symm (Sum.inl i)))) =
      smoothUnitEquationX (SmoothSpectatorCoefficients R q) r
        (smoothSpectatorUnit R q) i := by
  change smoothOriginalSpectatorRingEquiv R e
    (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
      (Ideal.Quotient.mk _ (MvPolynomial.X (some (e.symm (Sum.inl i)))))) = _
  rw [smoothOriginalSpectatorRingEquiv_mk, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X]
  rw [smoothOriginalVariableSplitEquiv_active]
  exact smoothSpectatorLocalizedEquationEquiv_active R r q i

theorem smoothOriginalSpectatorAlgEquiv_spectator (j : Fin q) :
    smoothOriginalSpectatorAlgEquiv R e
      (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
        (smoothFourEquationX R (e.symm (Sum.inr j)))) =
      Ideal.Quotient.mk _ (MvPolynomial.C (σ := Option (Fin r))
        (algebraMap (MvPolynomial (Fin q) R) (SmoothSpectatorCoefficients R q)
          (MvPolynomial.X j))) := by
  change smoothOriginalSpectatorRingEquiv R e
    (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
      (Ideal.Quotient.mk _ (MvPolynomial.X (some (e.symm (Sum.inr j)))))) = _
  rw [smoothOriginalSpectatorRingEquiv_mk, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X]
  rw [smoothOriginalVariableSplitEquiv_spectator]
  exact smoothSpectatorLocalizedEquationEquiv_spectator R r q j

end
end E11Paper1
