module

public import E11Paper1.Chart4.BZeroSpReesIdeal

@[expose] public section

/-!
# S-SPARSE-GEOMETRIC-REFINEMENT, part 3 (SG2): the eight charts of `Proj (Rees I)` ARE the eight
fixed charts, on WHOLE rings

For every fixed cone `σ` let `A_σ = A_(f_σ T)` be the degree-zero homogeneous localization of the
Rees algebra (the coordinate ring of the standard open `D₊(f_σ T)` of `BZeroSpReesBlowup`), and let
`χ_σ : A_σ → K = S[1/(k x1 x2 s)]` be its canonical map (`a Tⁿ / (f_σ T)ⁿ ↦ a / f_σⁿ`).

* `bZeroSpRees_ker`: `χ_σ` is injective (every element of `ker (S → K)` is `f_σ`-torsion);
* `bZeroSpRees_range`: the image of `χ_σ` is EXACTLY the image of the fixed chart embedding
  `spPhi σ`, i.e. the existing strict-transform algebra `bZeroSpBlowupAlgebra σ = S[y_σ]`:
  `⊆` because every slope `f_τ / f_σ` is the character `m_τ - m_σ`, non-negative on `σ`
  (`bZeroSpRees_convex`); `⊇` because every listed generator `y_σ,l = spFrac …` is a coordinate of
  `S` or a slope (`bZeroSpRees_generation`);
* `bZeroSpRees_ratio`: every slope `f_τ / f_σ` is the chart monomial with exponents
  `⟨m_τ - m_σ, ρ_l⟩`, which has the same support as the existing overlap element `spG σ τ`.

Hence `bZeroSpReesEquiv σ : A_σ ≃+* BZeroSpChartRing σ`, compatible with `bZeroSpFromSubst σ`
(literal first relation, signs, `x0`, spectator variables), sending the listed fractions to the
chart coordinates.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory AlgebraicGeometry HomogeneousLocalization

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

instance : Fintype bZeroSpGlueInput.J := inferInstanceAs (Fintype BZeroSpChart)

/-- The structure map `S → K`. -/
abbrev spψ : BZeroSparseSubstRing →+* BZeroSpTorusRing := algebraMap _ _

/-- The chart ring `A_(f_σ T)` of the model. -/
abbrev BZeroSpReesAway (σ : BZeroSpChart) : Type := FamAway bZeroSpReesGen σ

/-- The canonical chart map `χ_σ : A_(f_σ T) → K`. -/
abbrev bZeroSpReesχ (σ : BZeroSpChart) : BZeroSpReesAway σ →+* BZeroSpTorusRing :=
  famχ1 bZeroSpReesGen spψ bZeroSpReesGen_unit σ

/-- The slope `f_τ T / f_σ T ∈ A_(f_σ T)`. -/
def bZeroSpReesSlope (σ τ : BZeroSpChart) : BZeroSpReesAway σ :=
  Away.mk (reesGrade bZeroSpReesIdeal) (famT_mem bZeroSpReesGen σ) 1 (famT bZeroSpReesGen τ)
    (one_smul_one_mem (famT_mem bZeroSpReesGen τ))

theorem spChi_div (m m' : Fin 4 → ℤ) (v : BZeroSpTorusRing) (h : v * spChi m = spChi m') :
    v = spChi (m' - m) := by
  have h2 : (spChi (m' - m) : BZeroSpTorusRing) * spChi m = spChi m' := by
    rw [← Units.val_mul, ← spChi_add, sub_add_cancel]
  exact (Units.isUnit _).mul_left_injective (h.trans h2.symm)

/-- **The slope `f_τ / f_σ` is the character `χ^{m_τ - m_σ}` in `K`.** -/
theorem bZeroSpReesχ_slope (σ τ : BZeroSpChart) :
    bZeroSpReesχ σ (bZeroSpReesSlope σ τ) = spChi (spM τ - spM σ) := by
  have h := awayLift_mk (famΦ bZeroSpReesGen spψ) (famT_mem bZeroSpReesGen σ)
    (famΦ_unit1 bZeroSpReesGen spψ bZeroSpReesGen_unit σ) 1 (famT bZeroSpReesGen τ)
    (one_smul_one_mem (famT_mem bZeroSpReesGen τ))
  rw [pow_one, famΦ_T, famΦ_T, bZeroSpReesGen_image, bZeroSpReesGen_image] at h
  exact spChi_div _ _ _ h

theorem bZeroSpReesχ_base (σ : BZeroSpChart) (x : BZeroSparseSubstRing) :
    bZeroSpReesχ σ (reesBase (bZeroSpReesGen σ) (famIdeal_mem bZeroSpReesGen σ) x) = spψ x :=
  famχ1_base _ _ _ σ x

/-- **Injectivity of the chart maps** (kernel condition). -/
theorem bZeroSpReesχ_injective (σ : BZeroSpChart) : Function.Injective (bZeroSpReesχ σ) :=
  famχ1_injective _ _ _ bZeroSpRees_ker σ

/-- A character non-negative on the rays of `σ` lies in the image of the fixed chart `spPhi σ`
(it is the image of the chart monomial `spMon (spToricExp σ m)`). -/
theorem spChi_mem_phi_range (σ : BZeroSpChart) (m : Fin 4 → ℤ)
    (hm : ∀ l, 0 ≤ spPair m (spRayVec (spChartRay σ l))) :
    spPhi σ (Ideal.Quotient.mk _ (spMon (spToricExp σ m))) = spChi m := by
  rw [spPhi_mk, spVals_toric σ m hm]

/-- **The image of `A_(f_σ T)` in `K` is EXACTLY the image of the fixed chart `σ`.** -/
theorem bZeroSpRees_range (σ : BZeroSpChart) :
    (bZeroSpReesχ σ).range = (spPhi σ).toRingHom.range := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    refine awayLift_mem_of_fam (famΦ bZeroSpReesGen spψ) (famT_mem bZeroSpReesGen)
      (rees_adjoin_eq_top_fam rfl (famIdeal_mem bZeroSpReesGen)) σ
      (famΦ_unit1 bZeroSpReesGen spψ bZeroSpReesGen_unit σ) (spPhi σ).toRingHom.range ?_ ?_ y
    · intro c
      rw [reesGrade_zero_eq c]
      simp only [famΦ, RingHom.comp_apply, reesEvalOne_C]
      exact ⟨bZeroSpFromSubst σ _, RingHom.congr_fun (spPhi_comp_fromSubst_ringHom σ) _⟩
    · intro τ
      change bZeroSpReesχ σ (bZeroSpReesSlope σ τ) ∈ _
      rw [bZeroSpReesχ_slope]
      exact ⟨_, spChi_mem_phi_range σ _ (bZeroSpRees_convex σ τ)⟩
  · rintro _ ⟨a, rfl⟩
    have ha : spPhi σ a ∈ bZeroSpBlowupAlgebra σ := spPhi_range σ ▸ ⟨a, rfl⟩
    change spPhi σ a ∈ (bZeroSpReesχ σ).range
    generalize spPhi σ a = z at ha ⊢
    induction ha using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ⟨x, rfl⟩ | ⟨l, rfl⟩
      · exact ⟨_, bZeroSpReesχ_base σ x⟩
      · rw [← bZeroSpGen_spec, spVals_succ]
        rcases bZeroSpRees_generation σ l with ⟨τ, hτ⟩ | ⟨t, ht⟩
        · refine ⟨bZeroSpReesSlope σ τ, ?_⟩
          rw [bZeroSpReesχ_slope, hτ, spM_eq, spM_eq]
        · refine ⟨reesBase (bZeroSpReesGen σ) (famIdeal_mem bZeroSpReesGen σ) (spRGen t.castSucc),
            ?_⟩
          rw [bZeroSpReesχ_base, spRGen_image, ht]
    | algebraMap r =>
      refine ⟨reesBase (bZeroSpReesGen σ) (famIdeal_mem bZeroSpReesGen σ)
        (algebraMap ℂ BZeroSparseSubstRing r), ?_⟩
      rw [bZeroSpReesχ_base]
      exact (IsScalarTower.algebraMap_apply ℂ BZeroSparseSubstRing BZeroSpTorusRing r).symm
    | add x y _ _ hx hy => exact Subring.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subring.mul_mem _ hx hy

/-! ## The slopes as chart monomials, and their support -/

/-- The exponents `⟨m_τ - m_σ, ρ_l⟩` of the slope `f_τ / f_σ` in the coordinates of chart `σ`. -/
abbrev spSlopeExp (σ τ : BZeroSpChart) : Fin 4 → ℕ := spToricExp σ (spM τ - spM σ)

/-- The slope as an element of the fixed chart ring: the chart monomial `∏ y_{l+1}^{e_l}`. -/
abbrev bZeroSpSlopeMon (σ τ : BZeroSpChart) : BZeroSpChartRing σ :=
  Ideal.Quotient.mk _ (spMon (spSlopeExp σ τ))

theorem bZeroSpSlopeMon_phi (σ τ : BZeroSpChart) :
    spPhi σ (bZeroSpSlopeMon σ τ) = spChi (spM τ - spM σ) :=
  spChi_mem_phi_range σ _ (bZeroSpRees_convex σ τ)

theorem bZeroSpSlopeMon_eq (σ τ : BZeroSpChart) :
    bZeroSpSlopeMon σ τ = ∏ l, spX (c := σ) l.succ ^ spSlopeExp σ τ l := by
  rw [bZeroSpSlopeMon, spMon, map_prod]
  simp_rw [map_pow]

theorem spSlopeExp_cert (σ τ : BZeroSpChart) (l : Fin 4) :
    (l ∈ spOut σ τ → 1 ≤ spSlopeExp σ τ l ∧ spSlopeExp σ τ l ≤ 4) ∧
      (l ∉ spOut σ τ → spSlopeExp σ τ l = 0) := by
  have h := bZeroSpRees_cert σ τ l
  simp only [spSlopeExp, spToricExp, spM_eq]
  change (l ∈ spOut σ τ → 1 ≤ (spRPair σ τ l).toNat ∧ (spRPair σ τ l).toNat ≤ 4) ∧
    (l ∉ spOut σ τ → (spRPair σ τ l).toNat = 0)
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · obtain ⟨h1, h2⟩ := h.1 hl
    omega
  · rw [h.2 hl]; rfl

theorem bZeroSpSlopeMon_restrict (σ τ : BZeroSpChart) :
    bZeroSpSlopeMon σ τ = ∏ l ∈ spOut σ τ, spX (c := σ) l.succ ^ spSlopeExp σ τ l := by
  rw [bZeroSpSlopeMon_eq]
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro l _ hl
  rw [(spSlopeExp_cert σ τ l).2 hl, pow_zero]

/-- **The slope and the existing overlap element `spG σ τ` divide powers of each other.** -/
theorem bZeroSpRees_ratio (σ τ : BZeroSpChart) :
    ∃ r : BZeroSpChartRing σ, spPhi σ r * spψ (bZeroSpReesGen σ) =
      spψ (bZeroSpReesGen τ) ∧ (∃ m : ℕ, r ∣ spG σ τ ^ m) ∧ ∃ m : ℕ, spG σ τ ∣ r ^ m := by
  refine ⟨bZeroSpSlopeMon σ τ, ?_, ⟨4, ?_⟩, ⟨1, ?_⟩⟩
  · rw [bZeroSpSlopeMon_phi, bZeroSpReesGen_image, bZeroSpReesGen_image, ← Units.val_mul,
      ← spChi_add, sub_add_cancel]
  · change bZeroSpSlopeMon σ τ ∣ spH σ (spOut σ τ) ^ 4
    rw [bZeroSpSlopeMon_restrict, spH, ← Finset.prod_pow]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun l hl =>
      pow_dvd_pow _ ((spSlopeExp_cert σ τ l).1 hl).2
  · change spH σ (spOut σ τ) ∣ bZeroSpSlopeMon σ τ ^ 1
    rw [pow_one, bZeroSpSlopeMon_restrict, spH]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun l hl => by
      simpa using pow_dvd_pow (spX (c := σ) l.succ) ((spSlopeExp_cert σ τ l).1 hl).1

/-! ## The chart identifications -/

/-- **SG2: the WHOLE chart ring of the model is the fixed chart ring**:
`A_(f_σ T) ≃+* BZeroSpChartRing σ`. -/
def bZeroSpReesEquiv (σ : BZeroSpChart) : BZeroSpReesAway σ ≃+* BZeroSpChartRing σ :=
  bZeroSpGlueInput.famE1 bZeroSpReesGen spψ bZeroSpReesGen_unit bZeroSpRees_ker bZeroSpRees_range σ

/-- Compatibility with the embeddings into `K`: `spPhi σ ∘ E_σ = χ_σ`. -/
theorem bZeroSpReesEquiv_spec (σ : BZeroSpChart) (y : BZeroSpReesAway σ) :
    spPhi σ (bZeroSpReesEquiv σ y) = bZeroSpReesχ σ y :=
  bZeroSpGlueInput.famE1_spec _ _ _ _ _ σ y

/-- **Base compatibility**: `S → A_(f_σ T) ≅ BZeroSpChartRing σ` is EXACTLY the fixed
`bZeroSpFromSubst σ` (literal first relation, all signs, `x0`, spectator variables). -/
theorem bZeroSpReesEquiv_base (σ : BZeroSpChart) :
    (bZeroSpReesEquiv σ).toRingHom.comp (reesBase (bZeroSpReesGen σ) (famIdeal_mem bZeroSpReesGen σ)) =
      (bZeroSpFromSubst σ).toRingHom :=
  bZeroSpGlueInput.famE1_base _ _ _ _ _ (fun c => (bZeroSpFromSubst c).toRingHom)
    spPhi_comp_fromSubst_ringHom σ

theorem bZeroSpReesEquiv_base_apply (σ : BZeroSpChart) (x : BZeroSparseSubstRing) :
    bZeroSpReesEquiv σ (reesBase (bZeroSpReesGen σ) (famIdeal_mem bZeroSpReesGen σ) x) =
      bZeroSpFromSubst σ x :=
  RingHom.congr_fun (bZeroSpReesEquiv_base σ) x

/-- The literal `x0` and the coordinates of `S`: `E_σ (x_k) = bZeroSpSubst σ k`. -/
theorem bZeroSpReesEquiv_coords (σ : BZeroSpChart) (k : Fin 6) :
    bZeroSpReesEquiv σ (reesBase (bZeroSpReesGen σ) (famIdeal_mem bZeroSpReesGen σ) (chartX k)) =
      Ideal.Quotient.mk _ (bZeroSpSubst σ k) := by
  rw [bZeroSpReesEquiv_base_apply, bZeroSpFromSubst_X]

/-- **The slopes go to explicit chart monomials**: `E_σ (f_τ T / f_σ T) = ∏ y_{l+1}^{⟨m_τ-m_σ,ρ_l⟩}`. -/
theorem bZeroSpReesEquiv_slope (σ τ : BZeroSpChart) :
    bZeroSpReesEquiv σ (bZeroSpReesSlope σ τ) = bZeroSpSlopeMon σ τ := by
  apply spPhi_injective σ
  rw [bZeroSpReesEquiv_spec, bZeroSpReesχ_slope, bZeroSpSlopeMon_phi]

/-- **The chart coordinates come from the listed fractions**: `χ_σ (E_σ⁻¹ (y_{l+1})) =
bZeroSpGen σ l` (the explicit `spFrac` generators of `BZeroSparseResolutionBlowup`). -/
theorem bZeroSpReesEquiv_symm_coord (σ : BZeroSpChart) (l : Fin 4) :
    bZeroSpReesχ σ ((bZeroSpReesEquiv σ).symm (spX l.succ)) = bZeroSpGen σ l := by
  rw [← bZeroSpReesEquiv_spec, RingEquiv.apply_symm_apply, spPhi_spX_succ]

/-- The model chart, composed with the fixed embedding into `K`, lands in the EXACT existing
strict-transform algebra `bZeroSpBlowupAlgebra σ`, and equals `bZeroSpBlowupEquiv σ ∘ E_σ`. -/
theorem bZeroSpReesEquiv_blowupEquiv (σ : BZeroSpChart) (y : BZeroSpReesAway σ) :
    ((bZeroSpBlowupEquiv σ (bZeroSpReesEquiv σ y) : bZeroSpBlowupAlgebra σ) : BZeroSpTorusRing) =
      bZeroSpReesχ σ y := by
  rw [← bZeroSpReesEquiv_spec]
  rfl

end
end E11Paper1.Chart4
