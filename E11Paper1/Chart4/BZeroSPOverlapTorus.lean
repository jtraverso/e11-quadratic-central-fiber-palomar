module

public import E11Paper1.Chart4.BZeroSPOverlapCompat

@[expose] public section

/-!
# BZERO-RESOLVED-SP-OVERLAP, part 3: the common rings and the affine isomorphisms

The EXISTING common rings are `K_S = S[1/(k x1 x2 s)]` (sparse gluing) and `K_P = U3[1/(v p r)]`
(second-slope full gluing).  We build the comparison maps

* `θ_SP : K_S → K_P[1/h]` (the raw substitution `k ↦ 1/h`, `x1 ↦ h b_P`, localized), and
* `θ_PS : K_P → K_S` (the map `U3 → m3[1/a] → K_S` of the central piece, localized),

prove that `h` is a non-zero-divisor of `K_P`, and the two per-piece identities used by the
generic gluing tool:

* **`spoC1`**: `κ^P_p ∘ G_p = θ_SP ∘ φ^S_{c_S p}` on `U_S` (in `K_P[1/h]`);
* **`spoC2`**: `κ^S_p ∘ F_p = θ_PS ∘ φ^P_{c_P p}` on `U_P` (in `K_S`).

Both are DERIVED from the raw compatibilities (`spoF_fromSubst`, `spoG_fromSubst`) and the fact
that every chart coordinate times a raw torus monomial is raw (explicit witnesses); nothing is
assumed.  Finally the localized maps are mutually inverse:
**`spoE p : U_P[1/h] ≃ₐ[ℂ] U_S[1/a]`** for every piece.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Units on submonoid closures -/

theorem isUnit_of_mem_closure {M N : Type} [Monoid M] [Monoid N] (ρ : M →* N) (s : Set M)
    (hs : ∀ x ∈ s, IsUnit (ρ x)) {m : M} (hm : m ∈ Submonoid.closure s) : IsUnit (ρ m) := by
  induction hm using Submonoid.closure_induction with
  | mem x hx => exact hs x hx
  | one => rw [map_one]; exact isUnit_one
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy

/-- The raw torus generators `x1, x2, x3, s, k` (resp. `b_P, a_P, c_P, s, h`). -/
def spoTorusGens (R : Type) [CommRing R] [Algebra ℂ R] (π : BZeroIncidenceAmbient →ₐ[ℂ] R) :
    Set R :=
  {π (X 1), π (X 2), π (X 3), π (X 4), π (X 5)}

abbrev spoGensS : Set SPORawS := {chartX 1, chartX 2, chartX 3, chartX 4, chartX 5}
abbrev spoGensP : Set SPORawP := {chartX 1, chartX 2, chartX 3, chartX 4, chartX 5}

theorem spo_mem_closure_gen {R : Type} [Monoid R] {s : Set R} {x : R} (hx : x ∈ s) :
    x ∈ Submonoid.closure s := Submonoid.subset_closure hx

/-! ## Witnesses: every chart coordinate times a raw torus monomial is raw -/

macro "spo_wit" m:term "," m':term : tactic =>
  `(tactic| (refine ⟨$m, $m', ?_, ?_⟩ <;>
    first
      | ((try simp only [map_mul, map_neg, map_one, bZeroSpFromSubst_X, bZeroSSFromSubst_X]) <;>
         simp [bZeroSSSubst, spoSubstP_p1, spoSubstP_p2, spoSubstP_p3, spoSubstP_p4,
           spoToricP_p1, spoToricP_p2, spoToricP_p3, spoToricP_p4, spoSubstS_p1, spoSubstS_p2,
           spoSubstS_p3, spoSubstS_p4, bZeroSpSubst_explicit.1, bZeroSpSubst_explicit.2.1,
           bZeroSpSubst_explicit.2.2.1, bZeroSpSubst_explicit.2.2.2.1,
           bZeroSpSubst_explicit.2.2.2.2.2.2.1] <;> ring1)
      | (repeat' (first | exact one_mem _ | refine mul_mem ?_ ?_ | exact Submonoid.subset_closure (by simp)))))

/-- Witnesses for the four second-slope charts. -/
theorem spo_genP (p : BZeroSPPiece) (k : Fin 5) :
    ∃ m m' : SPORawP, (ssX k : BZeroSSChartRing (spoP p)) * bZeroSSFromSubst (spoP p) m =
      bZeroSSFromSubst (spoP p) m' ∧ m ∈ Submonoid.closure spoGensP := by
  cases p <;>
  rcases (by decide : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) k with
    rfl | rfl | rfl | rfl | rfl
  -- U1 (x0,a,b,q,h)
  · spo_wit 1, chartX 0
  · spo_wit 1, chartX 2
  · spo_wit 1, chartX 1
  · spo_wit chartX 2 * chartX 1, chartX 4
  · spo_wit 1, chartX 5
  -- U2 (x0,a,p,c,h)
  · spo_wit 1, chartX 0
  · spo_wit 1, chartX 2
  · spo_wit chartX 2 * chartX 3, -chartX 4
  · spo_wit 1, chartX 3
  · spo_wit 1, chartX 5
  -- U3 (x0,v,p,r,h)
  · spo_wit 1, chartX 0
  · spo_wit chartX 3, -chartX 4
  · spo_wit chartX 1, chartX 4
  · spo_wit chartX 2, chartX 4
  · spo_wit 1, chartX 5
  -- U4 (x0,b,v,c,h)
  · spo_wit 1, chartX 0
  · spo_wit 1, chartX 1
  · spo_wit chartX 1 * chartX 3, -chartX 4
  · spo_wit 1, chartX 3
  · spo_wit 1, chartX 5

/-- Witnesses for the four sparse comparison charts. -/
theorem spo_genS (p : BZeroSPPiece) (k : Fin 5) :
    ∃ m m' : SPORawS, (spX k : BZeroSpChartRing (spoS p)) * bZeroSpFromSubst (spoS p) m =
      bZeroSpFromSubst (spoS p) m' ∧ m ∈ Submonoid.closure spoGensS := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := bZeroSpSubst_explicit
  cases p <;>
  rcases (by decide : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) k with
    rfl | rfl | rfl | rfl | rfl
  -- cD: b = y3, c = y4, d = -(y1² y2 y3 y4), a = y2
  · spo_wit 1, chartX 0
  · spo_wit chartX 5 * chartX 1 * chartX 2, chartX 4
  · spo_wit 1, chartX 5
  · spo_wit 1, chartX 1
  · spo_wit 1, chartX 2
  -- cB: b = y1² y2 y3 y4, c = y3, d = -y4, a = y2
  · spo_wit 1, chartX 0
  · spo_wit chartX 5 * chartX 2 * chartX 3, -chartX 4
  · spo_wit 1, chartX 5
  · spo_wit 1, chartX 2
  · spo_wit 1, -chartX 3
  -- m3: a = y1, b = y1 y3 y4, c = y2 y4, d = -(y2 y3)
  · spo_wit 1, chartX 0
  · spo_wit 1, chartX 5
  · spo_wit chartX 1, chartX 4
  · spo_wit chartX 5 * chartX 2, chartX 4
  · spo_wit chartX 5 * chartX 3, -chartX 4
  -- cC: b = y3, c = y1² y2 y3 y4, d = -y4, a = y2
  · spo_wit 1, chartX 0
  · spo_wit chartX 5 * chartX 1 * chartX 3, -chartX 4
  · spo_wit 1, chartX 5
  · spo_wit 1, chartX 1
  · spo_wit 1, -chartX 3

/-! ## The common rings -/

/-- `K_S`. -/
abbrev SPOKS := BZeroSpTorusRing
/-- `K_P[1/h]`. -/
abbrev SPOKP := Localization.Away (ssK 4)

/-- **`h` is a non-zero-divisor of `K_P`** (from the literal hypersurface relation of `U3`). -/
theorem ssK4_isRegular : IsRegular (ssK 4) :=
  isRegular_algebraMap_away (ssX_isRegular .u3 4) ssTorusElt

theorem spoEpsP_injective : Function.Injective (algebraMap BZeroSSTorusRing SPOKP) :=
  IsLocalization.injective _ (Submonoid.powers_le.mpr ssK4_isRegular.mem_nonZeroDivisors)

/-- `ε : K_P → K_P[1/h]`. -/
abbrev spoEpsP : BZeroSSTorusRing →+* SPOKP := algebraMap _ _

theorem spoEpsP_phi_injective (p : BZeroSPPiece) :
    Function.Injective (spoEpsP.comp (ssPhi (spoP p)).toRingHom) :=
  spoEpsP_injective.comp (ssPhi_injective _)

/-- The raw P chart map into `K_P[1/h]` (through `U3`). -/
def spoSigKP : SPORawP →ₐ[ℂ] SPOKP :=
  (IsScalarTower.toAlgHom ℂ BZeroSSTorusRing SPOKP).comp
    ((IsScalarTower.toAlgHom ℂ (BZeroSSChartRing .u3) BZeroSSTorusRing).comp (bZeroSSFromSubst .u3))

theorem spoSigKP_X (k : Fin 6) :
    spoSigKP (chartX k) = algebraMap _ SPOKP (algebraMap (BZeroSSChartRing .u3) BZeroSSTorusRing
      (Ideal.Quotient.mk _ (bZeroSSSubst .u3 k))) := by
  simp [spoSigKP, bZeroSSFromSubst_X]

abbrev spoKhinv : SPOKP := IsLocalization.Away.invSelf (ssK 4)

theorem spoSigKP_h : spoSigKP (chartX 5) * spoKhinv = 1 := by
  rw [spoSigKP_X]
  simp only [bZeroSSSubst, Matrix.cons_val]
  exact IsLocalization.Away.mul_invSelf _

theorem spoSigKP_unit (x : SPORawP) (hx : x ∈ spoGensP) : IsUnit (spoSigKP x) := by
  simp only [spoGensP, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  have u4 : IsUnit (algebraMap BZeroSSTorusRing SPOKP (ssK 4)) :=
    IsLocalization.Away.algebraMap_isUnit _
  set f := algebraMap BZeroSSTorusRing SPOKP
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rw [spoSigKP_X] <;>
    simp only [bZeroSSSubst, bZeroSSToric, Matrix.cons_val, map_mul, map_neg] <;>
    first
      | exact u4
      | exact (ssK3_isUnit.map f).mul (ssK1_isUnit.map f)
      | exact (ssK1_isUnit.map f).mul (ssK2_isUnit.map f)
      | exact ((ssK2_isUnit.map f).mul (ssK3_isUnit.map f)).neg
      | exact ((ssK1_isUnit.map f).mul (ssK2_isUnit.map f)).mul (ssK3_isUnit.map f)

/-- The raw S chart map into `K_S`. -/
abbrev spoSigKS : SPORawS →ₐ[ℂ] SPOKS := IsScalarTower.toAlgHom ℂ SPORawS SPOKS

theorem spoSigKS_unit (x : SPORawS) (hx : x ∈ spoGensS) : IsUnit (spoSigKS x) := by
  simp only [spoGensS, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact spK1_isUnit
  · exact spK2_isUnit
  · exact spK3_isUnit
  · exact spK4_isUnit
  · exact spK5_isUnit

/-! ## `θ_SP : K_S → K_P[1/h]` -/

/-- The raw substitution `S → K_P[1/h]`. -/
def spoThetaSP0 : SPORawS →ₐ[ℂ] SPOKP := spoRawStoP spoSigKP spoKhinv spoSigKP_h

theorem spoThetaSP0_unit (x : SPORawS) (hx : x ∈ spoGensS) : IsUnit (spoThetaSP0 x) := by
  simp only [spoGensS, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  have hP : ∀ j, j ∈ spoGensP → IsUnit (spoSigKP j) := spoSigKP_unit
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    simp only [spoThetaSP0, spoRawStoP_X, spoStoPVals, Matrix.cons_val, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
  · exact (hP _ (by simp)).mul (hP _ (by simp))
  · exact hP _ (by simp)
  · exact hP _ (by simp)
  · exact hP _ (by simp)
  · exact isUnit_invSelf _

theorem spoThetaSP_unit : IsUnit (spoThetaSP0 spTorusElt) := by
  rw [spTorusElt, map_mul, map_mul, map_mul]
  exact (((spoThetaSP0_unit _ (by simp)).mul (spoThetaSP0_unit _ (by simp))).mul
    (spoThetaSP0_unit _ (by simp))).mul (spoThetaSP0_unit _ (by simp))

/-- **`θ_SP : K_S → K_P[1/h]`**. -/
def spoThetaSP : SPOKS →+* SPOKP := IsLocalization.Away.lift spTorusElt spoThetaSP_unit

theorem spoThetaSP_algebraMap (x : SPORawS) : spoThetaSP (algebraMap _ _ x) = spoThetaSP0 x :=
  IsLocalization.Away.lift_eq _ _ x

/-! ## `θ_PS : K_P → K_S` -/

theorem spPhi_spX_isUnit (c : BZeroSpChart) (l : Fin 4) : IsUnit (spPhi c (spX l.succ)) := by
  rw [spPhi_mk, aeval_X, spVals_succ]; exact Units.isUnit _

theorem spPhi_spoA (p : BZeroSPPiece) : spPhi (spoS p) (spoA p) = spK 5 := by
  rw [← spoA_subst, spPhi_mk, spVals_subst]

theorem spoA_phi_unit (p : BZeroSPPiece) : IsUnit ((spPhi (spoS p)).toRingHom (spoA p)) := by
  show IsUnit (spPhi (spoS p) (spoA p)); rw [spPhi_spoA]; exact spK5_isUnit

/-- `κ^S_p : U_S[1/a] → K_S` (the localized sparse chart embedding). -/
def spoKapS (p : BZeroSPPiece) : SPOS p →ₐ[ℂ] SPOKS :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (spoA p)) (f := spPhi (spoS p)) (by
    rintro ⟨_, n, rfl⟩; rw [map_pow]; exact (spoA_phi_unit p).pow n)

theorem spoKapS_algebraMap (p : BZeroSPPiece) (x : BZeroSpChartRing (spoS p)) :
    spoKapS p (algebraMap _ _ x) = spPhi (spoS p) x := IsLocalization.lift_eq _ _

theorem spoKapS_eq (p : BZeroSPPiece) :
    (spoKapS p).toRingHom = kLoc (spPhi (spoS p)).toRingHom (spoA p) (spoA_phi_unit p) :=
  kLoc_ext _ (RingHom.ext fun x => spoKapS_algebraMap p x)

theorem spoKapS_injective (p : BZeroSPPiece) : Function.Injective (spoKapS p) := by
  have := kLoc_injective (spPhi (spoS p)).toRingHom (spPhi_injective _) (spoA p) (spoA_phi_unit p)
  rw [← spoKapS_eq] at this
  exact this

theorem spoKapS_sigS (p : BZeroSPPiece) : (spoKapS p).comp (spoSigS p) = spoSigKS := by
  apply AlgHom.ext; intro x
  simp only [spoSigS, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', spoKapS_algebraMap]
  rw [← AlgHom.comp_apply, spPhi_comp_fromSubst]; rfl

theorem spoKapS_ainv (p : BZeroSPPiece) : spoSigKS (chartX 5) * spoKapS p (spoAinv p) = 1 := by
  rw [← spoKapS_sigS p, AlgHom.comp_apply, ← map_mul, spoSigS_k, map_one]

theorem spoKapS_unit (p : BZeroSPPiece) (l : Fin 4) :
    IsUnit (spoKapS p (spoSl p l.succ)) := by
  rw [spoKapS_algebraMap]; exact spPhi_spX_isUnit _ l

theorem spoKapS_ainv_unit (p : BZeroSPPiece) : IsUnit (spoKapS p (spoAinv p)) :=
  (isUnit_invSelf _).map _

/-- `U3 → m3[1/a] → K_S`. -/
def spoTau3 : BZeroSSChartRing .u3 →ₐ[ℂ] SPOKS := (spoKapS .p3).comp (spoF .p3)

theorem spoTau3_unit : IsUnit (spoTau3 ssTorusElt) := by
  simp only [ssTorusElt, spoTau3, AlgHom.comp_apply, map_mul]
  change IsUnit (spoKapS .p3 (spoF .p3 (ssX 1)) * spoKapS .p3 (spoF .p3 (ssX 2)) *
    spoKapS .p3 (spoF .p3 (ssX 3)))
  rw [spoF_X, spoF_X, spoF_X]
  simp only [spoFVals, Matrix.cons_val, map_mul]
  exact (((spoKapS_unit .p3 0).mul (spoKapS_unit .p3 3)).mul
    ((spoKapS_unit .p3 1).mul (spoKapS_ainv_unit .p3))).mul
      ((spoKapS_unit .p3 0).mul (spoKapS_unit .p3 2))

/-- **`θ_PS : K_P → K_S`**. -/
def spoThetaPS : BZeroSSTorusRing →+* SPOKS :=
  IsLocalization.Away.lift ssTorusElt (g := spoTau3.toRingHom) spoTau3_unit

theorem spoThetaPS_algebraMap (x : BZeroSSChartRing .u3) :
    spoThetaPS (algebraMap _ _ x) = spoTau3 x := IsLocalization.Away.lift_eq _ _ x

/-! ## `κ^P_p : U_P[1/h] → K_P[1/h]` -/

theorem spoH_phi_unit (p : BZeroSPPiece) :
    IsUnit ((spoEpsP.comp (ssPhi (spoP p)).toRingHom) (spoH p)) := by
  show IsUnit (algebraMap _ SPOKP (ssPhi (spoP p) (ssX 4)))
  rw [ssPhi_X]
  show IsUnit (algebraMap BZeroSSTorusRing SPOKP (ssK 4))
  exact IsLocalization.Away.algebraMap_isUnit _

/-- `κ^P_p : U_P[1/h] → K_P[1/h]`. -/
def spoKapP (p : BZeroSPPiece) : SPOP p →ₐ[ℂ] SPOKP :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (spoH p))
    (f := (IsScalarTower.toAlgHom ℂ BZeroSSTorusRing SPOKP).comp (ssPhi (spoP p))) (by
    rintro ⟨_, n, rfl⟩; rw [map_pow]; exact (spoH_phi_unit p).pow n)

theorem spoKapP_algebraMap (p : BZeroSPPiece) (x : BZeroSSChartRing (spoP p)) :
    spoKapP p (algebraMap _ _ x) = algebraMap _ SPOKP (ssPhi (spoP p) x) := IsLocalization.lift_eq _ _

theorem spoKapP_eq (p : BZeroSPPiece) :
    (spoKapP p).toRingHom = kLoc (spoEpsP.comp (ssPhi (spoP p)).toRingHom) (spoH p)
      (spoH_phi_unit p) :=
  kLoc_ext _ (RingHom.ext fun x => spoKapP_algebraMap p x)

theorem spoKapP_injective (p : BZeroSPPiece) : Function.Injective (spoKapP p) := by
  have := kLoc_injective _ (spoEpsP_phi_injective p) (spoH p) (spoH_phi_unit p)
  rw [← spoKapP_eq] at this
  exact this

theorem spoKapP_sigP (p : BZeroSPPiece) : (spoKapP p).comp (spoSigP p) = spoSigKP := by
  apply AlgHom.ext; intro x
  simp only [spoSigP, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', spoKapP_algebraMap]
  have := RingHom.congr_fun (ssPhi_comp_fromSubst (spoP p)) x
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [this]; rfl

/-! ## The per-piece identities C1, C2 -/

/-- **C2**: `κ^S_p ∘ F_p = θ_PS ∘ φ^P_{c_P p}` on `U_P`. -/
theorem spoC2 (p : BZeroSPPiece) :
    (spoKapS p).toRingHom.comp (spoF p).toRingHom = spoThetaPS.comp (ssPhi (spoP p)).toRingHom := by
  have key : ∀ q : BZeroSPPiece, (spoKapS q).comp (spoRawPS q) =
      spoRawPtoS spoSigKS (spoKapS q (spoAinv q)) (spoKapS_ainv q) := by
    intro q
    rw [spoRawPS, spoRawPtoS_comp _ _ _ _ (spoKapS q (spoAinv q))
      (by rw [← AlgHom.comp_apply, spoKapS_sigS]; exact spoKapS_ainv q)]
    congr 1
    exact spoKapS_sigS q
  have indep : ∀ q : BZeroSPPiece, spoRawPtoS spoSigKS (spoKapS q (spoAinv q)) (spoKapS_ainv q) =
      spoRawPtoS spoSigKS (spoKapS .p3 (spoAinv .p3)) (spoKapS_ainv .p3) := by
    intro q
    have : spoKapS q (spoAinv q) = spoKapS .p3 (spoAinv .p3) := by
      have h1 := spoKapS_ainv q
      have h2 := spoKapS_ainv .p3
      exact left_inv_eq_right_inv (a := spoSigKS (chartX 5)) (by rw [mul_comm]; exact h1) h2
    congr 1
  apply hyp_ringHom_eq_of_raw (bZeroSSFromSubst (spoP p))
  · intro r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← AlgHom.comp_apply (spoF p), spoF_fromSubst, ← AlgHom.comp_apply, key, indep]
    have := RingHom.congr_fun (ssPhi_comp_fromSubst (spoP p)) r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    erw [this, spoThetaPS_algebraMap, spoTau3, AlgHom.comp_apply]
    show _ = spoKapS .p3 (spoF .p3 (bZeroSSFromSubst (spoP .p3) r))
    rw [← AlgHom.comp_apply (spoF .p3), spoF_fromSubst, ← AlgHom.comp_apply, key]
  · intro k
    obtain ⟨m, m', hm, hmem⟩ := spo_genP p k
    refine ⟨m, m', hm, ?_⟩
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← AlgHom.comp_apply (spoF p), spoF_fromSubst, ← AlgHom.comp_apply, key]
    refine isUnit_of_mem_closure (spoRawPtoS spoSigKS _ (spoKapS_ainv p)).toRingHom.toMonoidHom
      _ ?_ hmem
    intro x hx
    simp only [spoGensP, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    change IsUnit (spoRawPtoS spoSigKS _ (spoKapS_ainv p) x)
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      simp only [spoRawPtoS_X, spoPtoSVals, Matrix.cons_val, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
    · exact (spoSigKS_unit _ (by simp)).mul (spoSigKS_unit _ (by simp))
    · exact spoSigKS_unit _ (by simp)
    · exact spoSigKS_unit _ (by simp)
    · exact spoSigKS_unit _ (by simp)
    · exact spoKapS_ainv_unit p

/-- **C1**: `κ^P_p ∘ G_p = θ_SP ∘ φ^S_{c_S p}` on `U_S`. -/
theorem spoC1 (p : BZeroSPPiece) :
    (spoKapP p).toRingHom.comp (spoG p).toRingHom = spoThetaSP.comp (spPhi (spoS p)).toRingHom := by
  have hinv : spoKapP p (spoHinv p) = spoKhinv := by
    have h1 : spoKapP p (spoHinv p) * spoSigKP (chartX 5) = 1 := by
      rw [← spoKapP_sigP p, AlgHom.comp_apply, ← map_mul, mul_comm, spoSigP_h, map_one]
    exact left_inv_eq_right_inv h1 spoSigKP_h
  have key : (spoKapP p).comp (spoRawSP p) = spoThetaSP0 := by
    rw [spoRawSP, spoRawStoP_comp _ _ _ _ spoKhinv (by
      rw [← AlgHom.comp_apply, spoKapP_sigP]; exact spoSigKP_h), spoThetaSP0]
    congr 1
    exact spoKapP_sigP p
  apply hyp_ringHom_eq_of_raw (bZeroSpFromSubst (spoS p))
  · intro r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← AlgHom.comp_apply (spoG p), spoG_fromSubst, ← AlgHom.comp_apply, key,
      ← AlgHom.comp_apply (spPhi _), spPhi_comp_fromSubst]
    exact (spoThetaSP_algebraMap r).symm
  · intro k
    obtain ⟨m, m', hm, hmem⟩ := spo_genS p k
    refine ⟨m, m', hm, ?_⟩
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← AlgHom.comp_apply (spoG p), spoG_fromSubst, ← AlgHom.comp_apply, key]
    exact isUnit_of_mem_closure spoThetaSP0.toRingHom.toMonoidHom _ spoThetaSP0_unit hmem

/-! ## The affine isomorphisms `U_P[1/h] ≃ U_S[1/a]` -/

theorem spoF_h_unit (p : BZeroSPPiece) : IsUnit (spoF p (spoH p)) := by
  rw [spoF_X]; cases p <;> exact isUnit_invSelf _

theorem spoG_a_unit (p : BZeroSPPiece) : IsUnit (spoG p (spoA p)) := by
  rw [← spoA_subst, ← bZeroSpFromSubst_X, ← AlgHom.comp_apply, spoG_fromSubst, spoRawSP,
    spoRawStoP_X]
  exact isUnit_invSelf _

/-- `F̃_p : U_P[1/h] → U_S[1/a]`. -/
def spoFt (p : BZeroSPPiece) : SPOP p →ₐ[ℂ] SPOS p :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (spoH p)) (f := spoF p) (by
    rintro ⟨_, n, rfl⟩; rw [map_pow]; exact (spoF_h_unit p).pow n)

/-- `G̃_p : U_S[1/a] → U_P[1/h]`. -/
def spoGt (p : BZeroSPPiece) : SPOS p →ₐ[ℂ] SPOP p :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (spoA p)) (f := spoG p) (by
    rintro ⟨_, n, rfl⟩; rw [map_pow]; exact (spoG_a_unit p).pow n)

theorem spoFt_algebraMap (p : BZeroSPPiece) (x : BZeroSSChartRing (spoP p)) :
    spoFt p (algebraMap _ _ x) = spoF p x := IsLocalization.lift_eq _ _

theorem spoGt_algebraMap (p : BZeroSPPiece) (x : BZeroSpChartRing (spoS p)) :
    spoGt p (algebraMap _ _ x) = spoG p x := IsLocalization.lift_eq _ _

theorem spoGt_sigS (p : BZeroSPPiece) : (spoGt p).comp (spoSigS p) = spoRawSP p := by
  apply AlgHom.ext; intro x
  simp only [spoSigS, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', spoGt_algebraMap]
  rw [← AlgHom.comp_apply, spoG_fromSubst]

theorem spoFt_sigP (p : BZeroSPPiece) : (spoFt p).comp (spoSigP p) = spoRawPS p := by
  apply AlgHom.ext; intro x
  simp only [spoSigP, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', spoFt_algebraMap]
  rw [← AlgHom.comp_apply, spoF_fromSubst]

/-- `G̃_p ∘ F_p = (U_P → U_P[1/h])`. -/
theorem spoGt_F (p : BZeroSPPiece) :
    (spoGt p).comp (spoF p) = IsScalarTower.toAlgHom ℂ (BZeroSSChartRing (spoP p)) (SPOP p) := by
  have hraw : (spoGt p).comp (spoRawPS p) = spoSigP p := by
    rw [spoRawPS, spoRawPtoS_comp _ _ _ _ (spoSigP p (chartX 5)) (by
      rw [← AlgHom.comp_apply, spoGt_sigS, spoRawSP]; exact spoRawStoP_k (spoSigP p) (spoHinv p) (spoSigP_h p))]
    have := spoRawPtoS_StoP (spoSigP p) (spoHinv p) (spoSigP_h p)
    refine Eq.trans ?_ this
    congr 1
    exact spoGt_sigS p
  have e : ∀ r, ((spoGt p).comp (spoF p)) (bZeroSSFromSubst (spoP p) r) = spoSigP p r := by
    intro r
    rw [← AlgHom.comp_apply, AlgHom.comp_assoc, spoF_fromSubst, hraw]
  have H := hyp_ringHom_eq_of_raw (bZeroSSFromSubst (spoP p))
    ((spoKapP p).toRingHom.comp ((spoGt p).comp (spoF p)).toRingHom)
    ((spoKapP p).toRingHom.comp
      (IsScalarTower.toAlgHom ℂ (BZeroSSChartRing (spoP p)) (SPOP p)).toRingHom)
    (fun r => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [e]; rfl)
    (fun k => by
      obtain ⟨m, m', hm, hmem⟩ := spo_genP p k
      refine ⟨m, m', hm, ?_⟩
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [e, ← AlgHom.comp_apply, spoKapP_sigP]
      exact isUnit_of_mem_closure spoSigKP.toRingHom.toMonoidHom _ spoSigKP_unit hmem)
  apply AlgHom.ext; intro x
  apply spoKapP_injective p
  exact RingHom.congr_fun H x

/-- `F̃_p ∘ G_p = (U_S → U_S[1/a])`. -/
theorem spoFt_G (p : BZeroSPPiece) :
    (spoFt p).comp (spoG p) = IsScalarTower.toAlgHom ℂ (BZeroSpChartRing (spoS p)) (SPOS p) := by
  have hraw : (spoFt p).comp (spoRawSP p) = spoSigS p := by
    rw [spoRawSP, spoRawStoP_comp _ _ _ _ (spoSigS p (chartX 5)) (by
      rw [← AlgHom.comp_apply, spoFt_sigP, spoRawPS]; exact spoRawPtoS_h (spoSigS p) (spoAinv p) (spoSigS_k p))]
    have := spoRawStoP_PtoS (spoSigS p) (spoAinv p) (spoSigS_k p)
    refine Eq.trans ?_ this
    congr 1
    exact spoFt_sigP p
  have e : ∀ r, ((spoFt p).comp (spoG p)) (bZeroSpFromSubst (spoS p) r) = spoSigS p r := by
    intro r
    rw [← AlgHom.comp_apply, AlgHom.comp_assoc, spoG_fromSubst, hraw]
  have H := hyp_ringHom_eq_of_raw (bZeroSpFromSubst (spoS p))
    ((spoKapS p).toRingHom.comp ((spoFt p).comp (spoG p)).toRingHom)
    ((spoKapS p).toRingHom.comp
      (IsScalarTower.toAlgHom ℂ (BZeroSpChartRing (spoS p)) (SPOS p)).toRingHom)
    (fun r => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [e]; rfl)
    (fun k => by
      obtain ⟨m, m', hm, hmem⟩ := spo_genS p k
      refine ⟨m, m', hm, ?_⟩
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [e, ← AlgHom.comp_apply, spoKapS_sigS]
      exact isUnit_of_mem_closure spoSigKS.toRingHom.toMonoidHom _ spoSigKS_unit hmem)
  apply AlgHom.ext; intro x
  apply spoKapS_injective p
  exact RingHom.congr_fun H x

theorem spoGt_Ft (p : BZeroSPPiece) : (spoGt p).comp (spoFt p) = AlgHom.id ℂ (SPOP p) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (spoH p))
  apply AlgHom.ext; intro x
  change spoGt p (spoFt p (algebraMap _ _ x)) = algebraMap _ _ x
  rw [spoFt_algebraMap, ← AlgHom.comp_apply, spoGt_F]; rfl

theorem spoFt_Gt (p : BZeroSPPiece) : (spoFt p).comp (spoGt p) = AlgHom.id ℂ (SPOS p) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (spoA p))
  apply AlgHom.ext; intro x
  change spoFt p (spoGt p (algebraMap _ _ x)) = algebraMap _ _ x
  rw [spoGt_algebraMap, ← AlgHom.comp_apply, spoFt_G]; rfl

/-- **The affine chart comparison** `U_P[1/h] ≃ₐ[ℂ] U_S[1/a]` of each piece. -/
def spoE (p : BZeroSPPiece) : SPOP p ≃ₐ[ℂ] SPOS p :=
  AlgEquiv.ofAlgHom (spoFt p) (spoGt p) (spoFt_Gt p) (spoGt_Ft p)

theorem spoE_algebraMap (p : BZeroSPPiece) (x : BZeroSSChartRing (spoP p)) :
    spoE p (algebraMap _ _ x) = spoF p x := spoFt_algebraMap p x

theorem spoE_symm_algebraMap (p : BZeroSPPiece) (x : BZeroSpChartRing (spoS p)) :
    (spoE p).symm (algebraMap _ _ x) = spoG p x := spoGt_algebraMap p x

end
end E11Paper1.Chart4
