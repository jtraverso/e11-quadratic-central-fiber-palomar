module

public import E11Paper1.Chart4.BZeroSPOverlapTorus

@[expose] public section

/-!
# BZERO-RESOLVED-SP-OVERLAP, SP2: the WHOLE resolved preimages and their four-piece covers

* `bZeroSPPreimageS : BZeroSparseResolved.Opens` — the preimage under the EXISTING resolution
  map `bZeroSpToQuadChart` of `D(k)` (the image of the actual quadratic S/P overlap, SP1), and
  `bZeroSPPreimageP : BZeroSecondSlopeResolved.Opens` — the preimage of `D(h)`.
* The restricted chart embeddings `jS p : Spec U_S[1/a] → S`, `jP p : Spec U_P[1/h] → P` with
  `range (jS p) = range(U_{c_S p}) ∩ S'`, `range (jP p) = range(U_{c_P p}) ∩ P'`.
* ALL-POINT covers: `S' = ⋃_p range (jS p)` and `P' = ⋃_p range (jP p)`.  On `S` the charts
  `cA, m1, m2, m4` are NOT discarded: every point of `S'` on them is proved to lie on `cB`
  (resp. `m3`) because the overlap element `g` of the ACTUAL intersection (`cA ∩ cB`, `m_i ∩ m3`)
  divides `a` there (`a = y1² y2 y3 y4`, `y1 y3 y4`, `y1 y3`, `y1 y4`): if `a` is a unit at a
  point, so is `g`.
* The unit conditions on all actual cross intersections of the pieces (`spoUnitsS`, `spoUnitsP`),
  derived from the explicit coordinate maps: the overlap element of the target charts maps to a
  product of coordinates of the source overlap element and of the slope.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Generic: points of a glued chart in an overlap lie on the other chart -/

theorem KGlueInput.ι_mem_range_of_basicOpen (D : KGlueInput) (i j : D.J) (y : D.U i)
    (hy : y ∈ (PrimeSpectrum.basicOpen (D.g i j) : Set (PrimeSpectrum (D.A i)))) :
    D.ι i y ∈ Set.range (D.ι j) := by
  have hr : y ∈ Set.range (D.f i j) := by
    change y ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap (D.A i) (D.Ov i j))))
    rw [range_specAway]; exact hy
  obtain ⟨z, rfl⟩ := hr
  refine ⟨(D.t i j ≫ D.f j i) z, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Category.assoc, D.glue_condition]

/-! ## The whole preimages -/

/-- **The WHOLE preimage in the resolved `S`** of the quadratic S/P overlap: `π_S⁻¹ D(k)`. -/
def bZeroSPPreimageS : BZeroSparseResolved.Opens :=
  bZeroSpToQuadChart ⁻¹ᵁ (PrimeSpectrum.basicOpen spQk : (BZeroChart1QuadChart .sparse).Opens)

/-- **The WHOLE preimage in the resolved `P`** of the quadratic S/P overlap: `π_P⁻¹ D(h)`. -/
def bZeroSPPreimageP : BZeroSecondSlopeResolved.Opens :=
  bZeroSSToQuadChart ⁻¹ᵁ (PrimeSpectrum.basicOpen spQh : (BZeroChart1QuadChart .secondSlope).Opens)

theorem mem_bZeroSPPreimageS (x : BZeroSparseResolved) :
    x ∈ bZeroSPPreimageS ↔
      bZeroSpToQuadChart x ∈ (PrimeSpectrum.basicOpen spQk : Set (PrimeSpectrum SPQuadS)) :=
  Iff.rfl

theorem mem_bZeroSPPreimageP (x : BZeroSecondSlopeResolved) :
    x ∈ bZeroSPPreimageP ↔
      bZeroSSToQuadChart x ∈ (PrimeSpectrum.basicOpen spQh : Set (PrimeSpectrum SPQuadP)) :=
  Iff.rfl

theorem bZeroSpFromQuad_k (c : BZeroSpChart) :
    bZeroSpFromQuad c spQk = Ideal.Quotient.mk _ (bZeroSpSubst c 5) := by
  rw [spFromQuad_of', if_neg (by decide), bZeroSpFromSubst_X]

theorem bZeroSSFromQuad_h (c : BZeroSSChart) : bZeroSSFromQuad c spQh = ssX 4 := by
  rw [ssFromQuad_of', if_neg (by decide), bZeroSSFromSubst_X]
  rfl

/-- A chart point of `S` lies in `S'` iff `k` (in that chart) does not vanish there. -/
theorem bZeroSpι_mem_SPpreimage (c : BZeroSpChart) (y : BZeroSpChartScheme c) :
    bZeroSpι c y ∈ bZeroSPPreimageS ↔
      y ∈ (PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (bZeroSpSubst c 5) : BZeroSpChartRing c) :
        Set (PrimeSpectrum (BZeroSpChartRing c))) := by
  rw [mem_bZeroSPPreimageS, ← Scheme.Hom.comp_apply, bZeroSpι_toQuadChart, spec_map_mem_basicOpen]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, bZeroSpFromQuad_k]

/-- A chart point of `P` lies in `P'` iff `h` does not vanish there. -/
theorem bZeroSSι_mem_SPpreimage (c : BZeroSSChart) (y : BZeroSSChartScheme c) :
    bZeroSSι c y ∈ bZeroSPPreimageP ↔
      y ∈ (PrimeSpectrum.basicOpen (ssX 4 : BZeroSSChartRing c) :
        Set (PrimeSpectrum (BZeroSSChartRing c))) := by
  rw [mem_bZeroSPPreimageP, ← Scheme.Hom.comp_apply, bZeroSSι_toQuadChart, spec_map_mem_basicOpen]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, bZeroSSFromQuad_h]

/-- On the sparse chart of a piece: membership in `S'` iff the slope `a = k` does not vanish. -/
theorem bZeroSpι_mem_SPpreimage' (p : BZeroSPPiece) (y : BZeroSpChartScheme (spoS p)) :
    bZeroSpι (spoS p) y ∈ bZeroSPPreimageS ↔
      y ∈ (PrimeSpectrum.basicOpen (spoA p) : Set (PrimeSpectrum (BZeroSpChartRing (spoS p)))) := by
  rw [bZeroSpι_mem_SPpreimage, spoA_subst]

/-! ## The restricted chart embeddings -/

/-- `Spec U_S[1/a] → U_S → S`. -/
def bZeroSPjS (p : BZeroSPPiece) : Spec (CommRingCat.of (SPOS p)) ⟶ BZeroSparseResolved :=
  Spec.map (CommRingCat.ofHom (algebraMap _ (SPOS p))) ≫ bZeroSpι (spoS p)

/-- `Spec U_P[1/h] → U_P → P`. -/
def bZeroSPjP (p : BZeroSPPiece) : Spec (CommRingCat.of (SPOP p)) ⟶ BZeroSecondSlopeResolved :=
  Spec.map (CommRingCat.ofHom (algebraMap _ (SPOP p))) ≫ bZeroSSι (spoP p)

instance (p : BZeroSPPiece) : IsOpenImmersion (bZeroSPjS p) := by unfold bZeroSPjS; infer_instance
instance (p : BZeroSPPiece) : IsOpenImmersion (bZeroSPjP p) := by unfold bZeroSPjP; infer_instance

theorem bZeroSPjS_eq_piece (p : BZeroSPPiece) :
    bZeroSPjS p = bZeroSpGlueInput.piece spoS spoA p := rfl

theorem bZeroSPjP_eq_piece (p : BZeroSPPiece) :
    bZeroSPjP p = bZeroSSGlueInput.piece spoP spoH p ≫ bZeroSSFullIso.hom := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap (BZeroSSChartRing (spoP p)) (SPOP p)))
  change f ≫ bZeroSSι (spoP p) = (f ≫ bZeroSSFullι (spoP p)) ≫ bZeroSSFullIso.hom
  exact (congrArg (fun g => f ≫ g) (bZeroSSFullIso_ι (spoP p)).symm).trans
    (Category.assoc _ _ _).symm

/-- `range (jS p) = range(U_{c_S p}) ∩ S'`. -/
theorem range_bZeroSPjS (p : BZeroSPPiece) :
    Set.range (bZeroSPjS p) = Set.range (bZeroSpι (spoS p)) ∩ bZeroSPPreimageS := by
  ext x
  rw [bZeroSPjS, mem_range_comp_specAway]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, rfl⟩, (bZeroSpι_mem_SPpreimage' p y).2 hy⟩
  · rintro ⟨⟨y, rfl⟩, hx⟩
    exact ⟨y, (bZeroSpι_mem_SPpreimage' p y).1 hx, rfl⟩

/-- `range (jP p) = range(U_{c_P p}) ∩ P'`. -/
theorem range_bZeroSPjP (p : BZeroSPPiece) :
    Set.range (bZeroSPjP p) = Set.range (bZeroSSι (spoP p)) ∩ bZeroSPPreimageP := by
  ext x
  rw [bZeroSPjP, mem_range_comp_specAway]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, rfl⟩, (bZeroSSι_mem_SPpreimage _ y).2 hy⟩
  · rintro ⟨⟨y, rfl⟩, hx⟩
    exact ⟨y, (bZeroSSι_mem_SPpreimage _ y).1 hx, rfl⟩

theorem bZeroSPjS_sub (p : BZeroSPPiece) : Set.range (bZeroSPjS p) ⊆ bZeroSPPreimageS := by
  rw [range_bZeroSPjS]; exact Set.inter_subset_right

theorem bZeroSPjP_sub (p : BZeroSPPiece) : Set.range (bZeroSPjP p) ⊆ bZeroSPPreimageP := by
  rw [range_bZeroSPjP]; exact Set.inter_subset_right

/-! ## Factorization of `cA, m1, m2, m4` through the comparison charts -/

theorem spG_dvd_spH (i j : BZeroSpChart) (S : Finset (Fin 4)) (h : spOut i j ⊆ S) :
    spG i j ∣ spH i S :=
  Finset.prod_dvd_prod_of_subset _ _ _ h

/-- A point of `S'` on the chart `c` with `g c c' ∣ a` lies on the chart `c'`. -/
theorem bZeroSp_factor (c c' : BZeroSpChart) (y : BZeroSpChartScheme c)
    (hx : bZeroSpι c y ∈ bZeroSPPreimageS)
    (hd : spG c c' ∣ (Ideal.Quotient.mk _ (bZeroSpSubst c 5) : BZeroSpChartRing c)) :
    bZeroSpι c y ∈ Set.range (bZeroSpι c') := by
  rw [bZeroSpι_mem_SPpreimage] at hx
  exact KGlueInput.ι_mem_range_of_basicOpen bZeroSpGlueInput c c' y (mem_basicOpen_of_dvd hd y hx)

theorem spo_factor_cA : spG .cA .cB ∣
    (Ideal.Quotient.mk _ (bZeroSpSubst .cA 5) : BZeroSpChartRing .cA) := by
  refine (spG_dvd_spH _ _ {0, 2, 3} (by decide)).trans ⟨spX 1 * spX 2, ?_⟩
  rw [bZeroSpSubst_explicit.1]
  simp [spH] <;> ring1

theorem spo_factor_m1 : spG .m1 .m3 ∣
    (Ideal.Quotient.mk _ (bZeroSpSubst .m1 5) : BZeroSpChartRing .m1) := by
  refine (spG_dvd_spH _ _ {0, 2, 3} (by decide)).trans ⟨1, ?_⟩
  rw [bZeroSpSubst_explicit.2.2.2.2.1]
  simp [spH] <;> ring1

theorem spo_factor_m2 : spG .m2 .m3 ∣
    (Ideal.Quotient.mk _ (bZeroSpSubst .m2 5) : BZeroSpChartRing .m2) := by
  refine (spG_dvd_spH _ _ {0, 2} (by decide)).trans ⟨1, ?_⟩
  rw [bZeroSpSubst_explicit.2.2.2.2.2.1]
  simp [spH] <;> ring1

theorem spo_factor_m4 : spG .m4 .m3 ∣
    (Ideal.Quotient.mk _ (bZeroSpSubst .m4 5) : BZeroSpChartRing .m4) := by
  refine (spG_dvd_spH _ _ {0, 3} (by decide)).trans ⟨1, ?_⟩
  rw [bZeroSpSubst_explicit.2.2.2.2.2.2.2]
  simp [spH] <;> ring1

/-- **ALL-POINT four-piece cover of the whole preimage `S'`.** -/
theorem bZeroSPPreimageS_cover (x : BZeroSparseResolved) (hx : x ∈ bZeroSPPreimageS) :
    ∃ p, x ∈ Set.range (bZeroSPjS p) := by
  obtain ⟨c, y, rfl⟩ := bZeroSp_chart_cover x
  have key : ∀ p, bZeroSpι c y ∈ Set.range (bZeroSpι (spoS p)) →
      ∃ q, bZeroSpι c y ∈ Set.range (bZeroSPjS q) :=
    fun p h => ⟨p, by rw [range_bZeroSPjS]; exact ⟨h, hx⟩⟩
  cases c
  · exact key .p2 (bZeroSp_factor .cA .cB y hx spo_factor_cA)
  · exact key .p2 ⟨y, rfl⟩
  · exact key .p4 ⟨y, rfl⟩
  · exact key .p1 ⟨y, rfl⟩
  · exact key .p3 (bZeroSp_factor .m1 .m3 y hx spo_factor_m1)
  · exact key .p3 (bZeroSp_factor .m2 .m3 y hx spo_factor_m2)
  · exact key .p3 ⟨y, rfl⟩
  · exact key .p3 (bZeroSp_factor .m4 .m3 y hx spo_factor_m4)

/-- **ALL-POINT four-piece cover of the whole preimage `P'`** (every chart of `P` is a piece:
`h` is a free coordinate of each). -/
theorem bZeroSPPreimageP_cover (x : BZeroSecondSlopeResolved) (hx : x ∈ bZeroSPPreimageP) :
    ∃ p, x ∈ Set.range (bZeroSPjP p) := by
  obtain ⟨c, y, rfl⟩ := bZeroSS_chart_cover x
  have key : ∀ p, spoP p = c → ∃ q, bZeroSSι c y ∈ Set.range (bZeroSPjP q) := by
    rintro p rfl
    exact ⟨p, by rw [range_bZeroSPjP]; exact ⟨⟨y, rfl⟩, hx⟩⟩
  cases c
  · exact key .p1 rfl
  · exact key .p2 rfl
  · exact key .p3 rfl
  · exact key .p4 rfl

/-! ## The unit conditions on the actual cross intersections -/

/-- The slope coordinate of the sparse chart of a piece. -/
def spoAcoord : (p : BZeroSPPiece) → BZeroSpChartRing (spoS p)
  | .p1 => spX 2
  | .p2 => spX 2
  | .p3 => spX 1
  | .p4 => spX 2

theorem spoA_eq_coord (p : BZeroSPPiece) : spoA p = spoAcoord p := by
  cases p <;> rfl

theorem spo_unitS_a (p : BZeroSPPiece) (j : BZeroSpChart) :
    IsUnit (algebraMap _ (Localization.Away (spoA p * spG (spoS p) j)) (spoAcoord p)) :=
  IsLocalization.Away.isUnit_of_dvd (spoA p * spG (spoS p) j) (by rw [← spoA_eq_coord]; exact dvd_mul_right _ _)

theorem spo_unitS_out (p : BZeroSPPiece) (j : BZeroSpChart) (l : Fin 4)
    (hl : l ∈ spOut (spoS p) j) :
    IsUnit (algebraMap _ (Localization.Away (spoA p * spG (spoS p) j))
      (spX l.succ : BZeroSpChartRing (spoS p))) :=
  IsLocalization.Away.isUnit_of_dvd (spoA p * spG (spoS p) j) (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hl) _)

theorem spo_unitS_inv (p : BZeroSPPiece) (j : BZeroSpChart) :
    IsUnit (kRes (spoA p) (spG (spoS p) j) (spoAinv p)) :=
  (isUnit_invSelf _).map _

theorem spo_unitP_h (p : BZeroSPPiece) (j : BZeroSSChart) :
    IsUnit (algebraMap _ (Localization.Away (spoH p * ssG (spoP p) j))
      (ssX 4 : BZeroSSChartRing (spoP p))) :=
  IsLocalization.Away.isUnit_of_dvd (spoH p * ssG (spoP p) j) (dvd_mul_right _ _)

theorem spo_unitP_inv (p : BZeroSPPiece) (j : BZeroSSChart) :
    IsUnit (kRes (spoH p) (ssG (spoP p) j) (spoHinv p)) :=
  (isUnit_invSelf _).map _

macro "spo_unitS_leaf" : tactic =>
  `(tactic| first
    | exact spo_unitS_inv _ _
    | exact spo_unitS_a _ _
    | exact spo_unitS_out _ _ 0 (by decide)
    | exact spo_unitS_out _ _ 1 (by decide)
    | exact spo_unitS_out _ _ 2 (by decide)
    | exact spo_unitS_out _ _ 3 (by decide))

/-! The overlap elements of the second-slope charts of the pieces (definitional). -/
theorem spoSSG_p1p1 : ssG (spoP .p1) (spoP .p1) = (1 : BZeroSSChartRing (spoP .p1)) := rfl
theorem spoSSG_p1p2 : ssG (spoP .p1) (spoP .p2) = (ssX 1 * ssX 3 : BZeroSSChartRing (spoP .p1)) := rfl
theorem spoSSG_p1p3 : ssG (spoP .p1) (spoP .p3) = (ssX 3 : BZeroSSChartRing (spoP .p1)) := rfl
theorem spoSSG_p1p4 : ssG (spoP .p1) (spoP .p4) = (ssX 2 * ssX 3 : BZeroSSChartRing (spoP .p1)) := rfl
theorem spoSSG_p2p1 : ssG (spoP .p2) (spoP .p1) = (ssX 1 * ssX 2 : BZeroSSChartRing (spoP .p2)) := rfl
theorem spoSSG_p2p2 : ssG (spoP .p2) (spoP .p2) = (1 : BZeroSSChartRing (spoP .p2)) := rfl
theorem spoSSG_p2p3 : ssG (spoP .p2) (spoP .p3) = (ssX 2 : BZeroSSChartRing (spoP .p2)) := rfl
theorem spoSSG_p2p4 : ssG (spoP .p2) (spoP .p4) = (ssX 2 * ssX 3 : BZeroSSChartRing (spoP .p2)) := rfl
theorem spoSSG_p3p1 : ssG (spoP .p3) (spoP .p1) = (ssX 1 : BZeroSSChartRing (spoP .p3)) := rfl
theorem spoSSG_p3p2 : ssG (spoP .p3) (spoP .p2) = (ssX 2 : BZeroSSChartRing (spoP .p3)) := rfl
theorem spoSSG_p3p3 : ssG (spoP .p3) (spoP .p3) = (1 : BZeroSSChartRing (spoP .p3)) := rfl
theorem spoSSG_p3p4 : ssG (spoP .p3) (spoP .p4) = (ssX 3 : BZeroSSChartRing (spoP .p3)) := rfl
theorem spoSSG_p4p1 : ssG (spoP .p4) (spoP .p1) = (ssX 1 * ssX 2 : BZeroSSChartRing (spoP .p4)) := rfl
theorem spoSSG_p4p2 : ssG (spoP .p4) (spoP .p2) = (ssX 2 * ssX 3 : BZeroSSChartRing (spoP .p4)) := rfl
theorem spoSSG_p4p3 : ssG (spoP .p4) (spoP .p3) = (ssX 2 : BZeroSSChartRing (spoP .p4)) := rfl
theorem spoSSG_p4p4 : ssG (spoP .p4) (spoP .p4) = (1 : BZeroSSChartRing (spoP .p4)) := rfl

/-- **Unit conditions for gluing the S-pieces into `P`**: on the actual intersection
`U_S[1/(a g)]` of two S-pieces, the overlap element of the target P-charts is a unit. -/
theorem spoUnitsS (p q : BZeroSPPiece) :
    IsUnit (kRes (spoA p) (spG (spoS p) (spoS q)) ((spoF p).toRingHom (ssG (spoP p) (spoP q)))) := by
  cases p <;> cases q <;>
  simp only [spoSSG_p1p1, spoSSG_p1p2, spoSSG_p1p3, spoSSG_p1p4, spoSSG_p2p1, spoSSG_p2p2, spoSSG_p2p3, spoSSG_p2p4, spoSSG_p3p1, spoSSG_p3p2, spoSSG_p3p3, spoSSG_p3p4, spoSSG_p4p1, spoSSG_p4p2, spoSSG_p4p3, spoSSG_p4p4, map_one, isUnit_one, map_mul, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, spoF_X, spoFVals, Matrix.cons_val, map_neg, kRes_algebraMap, IsUnit.neg_iff] <;>
  repeat (first | spo_unitS_leaf | apply IsUnit.neg | apply IsUnit.mul)

theorem spo_unitP_dvd {A : Type} [CommRing A] (h g x : A) (hx : x ∣ h * g) :
    IsUnit (algebraMap A (Localization.Away (h * g)) x) :=
  IsLocalization.Away.isUnit_of_dvd (h * g) hx

macro "spo_unitP_leaf" : tactic =>
  `(tactic| first
    | exact spo_unitP_inv _ _
    | exact spo_unitP_h _ _
    | exact spo_unitP_dvd _ _ _ (dvd_mul_left _ _)
    | exact spo_unitP_dvd _ _ _ (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    | exact spo_unitP_dvd _ _ _ (dvd_mul_of_dvd_right (dvd_mul_left _ _) _))

theorem isUnit_finset_prod {M ι : Type} [CommMonoid M] (s : Finset ι) (f : ι → M)
    (h : ∀ i ∈ s, IsUnit (f i)) : IsUnit (∏ i ∈ s, f i) :=
  Finset.prod_induction f IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one h

theorem spo_fin_succ_two : (2 : Fin 4).succ = 3 := rfl
theorem spo_fin_succ_three : (3 : Fin 4).succ = 4 := rfl

/-- **Unit conditions for gluing the P-pieces into `S`**. -/
theorem spoUnitsP (p q : BZeroSPPiece) :
    IsUnit (kRes (spoH p) (ssG (spoP p) (spoP q)) ((spoG p).toRingHom (spG (spoS p) (spoS q)))) := by
  rw [spG, spH, map_prod, map_prod]
  apply isUnit_finset_prod
  intro l hl
  cases p <;> cases q <;>
  rcases (by decide : ∀ l : Fin 4, l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) l with rfl | rfl | rfl | rfl <;>
  first
    | exact absurd hl (by decide)
    | (simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, spo_fin_succ_two, spo_fin_succ_three, spoG_X, spoGVals, Matrix.cons_val, map_mul, map_neg, kRes_algebraMap,
        IsUnit.neg_iff]
       repeat (first | spo_unitP_leaf | apply IsUnit.neg | apply IsUnit.mul))

end
end E11Paper1.Chart4
