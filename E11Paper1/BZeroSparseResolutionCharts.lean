module

public import E11Paper1.SparseToricHypersurfaceSNC
public import E11Paper1.OriginalPencilBZeroChart1QuadraticGate

@[expose] public section

/-!
# BZERO-SPARSE-QUADRATIC-RESOLUTION, part 1 (S1): the eight toric resolution charts

The ACTUAL target is `T = BZeroChart1QuadChartRing .sparse` (`= A_S[s]/(s² - t)`, with
`A_S = BZeroIncidenceChartRing .sparse`).  By `bZeroQuadSubstEquiv (bZeroIncidenceRelations .sparse)`
it is identified with the raw quotient

  `S = ℂ[x0,x1,x2,x3,s,k] ⧸ (x0 - B(x0,x1,x2,x3)·k,  k·x1·x2·x3 + s²)`

(coordinate 4 is `s`, coordinate 5 is `k`), `B = x3² + x0⁴x1⁴x2⁴ + x1⁴ + 1 + x2⁴ + x0⁴x3⁴`.
The first relation is the LITERAL `x0 - B·k` (the B-side incidence relation).

Put `a = k, b = x1, c = x2, d = x3`; the toric part is `abcd + s² = 0`.  Its lattice of
one-parameter subgroups contains the ten height-one points of `2Δ₃`
(corners `A,B,C,D` and edge midpoints `AB,…,CD`), written in a lattice basis (`spRayVec`).  We use
the unimodular triangulation with four corner tetrahedra and the middle octahedron split along the
diagonal `AB–CD` (eight maximal cones).  For each chart we give its four rays and the DUAL basis
(`spDual`), certified by `spDual_pairing`.  The toric functions of a chart are the monomials
`y^{⟨m, n_l⟩}` (`spMon`, `spToricExp`) for the characters `m_a, m_b, m_c, m_{-d}, m_s`, with the sign
`d = -y^{…}` forced by `abcd = -s²`.  Each chart keeps `x0` FREE (coordinate 0) and is the ACTUAL
hypersurface quotient of `ℂ[y0,…,y4]` by the image of the FIRST relation `x0 - B·k`.

We construct the chart maps `S → U_c` and `T → U_c`, certify that the second relation maps to `0`,
the chart relations explicitly, a polynomial non-degeneracy certificate for every chart (proved on
the ACTUAL sparse hypersurface, valid at EVERY point including the deepest one), smoothness, and
the deepest locus `a = b = c = d = s = 0` (where `x0 = 0`, `B = 1`), which lies on every chart.
-/

namespace E11Paper1
noncomputable section
open MvPolynomial CategoryTheory AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Rays, charts and dual bases -/

set_option backward.isDefEq.respectTransparency false in
/-- The ten height-one rays of `2Δ₃`: corners and edge midpoints. -/
inductive BZeroSpRay
  | A | B | C | D | AB | AC | AD | BC | BD | CD
  deriving DecidableEq, Fintype

/-- The ray vectors in a lattice basis `(AB, AC, AD, A)` of the cocharacter lattice.  The pairing
with the characters `m_a = (1,1,1,2)`, `m_b = e₀`, `m_c = e₁`, `m_{-d} = e₂`, `m_s = (1,1,1,1)` gives
the orders of `a, b, c, d, s` along the corresponding divisor. -/
def spRayVec : BZeroSpRay → Fin 4 → ℤ
  | .A => ![0, 0, 0, 1]
  | .B => ![2, 0, 0, -1]
  | .C => ![0, 2, 0, -1]
  | .D => ![0, 0, 2, -1]
  | .AB => ![1, 0, 0, 0]
  | .AC => ![0, 1, 0, 0]
  | .AD => ![0, 0, 1, 0]
  | .BC => ![1, 1, 0, -1]
  | .BD => ![1, 0, 1, -1]
  | .CD => ![0, 1, 1, -1]

set_option backward.isDefEq.respectTransparency false in
/-- The eight maximal cones: four corner tetrahedra and the four tetrahedra of the middle
octahedron around the diagonal `AB–CD`. -/
inductive BZeroSpChart
  | cA | cB | cC | cD | m1 | m2 | m3 | m4
  deriving DecidableEq, Fintype

/-- The rays of each chart (`y_{l+1}` is the coordinate of ray `l`). -/
def spChartRay : BZeroSpChart → Fin 4 → BZeroSpRay
  | .cA => ![.A, .AB, .AC, .AD]
  | .cB => ![.B, .AB, .BC, .BD]
  | .cC => ![.C, .AC, .BC, .CD]
  | .cD => ![.D, .AD, .BD, .CD]
  | .m1 => ![.AB, .CD, .AC, .AD]
  | .m2 => ![.AB, .CD, .AD, .BD]
  | .m3 => ![.AB, .CD, .BD, .BC]
  | .m4 => ![.AB, .CD, .BC, .AC]

/-- The dual basis of each chart: `y_{l+1} = χ^{spDual c l}`. -/
def spDual : BZeroSpChart → Fin 4 → Fin 4 → ℤ
  | .cA => ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]]
  | .cB => ![![0, -1, -1, -1], ![1, 1, 1, 2], ![0, 1, 0, 0], ![0, 0, 1, 0]]
  | .cC => ![![-1, 0, -1, -1], ![1, 1, 1, 2], ![1, 0, 0, 0], ![0, 0, 1, 0]]
  | .cD => ![![-1, -1, 0, -1], ![1, 1, 1, 2], ![1, 0, 0, 0], ![0, 1, 0, 0]]
  | .m1 => ![![1, 0, 0, 0], ![0, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 1]]
  | .m2 => ![![1, 1, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, -1, 0, -1]]
  | .m3 => ![![1, 1, 1, 2], ![0, 1, 1, 1], ![0, -1, 0, -1], ![0, 0, -1, -1]]
  | .m4 => ![![1, 0, 1, 1], ![0, 0, 1, 0], ![0, 0, -1, -1], ![0, 1, 0, 1]]

/-- The integer pairing. -/
def spPair (m n : Fin 4 → ℤ) : ℤ := ∑ i, m i * n i

/-- **Unimodularity / duality certificate**: `⟨spDual c l, ray c l'⟩ = δ_{l l'}`. -/
theorem spDual_pairing (c : BZeroSpChart) (l l' : Fin 4) :
    spPair (spDual c l) (spRayVec (spChartRay c l')) = if l = l' then 1 else 0 := by
  cases c <;> fin_cases l <;> fin_cases l' <;> rfl

/-- The characters `m_a, m_b, m_c, m_{-d}, m_s`. -/
def spCharA : Fin 4 → ℤ := ![1, 1, 1, 2]
def spCharB : Fin 4 → ℤ := ![1, 0, 0, 0]
def spCharC : Fin 4 → ℤ := ![0, 1, 0, 0]
def spCharD : Fin 4 → ℤ := ![0, 0, 1, 0]
def spCharS : Fin 4 → ℤ := ![1, 1, 1, 1]

/-- The exponent vector `(⟨m, n_l⟩)_l` of a character on a chart (as natural numbers). -/
def spToricExp (c : BZeroSpChart) (m : Fin 4 → ℤ) : Fin 4 → ℕ :=
  fun l => (spPair m (spRayVec (spChartRay c l))).toNat

/-- The monomial `y₁^{e₀} y₂^{e₁} y₃^{e₂} y₄^{e₃}`. -/
def spMon (e : Fin 4 → ℕ) : HypAmbient := ∏ l : Fin 4, X l.succ ^ e l

/-- The toric functions are honest (non-negative) monomials on every chart. -/
theorem spToricExp_nonneg (c : BZeroSpChart) :
    ∀ m ∈ ({spCharA, spCharB, spCharC, spCharD, spCharS} : Set (Fin 4 → ℤ)), ∀ l,
      0 ≤ spPair m (spRayVec (spChartRay c l)) := by
  intro m hm l
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> cases c <;> fin_cases l <;> decide

/-- `s` has order one along EVERY ray (height one): `⟨m_s, n⟩ = 1`. -/
theorem spCharS_height (r : BZeroSpRay) : spPair spCharS (spRayVec r) = 1 := by
  cases r <;> rfl

/-! ## The actual target and its raw presentation -/

/-- The actual sparse quadratic chart algebra `A_S[s]/(s² - t)`. -/
abbrev BZeroSparseQuadRing := BZeroChart1QuadChartRing .sparse

/-- Its raw quotient presentation after `t ↦ s²` (coordinate 4 is `s`, coordinate 5 is `k`). -/
abbrev BZeroSparseSubstRing := BZeroQuadSubstRing (bZeroIncidenceRelations .sparse)

/-- The explicit `ℂ`-algebra isomorphism `T ≃ S` (accepted R61 sources). -/
abbrev bZeroSparseSubstEquiv : BZeroSparseQuadRing ≃ₐ[ℂ] BZeroSparseSubstRing :=
  bZeroQuadSubstEquiv (bZeroIncidenceRelations .sparse)

/-- The sparse `B` as a polynomial in four variables `(x0, x1, x2, x3)`. -/
def spB (x0 x1 x2 x3 : HypAmbient) : HypAmbient :=
  x3 ^ 2 + x0 ^ 4 * x1 ^ 4 * x2 ^ 4 + x1 ^ 4 + 1 + x2 ^ 4 + x0 ^ 4 * x3 ^ 4

/-- **The relations of `S`, explicitly**: the LITERAL first relation `x0 - B·k` and
`k·x1·x2·x3 + s²`. -/
theorem bZeroSparseSubst_relations :
    bZeroQuadSubstRelations (bZeroIncidenceRelations .sparse) 0 =
      X 0 - (X 3 ^ 2 + X 0 ^ 4 * X 1 ^ 4 * X 2 ^ 4 + X 1 ^ 4 + 1 + X 2 ^ 4 +
        X 0 ^ 4 * X 3 ^ 4) * X 5 ∧
    bZeroQuadSubstRelations (bZeroIncidenceRelations .sparse) 1 =
      X 5 * X 1 * X 2 * X 3 + X 4 ^ 2 := by
  constructor <;>
  simp [bZeroQuadSubstRelations, bZeroIncidenceRelations,
    BZeroSaturationTask.ambientSparse_explicit, BZeroSaturationTask.substVar, Function.update]

/-! ## The chart substitutions, relations and algebras -/

/-- The chart substitution `S`-coordinates `(x0,x1,x2,x3,s,k) ↦ (y0, b, c, d, s, a)`. -/
def bZeroSpSubst (c : BZeroSpChart) : Fin 6 → HypAmbient :=
  ![X 0, spMon (spToricExp c spCharB), spMon (spToricExp c spCharC),
    -spMon (spToricExp c spCharD), spMon (spToricExp c spCharS), spMon (spToricExp c spCharA)]

/-- The chart substitutions, explicitly. -/
theorem bZeroSpSubst_explicit :
    bZeroSpSubst .cA = ![X 0, X 2, X 3, -X 4, X 1 * X 2 * X 3 * X 4, X 1 ^ 2 * X 2 * X 3 * X 4] ∧
    bZeroSpSubst .cB = ![X 0, X 1 ^ 2 * X 2 * X 3 * X 4, X 3, -X 4, X 1 * X 2 * X 3 * X 4, X 2] ∧
    bZeroSpSubst .cC = ![X 0, X 3, X 1 ^ 2 * X 2 * X 3 * X 4, -X 4, X 1 * X 2 * X 3 * X 4, X 2] ∧
    bZeroSpSubst .cD = ![X 0, X 3, X 4, -(X 1 ^ 2 * X 2 * X 3 * X 4), X 1 * X 2 * X 3 * X 4, X 2] ∧
    bZeroSpSubst .m1 = ![X 0, X 1, X 2 * X 3, -(X 2 * X 4), X 1 * X 2 * X 3 * X 4, X 1 * X 3 * X 4] ∧
    bZeroSpSubst .m2 = ![X 0, X 1 * X 4, X 2, -(X 2 * X 3 * X 4), X 1 * X 2 * X 3 * X 4, X 1 * X 3] ∧
    bZeroSpSubst .m3 = ![X 0, X 1 * X 3 * X 4, X 2 * X 4, -(X 2 * X 3), X 1 * X 2 * X 3 * X 4, X 1] ∧
    bZeroSpSubst .m4 = ![X 0, X 1 * X 3, X 2 * X 3 * X 4, -X 2, X 1 * X 2 * X 3 * X 4, X 1 * X 4] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · funext k
    fin_cases k <;>
    simp [bZeroSpSubst, spMon, spToricExp, spPair, spChartRay, spRayVec, spCharA, spCharB,
      spCharC, spCharD, spCharS, Fin.prod_univ_four, Fin.sum_univ_four]

/-- **The literal chart relation**: the image of the FIRST relation `x0 - B·k` of `S`. -/
def bZeroSpRelation (c : BZeroSpChart) : HypAmbient :=
  aeval (bZeroSpSubst c) (bZeroQuadSubstRelations (bZeroIncidenceRelations .sparse) 0)

/-- The chart relation is literally `x0 - B(x0, b, c, d)·a` in the chart variables. -/
theorem bZeroSpRelation_eq (c : BZeroSpChart) :
    bZeroSpRelation c = X 0 - spB (X 0) (bZeroSpSubst c 1) (bZeroSpSubst c 2) (bZeroSpSubst c 3) *
      bZeroSpSubst c 5 := by
  rw [bZeroSpRelation, bZeroSparseSubst_relations.1]
  simp [spB, bZeroSpSubst]

/-- **The eight actual resolution chart algebras** `ℂ[y0,…,y4] ⧸ (F_c)`. -/
abbrev BZeroSpChartRing (c : BZeroSpChart) := HypChartRing (bZeroSpRelation c)

/-- Coordinate `k` of a chart. -/
abbrev spX {c : BZeroSpChart} (k : Fin 5) : BZeroSpChartRing c := Ideal.Quotient.mk _ (X k)

/-- The second relation `k·x1·x2·x3 + s²` maps to zero already in the polynomial ring. -/
theorem bZeroSpSubst_second (c : BZeroSpChart) :
    aeval (bZeroSpSubst c) (bZeroQuadSubstRelations (bZeroIncidenceRelations .sparse) 1) = 0 := by
  rw [bZeroSparseSubst_relations.2]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := bZeroSpSubst_explicit
  cases c <;> simp [h1, h2, h3, h4, h5, h6, h7, h8] <;> ring

/-- **The actual chart maps** `S → U_c` (`x_k ↦ bZeroSpSubst c k`). -/
def bZeroSpFromSubst (c : BZeroSpChart) : BZeroSparseSubstRing →ₐ[ℂ] BZeroSpChartRing c :=
  chartQuotLift _ (fun k => Ideal.Quotient.mk _ (bZeroSpSubst c k)) (by
    intro j
    have hcomp : ∀ p : BZeroIncidenceAmbient,
        aeval (fun k => Ideal.Quotient.mk (Ideal.span {bZeroSpRelation c}) (bZeroSpSubst c k)) p =
          Ideal.Quotient.mk _ (aeval (bZeroSpSubst c) p) := by
      intro p
      have : (aeval (fun k => Ideal.Quotient.mk (Ideal.span {bZeroSpRelation c})
          (bZeroSpSubst c k))) =
          (Ideal.Quotient.mkₐ ℂ (Ideal.span {bZeroSpRelation c})).comp
            (aeval (bZeroSpSubst c)) := by
        apply MvPolynomial.algHom_ext; intro k; simp
      rw [this]; rfl
    rw [hcomp]
    fin_cases j
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    · change Ideal.Quotient.mk _ (aeval (bZeroSpSubst c)
        (bZeroQuadSubstRelations (bZeroIncidenceRelations .sparse) 1)) = 0
      rw [bZeroSpSubst_second, map_zero])

theorem bZeroSpFromSubst_X (c : BZeroSpChart) (k : Fin 6) :
    bZeroSpFromSubst c (chartX k) = Ideal.Quotient.mk _ (bZeroSpSubst c k) := by
  rw [show bZeroSpFromSubst c (chartX k) =
    aeval (fun k => Ideal.Quotient.mk (Ideal.span {bZeroSpRelation c}) (bZeroSpSubst c k)) (X k)
      from rfl, aeval_X]

theorem bZeroSpFromSubst_mk (c : BZeroSpChart) (q : BZeroIncidenceAmbient) :
    bZeroSpFromSubst c (Ideal.Quotient.mk _ q) =
      Ideal.Quotient.mk _ (aeval (bZeroSpSubst c) q) := by
  have : (bZeroSpFromSubst c).comp (Ideal.Quotient.mkₐ ℂ _) =
      (Ideal.Quotient.mkₐ ℂ (Ideal.span {bZeroSpRelation c})).comp (aeval (bZeroSpSubst c)) := by
    apply MvPolynomial.algHom_ext; intro k
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mkₐ_eq_mk,
      aeval_X]
    exact bZeroSpFromSubst_X c k
  exact congrArg (fun f => f q) this

/-- **The actual chart maps from the SAME sparse quadratic chart** `T → U_c`. -/
def bZeroSpFromQuad (c : BZeroSpChart) : BZeroSparseQuadRing →ₐ[ℂ] BZeroSpChartRing c :=
  (bZeroSpFromSubst c).comp bZeroSparseSubstEquiv.toAlgHom

/-- The new parameter `s` (the adjoined root) on each chart is `y1 y2 y3 y4`. -/
theorem bZeroSpFromQuad_root (c : BZeroSpChart) :
    bZeroSpFromQuad c (AdjoinRoot.root _) = spX 1 * spX 2 * spX 3 * spX 4 := by
  simp only [bZeroSpFromQuad, AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe]
  erw [show bZeroSparseSubstEquiv (AdjoinRoot.root _) = chartX 4 from
    bZeroQuadSubstEquiv_root _, bZeroSpFromSubst_X]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := bZeroSpSubst_explicit
  cases c <;> simp [h1, h2, h3, h4, h5, h6, h7, h8]

/-- The original coordinates of the raw sparse chart (`AdjoinRoot.of`) on each chart: every
original coordinate `x_k` (`k ≠ 4`) goes to `bZeroSpSubst c k`, and the ORIGINAL `t` to `s²`. -/
theorem bZeroSpFromQuad_of (c : BZeroSpChart) (k : Fin 6) :
    bZeroSpFromQuad c (AdjoinRoot.of _ (chartX k)) =
      Ideal.Quotient.mk _ (if k = 4 then bZeroSpSubst c 4 ^ 2 else bZeroSpSubst c k) := by
  simp only [bZeroSpFromQuad, AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe]
  erw [show bZeroSparseSubstEquiv (AdjoinRoot.of _ (chartX k)) =
    Ideal.Quotient.mk _ (BZeroSaturationTask.substVar 4 (X 4 ^ 2) (X k)) from
      bZeroQuadSubstEquiv_of _ (X k), bZeroSpFromSubst_mk]
  by_cases hk : k = 4
  · subst hk; simp [BZeroSaturationTask.substVar]
  · simp [BZeroSaturationTask.substVar, hk]

/-! ## Explicit chart relations and non-degeneracy certificates -/

/-- `x0 - B(x0, b, c, d)·a`. -/
def spRel (a b c d : HypAmbient) : HypAmbient := X 0 - spB (X 0) b c d * a

theorem bZeroSpRelation_explicit :
    bZeroSpRelation .cA = spRel (X 1 ^ 2 * X 2 * X 3 * X 4) (X 2) (X 3) (-X 4) ∧
    bZeroSpRelation .cB = spRel (X 2) (X 1 ^ 2 * X 2 * X 3 * X 4) (X 3) (-X 4) ∧
    bZeroSpRelation .cC = spRel (X 2) (X 3) (X 1 ^ 2 * X 2 * X 3 * X 4) (-X 4) ∧
    bZeroSpRelation .cD = spRel (X 2) (X 3) (X 4) (-(X 1 ^ 2 * X 2 * X 3 * X 4)) ∧
    bZeroSpRelation .m1 = spRel (X 1 * X 3 * X 4) (X 1) (X 2 * X 3) (-(X 2 * X 4)) ∧
    bZeroSpRelation .m2 = spRel (X 1 * X 3) (X 1 * X 4) (X 2) (-(X 2 * X 3 * X 4)) ∧
    bZeroSpRelation .m3 = spRel (X 1) (X 1 * X 3 * X 4) (X 2 * X 4) (-(X 2 * X 3)) ∧
    bZeroSpRelation .m4 = spRel (X 1 * X 4) (X 1 * X 3) (X 2 * X 3 * X 4) (-X 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := bZeroSpSubst_explicit
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [bZeroSpRelation_eq] <;> simp [spRel, h1, h2, h3, h4, h5, h6, h7, h8]

/-- The weight vector of the one-parameter subgroup scaling `a` by `λ²` and fixing `b, c, d`
(coordinates of the ray `A` in the chart basis). -/
def spWeight : BZeroSpChart → Fin 4 → ℤ
  | .cA => ![1, 0, 0, 0]
  | .cB => ![-1, 2, 0, 0]
  | .cC => ![-1, 2, 0, 0]
  | .cD => ![-1, 2, 0, 0]
  | .m1 => ![0, -1, 1, 1]
  | .m2 => ![1, 0, 1, -1]
  | .m3 => ![2, 1, -1, -1]
  | .m4 => ![1, 0, -1, 1]

/-- The certificate multiplier `G/2 = 2 x0² a (b⁴c⁴ + d⁴)`. -/
def spCertG (a b c d : HypAmbient) : HypAmbient := 2 * X 0 ^ 2 * a * (b ^ 4 * c ^ 4 + d ^ 4)

/-- The general shape of the non-degeneracy certificate:
`1 = ∂₀F - (G/2) Σ wₗ yₗ∂ₗF + G F` with `G = 4 x0² a (b⁴c⁴ + d⁴)`. -/
def SpCert (F a b c d : HypAmbient) (w : Fin 4 → ℤ) : Prop :=
  (1 : HypAmbient) = 1 * pderiv 0 F + (-(spCertG a b c d) * (w 0 : HypAmbient)) * (X 1 * pderiv 1 F) +
    (-(spCertG a b c d) * (w 1 : HypAmbient)) * (X 2 * pderiv 2 F) +
    (-(spCertG a b c d) * (w 2 : HypAmbient)) * (X 3 * pderiv 3 F) +
    (-(spCertG a b c d) * (w 3 : HypAmbient)) * (X 4 * pderiv 4 F) +
    (2 * spCertG a b c d) * F

theorem spLogNondeg_of_spCert {F a b c d : HypAmbient} {w : Fin 4 → ℤ} (h : SpCert F a b c d w) :
    SpLogNondeg F :=
  spLogNondeg_of_certificate F _ _ _ _ _ _ h

macro "sp_cert_tac" : tactic =>
  `(tactic| (simp only [SpCert, spCertG, spRel, spB, spWeight, map_add, map_sub, map_neg,
      map_mul, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Derivation.map_one_eq_zero,
      smul_eq_mul, nsmul_eq_mul, Pi.single_apply]; simp; ring))

theorem bZeroSp_cert_cA : SpCert (bZeroSpRelation .cA) (X 1 ^ 2 * X 2 * X 3 * X 4) (X 2) (X 3)
    (-X 4) (spWeight .cA) := by rw [bZeroSpRelation_explicit.1]; sp_cert_tac

theorem bZeroSp_cert_cB : SpCert (bZeroSpRelation .cB) (X 2) (X 1 ^ 2 * X 2 * X 3 * X 4) (X 3)
    (-X 4) (spWeight .cB) := by rw [bZeroSpRelation_explicit.2.1]; sp_cert_tac

theorem bZeroSp_cert_cC : SpCert (bZeroSpRelation .cC) (X 2) (X 3) (X 1 ^ 2 * X 2 * X 3 * X 4)
    (-X 4) (spWeight .cC) := by rw [bZeroSpRelation_explicit.2.2.1]; sp_cert_tac

theorem bZeroSp_cert_cD : SpCert (bZeroSpRelation .cD) (X 2) (X 3) (X 4)
    (-(X 1 ^ 2 * X 2 * X 3 * X 4)) (spWeight .cD) := by
  rw [bZeroSpRelation_explicit.2.2.2.1]; sp_cert_tac

theorem bZeroSp_cert_m1 : SpCert (bZeroSpRelation .m1) (X 1 * X 3 * X 4) (X 1) (X 2 * X 3)
    (-(X 2 * X 4)) (spWeight .m1) := by rw [bZeroSpRelation_explicit.2.2.2.2.1]; sp_cert_tac

theorem bZeroSp_cert_m2 : SpCert (bZeroSpRelation .m2) (X 1 * X 3) (X 1 * X 4) (X 2)
    (-(X 2 * X 3 * X 4)) (spWeight .m2) := by
  rw [bZeroSpRelation_explicit.2.2.2.2.2.1]; sp_cert_tac

theorem bZeroSp_cert_m3 : SpCert (bZeroSpRelation .m3) (X 1) (X 1 * X 3 * X 4) (X 2 * X 4)
    (-(X 2 * X 3)) (spWeight .m3) := by
  rw [bZeroSpRelation_explicit.2.2.2.2.2.2.1]; sp_cert_tac

theorem bZeroSp_cert_m4 : SpCert (bZeroSpRelation .m4) (X 1 * X 4) (X 1 * X 3) (X 2 * X 3 * X 4)
    (-X 2) (spWeight .m4) := by
  rw [bZeroSpRelation_explicit.2.2.2.2.2.2.2]; sp_cert_tac

/-- **Logarithmic non-degeneracy of every ACTUAL sparse chart hypersurface** (at every point,
including the deepest locus; no `F(0) = 1` is used). -/
theorem bZeroSp_logNondeg (c : BZeroSpChart) : SpLogNondeg (bZeroSpRelation c) := by
  cases c
  · exact spLogNondeg_of_spCert bZeroSp_cert_cA
  · exact spLogNondeg_of_spCert bZeroSp_cert_cB
  · exact spLogNondeg_of_spCert bZeroSp_cert_cC
  · exact spLogNondeg_of_spCert bZeroSp_cert_cD
  · exact spLogNondeg_of_spCert bZeroSp_cert_m1
  · exact spLogNondeg_of_spCert bZeroSp_cert_m2
  · exact spLogNondeg_of_spCert bZeroSp_cert_m3
  · exact spLogNondeg_of_spCert bZeroSp_cert_m4

/-- **Transversal derivative**: `constantCoeff (∂F_c/∂x0) = 1` (the chart relation is NOT
`F(0) = 1`: in fact `F_c(0) = 0`, see `bZeroSpRelation_constantCoeff`). -/
theorem bZeroSpRelation_pderiv_constantCoeff (c : BZeroSpChart) :
    constantCoeff (pderiv 0 (bZeroSpRelation c)) = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := bZeroSpRelation_explicit
  cases c <;>
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, spRel, spB, map_add, map_sub, map_neg, map_mul,
      Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Derivation.map_one_eq_zero,
      smul_eq_mul, nsmul_eq_mul, Pi.single_apply] <;> simp

/-- The chart relation VANISHES at the origin: `F_c(0) = 0` (so the hypothesis `F(0) = 1` of the
second-slope library is genuinely unavailable here). -/
theorem bZeroSpRelation_constantCoeff (c : BZeroSpChart) :
    constantCoeff (bZeroSpRelation c) = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := bZeroSpRelation_explicit
  cases c <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, spRel, spB]

/-- **Each of the eight resolution charts is smooth over `ℂ`.** -/
theorem bZeroSpChart_smooth (c : BZeroSpChart) : Algebra.Smooth ℂ (BZeroSpChartRing c) :=
  spChart_smooth _ (bZeroSp_logNondeg c)

/-! ## The deepest locus `a = b = c = d = s = 0` -/

/-- On the deepest locus of `S` the literal first relation forces `x0 = 0` and `B = 1`: for any
`ℂ`-algebra map `ρ : S → R` killing `k, x1, x2, x3, s`, we get `ρ(x0) = 0` and `ρ(B) = 1`. -/
theorem bZeroSparse_deepest_locus {R : Type} [CommRing R] [Algebra ℂ R]
    (ρ : BZeroSparseSubstRing →ₐ[ℂ] R) (hk : ρ (chartX 5) = 0) (h1 : ρ (chartX 1) = 0)
    (h2 : ρ (chartX 2) = 0) (h3 : ρ (chartX 3) = 0) :
    ρ (chartX 0) = 0 ∧
      aeval (fun k => ρ (chartX k))
        (X 3 ^ 2 + X 0 ^ 4 * X 1 ^ 4 * X 2 ^ 4 + X 1 ^ 4 + 1 + X 2 ^ 4 + X 0 ^ 4 * X 3 ^ 4 :
          BZeroIncidenceAmbient) = 1 := by
  have hrel := chart_relation_apply ρ 0
  rw [bZeroSparseSubst_relations.1] at hrel
  simp only [map_sub, map_add, map_mul, map_pow, map_one, aeval_X] at hrel
  rw [hk, mul_zero, sub_zero] at hrel
  refine ⟨hrel, ?_⟩
  simp only [map_add, map_mul, map_pow, map_one, aeval_X, hrel, h1, h2, h3]
  ring

/-- The deepest point `x0 = x1 = x2 = x3 = s = k = 0` IS a point of `S` (it is not empty). -/
def bZeroSparseDeepestPoint : BZeroSparseSubstRing →ₐ[ℂ] ℂ :=
  chartQuotLift _ (fun _ => 0) (by
    intro j
    fin_cases j
    · change aeval (fun _ => (0 : ℂ)) (bZeroQuadSubstRelations (bZeroIncidenceRelations .sparse) 0)
        = 0
      rw [bZeroSparseSubst_relations.1]; simp
    · change aeval (fun _ => (0 : ℂ)) (bZeroQuadSubstRelations (bZeroIncidenceRelations .sparse) 1)
        = 0
      rw [bZeroSparseSubst_relations.2]; simp)

/-- The origin of a chart: all chart coordinates `0`. -/
def bZeroSpOrigin (c : BZeroSpChart) : BZeroSpChartRing c →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ _ (aeval fun _ => (0 : ℂ)) (by
    intro a ha
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    have : aeval (fun _ => (0 : ℂ)) (bZeroSpRelation c) = 0 := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := bZeroSpRelation_explicit
      cases c <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, spRel, spB]
    rw [map_mul, this, mul_zero])

/-- **The deepest point lies on EVERY chart**: it is the image of the chart origin. -/
theorem bZeroSpOrigin_over_deepest (c : BZeroSpChart) :
    (bZeroSpOrigin c).comp (bZeroSpFromSubst c) = bZeroSparseDeepestPoint := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  rw [show Ideal.Quotient.mk _ (X k) = (chartX k : BZeroSparseSubstRing) from rfl,
    bZeroSpFromSubst_X]
  change aeval (fun _ => (0 : ℂ)) (bZeroSpSubst c k) = aeval (fun _ => (0 : ℂ)) (X k)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := bZeroSpSubst_explicit
  cases c <;> fin_cases k <;> simp [h1, h2, h3, h4, h5, h6, h7, h8]

end
end E11Paper1
