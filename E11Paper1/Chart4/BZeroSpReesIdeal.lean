module

public import E11Paper1.ReesKGlueComparison
public import E11Paper1.Chart4.BZeroSparseResolutionBlowup

@[expose] public section

/-!
# S-SPARSE-GEOMETRIC-REFINEMENT, part 2 (SG1): the monomial ideal and its certified fan

Fixed source `S = BZeroSparseSubstRing = ℂ[x0,x1,x2,x3,s,k] ⧸ (x0 - B·k, k x1 x2 x3 + s²)` with
the EXACT existing `B`.  Write `a = k`, `b = x1`, `c = x2`, `d = -x3` (so `a b c d = s²` in `S`).

**The ideal.**  For each of the eight FIXED cones `σ ∈ BZeroSpChart` we take the monomial
`f_σ = a^α b^β c^γ d^δ s^ε` with exponents `spFExp σ` (table below) and put
`I = (f_σ : σ) ⊆ S` (`bZeroSpReesIdeal`, a monomial ideal of `S`):

| `σ` | `cA` | `cB` | `cC` | `cD` | `m1` | `m2` | `m3` | `m4` |
|---|---|---|---|---|---|---|---|---|
| `f_σ` | `b c d s³` | `a³c²d²s` | `a²b d²s²` | `a²b c²s²` | `a b c d s²` | `a²b c²d s` | `a³b c²d²` | `a²b c d²s` |

`f_σ` is the vertex monomial of the support function
`φ = min(a,s) + min(b,s) + min(c,s) + min(d,s) + min(ad,s) + min(ac,s)` on cone `σ`: the four
corner walls come from `(a,s),(b,s),(c,s),(d,s)` and the two octahedral walls through the diagonal
`AB–CD` from `(ad,s)` and `(ac,s)` (all with lattice jump one).

**The certified fan** (all by `decide` on the FIXED data `spRayVec`, `spChartRay`, `spDual`):

* `spM σ` is the character of `f_σ`;
* `bZeroSpRees_convex`: `⟨m_τ - m_σ, ρ⟩ ≥ 0` for every ray `ρ` of `σ` and every `τ`;
* `bZeroSpRees_strict`: `⟨m_τ - m_σ, ρ⟩ = 0` iff `ρ` is also a ray of `τ` (exactly the overlap
  sets `spOut σ τ` of the existing gluing): the domains of linearity of `φ` are EXACTLY the eight
  fixed cones, i.e. the diagonal `AB–CD` triangulation, not another one;
* `bZeroSpRees_generation`: every dual basis vector `spDual σ l` is either the character of a
  coordinate `a, b, c, d` of `S` or a difference `m_τ - m_σ` (a slope `f_τ / f_σ`).

The actual model is mathlib's `Proj` of the graded Rees algebra (`BZeroSpReesBlowup`).
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## The monomials and the ideal -/

/-- The toric coordinates `(a, b, c, d, s) = (k, x1, x2, -x3, s)` of `S`. -/
def spRGen : Fin 5 → BZeroSparseSubstRing := ![spSk, spS1, spS2, -spS3, spSs]

/-- Their characters `m_a, m_b, m_c, m_d, m_s`. -/
def spRChar : Fin 5 → (Fin 4 → ℤ) := ![spCharA, spCharB, spCharC, spCharD, spCharS]

/-- The exponents `(α, β, γ, δ, ε)` of the vertex monomial `f_σ`. -/
def spFExp : BZeroSpChart → Fin 5 → ℕ
  | .cA => ![0, 1, 1, 1, 3]
  | .cB => ![3, 0, 2, 2, 1]
  | .cC => ![2, 1, 0, 2, 2]
  | .cD => ![2, 1, 2, 0, 2]
  | .m1 => ![1, 1, 1, 1, 2]
  | .m2 => ![2, 1, 2, 1, 1]
  | .m3 => ![3, 1, 2, 2, 0]
  | .m4 => ![2, 1, 1, 2, 1]

/-- **The eight vertex monomials** `f_σ = a^α b^β c^γ d^δ s^ε ∈ S`. -/
def bZeroSpReesGen (σ : BZeroSpChart) : BZeroSparseSubstRing :=
  ∏ t, spRGen t ^ spFExp σ t

/-- **The monomial ideal** `I = (f_σ : σ) ⊆ S`. -/
abbrev bZeroSpReesIdeal : Ideal BZeroSparseSubstRing := famIdeal bZeroSpReesGen

/-- **The independent geometric model**: mathlib's actual `Proj` of the graded Rees algebra
`⊕ₙ Iⁿ` of the monomial ideal `I` (the blow-up of `Spec S` along `I`). -/
abbrev BZeroSpReesBlowup : Scheme := ReesBlowup bZeroSpReesIdeal

/-- The canonical map of the model to `Spec S`. -/
abbrev bZeroSpReesMap : BZeroSpReesBlowup ⟶ Spec (CommRingCat.of BZeroSparseSubstRing) :=
  reesBlowupMap bZeroSpReesIdeal

/-- The explicit monomials. -/
theorem bZeroSpReesGen_explicit :
    bZeroSpReesGen .cA = spS1 * spS2 * (-spS3) * spSs ^ 3 ∧
    bZeroSpReesGen .cB = spSk ^ 3 * spS2 ^ 2 * (-spS3) ^ 2 * spSs ∧
    bZeroSpReesGen .cC = spSk ^ 2 * spS1 * (-spS3) ^ 2 * spSs ^ 2 ∧
    bZeroSpReesGen .cD = spSk ^ 2 * spS1 * spS2 ^ 2 * spSs ^ 2 ∧
    bZeroSpReesGen .m1 = spSk * spS1 * spS2 * (-spS3) * spSs ^ 2 ∧
    bZeroSpReesGen .m2 = spSk ^ 2 * spS1 * spS2 ^ 2 * (-spS3) * spSs ∧
    bZeroSpReesGen .m3 = spSk ^ 3 * spS1 * spS2 ^ 2 * (-spS3) ^ 2 ∧
    bZeroSpReesGen .m4 = spSk ^ 2 * spS1 * spS2 * (-spS3) ^ 2 * spSs := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [bZeroSpReesGen, spFExp, spRGen, Fin.prod_univ_five]

/-! ## The characters and the certified fan -/

/-- The character `m_σ = Σ_t (spFExp σ t) • m_t` of `f_σ`. -/
def spM (σ : BZeroSpChart) : Fin 4 → ℤ := ∑ t, (spFExp σ t : ℤ) • spRChar t

/-- The characters explicitly. -/
def spMv : BZeroSpChart → Fin 4 → ℤ
  | .cA => ![4, 4, 4, 3]
  | .cB => ![4, 6, 6, 7]
  | .cC => ![5, 4, 6, 6]
  | .cD => ![5, 6, 4, 6]
  | .m1 => ![4, 4, 4, 4]
  | .m2 => ![4, 5, 4, 5]
  | .m3 => ![4, 5, 5, 6]
  | .m4 => ![4, 4, 5, 5]

theorem spM_eq (σ : BZeroSpChart) : spM σ = spMv σ := by
  funext i
  cases σ <;> fin_cases i <;> decide

/-- The pairing values `⟨m_τ - m_σ, ρ_l⟩` on the rays of `σ`. -/
def spRPair (σ τ : BZeroSpChart) (l : Fin 4) : ℤ :=
  spPair (spMv τ - spMv σ) (spRayVec (spChartRay σ l))

/-- **Convexity / strictness certificate**: on the rays of `σ`, `⟨m_τ - m_σ, ρ⟩` is `0` exactly on
the rays shared with `τ` and lies in `[1, 4]` on the others. -/
theorem bZeroSpRees_cert (σ τ : BZeroSpChart) (l : Fin 4) :
    (l ∈ spOut σ τ → 1 ≤ spRPair σ τ l ∧ spRPair σ τ l ≤ 4) ∧
      (l ∉ spOut σ τ → spRPair σ τ l = 0) := by
  cases σ <;> cases τ <;> fin_cases l <;> decide

/-- **Convexity**: `⟨m_τ - m_σ, ρ⟩ ≥ 0` for every ray `ρ` of `σ`. -/
theorem bZeroSpRees_convex (σ τ : BZeroSpChart) (l : Fin 4) :
    0 ≤ spPair (spM τ - spM σ) (spRayVec (spChartRay σ l)) := by
  rw [spM_eq, spM_eq]
  by_cases h : l ∈ spOut σ τ
  · exact le_trans (by norm_num) ((bZeroSpRees_cert σ τ l).1 h).1
  · exact ((bZeroSpRees_cert σ τ l).2 h).ge

/-- **Strictness**: `⟨m_τ - m_σ, ρ⟩ = 0` iff the ray `ρ` of `σ` is also a ray of `τ`; so the
domains of linearity of the support function are exactly the eight fixed cones. -/
theorem bZeroSpRees_strict (σ τ : BZeroSpChart) (l : Fin 4) :
    spPair (spM τ - spM σ) (spRayVec (spChartRay σ l)) = 0 ↔
      ∃ l', spChartRay τ l' = spChartRay σ l := by
  rw [spM_eq, spM_eq]
  have hout : l ∈ spOut σ τ ↔ ∀ l', spChartRay τ l' ≠ spChartRay σ l := by
    simp [spOut]
  constructor
  · intro h0
    by_contra hne
    push_neg at hne
    have := ((bZeroSpRees_cert σ τ l).1 (hout.2 hne)).1
    change 1 ≤ spPair (spMv τ - spMv σ) _ at this
    omega
  · rintro ⟨l', hl'⟩
    exact (bZeroSpRees_cert σ τ l).2 (fun h => hout.1 h l' hl')

/-- **Generation certificate**: every dual basis vector of every chart is the character of one of
`a, b, c, d` or a difference `m_τ - m_σ`. -/
theorem bZeroSpRees_generation (σ : BZeroSpChart) (l : Fin 4) :
    (∃ τ, spDual σ l = spMv τ - spMv σ) ∨ ∃ t : Fin 4, spDual σ l = spRChar t.castSucc := by
  cases σ <;> fin_cases l <;> decide

/-! ## The images in the torus ring `K` -/

theorem spRGen_image (t : Fin 5) :
    algebraMap BZeroSparseSubstRing BZeroSpTorusRing (spRGen t) = spChi (spRChar t) := by
  fin_cases t
  · exact spChi_charA.symm
  · exact spChi_charB.symm
  · exact spChi_charC.symm
  · show algebraMap _ _ (-spS3) = (spChi spCharD : BZeroSpTorusRing)
    rw [map_neg, spChi_charD]
  · exact spChi_charS.symm

/-- **The image of `f_σ` in `K` is the character `χ^{m_σ}`** (a unit). -/
theorem bZeroSpReesGen_image (σ : BZeroSpChart) :
    algebraMap BZeroSparseSubstRing BZeroSpTorusRing (bZeroSpReesGen σ) = spChi (spM σ) := by
  rw [bZeroSpReesGen, map_prod, spM, spChi_sum, Units.coe_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [map_pow, spRGen_image, spChi_zsmul, zpow_natCast, Units.val_pow_eq_pow_val]

theorem bZeroSpReesGen_unit (σ : BZeroSpChart) :
    IsUnit (algebraMap BZeroSparseSubstRing BZeroSpTorusRing (bZeroSpReesGen σ)) := by
  rw [bZeroSpReesGen_image]; exact Units.isUnit _

/-! ## The kernel condition -/

theorem spRees_dvd_aux {A : Type} [CommRing A] (a b c d s : A) (h : s ^ 2 = a * b * c * d)
    (α β γ δ ε : ℕ) (hα : 1 ≤ 2 * α + ε) (hβ : 1 ≤ 2 * β + ε) (hγ : 1 ≤ 2 * γ + ε)
    (hδ : 1 ≤ 2 * δ + ε) :
    a * b * c * s ∣ (a ^ α * b ^ β * c ^ γ * d ^ δ * s ^ ε) ^ 4 := by
  obtain ⟨P, hP⟩ : ∃ P, 4 * α + 2 * ε = P + 2 := ⟨4 * α + 2 * ε - 2, by omega⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, 4 * β + 2 * ε = Q + 2 := ⟨4 * β + 2 * ε - 2, by omega⟩
  obtain ⟨R, hR⟩ : ∃ R, 4 * γ + 2 * ε = R + 2 := ⟨4 * γ + 2 * ε - 2, by omega⟩
  obtain ⟨T, hT⟩ : ∃ T, 4 * δ + 2 * ε = T + 2 := ⟨4 * δ + 2 * ε - 2, by omega⟩
  refine ⟨s * a ^ P * b ^ Q * c ^ R * d ^ (T + 1), ?_⟩
  calc (a ^ α * b ^ β * c ^ γ * d ^ δ * s ^ ε) ^ 4
      = a ^ (4 * α) * b ^ (4 * β) * c ^ (4 * γ) * d ^ (4 * δ) * (s ^ 2) ^ (2 * ε) := by ring
    _ = a ^ (4 * α + 2 * ε) * b ^ (4 * β + 2 * ε) * c ^ (4 * γ + 2 * ε) *
          d ^ (4 * δ + 2 * ε) := by rw [h]; ring
    _ = a ^ (P + 2) * b ^ (Q + 2) * c ^ (R + 2) * d ^ (T + 2) := by rw [hP, hQ, hR, hT]
    _ = (a * b * c * d) * (a ^ (P + 1) * b ^ (Q + 1) * c ^ (R + 1) * d ^ (T + 1)) := by ring
    _ = s ^ 2 * (a ^ (P + 1) * b ^ (Q + 1) * c ^ (R + 1) * d ^ (T + 1)) := by rw [h]
    _ = a * b * c * s * (s * a ^ P * b ^ Q * c ^ R * d ^ (T + 1)) := by ring

/-- `s² = a b c d` in `S` (with `d = -x3`): the second relation of `S`. -/
theorem spRees_s_sq : spSs ^ 2 = spSk * spS1 * spS2 * (-spS3) := by
  have h := spS_rel2
  linear_combination h

/-- `k x1 x2 s ∣ f_σ⁴` in `S`. -/
theorem spTorusElt_dvd_gen (σ : BZeroSpChart) : spTorusElt ∣ bZeroSpReesGen σ ^ 4 := by
  have key := fun α β γ δ ε (h1 : 1 ≤ 2 * α + ε) (h2 : 1 ≤ 2 * β + ε) (h3 : 1 ≤ 2 * γ + ε)
      (h4 : 1 ≤ 2 * δ + ε) =>
    spRees_dvd_aux spSk spS1 spS2 (-spS3) spSs spRees_s_sq α β γ δ ε h1 h2 h3 h4
  have he : bZeroSpReesGen σ = spSk ^ spFExp σ 0 * spS1 ^ spFExp σ 1 * spS2 ^ spFExp σ 2 *
      (-spS3) ^ spFExp σ 3 * spSs ^ spFExp σ 4 := by
    simp [bZeroSpReesGen, spRGen, Fin.prod_univ_five]
  rw [he, show spTorusElt = spSk * spS1 * spS2 * spSs from rfl]
  apply key <;> cases σ <;> decide

/-- **Kernel condition**: every element of `S` dying in `K` is killed by a power of every `f_σ`. -/
theorem bZeroSpRees_ker (x : BZeroSparseSubstRing)
    (hx : algebraMap BZeroSparseSubstRing BZeroSpTorusRing x = 0) (σ : BZeroSpChart) :
    ∃ m : ℕ, bZeroSpReesGen σ ^ m * x = 0 := by
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers spTorusElt) _ x).1 hx
  obtain ⟨w, hw⟩ := spTorusElt_dvd_gen σ
  refine ⟨4 * n, ?_⟩
  change spTorusElt ^ n * x = 0 at hn
  rw [pow_mul, hw, mul_pow, mul_comm (spTorusElt ^ n), mul_assoc, hn, mul_zero]

end
end E11Paper1.Chart4
