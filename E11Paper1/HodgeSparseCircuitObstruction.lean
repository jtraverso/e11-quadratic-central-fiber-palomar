module

public import E11Paper1.HodgeSparseAnticanonical

@[expose] public section

namespace E11Paper1

/-!
# The exceptional circuit obstruction

This file isolates the algebraic contradiction used on the unique
five-vertex facet.  It does not assert that a singular torus point supplies
the two hypotheses below; those geometric transport lemmas remain separate.
-/

/-- For an affinely independent real exponent family, the complex augmented
moment equations have only the zero coefficient vector.  Separating real and
imaginary parts reduces the assertion to the defining affine-independence
criterion over `ℝ`. -/
theorem affineIndependent_complexCritical_coefficients_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → GlobalRealPoint) (z : ι → ℂ)
    (hindependent : AffineIndependent ℝ p)
    (hsum : ∑ i : ι, z i = 0)
    (hmoments : ∀ j : Fin 4,
      ∑ i : ι, (p i j : ℂ) * z i = 0) :
    ∀ i : ι, z i = 0 := by
  rw [affineIndependent_iff] at hindependent
  have hreSum : ∑ i : ι, (z i).re = 0 := by
    have h := congrArg Complex.re hsum
    simpa using h
  have himSum : ∑ i : ι, (z i).im = 0 := by
    have h := congrArg Complex.im hsum
    simpa using h
  have hreMoments :
      ∑ i : ι, (z i).re • p i = 0 := by
    funext j
    have h := congrArg Complex.re (hmoments j)
    simpa [Complex.mul_re, mul_comm] using h
  have himMoments :
      ∑ i : ι, (z i).im • p i = 0 := by
    funext j
    have h := congrArg Complex.im (hmoments j)
    simpa [Complex.mul_im, mul_comm] using h
  intro i
  apply Complex.ext
  · exact hindependent Finset.univ (fun k => (z k).re)
      hreSum hreMoments i (Finset.mem_univ i)
  · exact hindependent Finset.univ (fun k => (z k).im)
      himSum himMoments i (Finset.mem_univ i)

/-- The augmented complex critical equations on a finite real support. -/
def ComplexCriticalValuesOnSupport
    (s : Finset GlobalRealPoint) (z : s → ℂ) : Prop :=
  (∑ i : s, z i = 0) ∧
  ∀ j : Fin 4, ∑ i : s, ((i : GlobalRealPoint) j : ℂ) * z i = 0

/-- A nonempty affinely independent support has no critical coefficient
vector whose entries are all nonzero. -/
theorem affineIndependent_noComplexCriticalNonzeroValues
    (s : Finset GlobalRealPoint)
    (hindependent : AffineIndependent ℝ
      ((↑) : s → GlobalRealPoint))
    (hne : s.Nonempty) (z : s → ℂ)
    (hz : ∀ i : s, z i ≠ 0) :
    ¬ ComplexCriticalValuesOnSupport s z := by
  rintro ⟨hsum, hmoments⟩
  have hzero := affineIndependent_complexCritical_coefficients_zero
    ((↑) : s → GlobalRealPoint) z hindependent hsum hmoments
  rcases hne with ⟨p, hp⟩
  exact hz ⟨p, hp⟩ (hzero ⟨p, hp⟩)

/-- Every nonempty support contained in an ordinary tetrahedral facet has no
critical nonzero value vector.  This includes all of its proper subfaces. -/
theorem e11SparseOrdinarySubface_noCriticalNonzeroValues
    (v : GlobalVertex) (hv : v ≠ 3)
    (s : Finset GlobalRealPoint)
    (hsubset : s ⊆ deltaRealFacetVertexFinset v)
    (hne : s.Nonempty) (z : s → ℂ)
    (hz : ∀ i : s, z i ≠ 0) :
    ¬ ComplexCriticalValuesOnSupport s z := by
  apply affineIndependent_noComplexCriticalNonzeroValues s
    ((e11SparseDeltaFacetSupport_affineIndependent v hv).mono hsubset)
    hne z hz

/-- The five nonzero monomial values are proportional to the exceptional
circuit `(2, 1, -1, -1, -1)` in internal vertex order. -/
def E11ExceptionalCircuitProportional
    (z : DeltaVertex → ℂ) (lambda : ℂ) : Prop :=
  z 0 = 2 * lambda ∧
  z 1 = lambda ∧
  z 2 = -lambda ∧
  z 4 = -lambda ∧
  z 5 = -lambda

/-- The multiplicative character relation attached to the exceptional
integral affine circuit. -/
def E11ExceptionalMultiplicativeRelation
    (z : DeltaVertex → ℂ) : Prop :=
  (z 0) ^ (2 : ℕ) * z 1 * (z 2)⁻¹ * (z 4)⁻¹ * (z 5)⁻¹ = 1

/-- A point of the dense four-dimensional complex torus. -/
abbrev E11ComplexTorusPoint := Fin 4 → ℂˣ

/-- Evaluation of a lattice character at a point of the complex torus. -/
noncomputable def e11EvaluateCharacter
    (x : E11ComplexTorusPoint) (m : GlobalLatticePoint) : ℂˣ :=
  ∏ i : Fin 4, x i ^ m i

/-- The six character values of the sparse section at a torus point. -/
noncomputable def e11SparseCharacterValues
    (x : E11ComplexTorusPoint) : DeltaVertex → ℂ :=
  fun v => (e11EvaluateCharacter x (deltaVertexCoord v) : ℂ)

/-- Vanishing of the exceptional face polynomial and of its four logarithmic
derivatives, written in the certified internal vertex order.  The five rows
are the augmented exponent matrix for vertices `0, 1, 2, 4, 5`. -/
def E11ExceptionalFaceCriticalValues (z : DeltaVertex → ℂ) : Prop :=
  z 0 + z 1 + z 2 + z 4 + z 5 = 0 ∧
  -z 0 + 3 * z 1 - z 2 - z 4 + 3 * z 5 = 0 ∧
  4 * z 2 - 4 * z 5 = 0 ∧
  4 * z 4 - 4 * z 5 = 0 ∧
  -2 * z 1 - 2 * z 2 - 2 * z 4 + 2 * z 5 = 0

/-- Vanishing of the full sparse polynomial and its four logarithmic
derivatives.  These are the five rows of the augmented six-vertex exponent
matrix in internal order. -/
def E11FullSupportCriticalValues (z : DeltaVertex → ℂ) : Prop :=
  z 0 + z 1 + z 2 + z 3 + z 4 + z 5 = 0 ∧
  -z 0 + 3 * z 1 - z 2 - z 3 - z 4 + 3 * z 5 = 0 ∧
  4 * z 2 - 4 * z 5 = 0 ∧
  4 * z 4 - 4 * z 5 = 0 ∧
  -2 * z 1 - 2 * z 2 + 2 * z 3 - 2 * z 4 + 2 * z 5 = 0

/-- Proportionality to the full-support circuit
`(2, 1, -1, 0, -1, -1)`. -/
def E11FullSupportCircuitProportional
    (z : DeltaVertex → ℂ) (lambda : ℂ) : Prop :=
  z 0 = 2 * lambda ∧
  z 1 = lambda ∧
  z 2 = -lambda ∧
  z 3 = 0 ∧
  z 4 = -lambda ∧
  z 5 = -lambda

/-- The kernel of the exceptional augmented exponent matrix is precisely the
line generated by `(2, 1, -1, -1, -1)`. -/
theorem e11ExceptionalFaceCriticalValues_circuitProportional
    (z : DeltaVertex → ℂ)
    (hcritical : E11ExceptionalFaceCriticalValues z) :
    E11ExceptionalCircuitProportional z (z 1) := by
  rcases hcritical with ⟨hsum, _, hy, hz, hw⟩
  have h2 : z 2 = z 5 := by
    linear_combination (1 / 4 : ℂ) * hy
  have h4 : z 4 = z 5 := by
    linear_combination (1 / 4 : ℂ) * hz
  have h5 : z 5 = -z 1 := by
    linear_combination (-1 / 2 : ℂ) * hw +
      (-1 / 4 : ℂ) * hy + (-1 / 4 : ℂ) * hz
  refine ⟨?_, rfl, ?_, ?_, h5⟩
  · rw [h2, h4, h5] at hsum
    linear_combination hsum
  · rw [h2, h5]
  · rw [h4, h5]

/-- The kernel of the full augmented exponent matrix is exactly its recorded
circuit line. -/
theorem e11FullSupportCriticalValues_circuitProportional
    (z : DeltaVertex → ℂ)
    (hcritical : E11FullSupportCriticalValues z) :
    E11FullSupportCircuitProportional z (z 1) := by
  rcases hcritical with ⟨hsum, hx, hy, hz, hw⟩
  have h2 : z 2 = z 5 := by
    linear_combination (1 / 4 : ℂ) * hy
  have h4 : z 4 = z 5 := by
    linear_combination (1 / 4 : ℂ) * hz
  rw [h2, h4] at hsum hx hw
  have h5 : z 5 = -z 1 := by
    linear_combination (1 / 4 : ℂ) * hsum + (1 / 4 : ℂ) * hx
  have h3 : z 3 = 0 := by
    rw [h5] at hw
    linear_combination (1 / 2 : ℂ) * hw
  refine ⟨?_, rfl, ?_, h3, ?_, h5⟩
  · rw [h5, h3] at hsum
    linear_combination hsum
  · rw [h2, h5]
  · rw [h4, h5]

/-- The exceptional circuit relation among exponent vectors produces the
required multiplicative relation at every point of the dense torus. -/
theorem e11SparseCharacterValues_multiplicativeRelation
    (x : E11ComplexTorusPoint) :
    E11ExceptionalMultiplicativeRelation (e11SparseCharacterValues x) := by
  simp [E11ExceptionalMultiplicativeRelation, e11SparseCharacterValues,
    e11EvaluateCharacter, deltaVertexCoord, deltaSupportCoord,
    Fin.prod_univ_succ]
  field_simp

theorem e11SparseCharacterValues_ne_zero
    (x : E11ComplexTorusPoint) (v : DeltaVertex) :
    e11SparseCharacterValues x v ≠ 0 := by
  simp [e11SparseCharacterValues]

/-- No nonzero torus values can simultaneously satisfy the critical-point
proportionality and the multiplicative circuit relation: after cancellation
they would imply `-4 = 1`. -/
theorem e11ExceptionalCircuitObstruction
    (z : DeltaVertex → ℂ)
    (hz : ∀ v : DeltaVertex, v ≠ 3 → z v ≠ 0)
    (lambda : ℂ)
    (hproportional : E11ExceptionalCircuitProportional z lambda)
    (hmultiplicative : E11ExceptionalMultiplicativeRelation z) : False := by
  rcases hproportional with ⟨h0, h1, h2, h4, h5⟩
  have hlambda : lambda ≠ 0 := by
    intro hlambdaZero
    apply hz 1 (by decide)
    rw [h1, hlambdaZero]
  unfold E11ExceptionalMultiplicativeRelation at hmultiplicative
  rw [h0, h1, h2, h4, h5] at hmultiplicative
  field_simp [hlambda] at hmultiplicative
  norm_num at hmultiplicative

/-- Character values of the sparse section at a genuine torus point can never
be proportional to the exceptional circuit. -/
theorem e11SparseCharacterValues_not_circuitProportional
    (x : E11ComplexTorusPoint) (lambda : ℂ) :
    ¬ E11ExceptionalCircuitProportional
      (e11SparseCharacterValues x) lambda := by
  intro hproportional
  exact e11ExceptionalCircuitObstruction
    (e11SparseCharacterValues x)
    (fun v _ => e11SparseCharacterValues_ne_zero x v)
    lambda hproportional
    (e11SparseCharacterValues_multiplicativeRelation x)

/-- The exceptional face polynomial has no critical zero on the dense complex
torus. -/
theorem e11SparseExceptionalFace_noCriticalTorusPoint
    (x : E11ComplexTorusPoint) :
    ¬ E11ExceptionalFaceCriticalValues (e11SparseCharacterValues x) := by
  intro hcritical
  exact e11SparseCharacterValues_not_circuitProportional x
    (e11SparseCharacterValues x 1)
    (e11ExceptionalFaceCriticalValues_circuitProportional
      (e11SparseCharacterValues x) hcritical)

/-- The complete six-term sparse section has no critical zero on the dense
complex torus: its circuit line has a forced zero coordinate. -/
theorem e11SparseFullSupport_noCriticalTorusPoint
    (x : E11ComplexTorusPoint) :
    ¬ E11FullSupportCriticalValues (e11SparseCharacterValues x) := by
  intro hcritical
  have hproportional :=
    e11FullSupportCriticalValues_circuitProportional
      (e11SparseCharacterValues x) hcritical
  exact e11SparseCharacterValues_ne_zero x 3 hproportional.2.2.2.1

/-- Kernel-checked section data together with the complete algebraic exclusion
of the exceptional circuit proportionality on the dense complex torus. -/
structure E11SparseDeltaRegularityFiniteEvidence : Prop where
  anticanonicalSection : E11SparseAnticanonicalEvidence
  exceptionalCircuitExcluded : ∀
    (x : E11ComplexTorusPoint) (lambda : ℂ),
    ¬ E11ExceptionalCircuitProportional
      (e11SparseCharacterValues x) lambda
  exceptionalFaceNondegenerate : ∀ x : E11ComplexTorusPoint,
    ¬ E11ExceptionalFaceCriticalValues (e11SparseCharacterValues x)
  fullSupportNondegenerate : ∀ x : E11ComplexTorusPoint,
    ¬ E11FullSupportCriticalValues (e11SparseCharacterValues x)
  ordinarySubfacesNondegenerate : ∀
    (v : GlobalVertex) (_hv : v ≠ 3)
    (s : Finset GlobalRealPoint),
    s ⊆ deltaRealFacetVertexFinset v → s.Nonempty →
    ∀ z : s → ℂ, (∀ i : s, z i ≠ 0) →
      ¬ ComplexCriticalValuesOnSupport s z

theorem e11SparseDeltaRegularityFiniteEvidence :
    E11SparseDeltaRegularityFiniteEvidence :=
  { anticanonicalSection := e11SparseAnticanonicalEvidence
    exceptionalCircuitExcluded :=
      e11SparseCharacterValues_not_circuitProportional
    exceptionalFaceNondegenerate :=
      e11SparseExceptionalFace_noCriticalTorusPoint
    fullSupportNondegenerate :=
      e11SparseFullSupport_noCriticalTorusPoint
    ordinarySubfacesNondegenerate :=
      e11SparseOrdinarySubface_noCriticalNonzeroValues }

end E11Paper1
