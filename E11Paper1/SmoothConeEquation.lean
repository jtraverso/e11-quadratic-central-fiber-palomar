module

public import E11Paper1.UnimodularConeSemigroup
public import E11Paper1.QuadraticChartEquations

@[expose] public section

namespace E11Paper1

noncomputable section

/-- The original smooth four-ray cone, in the actual common-parity lattice. -/
def smoothOriginalFourRayCell : SmoothCell := ![0, 1, 2, 3]

abbrev SmoothOriginalFourDualSemigroup :=
  integralDualConeSemigroup (smoothRelativeCellMatrix smoothOriginalFourRayCell)

def smoothOriginalFourHeight : SmoothOriginalFourDualSemigroup :=
  ⟨fun _ => 1, by
    intro j
    fin_cases j <;> norm_num [integralDualConeSemigroup, smoothRelativeCellMatrix,
      smoothOriginalFourRayCell, smoothRelativeRayCoord, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]⟩

/-! ## Explicit description of the original dual cone -/

/-- Membership in the actual dual semigroup of the original cone, written out:
the four pairings `m₀, 2m₁-m₀, 2m₂-m₀, 2m₃-m₀` are nonnegative. -/
theorem smoothOriginalFour_mem_iff (m : Fin 4 → ℤ) :
    m ∈ integralDualConeSemigroup
        (smoothRelativeCellMatrix smoothOriginalFourRayCell) ↔
      0 ≤ m 0 ∧ m 0 ≤ 2 * m 1 ∧ m 0 ≤ 2 * m 2 ∧ m 0 ≤ 2 * m 3 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [smoothRelativeCellMatrix, smoothOriginalFourRayCell,
      smoothRelativeRayCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3
    omega
  · rintro ⟨h0, h1, h2, h3⟩ j
    fin_cases j <;>
      simp [smoothRelativeCellMatrix, smoothOriginalFourRayCell,
        smoothRelativeRayCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
      omega

theorem smoothOriginalFour_bounds (m : SmoothOriginalFourDualSemigroup) :
    0 ≤ m.val 0 ∧ m.val 0 ≤ 2 * m.val 1 ∧ m.val 0 ≤ 2 * m.val 2 ∧
      m.val 0 ≤ 2 * m.val 3 :=
  (smoothOriginalFour_mem_iff m.val).1 m.2

/-- Every actual smooth refinement ray lies in the original cone. -/
theorem smoothOriginalFour_nonnegative_on_ray
    (m : SmoothOriginalFourDualSemigroup) (r : SmoothRay) :
    0 ≤ ∑ k : Fin 4, smoothRelativeRayCoord r k * m.val k := by
  obtain ⟨h0, h1, h2, h3⟩ := smoothOriginalFour_bounds m
  fin_cases r <;> simp [smoothRelativeRayCoord, Fin.sum_univ_succ] <;> omega

/-! ## The literal pairing and the exponent equivalence -/

/-- The integral pairing `⟨r, m⟩` of a smooth ray with a character, in the
declared common-parity lattice coordinates. -/
def smoothRayPairing (r : SmoothRay) (m : Fin 4 → ℤ) : ℤ :=
  ∑ k : Fin 4, smoothRelativeRayCoord r k * m k

theorem smoothRayPairing_nonneg (m : SmoothOriginalFourDualSemigroup)
    (r : SmoothRay) : 0 ≤ smoothRayPairing r m.val :=
  smoothOriginalFour_nonnegative_on_ray m r

theorem smoothRayPairing_add (r : SmoothRay) (m n : Fin 4 → ℤ) :
    smoothRayPairing r (m + n) = smoothRayPairing r m + smoothRayPairing r n := by
  simp [smoothRayPairing, mul_add, Finset.sum_add_distrib]

/-- Every smooth ray has height one: it pairs to `1` with the height
character `(1,1,1,1)`. -/
theorem smoothRayPairing_height (r : SmoothRay) :
    smoothRayPairing r (fun _ => 1) = 1 := by
  fin_cases r <;> simp [smoothRayPairing, smoothRelativeRayCoord, Fin.sum_univ_succ]

theorem smoothRayPairing_originalFour (m : Fin 4 → ℤ) :
    smoothRayPairing (smoothOriginalFourRayCell 0) m = m 0 ∧
      smoothRayPairing (smoothOriginalFourRayCell 1) m = 2 * m 1 - m 0 ∧
      smoothRayPairing (smoothOriginalFourRayCell 2) m = 2 * m 2 - m 0 ∧
      smoothRayPairing (smoothOriginalFourRayCell 3) m = 2 * m 3 - m 0 := by
  simp [smoothRayPairing, smoothOriginalFourRayCell, smoothRelativeRayCoord,
    Fin.sum_univ_succ]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The exponent vector of the character `m` of the original cone: its
pairings with the four original rays.  This is the exponent of the monomial
`x₁^{b₁}⋯x₄^{b₄}` (with `s` = all-one exponent). -/
def smoothOriginalFourExponentFun (m : SmoothOriginalFourDualSemigroup) :
    Fin 4 → ℕ :=
  fun j => (smoothRayPairing (smoothOriginalFourRayCell j) m.val).toNat

theorem smoothOriginalFourExponentFun_cast (m : SmoothOriginalFourDualSemigroup)
    (j : Fin 4) :
    (smoothOriginalFourExponentFun m j : ℤ) =
      smoothRayPairing (smoothOriginalFourRayCell j) m.val :=
  Int.toNat_of_nonneg (smoothRayPairing_nonneg m _)

theorem smoothOriginalFourExponentFun_explicit
    (m : SmoothOriginalFourDualSemigroup) :
    (smoothOriginalFourExponentFun m 0 : ℤ) = m.val 0 ∧
      (smoothOriginalFourExponentFun m 1 : ℤ) = 2 * m.val 1 - m.val 0 ∧
      (smoothOriginalFourExponentFun m 2 : ℤ) = 2 * m.val 2 - m.val 0 ∧
      (smoothOriginalFourExponentFun m 3 : ℤ) = 2 * m.val 3 - m.val 0 := by
  simp only [smoothOriginalFourExponentFun_cast]
  exact smoothRayPairing_originalFour m.val

theorem smoothOriginalFourExponentFun_mem (m : SmoothOriginalFourDualSemigroup) :
    smoothOriginalFourExponentFun m ∈ smoothInvariantExponentSubmonoid 4 := by
  obtain ⟨e0, e1, e2, e3⟩ := smoothOriginalFourExponentFun_explicit m
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> omega

/-- Inverse of the exponent map: a common-parity exponent `b` comes from the
character `(b₀, (b₁+b₀)/2, (b₂+b₀)/2, (b₃+b₀)/2)`. -/
def smoothOriginalFourCharacterFun (b : Fin 4 → ℕ) : Fin 4 → ℤ :=
  ![(b 0 : ℤ), ((b 1 + b 0) / 2 : ℕ), ((b 2 + b 0) / 2 : ℕ),
    ((b 3 + b 0) / 2 : ℕ)]

theorem smoothOriginalFourCharacterFun_mem
    (b : smoothInvariantExponentSubmonoid 4) :
    smoothOriginalFourCharacterFun b.val ∈ integralDualConeSemigroup
      (smoothRelativeCellMatrix smoothOriginalFourRayCell) := by
  have hb : ∀ i j, b.val i % 2 = b.val j % 2 := b.2
  have h10 := hb 1 0
  have h20 := hb 2 0
  have h30 := hb 3 0
  rw [smoothOriginalFour_mem_iff]
  simp [smoothOriginalFourCharacterFun]
  omega

/-- The literal common-parity exponent equivalence: a character of the
original cone goes to its four ray pairings. -/
def smoothOriginalFourExponentEquiv :
    SmoothOriginalFourDualSemigroup ≃+ smoothInvariantExponentSubmonoid 4 where
  toFun m := ⟨smoothOriginalFourExponentFun m, smoothOriginalFourExponentFun_mem m⟩
  invFun b := ⟨smoothOriginalFourCharacterFun b.val,
    smoothOriginalFourCharacterFun_mem b⟩
  left_inv m := by
    obtain ⟨e0, e1, e2, e3⟩ := smoothOriginalFourExponentFun_explicit m
    apply Subtype.ext
    funext j
    fin_cases j <;> simp [smoothOriginalFourCharacterFun] <;> omega
  right_inv b := by
    have hb : ∀ i j, b.val i % 2 = b.val j % 2 := b.2
    have h10 := hb 1 0
    have h20 := hb 2 0
    have h30 := hb 3 0
    apply Subtype.ext
    funext j
    apply Int.ofNat_inj.mp
    change (smoothOriginalFourExponentFun
      ⟨smoothOriginalFourCharacterFun b.val, _⟩ j : ℤ) = _
    rw [smoothOriginalFourExponentFun_cast]
    fin_cases j <;>
      simp [smoothRayPairing, smoothOriginalFourRayCell, smoothRelativeRayCoord,
        Fin.sum_univ_succ, smoothOriginalFourCharacterFun] <;> omega
  map_add' m n := by
    apply Subtype.ext
    funext j
    apply Int.ofNat_inj.mp
    change (smoothOriginalFourExponentFun (m + n) j : ℤ) =
      (smoothOriginalFourExponentFun m j : ℤ) + smoothOriginalFourExponentFun n j
    rw [smoothOriginalFourExponentFun_cast, smoothOriginalFourExponentFun_cast,
      smoothOriginalFourExponentFun_cast]
    exact smoothRayPairing_add _ _ _

theorem smoothOriginalFourExponentEquiv_apply_val
    (m : SmoothOriginalFourDualSemigroup) (j : Fin 4) :
    (smoothOriginalFourExponentEquiv m).val j =
      (∑ k : Fin 4, smoothRelativeRayCoord (smoothOriginalFourRayCell j) k *
        m.val k).toNat := rfl

theorem smoothOriginalFourExponentEquiv_height :
    (smoothOriginalFourExponentEquiv smoothOriginalFourHeight).val = fun _ => 1 := by
  funext j
  change (smoothRayPairing (smoothOriginalFourRayCell j) (fun _ => 1)).toNat = 1
  rw [smoothRayPairing_height]
  rfl

/-- Identify the literal common-parity exponent monoid, preserving s. -/
theorem smoothOriginalFour_exists_exponent_equiv :
    ∃ e : SmoothOriginalFourDualSemigroup ≃+ smoothInvariantExponentSubmonoid 4,
      (e smoothOriginalFourHeight).val = fun _ => 1 :=
  ⟨smoothOriginalFourExponentEquiv, smoothOriginalFourExponentEquiv_height⟩

/-! ## The literal equation `s² = x₁x₂x₃x₄` -/

/-- The original cone algebra is identified with the literal quotient
`R[s, x₁, …, x₄]/(s² - x₁x₂x₃x₄)` through the supplied invariant-exponent
presentation `smoothQuadraticBinomialQuotientEquiv` and the supplied
polynomial identification `smoothQuadraticEquationQuotientEquiv`. -/
def smoothOriginalFourEquationEquiv (R : Type*) [CommRing R] :
    AddMonoidAlgebra R SmoothOriginalFourDualSemigroup ≃ₐ[R]
      (MvPolynomial (Option (Fin 4)) R ⧸ smoothChartEquationIdeal R 4) :=
  ((AddMonoidAlgebra.domCongr R R smoothOriginalFourExponentEquiv).trans
    (smoothQuadraticBinomialQuotientEquiv R).symm).trans
      (smoothQuadraticEquationQuotientEquiv R 4)

/-- The free generator `s` (exponent `(0, 1)`) is sent to the all-one
invariant exponent. -/
theorem smoothFreeInvariantExponentHom_s :
    (smoothFreeInvariantExponentHom ((0, 1) : SmoothQuadraticFreeMonoid 4)).val =
      fun _ => 1 := by
  funext i
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem smoothQuadraticBinomialQuotientEquiv_mk_single
    (R : Type*) [CommRing R] (u : SmoothQuadraticFreeMonoid 4) (c : R) :
    smoothQuadraticBinomialQuotientEquiv R
        (Ideal.Quotient.mk (smoothQuadraticBinomialIdeal R 4)
          (AddMonoidAlgebra.single u c)) =
      AddMonoidAlgebra.single (smoothFreeInvariantExponentHom u) c := by
  unfold smoothQuadraticBinomialQuotientEquiv smoothQuadraticPresentationQuotientEquiv
  rw [AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk]
  change AddMonoidAlgebra.mapDomain smoothFreeInvariantExponentHom
    (AddMonoidAlgebra.single u c) = _
  rw [AddMonoidAlgebra.mapDomain_single]

set_option backward.isDefEq.respectTransparency false in
theorem smoothOriginalFourEquationEquiv_height (R : Type*) [CommRing R] :
    smoothOriginalFourEquationEquiv R
        (AddMonoidAlgebra.single smoothOriginalFourHeight 1) =
      Ideal.Quotient.mk (smoothChartEquationIdeal R 4) (MvPolynomial.X none) := by
  have hdom : AddMonoidAlgebra.domCongr R R smoothOriginalFourExponentEquiv
      (AddMonoidAlgebra.single smoothOriginalFourHeight (1 : R)) =
      AddMonoidAlgebra.single
        (smoothFreeInvariantExponentHom ((0, 1) : SmoothQuadraticFreeMonoid 4)) 1 := by
    rw [AddMonoidAlgebra.domCongr_single]
    congr 1
    apply Subtype.ext
    rw [smoothOriginalFourExponentEquiv_height, smoothFreeInvariantExponentHom_s]
  have hsymm : (smoothQuadraticBinomialQuotientEquiv R).symm
      (AddMonoidAlgebra.single
        (smoothFreeInvariantExponentHom ((0, 1) : SmoothQuadraticFreeMonoid 4)) 1) =
      Ideal.Quotient.mk (smoothQuadraticBinomialIdeal R 4)
        (AddMonoidAlgebra.single ((0, 1) : SmoothQuadraticFreeMonoid 4) 1) := by
    rw [AlgEquiv.symm_apply_eq, smoothQuadraticBinomialQuotientEquiv_mk_single]
  have hfin : smoothFreeMonoidOptionFinsuppEquiv 4 ((0, 1) : SmoothQuadraticFreeMonoid 4) =
      Finsupp.single none 1 := by
    apply Finsupp.ext
    intro o
    cases o <;> simp [smoothFreeMonoidOptionFinsuppEquiv]
  unfold smoothOriginalFourEquationEquiv
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hdom, hsymm]
  unfold smoothQuadraticEquationQuotientEquiv
  rw [Ideal.quotientEquivAlg_mk]
  congr 1
  change AddMonoidAlgebra.domCongr R R (smoothFreeMonoidOptionFinsuppEquiv 4)
    (AddMonoidAlgebra.single ((0, 1) : SmoothQuadraticFreeMonoid 4) 1) = _
  rw [AddMonoidAlgebra.domCongr_single, hfin]
  rfl

/-- The original cone algebra is the literal s²-x₁x₂x₃x₄ quotient over R. -/
theorem smoothOriginalFour_exists_equation_equiv (R : Type) [CommRing R] :
    ∃ e : AddMonoidAlgebra R SmoothOriginalFourDualSemigroup ≃ₐ[R]
        (MvPolynomial (Option (Fin 4)) R ⧸ smoothChartEquationIdeal R 4),
      e (AddMonoidAlgebra.single smoothOriginalFourHeight 1) =
        Ideal.Quotient.mk (smoothChartEquationIdeal R 4) (MvPolynomial.X none) :=
  ⟨smoothOriginalFourEquationEquiv R, smoothOriginalFourEquationEquiv_height R⟩

/-! ## Literal refinement exponents -/

/-- The refinement exponent map of a cell `c`: the character `m` of the
original cone goes to its pairings with the four rays of `c`. -/
def smoothRefinementExponentHom (c : SmoothCell) :
    SmoothOriginalFourDualSemigroup →+ (Fin 4 →₀ ℕ) where
  toFun m := Finsupp.equivFunOnFinite.symm
    fun j => (smoothRayPairing (c j) m.val).toNat
  map_zero' := by
    apply Finsupp.ext
    intro j
    simp [smoothRayPairing]
  map_add' m n := by
    apply Finsupp.ext
    intro j
    apply Int.ofNat_inj.mp
    change ((smoothRayPairing (c j) (m + n).val).toNat : ℤ) =
      ((smoothRayPairing (c j) m.val).toNat + (smoothRayPairing (c j) n.val).toNat : ℕ)
    rw [Int.natCast_add, Int.toNat_of_nonneg (smoothRayPairing_nonneg _ _),
      Int.toNat_of_nonneg (smoothRayPairing_nonneg _ _),
      Int.toNat_of_nonneg (smoothRayPairing_nonneg _ _)]
    exact smoothRayPairing_add _ _ _

theorem smoothRefinementExponentHom_apply (c : SmoothCell)
    (m : SmoothOriginalFourDualSemigroup) (j : Fin 4) :
    smoothRefinementExponentHom c m j =
      (∑ k : Fin 4, smoothRelativeRayCoord (c j) k * m.val k).toNat := rfl

theorem smoothRefinementExponentHom_cast (c : SmoothCell)
    (m : SmoothOriginalFourDualSemigroup) (j : Fin 4) :
    (smoothRefinementExponentHom c m j : ℤ) =
      ∑ k : Fin 4, smoothRelativeRayCoord (c j) k * m.val k :=
  Int.toNat_of_nonneg (smoothOriginalFour_nonnegative_on_ray m _)

theorem smoothRefinementExponentHom_height (c : SmoothCell) :
    smoothRefinementExponentHom c smoothOriginalFourHeight =
      Finsupp.equivFunOnFinite.symm (fun _ => 1) := by
  apply Finsupp.ext
  intro j
  change (smoothRayPairing (c j) (fun _ => 1)).toNat = 1
  rw [smoothRayPairing_height]
  rfl

/-- Literal refinement exponents, not an arbitrary map with the right height. -/
theorem smoothOriginalFour_exists_refinement_exponents (c : SmoothCell) :
    ∃ f : SmoothOriginalFourDualSemigroup →+ (Fin 4 →₀ ℕ),
      (∀ m j, f m j =
        (∑ k : Fin 4, smoothRelativeRayCoord (c j) k * m.val k).toNat) ∧
      f smoothOriginalFourHeight = Finsupp.equivFunOnFinite.symm (fun _ => 1) :=
  ⟨smoothRefinementExponentHom c, smoothRefinementExponentHom_apply c,
    smoothRefinementExponentHom_height c⟩

end
end E11Paper1
