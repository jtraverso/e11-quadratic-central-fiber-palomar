module

public import E11Paper1.OriginalSectorAffineComparisons
public import E11Paper1.OriginalSectorGraphIdentification
public import E11Paper1.BZeroQuadChartDivisor

@[expose] public section

/-! Coordinate regularity: coordinate regularity in the actual graph
charts. A unit constant coefficient is used for regularity, not reducedness
or smoothness. The whole models are not replaced by their torus. -/
namespace E11Paper1
noncomputable section
open MvPolynomial
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace OriginalSectorGraphRegularity

def constAlg (σ : Type) : MvPolynomial σ ℂ →ₐ[ℂ] ℂ where
  __ := MvPolynomial.constantCoeff
  commutes' a := by simp

theorem sparse_at_zero (i : Fin 10) : opIncSparse i (fun _ : Fin 4 => (0 : ℂ)) = 1 := by
  rw [opIncSparse, OriginalSectorTable.sparse_eq_table]
  simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_prod,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
  have h : ∀ j : Fin 10, (∑ v : Fin 6, ∏ k : Fin 4,
      (0 : ℕ) ^ OriginalSectorTable.exponents j v k) = 1 := by decide +kernel
  simpa only [Nat.cast_sum, Nat.cast_prod, Nat.cast_pow, Nat.cast_zero, Nat.cast_one]
    using congrArg (fun n : ℕ => (n : ℂ)) (h i)

theorem character_ne_zero (v : Fin 6) : UniversalSectorFan.character v ≠ 0 := by
  fin_cases v <;> decide +kernel

theorem sign_constant (c : Fin 15) (p : HypAmbient) :
    constAlg (Fin 5) (UniversalSectorFan.signHom c p) = constAlg (Fin 5) p := by
  have h : (constAlg (Fin 5)).comp (UniversalSectorFan.signHom c) = constAlg (Fin 5) := by
    apply MvPolynomial.algHom_ext
    intro l
    simp [constAlg, UniversalSectorFan.signHom]
  exact AlgHom.congr_fun h p

theorem character_constant (c : Fin 15) (v : Fin 6) :
    constAlg (Fin 5) (UniversalSectorFan.coefficientEquiv c (UniversalSectorFan.charMonomial c v)) = 0 := by
  let m : UniversalSectorFan.Cone c := ⟨UniversalSectorFan.character v, by
    intro r hr
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hr
    exact UniversalSectorFan.character_nonnegative c v l⟩
  have hm : m ≠ 0 := by
    intro h
    exact character_ne_zero v (congrArg Subtype.val h)
  have he : UniversalSectorFan.exponentEquiv c m ≠ 0 := by
    intro h
    apply hm
    apply (UniversalSectorFan.exponentEquiv c).injective
    simpa only [map_zero] using h
  change constAlg (Fin 5) (UniversalSectorFan.coefficientEquiv c (AddMonoidAlgebra.single m 1)) = 0
  change constAlg (Fin 5) (UniversalSectorFan.signHom c
    (UniversalSectorFan.positiveCoefficientEquiv c (AddMonoidAlgebra.single m 1))) = 0
  rw [sign_constant, UniversalSectorFan.positiveCoefficientEquiv_single]
  change MvPolynomial.constantCoeff (MvPolynomial.monomial (UniversalSectorFan.exponentEquiv c m) (1 : ℂ)) = 0
  rw [MvPolynomial.constantCoeff_monomial, if_neg he]

def evaluation (c : Fin 15) : OriginalSectorGlued.AmbientRing →ₐ[ℂ] ℂ :=
  (constAlg (Fin 5)).comp ((UniversalSectorFan.coefficientEquiv c).toAlgHom.comp
    (UniversalSectorFan.ambientAlg c))

theorem evaluation_eq (c : Fin 15) : evaluation c = constAlg (Fin 6) := by
  apply MvPolynomial.algHom_ext
  intro v
  change constAlg (Fin 5) (UniversalSectorFan.coefficientEquiv c
    (UniversalSectorFan.ambientAlg c (X v))) = constAlg (Fin 6) (X v)
  rw [UniversalSectorFan.ambientAlg, MvPolynomial.aeval_X]
  simpa [constAlg] using character_constant c v

theorem ambient_graph_constant (i : Fin 10) :
    constAlg (Fin 6) (OriginalSectorGlued.graphPolynomial i) = -1 := by
  rw [OriginalSectorGlued.graphPolynomial, map_sub]
  have hx : constAlg (Fin 6) (X (5 : Fin 6)) = 0 := by simp [constAlg]
  have h := opIncSparse_map i (constAlg (Fin 6)) OriginalSectorGlued.ambientCoordinates
  have hc : (fun k => constAlg (Fin 6) (OriginalSectorGlued.ambientCoordinates k)) =
      (fun _ : Fin 4 => (0 : ℂ)) := by
    funext k
    fin_cases k <;> simp [OriginalSectorGlued.ambientCoordinates, constAlg]
  rw [hx, h, hc, sparse_at_zero]
  ring

theorem graph_constant (i : Fin 10) (c : Fin 15) :
    MvPolynomial.constantCoeff (OriginalSectorGraph.graphPolynomial i c) = -1 := by
  change evaluation c (OriginalSectorGlued.graphPolynomial i) = -1
  rw [evaluation_eq]
  exact ambient_graph_constant i

theorem regular_of_equiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B)
    (x : A) (h : IsRegular (e x)) : IsRegular x := by
  apply isLeftRegular_iff_isRegular.mp
  intro a b hab
  apply e.injective
  apply h.left
  simpa only [map_mul] using congrArg e hab

theorem hyp_regular (F : HypAmbient) (hF : MvPolynomial.constantCoeff F = -1) (l : Fin 5) :
    IsRegular (hypX l : HypChartRing F) := by
  have hn : MvPolynomial.constantCoeff (-F) = 1 := by
    simp only [map_neg, hF, neg_neg]
  let e : HypChartRing F ≃ₐ[ℂ] HypChartRing (-F) :=
    Ideal.quotientEquivAlgOfEq ℂ (Ideal.span_singleton_neg F).symm
  apply regular_of_equiv e.toRingEquiv (hypX l)
  change IsRegular (hypX l : HypChartRing (-F))
  exact hyp_isRegular_hypX (-F) hn l

def coordinate (i : Fin 10) (c : Fin 15) (l : Fin 5) : OriginalSectorGlued.ChartRing i c :=
  (OriginalSectorGraph.coefficientQuotient i c).symm (hypX l)

theorem coordinate_regular (i : Fin 10) (c : Fin 15) (l : Fin 5) : IsRegular (coordinate i c l) := by
  apply regular_of_equiv (OriginalSectorGraph.coefficientQuotient i c).toRingEquiv (coordinate i c l)
  change IsRegular (OriginalSectorGraph.coefficientQuotient i c
    ((OriginalSectorGraph.coefficientQuotient i c).symm (hypX l)))
  rw [AlgEquiv.apply_symm_apply]
  exact hyp_regular _ (graph_constant i c) l

theorem product_regular (i : Fin 10) (c : Fin 15) (S : Finset (Fin 5)) :
    IsRegular (∏ l ∈ S, coordinate i c l) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (isRegular_one : IsRegular (1 : OriginalSectorGlued.ChartRing i c))
  | @insert l S hl ih =>
      rw [Finset.prod_insert hl]
      exact (coordinate_regular i c l).mul ih

end OriginalSectorGraphRegularity
end
end E11Paper1
