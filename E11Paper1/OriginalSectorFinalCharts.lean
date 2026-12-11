module

public import E11Paper1.OriginalSectorPolynomialTable
public import E11Paper1.OriginalIncidenceGenericCharts
public import E11Paper1.BZeroSPQRReesAtlas
public import E11Paper1.OriginalPencilGlobalQuadraticFamily

@[expose] public section

/-! The fifteen final affine equations and literal original-pencil maps for
EVERY smooth original sector, with its own B_i. The S/P/Q/R substitutions are
the frozen ones. This supplies affine charts and parameter/fibre interfaces;
it does not assert that these charts have been glued for the other sectors. -/

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000

namespace OriginalSectorCharts

def remainingSector : Fin 6 → Fin 10 := ![1, 2, 4, 6, 8, 9]

theorem remaining_excludes_verified (k : Fin 6) :
    remainingSector k ≠ 0 ∧ remainingSector k ≠ 3 ∧
      remainingSector k ≠ 5 ∧ remainingSector k ≠ 7 := by
  fin_cases k <;> decide

theorem all_sector_cases (i : Fin 10) : i = 0 ∨ i = 3 ∨
    (∃ k : Fin 2, i = OriginalSectorTable.sector k) ∨
      (∃ k : Fin 6, i = remainingSector k) := by
  revert i
  decide

abbrev Index := BZeroSPQRChart

def coordinates : Index → Fin 4 → HypAmbient
  | .inl c => ![X 0, bZeroSpSubst c 1, bZeroSpSubst c 2, bZeroSpSubst c 3]
  | .inr (.inl c) => ![X 0, X 4 * bZeroSSToric c 1, bZeroSSToric c 0, bZeroSSToric c 2]
  | .inr (.inr none) => ![X 0, X 1, X 2, -(X 3 ^ 2 * X 4)]
  | .inr (.inr (some c)) => ![X 0, X 1, X 4 * bZeroResSubst c 2, bZeroResSubst c 3]

def root : Index → HypAmbient
  | .inl c => bZeroSpSubst c 4
  | .inr (.inl c) => bZeroSSToric c 3
  | .inr (.inr none) => X 3
  | .inr (.inr (some c)) => bZeroResSubst c 4

def relation (i : Fin 10) : Index → HypAmbient
  | .inl c => X 0 - opIncSparse i (coordinates (.inl c)) * bZeroSpSubst c 5
  | .inr (.inl c) => opIncSparse i (coordinates (.inr (.inl c))) - X 0 * X 4
  | .inr (.inr none) => opIncSparse i (coordinates (.inr (.inr none))) - X 0 * X 1 * X 2 * X 4
  | .inr (.inr (some c)) =>
      opIncSparse i (coordinates (.inr (.inr (some c)))) - X 0 * X 1 * X 4

def factor : Index → HypAmbient
  | .inl c => bZeroSpSubst c 1 * bZeroSpSubst c 2 * bZeroSpSubst c 3
  | c => root c ^ 2

private theorem sparse_identity {A : Type} [CommRing A] (x b c d s k B : A)
    (h : k * b * c * d + s ^ 2 = 0) :
    x*b*c*d + s^2*B = (b*c*d)*(x-B*k) := by linear_combination B*h

private theorem slope_identity {A : Type} [CommRing A] (x h a b c s B : A)
    (ht : a*b*c + s^2 = 0) :
    x*(h*b)*a*c + s^2*B = s^2*(B-x*h) := by linear_combination (x*h)*ht

private theorem last_identity {A : Type} [CommRing A] (x y h w c s B : A)
    (ht : w*c + s^2 = 0) :
    x*y*(h*w)*c + s^2*B = s^2*(B-x*y*h) := by linear_combination (x*y*h)*ht

theorem equation_identity (i : Fin 10) (c : Index) :
    coordinates c 0 * coordinates c 1 * coordinates c 2 * coordinates c 3 +
      root c ^ 2 * opIncSparse i (coordinates c) = factor c * relation i c := by
  rcases c with c | (c | c)
  · apply sparse_identity
    have h := bZeroSpSubst_second c
    rw [bZeroSparseSubst_relations.2] at h
    change bZeroSpSubst c 5 * bZeroSpSubst c 1 * bZeroSpSubst c 2 *
      bZeroSpSubst c 3 + bZeroSpSubst c 4 ^ 2 = 0
    simpa only [map_add, map_mul, map_pow, aeval_X] using h
  · apply slope_identity
    cases c <;> simp [coordinates, root, bZeroSSToric] <;> ring
  · cases c with
    | none => dsimp [coordinates, root, factor, relation]; ring
    | some c =>
      apply last_identity
      cases c <;> simp [coordinates, root, bZeroResSubst] <;> ring

abbrev Ring (i : Fin 10) (c : Index) := HypChartRing (relation i c)

def x (i : Fin 10) (c : Index) (k : Fin 4) : Ring i c :=
  Ideal.Quotient.mk _ (coordinates c k)
def s (i : Fin 10) (c : Index) : Ring i c := Ideal.Quotient.mk _ (root c)

theorem sparse_map (i : Fin 10) (c : Index) : opIncSparse i (x i c) =
    Ideal.Quotient.mk _ (opIncSparse i (coordinates c)) :=
  (opIncSparse_map i (Ideal.Quotient.mkₐ ℂ (Ideal.span {relation i c})) (coordinates c)).symm

theorem literal_equation (i : Fin 10) (c : Index) :
    x i c 0 * x i c 1 * x i c 2 * x i c 3 + (s i c)^2 * opIncSparse i (x i c) = 0 := by
  have h := congrArg (Ideal.Quotient.mk (Ideal.span {relation i c})) (equation_identity i c)
  simp only [map_add, map_mul, map_pow] at h
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), mul_zero] at h
  simpa only [x, s, sparse_map] using h

def rawPencilHom (i : Fin 10) (c : Index) : OriginalPencilSmoothChartAlgebra i →+* Ring i c :=
  opIncPencilHom i (x i c) (s i c ^ 2) (literal_equation i c)

def toOriginal (i : Fin 10) (c : Index) : Spec (CommRingCat.of (Ring i c)) ⟶
    OriginalPencilSchemeChart i.succ :=
  Spec.map (CommRingCat.ofHom (rawPencilHom i c)) ≫ (originalPencilSmoothSpecIso i).hom

def parameter (i : Fin 10) (c : Index) : Spec (CommRingCat.of (Ring i c)) ⟶
    Spec (CommRingCat.of (Polynomial ℂ)) := Spec.map (CommRingCat.ofHom (principalParameterHom (s i c)))

theorem rawPencilHom_parameter (i : Fin 10) (c : Index) :
    (rawPencilHom i c).comp (originalPencilSmoothToParameterHom i) =
      (principalParameterHom (s i c)).comp (squareParameterRingHom ℂ) := by
  apply Polynomial.ringHom_ext
  · intro z
    simp [rawPencilHom, opIncPencilHom, originalPencilSmoothToParameterHom,
      principalParameterHom, squareParameterRingHom]
  · simp [rawPencilHom, opIncPencilHom, originalPencilSmoothToParameterHom,
      principalParameterHom, squareParameterRingHom]

theorem literal_square (i : Fin 10) (c : Index) :
    toOriginal i c ≫ originalPencilChartToParameterSpec i.succ =
      parameter i c ≫ bZeroIncidenceSquareParameter := by
  rw [toOriginal, Category.assoc, originalPencilSmoothSpecIso_over_complex_parameter]
  change Spec.map (CommRingCat.ofHom (rawPencilHom i c)) ≫
      Spec.map (CommRingCat.ofHom (originalPencilSmoothToParameterHom i)) =
    Spec.map (CommRingCat.ofHom (principalParameterHom (s i c))) ≫
      Spec.map (CommRingCat.ofHom (squareParameterRingHom ℂ))
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    rawPencilHom_parameter]

def toQuadraticChart (i : Fin 10) (c : Index) : Spec (CommRingCat.of (Ring i c)) ⟶
    OriginalPencilGlobalQuadraticChart i.succ :=
  pullback.lift (toOriginal i c) (parameter i c) (literal_square i c)

@[reassoc]
theorem toQuadraticChart_fst (i : Fin 10) (c : Index) :
    toQuadraticChart i c ≫ pullback.fst (originalPencilChartToParameterSpec i.succ)
      bZeroIncidenceSquareParameter = toOriginal i c := pullback.lift_fst _ _ _
@[reassoc]
theorem toQuadraticChart_snd (i : Fin 10) (c : Index) :
    toQuadraticChart i c ≫ pullback.snd (originalPencilChartToParameterSpec i.succ)
      bZeroIncidenceSquareParameter = parameter i c := pullback.lift_snd _ _ _

def toGlobalQuadratic (i : Fin 10) (c : Index) : Spec (CommRingCat.of (Ring i c)) ⟶
    OriginalPencilGlobalQuadraticFamily := toQuadraticChart i c ≫ originalPencilGlobalQuadraticChartι i.succ

@[reassoc]
theorem toGlobalQuadratic_parameter (i : Fin 10) (c : Index) :
    toGlobalQuadratic i c ≫ originalPencilGlobalQuadraticParameter = parameter i c := by
  rw [toGlobalQuadratic, Category.assoc, originalPencilGlobalQuadraticChartι_parameter,
    toQuadraticChart_snd]

abbrev ZeroFiber (i : Fin 10) (c : Index) : Scheme :=
  pullback (parameter i c) (polynomialZeroLocusι ℂ)

def zeroIso (i : Fin 10) (c : Index) :
    Spec (CommRingCat.of (Ring i c ⧸ Ideal.span {s i c})) ≅ ZeroFiber i c :=
  (principalZeroFiber_isPullback (R := ℂ) (s i c)).isoPullback

theorem complete (i : Fin 10) (c : Index) :
    x i c 0 * x i c 1 * x i c 2 * x i c 3 + (s i c)^2 * opIncSparse i (x i c) = 0 ∧
    toQuadraticChart i c ≫ pullback.fst (originalPencilChartToParameterSpec i.succ)
      bZeroIncidenceSquareParameter = toOriginal i c ∧
    toGlobalQuadratic i c ≫ originalPencilGlobalQuadraticParameter = parameter i c :=
  ⟨literal_equation i c, toQuadraticChart_fst i c, toGlobalQuadratic_parameter i c⟩

end OriginalSectorCharts
end
end E11Paper1
