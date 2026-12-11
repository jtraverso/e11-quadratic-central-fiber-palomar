module

public import E11Paper1.OriginalSmoothActualFacePresentation

@[expose] public section

/-! Whole smooth-source coverage over the ACTUAL common coefficient/root cover.
All fifteen charts and all scheme points are used; the root s is not inverted. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace OriginalSmoothCommonFourCover
open OriginalSectorGraphEmbeddings OriginalSmoothActualCoefficientBase OriginalSmoothFaceNormalization

local instance (i : Fin 10) (c : Fin 15) : CommRing ((input i).A c) := (input i).instA c

def selected : Fin 4 → Fin 15 := ![0,1,2,7]
def selector : Fin 15 → Fin 4 := ![0,1,2,0,0,0,1,3,0,1,1,2,0,0,2]
def weight (c : Fin 15) (l : Fin 5) : ℕ :=
  OriginalSectorUnitSparse.bWeight c l +
    (UniversalSectorFan.pair (UniversalSectorFan.ray c l) (UniversalSectorFan.character 3)).toNat

theorem separator (c : Fin 15) : UniversalSectorFan.separator c (weight c) =
    UniversalSectorFan.character 5 + UniversalSectorFan.character 3 := by
  fin_cases c <;> decide +kernel

theorem weight_bounds (c : Fin 15) (l : Fin 5) :
    UniversalSectorFan.weight c (selected (selector c)) l ≤ weight c l := by
  fin_cases c <;> fin_cases l <;> decide +kernel

theorem denominator (c : Fin 15) : UniversalSectorFan.monomialDenominator c (weight c) =
    UniversalSectorFan.charMonomial c 5 * UniversalSectorFan.charMonomial c 3 := by
  unfold UniversalSectorFan.monomialDenominator UniversalSectorFan.charMonomial
  rw [AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  exact Subtype.ext (separator c)

def dValue (i : Fin 10) (c : Fin 15) : OriginalSectorGlued.ChartRing i c :=
  Ideal.Quotient.mk _ (UniversalSectorFan.charMonomial c 3)

theorem original_d (i : Fin 10) (c : Fin 15) :
    OriginalSectorGlued.originalX i c 3 = -dValue i c := by
  change Ideal.Quotient.mk _ (-UniversalSectorFan.charMonomial c 3) = _
  exact map_neg _ _

theorem separator_dvd_bd (i : Fin 10) (c : Fin 15) :
    (input i).g c (selected (selector c)) ∣ OriginalSectorUnitSparse.bValue i c * dValue i c := by
  obtain ⟨a, ha⟩ := RetainedReesCrossImages.denominator_dvd c _ _ (weight_bounds c)
  let π : UniversalSectorFan.A c →+* OriginalSectorGlued.ChartRing i c :=
    Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c})
  refine ⟨π a, ?_⟩
  change π (UniversalSectorFan.charMonomial c 5) * π (UniversalSectorFan.charMonomial c 3) =
    π (UniversalSectorFan.monomialDenominator c _) * π a
  exact (map_mul π _ _).symm.trans
    ((congrArg π ((denominator c).symm.trans ha)).trans (map_mul π _ _))

theorem point_in_selected (i : Fin 10) (c : Fin 15)
    (a : Spec (CommRingCat.of (OriginalSectorGlued.ChartRing i c)))
    (hB : OriginalSectorUnitSparse.bValue i c ∉ a.asIdeal)
    (hD : dValue i c ∉ a.asIdeal) :
    OriginalSectorGlued.chart i c a ∈ Set.range (OriginalSectorGlued.chart i (selected (selector c))) := by
  have hBD : OriginalSectorUnitSparse.bValue i c * dValue i c ∉ a.asIdeal :=
    fun h => (a.isPrime.mem_or_mem h).elim hB hD
  have hy : (input i).g c (selected (selector c)) ∉ a.asIdeal := by
    intro hh
    obtain ⟨b, hb⟩ := separator_dvd_bd i c
    let g : OriginalSectorGlued.ChartRing i c := (input i).g c (selected (selector c))
    let f : OriginalSectorGlued.ChartRing i c := b
    have hg : g ∈ a.asIdeal := hh
    have hmul := a.asIdeal.mul_mem_left f hg
    have hEq : OriginalSectorUnitSparse.bValue i c * dValue i c = f * g :=
      hb.trans (mul_comm g f)
    exact hBD (hEq.symm ▸ hmul)
  have hr : a ∈ Set.range ((input i).f c (selected (selector c))) := by
    change a ∈ Set.range (localizationAwaySpecι _ ((input i).g c (selected (selector c))))
    rw [range_localizationAwaySpecι]
    exact hy
  obtain ⟨u, hu⟩ := hr
  refine ⟨((input i).t c (selected (selector c)) ≫ (input i).f (selected (selector c)) c) u, ?_⟩
  have h := congrArg (fun f => f u) (RetainedReesR.actualGraph_pair_isPullback i c (selected (selector c))).w
  change OriginalSectorGlued.chart i c ((input i).f c (selected (selector c)) u) =
    OriginalSectorGlued.chart i (selected (selector c))
      (((input i).t c (selected (selector c)) ≫ (input i).f (selected (selector c)) c) u) at h
  exact h.symm.trans (congrArg (OriginalSectorGlued.chart i c) hu)

def rawCoefficient (i : Fin 10) : MvPolynomial (Fin 4) ℂ →+* OriginalPencilSmoothChartAlgebra i :=
  (Ideal.Quotient.mk _).comp Polynomial.C

def modelBase (i : Fin 10) : OriginalSectorGlued.Model i ⟶ Spec (CommRingCat.of (MvPolynomial (Fin 4) ℂ)) :=
  OriginalSectorGlued.toRawOriginal i ≫ Spec.map (CommRingCat.ofHom (rawCoefficient i))

@[reassoc]
theorem chart_base (i : Fin 10) (c : Fin 15) : OriginalSectorGlued.chart i c ≫ modelBase i =
    Spec.map (CommRingCat.ofHom ((OriginalSectorGlued.rawChartHom i c).comp (rawCoefficient i))) := by
  rw [modelBase, OriginalSectorGlued.chart_toRawOriginal_assoc]
  change Spec.map (CommRingCat.ofHom (OriginalSectorGlued.rawChartHom i c)) ≫ _ = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

abbrev CommonSmooth (k : Fin 4) := pullback (modelBase (originalExceptionalNeighbor k))
  (Spec.map (CommRingCat.ofHom (polynomialHom k).toRingHom))

def projection (k : Fin 4) : CommonSmooth k ⟶ OriginalSectorGlued.Model (originalExceptionalNeighbor k) :=
  pullback.fst _ _

theorem chart_notMem (k : Fin 4) (c : Fin 15)
    (a : Spec (CommRingCat.of (OriginalSectorGlued.ChartRing (originalExceptionalNeighbor k) c)))
    (b : Spec (CommRingCat.of (D k)))
    (h : modelBase (originalExceptionalNeighbor k) (OriginalSectorGlued.chart (originalExceptionalNeighbor k) c a) =
      Spec.map (CommRingCat.ofHom (polynomialHom k).toRingHom) b)
    (p : MvPolynomial (Fin 4) ℂ) (hp : IsUnit (polynomialHom k p)) :
    (OriginalSectorGlued.rawChartHom (originalExceptionalNeighbor k) c) (rawCoefficient _ p) ∉ a.asIdeal := by
  have hb : p ∉ (Spec.map (CommRingCat.ofHom (polynomialHom k).toRingHom) b).asIdeal :=
    fun hh => b.isPrime.ne_top (b.asIdeal.eq_top_of_isUnit_mem hh hp)
  rw [← h, ← Scheme.Hom.comp_apply, chart_base] at hb
  exact hb

/-- Every point of the actual whole smooth source after coefficient change
lies in one of the four selected chart images, also on the literal zero fibre. -/
theorem whole_cover (k : Fin 4) (z : CommonSmooth k) :
    ∃ f : Fin 4, projection k z ∈
      Set.range (OriginalSectorGlued.chart (originalExceptionalNeighbor k) (selected f)) := by
  obtain ⟨c, a, ha⟩ := OriginalSectorGlued.chart_cover (originalExceptionalNeighbor k) (projection k z)
  let b : Spec (CommRingCat.of (D k)) :=
    (pullback.snd (modelBase (originalExceptionalNeighbor k))
      (Spec.map (CommRingCat.ofHom (polynomialHom k).toRingHom))) z
  have he : modelBase (originalExceptionalNeighbor k) (projection k z) =
      Spec.map (CommRingCat.ofHom (polynomialHom k).toRingHom) b :=
    congrArg (fun f => f z) (pullback.condition
      (f := modelBase (originalExceptionalNeighbor k))
      (g := Spec.map (CommRingCat.ofHom (polynomialHom k).toRingHom)))
  rw [← ha] at he
  have hB := chart_notMem k c a b he
    (originalPencilSmoothSparsePolynomial (originalExceptionalNeighbor k))
    (by rw [polynomialHom_sparse]; exact (bUnit k).isUnit)
  have hD := chart_notMem k c a b he (MvPolynomial.X 3) (coordinate_isUnit k)
  rw [rawCoefficient, RingHom.comp_apply, OriginalSectorGlued.rawChartHom, opIncPencilHom_coefficient] at hB hD
  change opIncSparse (originalExceptionalNeighbor k) (OriginalSectorGlued.originalX _ c) ∉ a.asIdeal at hB
  rw [← OriginalSectorUnitSparse.bValue_literal] at hB
  rw [MvPolynomial.eval₂_X] at hD
  rw [original_d, neg_mem_iff] at hD
  refine ⟨selector c, ?_⟩
  rw [← ha]
  exact point_in_selected _ c a hB hD

end OriginalSmoothCommonFourCover
end
end E11Paper1
