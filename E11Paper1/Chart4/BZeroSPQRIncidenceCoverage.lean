module

public import E11Paper1.Chart4.BZeroSPQRReesAtlas
public import E11Paper1.Chart4.OriginalPencilBZeroQuadraticGluing

@[expose] public section

/-! Coverage of the ORIGINAL local incidence patch after the literal quadratic
base change, by the same independent SPQR Rees model. This goes beyond
coverage of the intermediate ordered-modification target. It does not cover
the other ten original pencil charts or close global T1-F. -/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 50000

def bZeroQuadIncidencePullbackIso : BZeroChart1QuadraticFamily ≅
    pullback bZeroChart1ToIncidence
      (pullback.fst bZeroIncidenceGluedParameter bZeroIncidenceSquareParameter) :=
  (pullbackRightPullbackFstIso bZeroIncidenceGluedParameter
    bZeroIncidenceSquareParameter bZeroChart1ToIncidence).symm

def bZeroQuadToIncidenceQuadratic :
    BZeroChart1QuadraticFamily ⟶ BZeroIncidenceGluedQuadraticFamily :=
  bZeroQuadIncidencePullbackIso.hom ≫ pullback.snd _ _

instance : Surjective bZeroQuadToIncidenceQuadratic := by
  letI := bZeroChart1ToIncidence_surjective
  unfold bZeroQuadToIncidenceQuadratic
  infer_instance

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem bZeroQuadToIncidenceQuadratic_parameter :
    bZeroQuadToIncidenceQuadratic ≫ bZeroIncidenceGluedQuadraticParameter =
      bZeroChart1QuadParameter := by
  unfold bZeroQuadToIncidenceQuadratic bZeroQuadIncidencePullbackIso
    bZeroIncidenceGluedQuadraticParameter bZeroChart1QuadParameter
  rw [Category.assoc]
  exact pullbackRightPullbackFstIso_inv_snd_snd bZeroIncidenceGluedParameter
    bZeroIncidenceSquareParameter bZeroChart1ToIncidence

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem bZeroQuadToIncidenceQuadratic_projection :
    bZeroQuadToIncidenceQuadratic ≫
      pullback.fst bZeroIncidenceGluedParameter bZeroIncidenceSquareParameter =
      bZeroChart1QuadToIncidence := by
  unfold bZeroQuadToIncidenceQuadratic bZeroQuadIncidencePullbackIso
    bZeroChart1QuadToIncidence bZeroChart1QuadToModified
  rw [Category.assoc]
  exact pullbackRightPullbackFstIso_inv_snd_fst bZeroIncidenceGluedParameter
    bZeroIncidenceSquareParameter bZeroChart1ToIncidence

namespace SPQRRees

def toIncidenceQuadratic : Model ⟶ BZeroIncidenceGluedQuadraticFamily :=
  toQuad ≫ bZeroQuadToIncidenceQuadratic

instance : Surjective toIncidenceQuadratic := by
  unfold toIncidenceQuadratic
  infer_instance

@[reassoc]
theorem toIncidenceQuadratic_parameter :
    toIncidenceQuadratic ≫ bZeroIncidenceGluedQuadraticParameter = parameter := by
  rw [toIncidenceQuadratic, Category.assoc, bZeroQuadToIncidenceQuadratic_parameter]
  rfl

@[reassoc]
theorem toIncidenceQuadratic_global :
    toIncidenceQuadratic ≫ bZeroIncidenceGluedQuadraticToGlobal = toGlobal := by
  rw [toIncidenceQuadratic, bZeroIncidenceGluedQuadraticToGlobal, Category.assoc,
    bZeroQuadToIncidenceQuadratic_projection_assoc, ← bZeroChart1QuadToGlobal_eq]
  rfl

/-- All scheme points of the ORIGINAL local quadratic incidence target. -/
theorem incidence_covered (z : BZeroIncidenceGluedQuadraticFamily) :
    ∃ c y, (chart c ≫ toIncidenceQuadratic) y = z := by
  obtain ⟨x, hx⟩ := toIncidenceQuadratic.surjective z
  obtain ⟨c, y, hy⟩ := chart_cover x
  refine ⟨c, y, ?_⟩
  rw [Scheme.Hom.comp_apply, hy, hx]

theorem incidence_baseChange_surjective {T : Scheme}
    (g : T ⟶ BZeroIncidenceGluedQuadraticFamily) :
    Surjective (pullback.snd toIncidenceQuadratic g) := inferInstance

abbrev IncidenceZeroFiber : Scheme :=
  pullback bZeroIncidenceGluedQuadraticParameter (polynomialZeroLocusι ℂ)

def incidenceZeroFiberPullbackIso : ZeroFiber ≅
    pullback toIncidenceQuadratic
      (pullback.fst bZeroIncidenceGluedQuadraticParameter (polynomialZeroLocusι ℂ)) :=
  pullback.congrHom toIncidenceQuadratic_parameter.symm rfl ≪≫
    (pullbackRightPullbackFstIso bZeroIncidenceGluedQuadraticParameter
      (polynomialZeroLocusι ℂ) toIncidenceQuadratic).symm

def zeroFiberToIncidence : ZeroFiber ⟶ IncidenceZeroFiber :=
  incidenceZeroFiberPullbackIso.hom ≫ pullback.snd _ _

instance : Surjective zeroFiberToIncidence := by
  unfold zeroFiberToIncidence
  infer_instance

/-- Coverage of the literal central fibre, not just points of the total space. -/
theorem incidence_zeroFiber_covered (z : IncidenceZeroFiber) :
    ∃ c y, (fiberChart c ≫ zeroFiberToIncidence) y = z := by
  obtain ⟨x, hx⟩ := zeroFiberToIncidence.surjective z
  obtain ⟨c, y, hy⟩ := fiberChart_cover x
  refine ⟨c, y, ?_⟩
  rw [Scheme.Hom.comp_apply, hy, hx]

theorem incidence_zeroFiber_baseChange_surjective {T : Scheme}
    (g : T ⟶ IncidenceZeroFiber) :
    Surjective (pullback.snd zeroFiberToIncidence g) := inferInstance

/-- The literal new s=0 fibre is the ORIGINAL incidence t=0 fibre. -/
def incidenceZeroFiberComparison : IncidenceZeroFiber ≅ BZeroIncidenceGluedZeroFiber :=
  pullbackLeftPullbackSndIso bZeroIncidenceGluedParameter bZeroIncidenceSquareParameter
      (polynomialZeroLocusι ℂ) ≪≫
    pullback.congrHom rfl polynomialZeroLocusι_squareParameter

def toOriginalIncidenceZeroFiber : ZeroFiber ⟶ BZeroIncidenceGluedZeroFiber :=
  zeroFiberToIncidence ≫ incidenceZeroFiberComparison.hom

instance : Surjective toOriginalIncidenceZeroFiber := by
  unfold toOriginalIncidenceZeroFiber
  infer_instance

theorem original_incidence_zeroFiber_covered (z : BZeroIncidenceGluedZeroFiber) :
    ∃ c y, (fiberChart c ≫ toOriginalIncidenceZeroFiber) y = z := by
  obtain ⟨x, hx⟩ := toOriginalIncidenceZeroFiber.surjective z
  obtain ⟨c, y, hy⟩ := fiberChart_cover x
  refine ⟨c, y, ?_⟩
  rw [Scheme.Hom.comp_apply, hy, hx]

theorem original_incidence_zeroFiber_baseChange_surjective {T : Scheme}
    (g : T ⟶ BZeroIncidenceGluedZeroFiber) :
    Surjective (pullback.snd toOriginalIncidenceZeroFiber g) := inferInstance

theorem incidence_coverage_complete :
    Surjective toIncidenceQuadratic ∧
    (∀ z : BZeroIncidenceGluedQuadraticFamily,
      ∃ c y, (chart c ≫ toIncidenceQuadratic) y = z) ∧
    toIncidenceQuadratic ≫ bZeroIncidenceGluedQuadraticParameter = parameter ∧
    toIncidenceQuadratic ≫ bZeroIncidenceGluedQuadraticToGlobal = toGlobal ∧
    Surjective zeroFiberToIncidence ∧
    (∀ z : IncidenceZeroFiber, ∃ c y, (fiberChart c ≫ zeroFiberToIncidence) y = z) :=
  ⟨inferInstance, incidence_covered, toIncidenceQuadratic_parameter,
    toIncidenceQuadratic_global, inferInstance, incidence_zeroFiber_covered⟩

end SPQRRees
end
end E11Paper1.Chart4
