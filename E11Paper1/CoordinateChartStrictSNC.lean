module

public import E11Paper1.E11CoordinateQuotientRegularity
public import E11Paper1.RegularSequenceQuotientCriterion
public import E11Paper1.StrictNormalCrossings
public import Mathlib.RingTheory.KrullDimension.Regular

@[expose] public section

namespace E11Paper1

noncomputable section

variable (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]
  (e : A ≃ₐ[K] MvPolynomial (Fin 4) K)

theorem coordinateStratumIdeal_eq_sup (T : Finset (Fin 4)) :
    coordinateStratumIdeal K e T = T.sup (fun k => Ideal.span {e.symm (MvPolynomial.X k)}) := by
  simp only [coordinateStratumIdeal, Finset.sup_eq_iSup]

theorem coordinateStratumIdeal_eq_ofList (ks : List (Fin 4)) :
    coordinateStratumIdeal K e ks.toFinset =
      Ideal.ofList (ks.map (fun k => e.symm (MvPolynomial.X k))) := by
  rw [coordinateStratumIdeal_eq_sup, ideal_ofList_map_eq_finset_sup]

/-- Distinct coordinate equations are a weakly regular sequence in the actual ring. -/
theorem coordinateChartGenerators_weaklyRegular (ks : List (Fin 4)) (hks : ks.Nodup) :
    RingTheory.Sequence.IsWeaklyRegular A
      (ks.map (fun k => e.symm (MvPolynomial.X k))) := by
  apply isWeaklyRegular_of_regular_quotient_prefixes
  intro n hn
  have hn' : n < ks.length := by simpa using hn
  have hk : ks[n] ∉ (ks.take n).toFinset := by
    rw [List.mem_toFinset]
    intro hmem
    have ht := (List.mem_take_iff_idxOf_lt (List.getElem_mem hn')).mp hmem
    rw [hks.idxOf_getElem n hn'] at ht
    exact (Nat.lt_irrefl n) ht
  have h := coordinateStratumQuotient_coordinate_regular K e (ks.take n).toFinset ks[n] hk
  rw [coordinateStratumIdeal_eq_ofList] at h
  simp only [List.getElem_map]
  rw [← List.map_take]
  exact h

/-- Every prime of an actual coordinate intersection has the exact dimension drop. -/
theorem coordinateChartStratum_atPrime_dimension_drop (T : Finset (Fin 4))
    (p : Ideal A) [p.IsPrime] (hp : coordinateStratumIdeal K e T ≤ p) :
    ringKrullDim (Localization.AtPrime p ⧸
      (coordinateStratumIdeal K e T).map (algebraMap A (Localization.AtPrime p))) +
      T.card = ringKrullDim (Localization.AtPrime p) := by
  letI : Algebra.Smooth K (MvPolynomial (Fin 4) K) := ⟨inferInstance, inferInstance⟩
  haveI : Algebra.Smooth K A := Algebra.Smooth.of_equiv e.symm
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have hw := coordinateChartGenerators_weaklyRegular K e T.toList T.nodup_toList
  have hr := hw.isRegular_of_isLocalization_of_mem (Localization.AtPrime p) p (by
    intro r hr
    apply hp
    rw [← T.toList_toFinset, coordinateStratumIdeal_eq_ofList]
    exact Ideal.subset_span hr)
  have hd := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular _ hr
  rw [← Ideal.map_ofList, ← coordinateStratumIdeal_eq_ofList] at hd
  rw [T.toList_toFinset] at hd
  simpa only [List.length_map, Finset.length_toList] using hd

/-- Intrinsic strict SNC: the present coordinates extend to regular local parameters. -/
theorem coordinateChart_isStrictNormalCrossingsAt (L : Finset (Fin 4))
    (p : Ideal A) [p.IsPrime] :
    IsStrictNormalCrossingsAt L (fun k => e.symm (MvPolynomial.X k)) p := by
  letI : Algebra.Smooth K (MvPolynomial (Fin 4) K) := ⟨inferInstance, inferInstance⟩
  haveI : Algebra.Smooth K A := Algebra.Smooth.of_equiv e.symm
  refine isStrictNormalCrossingsAt_of_smooth (algebraMap K A)
    (RingHom.smooth_algebraMap.mpr inferInstance) L _ ?_ ?_ p
  · intro T _ q _ hq
    rw [← coordinateStratumIdeal_eq_sup]
    haveI := coordinateStratumQuotient_smooth K e T
    change (algebraMap K (A ⧸ coordinateStratumIdeal K e T)).Smooth
    exact RingHom.smooth_algebraMap.mpr inferInstance
  · intro T _ q _ hq
    rw [← coordinateStratumIdeal_eq_sup] at hq ⊢
    exact coordinateChartStratum_atPrime_dimension_drop K e T q hq

/-- All 96 canonical chart occurrences, including the 80 nonexceptional ones. -/
theorem e11AffineChart_isStrictNormalCrossingsAt (i : E11AffineChartIndex)
    (p : Ideal (UnimodularAffineToricCoordinateRing K (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i))) [p.IsPrime] :
    IsStrictNormalCrossingsAt Finset.univ (e11AffineChartCoordinate K i) p :=
  coordinateChart_isStrictNormalCrossingsAt K
    (unimodularAffineToricCoordinateRingEquiv K (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i)) Finset.univ p

/-- Concrete consumer: localized actual chart-intersection ideals, not assigned dimensions. -/
theorem e11AffineChart_actualStrata_regular (i : E11AffineChartIndex) (T : Finset (Fin 4))
    (p : Ideal (UnimodularAffineToricCoordinateRing K (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i))) [p.IsPrime]
    (hp : e11AffineChartCoordinateStratumIdeal K i T ≤ p) :
    IsRegularLocalDomainQuotient
      ((e11AffineChartCoordinateStratumIdeal K i T).map (algebraMap _ (Localization.AtPrime p))) ∧
    ringKrullDim (Localization.AtPrime p ⧸
      (e11AffineChartCoordinateStratumIdeal K i T).map (algebraMap _ (Localization.AtPrime p))) +
      T.card = ringKrullDim (Localization.AtPrime p) := by
  let e := unimodularAffineToricCoordinateRingEquiv K (e11AffineChartMatrix i)
    (e11AffineChartMatrix_det_isUnit i)
  have hSNC := e11AffineChart_isStrictNormalCrossingsAt K i p
  letI : Algebra.Smooth K (MvPolynomial (Fin 4) K) := ⟨inferInstance, inferInstance⟩
  haveI : Algebra.Smooth K _ := Algebra.Smooth.of_equiv e.symm
  haveI : IsNoetherianRing (UnimodularAffineToricCoordinateRing K (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i)) := Algebra.FiniteType.isNoetherianRing K _
  have hmem : ∀ k ∈ T, e11AffineChartCoordinate K i k ∈ p := by
    intro k hk
    have hle : e11AffineChartCoordinateComponentIdeal K i k ≤
        e11AffineChartCoordinateStratumIdeal K i T :=
      le_iSup_of_le k (le_iSup_of_le hk le_rfl)
    exact hp (hle (Ideal.mem_span_singleton_self _))
  obtain ⟨hreg, hdim, _⟩ := hSNC.stratum_regular T (Finset.subset_univ _) hmem
  have hideal :
      (e11AffineChartCoordinateStratumIdeal K i T).map (algebraMap _ (Localization.AtPrime p)) =
        Ideal.span ((algebraMap _ (Localization.AtPrime p) ∘ e11AffineChartCoordinate K i) '' T) := by
    change (coordinateStratumIdeal K e T).map _ = _
    rw [coordinateStratumIdeal_eq_sup, finset_sup_span_singleton, Ideal.map_span, Set.image_comp]
    rfl
  rw [hideal]
  exact ⟨hreg, hdim⟩

end
end E11Paper1
