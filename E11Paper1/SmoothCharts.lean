module

public import E11Paper1.GlobalRefinement
public import E11Paper1.LocalTriangulation

@[expose] public section

namespace E11Paper1

/-!
# The ten smooth local height subdivisions

Local indices `0..3` are the four vertices and `4..9` are the midpoints
`01,02,03,12,13,23`. Coordinates are multiplied by two. Consequently a cell
is relatively unimodular precisely when its determinant has absolute value
two. Supporting functionals are also multiplied by two, so every check is
integral.
-/

abbrev SmoothRay := Fin 10
abbrev SmoothCell := Fin 4 → SmoothRay
abbrev SmoothSupport := Fin 4 → ℤ
abbrev SmoothWeights := Fin 10 → ℤ

def smoothScaledCoord : SmoothRay → Fin 4 → ℤ
  | 0 => ![2, 0, 0, 0] | 1 => ![0, 2, 0, 0]
  | 2 => ![0, 0, 2, 0] | 3 => ![0, 0, 0, 2]
  | 4 => ![1, 1, 0, 0] | 5 => ![1, 0, 1, 0]
  | 6 => ![1, 0, 0, 1] | 7 => ![0, 1, 1, 0]
  | 8 => ![0, 1, 0, 1] | 9 => ![0, 0, 1, 1]

def smoothCellMatrix (c : SmoothCell) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => smoothScaledCoord (c j) i

def IsSmoothUnimodular (c : SmoothCell) : Prop :=
  (smoothCellMatrix c).det.natAbs = 2

instance (c : SmoothCell) : Decidable (IsSmoothUnimodular c) := by
  unfold IsSmoothUnimodular
  infer_instance

def smoothSupportValue (s : SmoothSupport) (r : SmoothRay) : ℤ :=
  ∑ i, s i * smoothScaledCoord r i

def SupportsSmoothExactly (w : SmoothWeights) (s : SmoothSupport)
    (c : SmoothCell) : Prop :=
  (∀ j, smoothSupportValue s (c j) = 2 * w (c j)) ∧
  (∀ r, smoothSupportValue s r ≤ 2 * w r) ∧
  (∀ r, smoothSupportValue s r = 2 * w r → ∃ j, c j = r)

instance (w : SmoothWeights) (s : SmoothSupport) (c : SmoothCell) :
    Decidable (SupportsSmoothExactly w s c) := by
  unfold SupportsSmoothExactly
  infer_instance

/-- Exact smooth support is strictly below the height function away from its
cell. -/
theorem SupportsSmoothExactly.strict_of_not_vertex
    {w : SmoothWeights} {s : SmoothSupport} {c : SmoothCell}
    (h : SupportsSmoothExactly w s c) (r : SmoothRay)
    (hnot : ¬ ∃ j, c j = r) :
    smoothSupportValue s r < 2 * w r := by
  exact lt_of_le_of_ne (h.2.1 r) fun heq => hnot (h.2.2 r heq)

/-- Integral smooth support values are separated from every off-cell ray by
at least one unit. -/
theorem SupportsSmoothExactly.unit_gap_of_not_vertex
    {w : SmoothWeights} {s : SmoothSupport} {c : SmoothCell}
    (h : SupportsSmoothExactly w s c) (r : SmoothRay)
    (hnot : ¬ ∃ j, c j = r) :
    smoothSupportValue s r ≤ 2 * w r - 1 := by
  have hstrict := h.strict_of_not_vertex r hnot
  omega

def smoothPatternA : List SmoothCell :=
  [![0,4,5,6], ![1,4,7,8], ![2,5,7,9], ![3,6,8,9],
   ![4,5,6,9], ![4,5,7,9], ![4,6,8,9], ![4,7,8,9]]

def smoothPatternB : List SmoothCell :=
  [![0,4,5,6], ![1,4,6,7], ![1,6,7,8], ![2,5,7,9],
   ![3,6,7,8], ![3,6,7,9], ![4,5,6,7], ![5,6,7,9]]

def smoothPatternC : List SmoothCell :=
  [![0,4,5,9], ![0,4,6,9], ![1,4,7,8], ![2,5,7,9],
   ![3,4,6,9], ![3,4,8,9], ![4,5,7,9], ![4,7,8,9]]

def smoothPatternD : List SmoothCell :=
  [![0,4,5,6], ![1,4,7,8], ![2,5,7,9], ![3,6,8,9],
   ![4,5,6,7], ![4,6,7,8], ![5,6,7,9], ![6,7,8,9]]

def smoothPatternE : List SmoothCell :=
  [![0,4,5,6], ![1,4,6,7], ![1,6,7,8], ![2,5,6,7],
   ![2,6,7,9], ![3,6,8,9], ![4,5,6,7], ![6,7,8,9]]

def smoothPatternF : List SmoothCell :=
  [![0,4,5,9], ![0,4,6,9], ![1,4,7,8], ![2,5,7,9],
   ![3,6,8,9], ![4,5,7,9], ![4,6,8,9], ![4,7,8,9]]

def smoothPatternG : List SmoothCell :=
  [![0,4,5,6], ![1,4,7,8], ![2,5,7,9], ![3,4,6,9],
   ![3,4,8,9], ![4,5,6,9], ![4,5,7,9], ![4,7,8,9]]

def smoothWeights1 : SmoothWeights := ![0,0,0,0,-19,-16,-13,-17,-14,-13]
def smoothWeights2 : SmoothWeights := ![0,0,0,0,-17,-14,-20,-13,-2,-9]
def smoothWeights3 : SmoothWeights := ![0,0,0,0,-13,-13,-2,-17,-9,-20]
def smoothWeights4 : SmoothWeights := ![0,0,0,0,-19,-18,-13,-9,-14,-20]
def smoothWeights5 : SmoothWeights := ![0,0,0,0,-9,-14,-20,-20,-10,-9]
def smoothWeights6 : SmoothWeights := ![0,0,0,0,-16,-18,-13,-10,-13,-20]
def smoothWeights7 : SmoothWeights := ![0,0,0,0,-10,-13,-13,-20,-16,-17]
def smoothWeights8 : SmoothWeights := ![0,0,0,0,-17,-9,-20,-10,-2,-10]
def smoothWeights9 : SmoothWeights := ![0,0,0,0,-10,-13,-2,-16,-10,-20]
def smoothWeights10 : SmoothWeights := ![0,0,0,0,-20,-16,-10,-17,-9,-20]

def smoothSupports1 : List SmoothSupport :=
  [![0,-38,-32,-26], ![-38,0,-34,-28], ![-32,-34,0,-26], ![-26,-28,-26,0],
   ![-16,-22,-16,-10], ![-18,-20,-14,-12], ![-18,-20,-18,-8], ![-20,-18,-16,-10]]
def smoothSupports2 : List SmoothSupport :=
  [![0,-34,-28,-40], ![-34,0,-26,-6], ![-36,0,-26,-4], ![-28,-26,0,-18],
   ![-40,-4,-22,0], ![-40,-8,-18,0], ![-18,-16,-10,-22], ![-25,-23,-3,-15]]
def smoothSupports3 : List SmoothSupport :=
  [![0,-26,-26,-14], ![0,-26,-36,-4], ![-26,0,-34,-18], ![-26,-34,0,-40],
   ![-4,-22,-40,0], ![-8,-18,-40,0], ![-9,-17,-17,-23], ![-20,-6,-28,-12]]
def smoothSupports4 : List SmoothSupport :=
  [![0,-38,-36,-26], ![-38,0,-18,-28], ![-36,-18,0,-40], ![-26,-28,-40,0],
   ![-11,-27,-25,-15], ![-28,-10,-8,-32], ![-18,-20,-32,-8], ![-35,-3,-15,-25]]
def smoothSupports5 : List SmoothSupport :=
  [![0,-18,-28,-40], ![-18,0,-40,-22], ![-20,0,-40,-20], ![-28,-40,0,-18],
   ![-40,-20,-20,0], ![-40,-22,-18,0], ![-3,-15,-25,-37], ![-25,-37,-3,-15]]
def smoothSupports6 : List SmoothSupport :=
  [![0,-32,-36,-26], ![-32,0,-20,-26], ![-36,-20,0,-40], ![-26,-26,-40,0],
   ![-11,-21,-25,-15], ![-24,-8,-12,-28], ![-16,-16,-30,-10], ![-29,-3,-17,-23]]
def smoothSupports7 : List SmoothSupport :=
  [![0,-20,-26,-26], ![-20,0,-40,-32], ![-26,-40,0,-34], ![-26,-32,-34,0],
   ![-3,-17,-23,-23], ![-7,-13,-27,-19], ![-9,-23,-17,-17], ![-13,-19,-21,-13]]
def smoothSupports8 : List SmoothSupport :=
  [![0,-34,-18,-40], ![-34,0,-20,-6], ![-36,0,-20,-4], ![-18,-20,0,-22],
   ![-20,-20,0,-20], ![-40,-4,-20,0], ![-16,-18,-2,-24], ![-38,-2,-18,-2]]
def smoothSupports9 : List SmoothSupport :=
  [![0,-20,-26,-14], ![0,-20,-36,-4], ![-20,0,-32,-20], ![-26,-32,0,-40],
   ![-4,-20,-40,0], ![-7,-13,-19,-21], ![-2,-18,-38,-2], ![-14,-6,-26,-14]]
def smoothSupports10 : List SmoothSupport :=
  [![0,-40,-32,-20], ![-40,0,-34,-18], ![-32,-34,0,-40], ![-20,-20,-40,0],
   ![-22,-18,-40,0], ![-6,-34,-26,-14], ![-19,-21,-13,-27], ![-34,-6,-28,-12]]

def smoothChartCellLists : List (List SmoothCell) :=
  [smoothPatternA, smoothPatternB, smoothPatternC, smoothPatternA, smoothPatternB,
   smoothPatternA, smoothPatternD, smoothPatternE, smoothPatternF, smoothPatternG]

def smoothChartSupportLists : List (List SmoothSupport) :=
  [smoothSupports1, smoothSupports2, smoothSupports3, smoothSupports4, smoothSupports5,
   smoothSupports6, smoothSupports7, smoothSupports8, smoothSupports9, smoothSupports10]

def smoothChartWeights : List SmoothWeights :=
  [smoothWeights1, smoothWeights2, smoothWeights3, smoothWeights4, smoothWeights5,
   smoothWeights6, smoothWeights7, smoothWeights8, smoothWeights9, smoothWeights10]

abbrev SmoothRayMap := Fin 10 → RefinedRay

def smoothRayMap1 : SmoothRayMap :=
  ![.original 0,.original 1,.original 2,.original 4,.midpoint .m01,
    .midpoint .m02,.midpoint .m04,.midpoint .m12,.midpoint .m14,.midpoint .m24]
def smoothRayMap2 : SmoothRayMap :=
  ![.original 1,.original 2,.original 4,.original 6,.midpoint .m12,
    .midpoint .m14,.midpoint .m16,.midpoint .m24,.midpoint .m26,.midpoint .m46]
def smoothRayMap3 : SmoothRayMap :=
  ![.original 2,.original 4,.original 5,.original 6,.midpoint .m24,
    .midpoint .m25,.midpoint .m26,.midpoint .m45,.midpoint .m46,.midpoint .m56]
def smoothRayMap4 : SmoothRayMap :=
  ![.original 0,.original 1,.original 3,.original 4,.midpoint .m01,
    .midpoint .m03,.midpoint .m04,.midpoint .m13,.midpoint .m14,.midpoint .m34]
def smoothRayMap5 : SmoothRayMap :=
  ![.original 1,.original 3,.original 4,.original 6,.midpoint .m13,
    .midpoint .m14,.midpoint .m16,.midpoint .m34,.midpoint .m36,.midpoint .m46]
def smoothRayMap6 : SmoothRayMap :=
  ![.original 0,.original 2,.original 3,.original 4,.midpoint .m02,
    .midpoint .m03,.midpoint .m04,.midpoint .m23,.midpoint .m24,.midpoint .m34]
def smoothRayMap7 : SmoothRayMap :=
  ![.original 2,.original 3,.original 4,.original 5,.midpoint .m23,
    .midpoint .m24,.midpoint .m25,.midpoint .m34,.midpoint .m35,.midpoint .m45]
def smoothRayMap8 : SmoothRayMap :=
  ![.original 1,.original 2,.original 3,.original 6,.midpoint .m12,
    .midpoint .m13,.midpoint .m16,.midpoint .m23,.midpoint .m26,.midpoint .m36]
def smoothRayMap9 : SmoothRayMap :=
  ![.original 2,.original 3,.original 5,.original 6,.midpoint .m23,
    .midpoint .m25,.midpoint .m26,.midpoint .m35,.midpoint .m36,.midpoint .m56]
def smoothRayMap10 : SmoothRayMap :=
  ![.original 3,.original 4,.original 5,.original 6,.midpoint .m34,
    .midpoint .m35,.midpoint .m36,.midpoint .m45,.midpoint .m46,.midpoint .m56]

def smoothChartRayMaps : List SmoothRayMap :=
  [smoothRayMap1, smoothRayMap2, smoothRayMap3, smoothRayMap4, smoothRayMap5,
   smoothRayMap6, smoothRayMap7, smoothRayMap8, smoothRayMap9, smoothRayMap10]

def smoothGlobalCones : List GlobalCone := globalMaximalCones.drop 1

def mappedSmoothRaySet (m : SmoothRayMap) : Finset RefinedRay :=
  Finset.univ.image m

def SmoothRegularityCertificate
    (w : SmoothWeights) (cells : List SmoothCell) (supports : List SmoothSupport) : Prop :=
  List.Forall₂ (fun c s => SupportsSmoothExactly w s c) cells supports

/-- Quantitative strict form of a smooth regularity certificate. -/
def SmoothStrictRegularityCertificate
    (w : SmoothWeights) (cells : List SmoothCell)
    (supports : List SmoothSupport) : Prop :=
  List.Forall₂ (fun c s => ∀ r, (¬ ∃ j, c j = r) →
    smoothSupportValue s r ≤ 2 * w r - 1) cells supports

/-- Every exact smooth regularity certificate supplies strict coherence. -/
theorem SmoothRegularityCertificate.strictCoherence
    {w : SmoothWeights} {cells : List SmoothCell}
    {supports : List SmoothSupport}
    (h : SmoothRegularityCertificate w cells supports) :
    SmoothStrictRegularityCertificate w cells supports := by
  induction h with
  | nil => exact .nil
  | cons hhead _ ih =>
      exact .cons (fun r hnot => hhead.unit_gap_of_not_vertex r hnot) ih

instance (w : SmoothWeights) (cells : List SmoothCell) (supports : List SmoothSupport) :
    Decidable (SmoothRegularityCertificate w cells supports) := by
  unfold SmoothRegularityCertificate
  infer_instance

set_option maxRecDepth 5000

theorem smoothPatternA_unimodular : smoothPatternA.Forall IsSmoothUnimodular := by decide
theorem smoothPatternB_unimodular : smoothPatternB.Forall IsSmoothUnimodular := by decide
theorem smoothPatternC_unimodular : smoothPatternC.Forall IsSmoothUnimodular := by decide
theorem smoothPatternD_unimodular : smoothPatternD.Forall IsSmoothUnimodular := by decide
theorem smoothPatternE_unimodular : smoothPatternE.Forall IsSmoothUnimodular := by decide
theorem smoothPatternF_unimodular : smoothPatternF.Forall IsSmoothUnimodular := by decide
theorem smoothPatternG_unimodular : smoothPatternG.Forall IsSmoothUnimodular := by decide

theorem smoothChart1_regular : SmoothRegularityCertificate smoothWeights1 smoothPatternA smoothSupports1 := by
  repeat first | apply List.Forall₂.nil | apply List.Forall₂.cons | decide
theorem smoothChart2_regular : SmoothRegularityCertificate smoothWeights2 smoothPatternB smoothSupports2 := by
  repeat first | apply List.Forall₂.nil | apply List.Forall₂.cons | decide
theorem smoothChart3_regular : SmoothRegularityCertificate smoothWeights3 smoothPatternC smoothSupports3 := by
  repeat first | apply List.Forall₂.nil | apply List.Forall₂.cons | decide
theorem smoothChart4_regular : SmoothRegularityCertificate smoothWeights4 smoothPatternA smoothSupports4 := by
  repeat first | apply List.Forall₂.nil | apply List.Forall₂.cons | decide
theorem smoothChart5_regular : SmoothRegularityCertificate smoothWeights5 smoothPatternB smoothSupports5 := by
  repeat first | apply List.Forall₂.nil | apply List.Forall₂.cons | decide
theorem smoothChart6_regular : SmoothRegularityCertificate smoothWeights6 smoothPatternA smoothSupports6 := by
  repeat first | apply List.Forall₂.nil | apply List.Forall₂.cons | decide
theorem smoothChart7_regular : SmoothRegularityCertificate smoothWeights7 smoothPatternD smoothSupports7 := by
  repeat first | apply List.Forall₂.nil | apply List.Forall₂.cons | decide
theorem smoothChart8_regular : SmoothRegularityCertificate smoothWeights8 smoothPatternE smoothSupports8 := by
  repeat first | apply List.Forall₂.nil | apply List.Forall₂.cons | decide
theorem smoothChart9_regular : SmoothRegularityCertificate smoothWeights9 smoothPatternF smoothSupports9 := by
  repeat first | apply List.Forall₂.nil | apply List.Forall₂.cons | decide
theorem smoothChart10_regular : SmoothRegularityCertificate smoothWeights10 smoothPatternG smoothSupports10 := by
  repeat first | apply List.Forall₂.nil | apply List.Forall₂.cons | decide

theorem smoothChartCellCounts :
    smoothChartCellLists.map List.length = [8,8,8,8,8,8,8,8,8,8] := by decide

theorem total_smooth_maximal_cells :
    (smoothChartCellLists.map List.length).sum = 80 := by decide

theorem total_global_maximal_cells : 80 + 16 = 96 := by norm_num

/-- All ten local weight vectors are literal pullbacks of the unique global
height function. -/
theorem smoothWeights_are_global_restrictions :
    (smoothChartRayMaps.zip smoothChartWeights).Forall fun mw =>
      ∀ i, globalSubdivisionHeight (mw.1 i) = mw.2 i := by
  decide

/-- Each local ten-ray indexing maps onto exactly the rays selected globally
for the corresponding smooth maximal cone. -/
theorem smoothRayMaps_cover_chartRays :
    (smoothChartRayMaps.zip smoothGlobalCones).Forall fun mc =>
      mappedSmoothRaySet mc.1 = chartRays mc.2 := by
  decide

end E11Paper1
