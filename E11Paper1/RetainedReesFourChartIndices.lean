module

public import E11Paper1.RetainedReesSectorOneOriginal
public import E11Paper1.Chart4.BZeroSPQRReesAtlas

@[expose] public section

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
namespace RetainedReesIndices

def oldSparse : BZeroSpChart → E11Paper1.BZeroSpChart
  | .cA => .cA | .cB => .cB | .cC => .cC | .cD => .cD
  | .m1 => .m1 | .m2 => .m2 | .m3 => .m3 | .m4 => .m4

def oldP : BZeroSSChart → E11Paper1.BZeroSSChart
  | .u1 => .u1 | .u2 => .u2 | .u3 => .u3 | .u4 => .u4

def oldR : BZeroResSide → E11Paper1.BZeroResSide | .w => .w | .s => .s

theorem sparseSubst (c : BZeroSpChart) (k : Fin 6) :
    E11Paper1.bZeroSpSubst (oldSparse c) k = bZeroSpSubst c k := by
  cases c <;> fin_cases k <;> rfl

theorem pToric (c : BZeroSSChart) (k : Fin 4) :
    E11Paper1.bZeroSSToric (oldP c) k = bZeroSSToric c k := by
  cases c <;> fin_cases k <;> rfl

theorem rSubst (c : BZeroResSide) (k : Fin 6) :
    E11Paper1.bZeroResSubst (oldR c) k = bZeroResSubst c k := by
  cases c <;> fin_cases k <;> rfl

theorem sparse_three {A : Type} [CommRing A] [Algebra ℂ A] (x : Fin 4 → A) :
    opIncSparse 3 x = bZeroIncidenceSparse x := rfl

end RetainedReesIndices
end
end E11Paper1.Chart4
