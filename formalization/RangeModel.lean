import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

open Real
noncomputable section
namespace Research.CatalanRange

/-- Coefficients of negative powers of sqrt(1-4z) divided by Catalan(n-1). -/
def coeff (n r : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 4*n-2
  | 2 => r
  | k+3 => coeff n r (k+1)*(2*n+(k+1:ℕ))/(k+1:ℕ)

/-- Four unnormalized moments from the Laurent coefficients of the Catalan generating function. -/
def rawMom (j : ℕ) (n r : ℝ) : ℝ :=
  match j with
  | 1 => (1:ℝ)/4*(-2) + (-1:ℝ)/4*(coeff n r 0) + (-1:ℝ)/4*(coeff n r 1) + (1:ℝ)/4*(coeff n r 2)
  | 2 => (-1:ℝ)/8*(-2) + (1:ℝ)/8*(coeff n r 0) + (1:ℝ)/8*(coeff n r 1) + (1:ℝ)/2*(coeff n r 2) + (-5:ℝ)/8*(coeff n r 3) + (-5:ℝ)/8*(coeff n r 4) + (5:ℝ)/8*(coeff n r 5)
  | 3 => (1:ℝ)/16*(-2) + (-1:ℝ)/16*(coeff n r 0) + (-1:ℝ)/16*(coeff n r 1) + (7:ℝ)/16*(coeff n r 2) + (-63:ℝ)/16*(coeff n r 3) + (27:ℝ)/16*(coeff n r 4) + (177:ℝ)/16*(coeff n r 5) + (-123:ℝ)/16*(coeff n r 6) + (-57:ℝ)/8*(coeff n r 7) + (45:ℝ)/8*(coeff n r 8)
  | 4 => (-1:ℝ)/32*(-2) + (1:ℝ)/32*(coeff n r 0) + (1:ℝ)/32*(coeff n r 1) + (1:ℝ)/2*(coeff n r 2) + (-407:ℝ)/32*(coeff n r 3) + (671:ℝ)/16*(coeff n r 4) + (727:ℝ)/16*(coeff n r 5) + (-459:ℝ)/2*(coeff n r 6) + (1029:ℝ)/32*(coeff n r 7) + (11193:ℝ)/32*(coeff n r 8) + (-5391:ℝ)/32*(coeff n r 9) + (-651:ℝ)/4*(coeff n r 10) + (3315:ℝ)/32*(coeff n r 11)
  | _ => 0

def polyMom (j : ℕ) (n r : ℝ) := rawMom j n r / (n*sqrt n)^j

def gapAt (l a b c d : ℝ) : ℝ :=
  1-(2120/1000)*a+(1657600/1000000)*b-(566040/1000000)*c+(71289/1000000)*d+
  l*(2120/1000-(1657600/1000000)*a+(566040/1000000)*b-(71289/1000000)*c-1/a)

def gapExpr (n r : ℝ) : ℝ := gapAt (log n/log 2/sqrt n) (polyMom 1 n r) (polyMom 2 n r)
  (polyMom 3 n r) (polyMom 4 n r)

end Research.CatalanRange
