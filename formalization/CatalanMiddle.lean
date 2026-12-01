import CatalanMomentBridge
import CatalanFourMoments
open Real
noncomputable section
namespace Research.CatalanSeries
open Catalan CatalanGap CatalanRange

theorem actual_raw (m j : ℕ) (hj : 1≤j) (hj' : j≤4) :
    avCoeff m (M j)=rawMom j (m+1:ℕ) (coefR (m+1)) := by
  have zero : coeff (m+1:ℕ) (coefR (m+1)) 0=0 := rfl
  interval_cases j
  all_goals first | rw [moment_1_0] | rw [moment_2_0] | rw [moment_3_0] | rw [moment_4_0]
  all_goals
    simp only [rawMom,av_add,av_Cmul,av_one,av_Z,powers_coeff,zero]
    push_cast;ring

theorem actual_poly (n j : ℕ) (hj : 1≤j) (hj' : j≤4) :
    avg (fun t : Samples n => normS t^j) = polyMom j (n+2:ℕ) (coefR (n+2)) := by
  rw [norm_moment,actual_raw (n+1) j hj hj'];rfl

theorem actual_gap_le (n : ℕ) :
    gap n ≤ gapExpr (n+2:ℕ) (coefR (n+2)) := by
  simpa only [actual_poly n 1 (by decide) (by decide),actual_poly n 2 (by decide) (by decide),
    actual_poly n 3 (by decide) (by decide),actual_poly n 4 (by decide) (by decide),gapExpr,L]
    using gap_four n
end Research.CatalanSeries
