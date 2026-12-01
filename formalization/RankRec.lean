import RankDigits

open Finset
namespace Research.CatalanGap
open Research.RankCompute

def conv (f : ℕ→ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => conv f n j + f j*f (n-j)

theorem conv_eq (f : ℕ→ℕ) (n j : ℕ) : conv f n j= ∑ i∈range j,f i*f (n-i) := by
  induction j with
  | zero => simp [conv]
  | succ j ih => simp [conv,ih,sum_range_succ]

theorem code_rec (m : ℕ) : countWeight base (m+1)=
    (conv (countWeight base) m (m+1)) <<< (400*(m+2)) := by
  rw [countWeight_succ,conv_eq,Finset.sum_range, Nat.shiftLeft_eq,pow_mul]
  exact mul_comm _ _
end Research.CatalanGap
