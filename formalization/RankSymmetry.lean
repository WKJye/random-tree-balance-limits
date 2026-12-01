import RankRec
open Finset
namespace Research.CatalanGap

/-- The ordered root sum has equal summands on either side of its midpoint. -/
theorem conv_half (f : ℕ→ℕ) (m:ℕ) :
  conv f m (m+1)=2*conv f m ((m+1)/2)+(if m%2=0 then f (m/2)*f (m/2) else 0) := by
  rw [conv_eq,conv_eq]
  let k := (m+1)/2
  let j := (m+2)/2
  let a (i:ℕ) := f i*f (m-i)
  have hj : j+k=m+1 := by dsimp [j,k];omega
  have left : (∑ i∈range j,a i)=(∑ i∈range k,a i)+(if m%2=0 then f (m/2)*f (m/2) else 0) := by
    split_ifs with h
    · have hjk : j=k+1 := by dsimp [j,k];omega
      rw [hjk,sum_range_succ]
      have t : k=m/2 := by dsimp [k];omega
      have u : m-k=m/2 := by dsimp [k];omega
      rw [show a k=f k*f (m-k) from rfl,t] at *
      rw [u]
    · have hjk : j=k := by dsimp [j,k];omega
      rw [hjk,add_zero]
  have right : (∑ i∈range k,a (j+i))=∑ i∈range k,a i := by
    rw [←sum_range_reflect a k]
    apply sum_congr rfl
    intro i hi
    have h:=mem_range.mp hi
    unfold a
    have t : m-(j+i)=k-1-i := by dsimp [j,k] at *;omega
    have s : m-(k-1-i)=j+i := by dsimp [j,k] at *;omega
    rw [t,s,mul_comm]
  change (∑ i∈range (m+1),a i)=2*(∑ i∈range k,a i)+_
  rw [←hj,sum_range_add,left,right]
  omega
/-- Parenthesization of the left half used by the numeric certificate. -/
def halfTerms (f:ℕ→ℕ) (m:ℕ) : ℕ→ℕ
  | 0 => 0
  | 1 => f 0 * f m
  | j+2 => halfTerms f m (j+1)+f (j+1)*f (m-(j+1))

theorem halfTerms_eq (f:ℕ→ℕ) (m j:ℕ) : halfTerms f m j=conv f m j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    cases j with
    | zero => simp [conv,halfTerms]
    | succ j => rw [halfTerms,conv,ih]

theorem half_compute (f:ℕ→ℕ) (m:ℕ) :
  2*halfTerms f m ((m+1)/2)+(if m%2=0 then f (m/2)*f (m/2) else 0) = conv f m (m+1) := by
  rw [halfTerms_eq,conv_half f m]
end Research.CatalanGap
