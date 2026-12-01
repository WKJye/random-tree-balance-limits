import CatalanCoefficients
import RangeModel
open PowerSeries Finset Real
open scoped PowerSeries
noncomputable section
namespace Research.CatalanSeries
open CatalanGap Catalan

theorem powers_coeff (m j : ℕ) : avCoeff m (Y^j)=
    CatalanRange.coeff (m+1:ℕ) (coefR (m+1)) j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [CatalanRange.coeff]
    | 1 => simpa only [pow_one,CatalanRange.coeff] using av_Y m
    | 2 => exact av_Y2 m
    | j+3 => rw [av_recur,ih (j+1) (by omega),CatalanRange.coeff]

theorem av_samples (n j : ℕ) : avCoeff (n+1) (M j)=
    avg (fun t : Samples n => (sackin t:ℝ)^j) := by
  rw [avCoeff,M,coeff_succ_X_mul,coeff_mk]
  have c : Fintype.card (Samples n)=catalan (n+1) := level_count (n+1)
  simp only [avg,c,r,Rat.cast_sum,Rat.cast_pow,Rat.cast_natCast]
  apply congrArg (fun x : ℝ => x/(catalan (n+1):ℝ))
  change (∑ t : Samples n, (path t.val:ℝ)^j)=_
  apply sum_congr rfl;intro i _;rw [real_sackin]

theorem norm_moment (n j : ℕ) :
    avg (fun t : Samples n => normS t^j)=avCoeff (n+1) (M j)/(((n+2:ℕ):ℝ)*sqrt (n+2:ℕ))^j := by
  rw [av_samples];unfold normS avg
  simp only [div_pow,←sum_div];ring

theorem gap_four (n : ℕ) :
    let f := fun j : ℕ => avg (fun t : Samples n => normS t^j)
    gap n ≤ CatalanRange.gapAt (L (n+2)) (f 1) (f 2) (f 3) (f 4) := by
  have lpos : 0<L (n+2) := by unfold L; exact div_pos (div_pos (log_pos (by exact_mod_cast (show 1<n+2 by omega))) (log_pos (by norm_num))) (sqrt_pos.mpr (by positivity))
  let a : ℝ := 1060/1000
  let b : ℝ := 267/1000
  have h:=moment_certificate (normS (n:=n)) lpos norm_lower a b
  change gap n ≤ _
  unfold gap
  have cc : ((Fintype.card (Samples n)):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine h.trans_eq ?_
  unfold CatalanRange.gapAt avg
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,pow_one]
  dsimp [a,b]
  field_simp [cc];ring

end Research.CatalanSeries
