import CatalanParam
import CatalanTail

open PowerSeries Finset Real
open scoped PowerSeries
noncomputable section
namespace Research.CatalanSeries
open CatalanGap Catalan
/-- The coefficient with m+1 leaves, divided by the number of ordered full trees. -/
def avCoeff (m : ℕ) (f : PS) : ℝ := ((coeff ℚ (m+1) f : ℚ):ℝ)/(catalan m:ℝ)
lemma cat_pos (m : ℕ) : 0<(catalan m:ℝ) := by
  rw [←level_count]; have : Nonempty (Level m) := by
    cases m with
    | zero => exact ⟨⟨.leaf,rfl⟩⟩
    | succ n => exact (inferInstance : Nonempty (Samples n))
  exact_mod_cast Fintype.card_pos
@[simp] theorem av_add (m : ℕ) (f g : PS) : avCoeff m (f+g)=avCoeff m f+avCoeff m g := by simp [avCoeff,add_div]
@[simp] theorem av_Cmul (m : ℕ) (c : ℚ) (f : PS) : avCoeff m (C ℚ c*f)=(c:ℝ)*avCoeff m f := by simp [avCoeff,coeff_C_mul,mul_div_assoc]
@[simp] theorem av_one (m : ℕ) : avCoeff m 1=0 := by simp [avCoeff,coeff_one]
@[simp] theorem av_base (m : ℕ) : avCoeff m (M 0)=1 := by
  rw [avCoeff,M,coeff_succ_X_mul,coeff_mk]
  simp [r,level_count,(cat_pos m).ne']
theorem av_Z (m : ℕ) : avCoeff m Z= -2 := by
  have h:Z=1+((C ℚ (-2))*M 0) := by unfold Z; rw [map_neg,show C ℚ (2:ℚ)=(2:PS) from rfl]; ring
  rw [h,av_add,av_Cmul,av_one,av_base];norm_num
lemma av_D (m : ℕ) (f : PS) : avCoeff m (D f)=(m+1:ℕ)*avCoeff m f := by
  simp [avCoeff,coeff_D,mul_div_assoc]
theorem av_Y (m : ℕ) : avCoeff m Y=4*(m+1:ℕ)-2 := by
  have h : Z+ C ℚ (-2)*(D Z)=Y := by rw [map_neg,show C ℚ (2:ℚ)=(2:PS) from rfl]; linear_combination -D_Z
  rw [←h,av_add,av_Cmul,av_D,av_Z];push_cast;ring
lemma ysq_geom : Y^2=1+4*X*Y^2 := by
  linear_combination -Y^2*Zsq+(Z*Y+1)*ZY
theorem ysq_coeff (n : ℕ) : coeff ℚ n (Y^2)=4^n := by
  induction n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply,Y,Z,M,constantCoeff_inv]
  | succ n ih =>
    have h:=congrArg (coeff ℚ (n+1)) ysq_geom
    rw [show (4:PS)*X*Y^2=C ℚ 4*(X*Y^2) by rw [show C ℚ 4=(4:PS) from rfl];ring,map_add,coeff_one,if_neg (by omega),
      coeff_C_mul,coeff_succ_X_mul,ih] at h
    rw [h,pow_succ];ring
def coefR (n : ℕ) : ℝ := (4:ℝ)^n/(catalan (n-1):ℝ)
theorem av_Y2 (m : ℕ) : avCoeff m (Y^2)=coefR (m+1) := by simp [avCoeff,ysq_coeff,coefR]
theorem coefR_formula (m : ℕ) : coefR (m+1)=4*(m+1:ℕ)*R m := by
  have h:=succ_mul_catalan_eq_centralBinom m
  have b : 0<(m.centralBinom:ℝ) := by exact_mod_cast Nat.centralBinom_pos m
  have e : ((m+1:ℕ):ℝ)*(catalan m:ℝ)=m.centralBinom := by exact_mod_cast h
  simp only [coefR,Nat.add_sub_cancel,R,pow_succ]
  push_cast at e ⊢; field_simp [(cat_pos m).ne',b.ne'];linear_combination (-4*(4:ℝ)^m)*e
theorem coefR_one : coefR 1=4 := by norm_num [coefR,catalan_zero]
theorem coefR_next (n : ℕ) (hn : 1≤n) : coefR (n+1)=coefR n*(2*((n:ℝ)+1))/(2*(n:ℝ)-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [coefR_formula,coefR_formula,Rstep]
  push_cast; rw [show 2*((m:ℝ)+1)-1=2*m+1 by ring];field_simp;ring
theorem av_recur (m j : ℕ) :
    avCoeff m (Y^(j+3))=avCoeff m (Y^(j+1))*(2*(m+1:ℕ)+(j+1:ℕ))/(j+1:ℕ) := by
  have rel : 2*D (Y^(j+1)) = (j+1:ℕ)*(Y^(j+3)-Y^(j+1)) := by
    rw [D_pow,Nat.add_sub_cancel]
    linear_combination ((j+1:ℕ):PS)*Y^j*D_Y
  have h := congrArg (avCoeff m) rel
  have p (c : ℕ) (f : PS) : avCoeff m ((c:PS)*f)=(c:ℝ)*avCoeff m f := by
    simpa using av_Cmul m (c:ℚ) f
  have sub (f g : PS) : avCoeff m (f-g)=avCoeff m f-avCoeff m g := by simp [avCoeff,sub_div]
  rw [show (2:PS)=((2:ℕ):PS) by norm_num,p,p,sub,av_D] at h
  have nz : ((j+1:ℕ):ℝ)≠0 := by positivity
  apply (eq_div_iff nz).mpr
  linear_combination -h

end Research.CatalanSeries
