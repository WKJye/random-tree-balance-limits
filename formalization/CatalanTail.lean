import CatalanGap
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Real Set Finset
namespace Research.CatalanGap

def R (m : ℕ) := (4:ℝ)^m / (m.centralBinom:ℝ)

private theorem Rpos (m : ℕ) : 0<R m :=
  div_pos (pow_pos (by norm_num) _) (by exact_mod_cast m.centralBinom_pos)

theorem Rstep (m : ℕ) : R (m+1)=R m*(2*((m:ℝ)+1)/(2*m+1)) := by
  have h := Nat.succ_mul_centralBinom_succ m
  have H : ((m:ℝ)+1)*((m+1).centralBinom:ℝ)=2*(2*(m:ℝ)+1)*m.centralBinom := by exact_mod_cast h
  have p0 : (0:ℝ)<m.centralBinom := by exact_mod_cast m.centralBinom_pos
  have p1 : (0:ℝ)<(m+1).centralBinom := by exact_mod_cast (m+1).centralBinom_pos
  have p2 : 0<2*(m:ℝ)+1 := by positivity
  unfold R; rw [pow_succ]; field_simp
  nlinarith only [congrArg (fun x:ℝ=>x*(4:ℝ)^m*2) H]

theorem central_tail (m : ℕ) (hm : 16≤m) : R m<(9/5:ℝ)*sqrt m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hc : Nat.centralBinom 16=601080390 := by decide
    norm_num [R,hc]
  | succ m hm ih =>
    have mp :(0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
    have u := Real.sqrt_pos.mpr mp
    have v := Real.sqrt_pos.mpr (show 0<(m:ℝ)+1 by positivity)
    have s1 := Real.sq_sqrt mp.le
    have s2 := Real.sq_sqrt (show 0≤(m:ℝ)+1 by positivity)
    have factor : sqrt m * (2*((m:ℝ)+1)/(2*m+1)) < sqrt ((m:ℝ)+1) := by
      rw [← mul_div_assoc, div_lt_iff₀ (show 0 < 2*(m:ℝ)+1 by positivity)]
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      calc
        (√(m:ℝ)*(2*((m:ℝ)+1)))^2 = m*4*((m:ℝ)+1)^2 := by rw [mul_pow,s1]; ring
        _ < ((m:ℝ)+1)*(2*m+1)^2 := by nlinarith
        _ = (√((m:ℝ)+1)*(2*m+1))^2 := by rw [mul_pow,s2]
    rw [Rstep,Nat.cast_add,Nat.cast_one]
    have ip := mul_lt_mul_of_pos_right ih (show 0<2*((m:ℝ)+1)/(2*m+1) by positivity)
    nlinarith only [ip,factor]

theorem depth_upper {m : ℕ} (hm : 16≤m) (hR : 1<R m) :
    R m / (2*m) - 1/(R m-1) < (31/90:ℝ)/sqrt m := by
  have mr : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have u := sqrt_pos.mpr mr
  have e := sq_sqrt mr.le
  have b := central_tail m hm
  have p := Rpos m
  have g : 1/((9/5:ℝ)*sqrt m)<1/(R m-1) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have z := div_lt_div_of_pos_right b (show 0<2*(m:ℝ) by positivity)
  have id : (9/5:ℝ)*sqrt m/(2*m)-1/((9/5:ℝ)*sqrt m)=(31/90:ℝ)/sqrt m := by
    field_simp; nlinarith
  linarith

def T (x : ℝ) := log x / sqrt (x-1)
theorem T_anti : AntitoneOn T (Ici 8) := by
  have D (x : ℝ) (hx : 8≤x) : HasDerivAt T
      ((x⁻¹*sqrt (x-1)-log x*(1/(2*sqrt (x-1))))/(sqrt (x-1))^2) x := by
    have p : 0<x-1 := by linarith
    have g := ((hasDerivAt_id x).sub_const 1).sqrt p.ne'
    convert (Real.hasDerivAt_log (show x≠0 by linarith)).div g (sqrt_pos.mpr p).ne' using 1 <;> ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun x hx => (D x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (D x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have h8 : 8≤x := interior_subset hx
    rw [(D x h8).deriv]
    have hp : 0<x := by linarith
    have q : 0<x-1 := by linarith
    have logx : 2<log x := by
      have u := log_le_log (by norm_num : (0:ℝ)<2^3) (show (2:ℝ)^3≤x by norm_num; exact h8)
      rw [log_pow] at u; norm_num at u; linarith [Real.log_two_gt_d9]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have ss := sqrt_pos.mpr q
    have eq := sq_sqrt q.le
    rw [sub_nonpos]
    apply (mul_le_mul_right (show 0<x*(2*sqrt (x-1)) by positivity)).mp
    calc
      _ = 2*(sqrt (x-1))^2 := by
        calc _ = sqrt (x-1)*(2*sqrt (x-1)) := by field_simp; ring
             _ = _ := by ring
      _ ≤ log x*x := by nlinarith only [eq,mul_le_mul_of_nonneg_right logx.le hp.le]
      _ = _ := by field_simp; ring

theorem large_cutoff {n : ℕ} (hn : 2^17 ≤ n) :
    (31/90:ℝ)*((log n)/(log 2))/sqrt ((n:ℝ)-1)<(17082/1000000:ℝ) := by
  have H : ((2:ℝ)^17)≤n := by exact_mod_cast hn
  have base : (8:ℝ)≤(2:ℝ)^17 := by norm_num
  have l := T_anti base (base.trans H) H
  dsimp [T] at l
  rw [log_pow] at l
  have sq : 360 < sqrt ((2:ℝ)^17-1) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have c := Real.log_pos (by norm_num : (1:ℝ)<2)
  have p : 0<sqrt ((2:ℝ)^17-1) := by linarith
  have l2 : ((17:ℝ)*log 2)/sqrt ((2:ℝ)^17-1) < (17*log 2)/360 :=
    div_lt_div_of_pos_left (by positivity) (by norm_num) sq
  have h := (div_lt_iff₀ c).mpr (show log n/sqrt ((n:ℝ)-1)<((17:ℝ)/360)*log 2 by
    push_cast at l; linarith only [l,l2])
  calc
    _ = (31/90:ℝ)*((log n / sqrt ((n:ℝ)-1))/log 2) := by ring
    _ < (31/90:ℝ)*(17/360) := mul_lt_mul_of_pos_left h (by norm_num)
    _ < _ := by norm_num

end Research.CatalanGap
