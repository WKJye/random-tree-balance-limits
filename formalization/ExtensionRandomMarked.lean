import MarkedExpect
import Mathlib.Analysis.PSeries

/-! Exact second inverse moment of the depth of a uniformly marked leaf
on the uniform plane binary tree. The series use the number of internal
vertices as their size parameter. -/
noncomputable section
open PowerSeries Finset
namespace Research.RandomMarked
open Research.Catalan Research.CatalanGap Research.MarkedSeries Research.MarkedProfile

/-- Coefficients of the series weighting a marked leaf by 1/depth. -/
private def H : PS := PowerSeries.mk fun m =>
  if m=0 then 0 else (4:ℝ)^m/(2*m)

private theorem Hcoeff (m : ℕ) : coeff ℝ (m+1) H =
    (4:ℝ)^(m+1)/(2*((m:ℝ)+1)) := by simp [H,coeff_mk]

private theorem harmonic_agrees {m k : ℕ} (hk : m ≤ k) :
    coeff ℝ m (harmonic k) = coeff ℝ m H := by
  rw [← Nat.add_sub_of_le hk]
  generalize k-m = t
  induction t with
  | zero =>
    simp only [Nat.add_zero]
    cases m with
    | zero => simp [harmonic,H,coeff_mk]
    | succ m =>
      rw [Hcoeff, harmonic, map_sum]
      simp only [coeff_C_mul,← div_eq_inv_mul]
      exact recip_coeff m
  | succ t ih =>
    rw [show m+(t+1) = (m+t)+1 by omega, harmonic, sum_range_succ, map_add,
      coeff_C_mul, show coeff ℝ m (A^(m+t+1))=0 by
        simpa only [mul_one] using vanish (m+t+1) m (by omega) 1, mul_zero, add_zero]
    exact ih

private theorem derivHinf : derivative ℝ H=2*Y := by
  ext m
  rw [coeff_derivative,Hcoeff,show (2:PS)*Y=Y+Y by ring,map_add,Y,coeff_mk]
  rw [pow_succ]
  field_simp
  ring

private theorem DU : (1-4*X)*derivative ℝ U = 2*U := by
  have h := congrArg (derivative ℝ) Uinv
  simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, zero_sub,
    smul_eq_mul, deriv_A] at h
  rw [← square]
  linear_combination (1-A)*h + (2*U)*Uinv

private theorem Uzero : coeff ℝ 0 U=1 := by
  simp [coeff_zero_eq_constantCoeff,U,Y,A,constantCoeff_mk]

/-- Coefficient recurrence of (1−4X)F' = 2F + G. -/
private theorem coefficient_step (F G : PS) (hg : (1-4*X)*derivative ℝ F = 2*F + G) (m : ℕ) :
    ((m:ℝ)+1)*coeff ℝ (m+1) F = (4*m+2)*coeff ℝ m F + coeff ℝ m G := by
  have h := congrArg (coeff ℝ m) hg
  rw [show ((1:PS)-4*X)*derivative ℝ F =
      derivative ℝ F - PowerSeries.C ℝ 4 * (X * derivative ℝ F) by
        change (1-4*X)*_ = _ - 4*(X*_); ring,
    show (2:PS)*F=F+F by ring, map_add, map_add, map_sub, coeff_C_mul, coeff_derivative] at h
  have hshift : coeff ℝ m (X * derivative ℝ F) = (m:ℝ)*coeff ℝ m F := by
    cases m with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
  rw [hshift] at h
  linarith only [h]

private theorem Ucoeff (m : ℕ) : coeff ℝ m U = (m.centralBinom:ℝ) := by
  induction m with
  | zero => simp [Uzero]
  | succ m ih =>
    have h := coefficient_step U 0 (by simpa using DU) m
    rw [ih, map_zero, add_zero] at h
    have hc : ((m:ℝ)+1)*((m+1).centralBinom:ℝ) = 2*(2*(m:ℝ)+1)*m.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    apply (mul_left_cancel₀ (by positivity : (m:ℝ)+1 ≠ 0))
    linarith only [h,hc]

private theorem DHU : (1-4*X)*derivative ℝ (H*U)=2*(H*U)+2*U := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivHinf]
  linear_combination H*DU + (2*U)*geometric

/-- Odd harmonic sum 1 + 1/3 + ... + 1/(2m−1). -/
def oddSum (m : ℕ) : ℝ := ∑ i ∈ range m, 1 / (2*(i:ℝ)+1)

private theorem HUcoeff (m : ℕ) : coeff ℝ m (H*U) = (m.centralBinom:ℝ)*oddSum m := by
  induction m with
  | zero => simp [coeff_zero_eq_constantCoeff,H,constantCoeff_mk,oddSum]
  | succ m ih =>
    have h := coefficient_step (H*U) (2*U) DHU m
    rw [ih, show (2:PS)*U=U+U by ring, map_add, Ucoeff] at h
    have hc : ((m:ℝ)+1)*((m+1).centralBinom:ℝ) = 2*(2*(m:ℝ)+1)*m.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    apply (mul_left_cancel₀ (by positivity : (m:ℝ)+1 ≠ 0))
    have ho : oddSum (m+1) = oddSum m + 1/(2*(m:ℝ)+1) := Finset.sum_range_succ _ _
    rw [h, ← mul_assoc ((m:ℝ)+1) ((m+1).centralBinom:ℝ), hc, ho]
    field_simp
    ring

private def squared (k : ℕ) : PS := ∑ j ∈ range k,
  PowerSeries.C ℝ (((j:ℝ)+1)⁻¹)^2 * A^(j+1)

private theorem scaled_deriv_A : 2*X*derivative ℝ A = (1+U)*A := by
  rw [deriv_A]
  linear_combination U*square + A*Uinv

private theorem derivSquared (k : ℕ) : 2*X*derivative ℝ (squared k) =
    (1+U)*harmonic k := by
  unfold squared harmonic
  rw [map_sum,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [show (PowerSeries.C ℝ (((j:ℝ)+1)⁻¹))^2 =
      PowerSeries.C ℝ ((((j:ℝ)+1)⁻¹)^2) by rw [map_pow], Derivation.leibniz,derivative_C,
      smul_zero,add_zero,Derivation.leibniz_pow]
  simp only [smul_eq_mul,add_tsub_cancel_right,nsmul_eq_mul,Nat.cast_succ]
  let d : PS := PowerSeries.C ℝ (((j:ℝ)+1)⁻¹)
  have hd : d*((j:PS)+1)=1 := by
    rw [←map_natCast (PowerSeries.C ℝ) j,←map_one (PowerSeries.C ℝ),←map_add]
    dsimp [d]; rw [←map_mul,inv_mul_cancel₀ (by positivity),map_one]
  rw [map_pow, pow_succ A j]
  change 2*X*(d^2*(((j:PS)+1)*(A^j*derivative ℝ A))) = (1+U)*(d*(A^j*A))
  linear_combination (d*A^j)*scaled_deriv_A + (2*X*d*A^j*derivative ℝ A)*hd

/-- The full uniform (tree,leaf) law: no weak limit or asymptotic input. -/
theorem mean_marked_inverse_square (n : ℕ) :
    avg (fun t : Samples n => avg (fun i : Fin (n+2) => ((depth t i:ℝ)⁻¹)^2)) =
      (2*oddSum (n+1) + R (n+1)/((n:ℝ)+1))/(4*((n:ℝ)+1)) := by
  have h := congrArg (coeff ℝ (n+1)) (derivSquared (n+1))
  have heq : coeff ℝ (n+1) ((1+U)*harmonic (n+1)) = coeff ℝ (n+1) (H+H*U) := by
    rw [show H+H*U=(1+U)*H by ring, coeff_mul, coeff_mul]
    apply sum_congr rfl
    intro ab hab
    have hh := Finset.mem_antidiagonal.mp hab
    rw [harmonic_agrees (m:=ab.2) (by omega)]
  rw [heq,map_add,Hcoeff,HUcoeff,show (2:PS)*X*derivative ℝ (squared (n+1)) =
    PowerSeries.C ℝ 2*(X*derivative ℝ (squared (n+1))) by change (2:PS)*X*_ = 2*(X*_); ring, coeff_C_mul,coeff_succ_X_mul,
    coeff_derivative, squared,map_sum] at h
  simp only [←map_pow, coeff_C_mul, Nat.cast_succ] at h
  have hh := by_depth n (fun d => ((d:ℝ)⁻¹)^2)
  rw [sum_range_succ'] at hh
  simp only [Nat.cast_zero,inv_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_mul,add_zero,Nat.cast_succ,coefficients] at hh
  have hcard : ((n:ℝ)+2)*Fintype.card (Samples n) = ((n+1).centralBinom:ℝ) := by
    exact_mod_cast total_marks n
  have hc : (0:ℝ)<Fintype.card (Samples n) := by exact_mod_cast Fintype.card_pos
  have hb : (0:ℝ)<(n+1).centralBinom := by exact_mod_cast Nat.centralBinom_pos _
  unfold avg R
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat,←sum_div]
  rw [hh, div_div, hcard]
  generalize (∑ x ∈ range (n+1), ((x:ℝ)+1)⁻¹^2 * coeff ℝ (n+1) (A^(x+1))) = total at h ⊢
  field_simp at h ⊢
  linear_combination ((n+1).centralBinom:ℝ)*h

open Filter

/-- Mean depth of the remaining leaves when the marked leaf i is omitted. -/
def otherMean {n : ℕ} (t : Samples n) (i : Fin (n+2)) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, (depth t j:ℝ)) / ((n:ℝ)+1)

/-- In an N-leaf tree, put 1−N⁻² on leaf i, and distribute the remaining
N⁻² equally over the other N−1 leaves. -/
def dominantMean {n : ℕ} (t : Samples n) (i : Fin (n+2)) : ℝ :=
  (1 - 1/((n:ℝ)+2)^2)*(depth t i:ℝ) + (1/((n:ℝ)+2)^2)*otherMean t i

open private Research.MarkedProfile.bound_depths from MarkedExpect in
private theorem otherMean_bounds {n : ℕ} (t : Samples n) (i : Fin (n+2)) :
    0 ≤ otherMean t i ∧ otherMean t i ≤ (n:ℝ)+2 := by
  unfold otherMean
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, ((n:ℝ)+2) := by
        apply sum_le_sum
        intro j _
        have hv : depth t j ∈ t.val.depths 0 := List.get_mem _ _
        have hh := Research.MarkedProfile.bound_depths t.val 0 _ hv
        rw [t.property, zero_add] at hh
        exact_mod_cast hh.le
      _ = _ := by
        simp [Finset.card_erase_of_mem (mem_univ i), nsmul_eq_mul]
        ring

private theorem dominant_bounds {n : ℕ} (t : Samples n) (i : Fin (n+2)) :
    0 < dominantMean t i ∧ dominantMean t i ≤ 2*(depth t i:ℝ) := by
  let N := (n:ℝ)+2
  have hN : 1 < N := by dsimp [N]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hNpos := zero_lt_one.trans hN
  have he : 0 < 1/N^2 := by positivity
  have hep : 1/N^2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have hd : (1:ℝ) ≤ depth t i := by exact_mod_cast depth_pos t i
  obtain ⟨hlo,hhi⟩ := otherMean_bounds t i
  change 0 < (1-1/N^2)*(depth t i:ℝ) + (1/N^2)*otherMean t i ∧
    (1-1/N^2)*(depth t i:ℝ) + (1/N^2)*otherMean t i ≤ 2*(depth t i:ℝ)
  constructor
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hep) (zero_lt_one.trans_le hd))
      (mul_nonneg he.le hlo)
  · have hu := mul_le_mul_of_nonneg_left (show otherMean t i ≤ N from hhi) he.le
    have hsmall : (1/N^2)*N ≤ 1 := by
      rw [show (1/N^2)*N=1/N by field_simp; ring]
      exact (div_le_one hNpos).mpr hN.le
    nlinarith [mul_nonneg he.le (zero_le_one.trans hd)]

private theorem oddSum_diverges : Tendsto (fun n => oddSum (n+1)) atTop atTop := by
  apply tendsto_atTop_mono _ ((Real.tendsto_sum_range_one_div_nat_succ_atTop).const_mul_atTop
    (show (0:ℝ)<1/2 by norm_num))
  intro n
  unfold oddSum
  rw [Finset.mul_sum,sum_range_succ]
  refine (sum_le_sum fun i (_ : i ∈ range n) => ?_).trans (le_add_of_nonneg_right (by positivity))
  have hd : (0:ℝ) < 2*(i:ℝ)+1 := by positivity
  calc
    (1/2:ℝ)*(1/((i:ℝ)+1)) = 1/(2*((i:ℝ)+1)) := by field_simp
    _ ≤ 1/(2*(i:ℝ)+1) := one_div_le_one_div_of_le hd (by linarith)

/-- At the critical exponent two the normalized score for the stated
positive N-dependent abundance vector has divergent second moment.
N·L⁻² is exactly (√N J/H)² on the binary tree. -/
theorem dominant_critical_diverges :
    Tendsto (fun n : ℕ => ((n:ℝ)+2) * avg (fun t : Samples n =>
      avg (fun i : Fin (n+2) => ((dominantMean t i)⁻¹)^2))) atTop atTop := by
  apply tendsto_atTop_mono _ (oddSum_diverges.const_mul_atTop (show (0:ℝ)<1/8 by norm_num))
  intro n
  have hpoint (t : Samples n) (i : Fin (n+2)) :
      ((depth t i:ℝ)⁻¹)^2 / 4 ≤ ((dominantMean t i)⁻¹)^2 := by
    obtain ⟨hp,hb⟩ := dominant_bounds t i
    have hi := inv_anti₀ hp hb
    have hs := pow_le_pow_left₀ (inv_nonneg.mpr (hp.le.trans hb)) hi 2
    simpa only [mul_inv_rev, mul_pow, div_pow, inv_pow, show (2:ℝ)^2 = 4 by norm_num,
      div_eq_mul_inv] using hs
  have hmean := avg_mono (fun t : Samples n => avg_mono (hpoint t))
  have havg {α : Type} [Fintype α] (f : α → ℝ) :
      avg (fun i => f i/4) = (avg f)/4 := by
    unfold avg; rw [← sum_div]; ring
  let f := fun (t : Samples n) (i : Fin (n+2)) => ((depth t i:ℝ)⁻¹)^2
  change avg (fun t : Samples n => avg (fun i => f t i /4)) ≤ _ at hmean
  simp_rw [havg (f _)] at hmean
  rw [havg (fun t => avg (f t)), show avg (fun t => avg (f t)) = _ from mean_marked_inverse_square n] at hmean
  let E := avg (fun t : Samples n => avg (fun i : Fin (n+2) => ((dominantMean t i)⁻¹)^2))
  change (2*oddSum (n+1)+R (n+1)/((n:ℝ)+1))/(4*((n:ℝ)+1))/4 ≤ E at hmean
  have hr : 0 ≤ R (n+1)/((n:ℝ)+1) := by unfold R; positivity
  have he : 0 ≤ E := by unfold E avg; positivity
  change (1/8:ℝ)*oddSum (n+1) ≤ ((n:ℝ)+2)*E
  rw [div_le_iff₀ (by norm_num), div_le_iff₀ (by positivity)] at hmean
  nlinarith

end Research.RandomMarked
