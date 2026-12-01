import AiryStrict
import MarkedExpect
import Mathlib.Data.Real.Pi.Wallis

noncomputable section
open Real Filter MeasureTheory Finset
open scoped Topology
namespace Research.Airy
open Catalan CatalanGap MarkedProfile

/-- Wallis' product in the normalization of the marked-leaf counts. -/
theorem squared_ratio (m : ℕ) : R m ^ 2 = (2*(m:ℝ)+1)*Wallis.W m := by
  induction m with
  | zero => simp [R,Wallis.W,Nat.centralBinom_zero]
  | succ m ih =>
    rw [Rstep,Wallis.W_succ,mul_pow,ih,Nat.cast_succ]
    have h : 2*(m:ℝ)+1≠0 := by positivity
    have k : 2*(m:ℝ)+3≠0 := by positivity
    field_simp [h,k]
    ring

theorem first_moment_from_counts :
    Tendsto (fun n => ∫ x, x ∂(law n : Measure ℝ)) atTop (𝓝 (sqrt π)) := by
  let N := fun n : ℕ => ((n+2:ℕ):ℝ)
  have Npos (n : ℕ) : 0 < N n := by dsimp [N];positivity
  have Ngrow : Tendsto N atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have z : Tendsto (fun n => (N n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp Ngrow
  have sqz := z.sqrt
  rw [Real.sqrt_zero] at sqz
  have factor := (tendsto_const_nhds (x:=(2:ℝ))).sub z
  have wallis := Wallis.tendsto_W_nhds_pi_div_two.comp (tendsto_add_atTop_nat 1)
  have lim := (wallis.mul factor).sqrt
  rw [show π/2*(2-0)=π by ring] at lim
  have point (n : ℕ) : sqrt (Wallis.W (n+1)*(2-(N n)⁻¹))=R (n+1)/sqrt (N n) := by
    have ns := Npos n
    have rpos : 0<R (n+1) := div_pos (pow_pos (by norm_num) _)
      (by exact_mod_cast (n+1).centralBinom_pos)
    have e : Wallis.W (n+1)*(2-(N n)⁻¹)=(R (n+1))^2/(N n) := by
      rw [squared_ratio]
      field_simp [ns.ne']
      unfold N
      push_cast
      ring
    rw [e,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq rpos.le]
  have final := lim.sub sqz
  rw [sub_zero] at final
  apply final.congr
  intro n
  rw [law_avg n (fun x : ℝ => x) measurable_id]
  change sqrt (Wallis.W (n+1)*(2-(N n)⁻¹))-sqrt ((N n)⁻¹)=_
  rw [point,Real.sqrt_inv,←one_div,←sub_div,←(mean_marked n).2]
  unfold avg normS
  simp only [←sum_div,div_div,N,Nat.cast_add,Nat.cast_ofNat]
  ring

/-- The only asymptotic inputs for both balance limits are the positive atomless
weak limit and the width tail. The original finite-tree mean is computed above. -/
theorem balance_from_width_and_weak {A : ProbabilityMeasure ℝ} [NoAtoms (A : Measure ℝ)]
    (positive : ∀ᵐ x ∂(A : Measure ℝ),0<x) (weak : Tendsto law atTop (𝓝 A))
    {C c : ℝ} (hC : 0≤C) (hc : 0<c)
    (W : ∀ n u,0<u →
      (uniform n : Measure (Samples n)).real {t | u≤(Catalan.width t:ℝ)} ≤ C*exp (-c*u^2/(2*(n+2:ℕ)-1:ℝ))) :
    Tendsto (fun n => meanBalance n/L (n+2)) atTop (𝓝 (normalizedConstant A)) ∧
    Tendsto (fun n => gap n/L (n+2)) atTop (𝓝 (normalizedConstant A-(sqrt π)⁻¹)) ∧
    Tendsto gap atTop (𝓝 0) :=
  balance_limits ⟨positive,weak,first_moment_from_counts,⟨C,c,hC,hc,W⟩⟩
end Research.Airy
