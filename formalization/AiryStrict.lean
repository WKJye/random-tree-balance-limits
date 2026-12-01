import Airy
open MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Research.Airy

/-- Strict Jensen inequality in the normalization used for the Airy limit. -/
theorem strict_constant {P : ProbabilityMeasure ℝ} [NoAtoms (P : Measure ℝ)] (lit : Literature P)
    (finiteMean : Integrable (fun x : ℝ => x) (P : Measure ℝ))
    (mean : (∫ x : ℝ, x ∂(P : Measure ℝ))=sqrt π) :
    (sqrt π)⁻¹ < normalizedConstant P := by
  let b := sqrt π
  have bpos : 0<b := sqrt_pos.mpr pi_pos
  have ne : ∀ᵐ x : ℝ ∂(P:Measure ℝ), x≠b := by
    rw [ae_iff]; simpa using (measure_singleton (μ:=(P:Measure ℝ)) b)
  obtain ⟨C,c,hC,hc,H⟩ := lit.width
  have ip : Integrable (fun x : ℝ => x⁻¹) (P : Measure ℝ) := by
    simpa only [Real.rpow_neg_one] using (Catalan.all_inverse_moments P lit.positive lit.weakLimit hC hc H (q:=1) zero_lt_one).1
  let f := fun x : ℝ => x-2*b+b^2*x⁻¹
  have fp : ∀ᵐ x ∂(P : Measure ℝ), 0<f x := by
    filter_upwards [lit.positive,ne] with x xp neq
    have square := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr neq)) xp
    exact (show f x = (x-b)^2/x by dsimp [f];field_simp [xp.ne'];ring).symm ▸ square
  have fi : Integrable f (P : Measure ℝ) := (finiteMean.sub (integrable_const _)).add (ip.const_mul _)
  have pos : 0<(∫ x, f x ∂(P : Measure ℝ)) := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae (fp.mono fun _ h => h.le)) ?_
    intro z
    have eq := (integral_eq_zero_iff_of_nonneg_ae (fp.mono fun _ h => h.le) fi).mp z.symm
    obtain ⟨x,hp,hz⟩ := (fp.and eq).exists
    exact hp.ne' hz
  change 0<(∫ x : ℝ, (x-2*b)+b^2*x⁻¹ ∂(P : Measure ℝ)) at pos
  rw [integral_add (f:=fun x : ℝ => x-2*b) (g:=fun x : ℝ => b^2*x⁻¹) (finiteMean.sub (integrable_const _)) (ip.const_mul _),integral_sub (f:=fun x : ℝ => x) (g:=fun _ : ℝ => 2*b) finiteMean (integrable_const _), integral_const, integral_const_mul, mean] at pos
  simp at pos
  change b⁻¹<∫ x : ℝ, x⁻¹ ∂(P : Measure ℝ)
  have e : b*b⁻¹=1 := mul_inv_cancel₀ bpos.ne'
  change 0<b-2*b+b^2*(∫ x : ℝ, x⁻¹ ∂(P : Measure ℝ)) at pos
  apply (mul_lt_mul_left (sq_pos_of_pos bpos)).mp
  calc b^2*b⁻¹ = b := by linear_combination b*e
       _ < _ := by linarith

end Research.Airy
