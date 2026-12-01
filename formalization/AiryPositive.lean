import AiryMean
noncomputable section
open Real Filter MeasureTheory Finset
open scoped Topology
namespace Research.Airy
open Catalan CatalanGap

/-- A bounded continuous minorant of the strict Jensen remainder on the positive half-line. -/
private def test (b : ℝ) : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
  ⟨fun x=>min 1 ((x-b)^2/(1+|x|)),by apply continuous_const.min;exact ((continuous_id.sub continuous_const).pow 2).div (continuous_const.add continuous_id.abs) (fun x=>by change (1:ℝ)+|x|≠0;linarith [abs_nonneg x])⟩ 1 (by
    intro x y
    dsimp only [ContinuousMap.coe_mk,Real.dist_eq]
    have limits (x : ℝ) : 0≤min 1 ((x-b)^2/(1+|x|)) ∧ min 1 ((x-b)^2/(1+|x|))≤1 :=
      ⟨le_min zero_le_one (div_nonneg (sq_nonneg _) (by positivity)),min_le_left _ _⟩
    rw [abs_le];constructor <;> linarith [limits x,limits y])

private lemma test_bound {x : ℝ} (b : ℝ) (xp : 0<x) :
    test b x≤x-2*b+b^2*x⁻¹ := by
  change min 1 ((x-b)^2/(1+|x|))≤_
  rw [abs_of_pos xp]
  calc
    _ ≤ (x-b)^2/(1+x) := min_le_right _ _
    _ ≤ (x-b)^2/x := div_le_div_of_nonneg_left (sq_nonneg _) xp (by linarith)
    _ = x-2*b+b^2*x⁻¹ := by field_simp;ring

private lemma test_positive (A : ProbabilityMeasure ℝ) [NoAtoms (A : Measure ℝ)] (b : ℝ) :
    0<∫ x,test b x ∂(A : Measure ℝ) := by
  have ne : ∀ᵐ x : ℝ ∂(A:Measure ℝ), x≠b := by
    rw [ae_iff]; simpa using (measure_singleton (μ:=(A:Measure ℝ)) b)
  have pt : ∀ᵐ x ∂(A:Measure ℝ),0<test b x := by
    filter_upwards [ne] with x h
    change 0<min 1 ((x-b)^2/(1+|x|))
    exact lt_min zero_lt_one (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (by positivity))
  have nn := pt.mono (fun _ h=>h.le)
  apply lt_of_le_of_ne (integral_nonneg_of_ae nn)
  intro eq
  have z := (integral_eq_zero_iff_of_nonneg_ae nn ((test b).integrable (μ:=(A:Measure ℝ)))).mp eq.symm
  obtain ⟨x,p,zero⟩ := (pt.and z).exists
  exact p.ne' zero

private lemma integrate_test_tree (n : ℕ) (b : ℝ) :
    (∫ x, test b x ∂(law n : Measure ℝ)) ≤
      (∫ x, x ∂(law n : Measure ℝ))-2*b+b^2*(∫ x : ℝ,x⁻¹ ∂(law n : Measure ℝ)) := by
  rw [law_avg n _ (test b).continuous.measurable,law_avg n (fun x:ℝ=>x) measurable_id,law_avg n (fun x:ℝ=>x⁻¹) measurable_inv]
  have le := avg_mono (fun t : Samples n=>test_bound b ((scale_pos n).trans_le (norm_lower t)))
  apply le.trans_eq
  dsimp only [avg];rw [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
  have card : (Fintype.card (Samples n):ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp;ring_nf;rw [mul_sum]

/-- No first-moment identity for the limit law is required. The finite-tree mean comes from
the marked-leaf counts and the non-atomic weak limit forces a strictly positive remainder. -/
theorem strict_from_width_and_weak {A : ProbabilityMeasure ℝ} [NoAtoms (A : Measure ℝ)]
    (positive : ∀ᵐ x ∂(A : Measure ℝ),0<x) (weak : Tendsto law atTop (𝓝 A))
    {C c : ℝ} (hC : 0≤C) (hc : 0<c)
    (W : ∀ n u,0<u →
      (uniform n : Measure (Samples n)).real {t | u≤(Catalan.width t:ℝ)} ≤ C*exp (-c*u^2/(2*(n+2:ℕ)-1:ℝ))) :
    (sqrt π)⁻¹ < normalizedConstant A := by
  let b := sqrt π
  have bp : 0<b := sqrt_pos.mpr pi_pos
  have mono := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak (test b)
  have invlim := (all_inverse_moments A positive weak hC hc W (q:=1) zero_lt_one).2
  simp only [Real.rpow_neg_one] at invlim
  have rhs := (first_moment_from_counts.sub (tendsto_const_nhds (x:=2*b))).add (invlim.const_mul (b^2))
  have bound := le_of_tendsto_of_tendsto' mono rhs (fun n=>integrate_test_tree n b)
  have gt := (test_positive A b).trans_le bound
  change 0<b-2*b+b^2*normalizedConstant A at gt
  apply (mul_lt_mul_left (sq_pos_of_pos bp)).mp
  calc
    b^2*b⁻¹=b := by field_simp;ring
    _ < _ := by linarith

theorem ratio_from_width_and_weak {A : ProbabilityMeasure ℝ} [NoAtoms (A : Measure ℝ)]
    (positive : ∀ᵐ x ∂(A : Measure ℝ),0<x) (weak : Tendsto law atTop (𝓝 A))
    {C c : ℝ} (hC : 0≤C) (hc : 0<c)
    (W : ∀ n u,0<u →
      (uniform n : Measure (Samples n)).real {t | u≤(Catalan.width t:ℝ)} ≤ C*exp (-c*u^2/(2*(n+2:ℕ)-1:ℝ))) :
    Tendsto (fun n => meanBalance n/(L (n+2)*normalizedConstant A)) atTop (𝓝 1) ∧
    Tendsto (fun n => gap n/(L (n+2)*(normalizedConstant A-(sqrt π)⁻¹))) atTop (𝓝 1) := by
  have p := strict_from_width_and_weak positive weak hC hc W
  have z : 0<normalizedConstant A := (inv_pos.mpr (sqrt_pos.mpr pi_pos)).trans p
  have h := balance_from_width_and_weak positive weak hC hc W
  have l := h.1.div_const (normalizedConstant A)
  have r := h.2.1.div_const (normalizedConstant A-(sqrt π)⁻¹)
  simpa only [div_self z.ne',div_self (sub_pos.mpr p).ne',←div_mul_eq_div_div] using And.intro l r

theorem gamma_ratio {P : ProbabilityMeasure ℝ}
    (excursionFormula : (∫ x : ℝ,x⁻¹ ∂(P:Measure ℝ)) =
      sqrt 8 * (sqrt π/2)*(3-16*π^3*sqrt 3/(Gamma (1/3))^6))
    (A : ProbabilityMeasure ℝ) (ident : A=P.map (measurable_const_mul (sqrt 8)).aemeasurable)
    [NoAtoms (A : Measure ℝ)]
    (positive : ∀ᵐ x ∂(A : Measure ℝ),0<x) (weak : Tendsto law atTop (𝓝 A))
    {C c : ℝ} (hC : 0≤C) (hc : 0<c)
    (W : ∀ n u,0<u →
      (uniform n : Measure (Samples n)).real {t | u≤(Catalan.width t:ℝ)} ≤ C*exp (-c*u^2/(2*(n+2:ℕ)-1:ℝ))) :
    (sqrt π)⁻¹<gammaConstant ∧
    Tendsto (fun n => meanBalance n/(L (n+2)*gammaConstant)) atTop (𝓝 1) ∧
    Tendsto (fun n => gap n/(L (n+2)*(gammaConstant-(sqrt π)⁻¹))) atTop (𝓝 1) := by
  have eq : normalizedConstant A=gammaConstant := ident ▸ normalized_gamma excursionFormula
  rw [←eq]
  exact ⟨strict_from_width_and_weak positive weak hC hc W,ratio_from_width_and_weak positive weak hC hc W⟩
end Research.Airy
