import CatalanGap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

noncomputable section
open Real Filter MeasureTheory Set Finset
open scoped Topology
namespace Research.Airy
open Catalan CatalanGap
theorem law_avg (n : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂(law n : Measure ℝ))=avg (fun t : Samples n => f (normS t)) := by
  change (∫ x, f x ∂Measure.map (normS (n:=n)) (uniform n : Measure (Samples n)))=_
  rw [integral_map (measurable_of_finite (normS (n:=n))).aemeasurable hf.aestronglyMeasurable]
  rw [integral_fintype _ .of_finite]
  have H (i : Samples n) : (uniform n : Measure _).real {i}=(Fintype.card (Samples n):ℝ)⁻¹ := by
    change (((PMF.uniformOfFintype (Samples n)).toMeasure {i}).toReal) = _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),PMF.uniformOfFintype_apply,
      ENNReal.toReal_inv,ENNReal.toReal_natCast]
  simp_rw [H,smul_eq_mul]
  rw [←mul_sum]; unfold avg; ring

/-- Expected tree balance, computed leafwise from the Sackin statistic. -/
def meanBalance (n : ℕ) := avg (fun t : Samples n =>
  ((n+2:ℕ):ℝ)*(log (n+2:ℕ)/log 2)/(sackin t : ℝ))

theorem meanBalance_eq (n : ℕ) : meanBalance n = L (n+2)*avg (fun t : Samples n => (normS t)⁻¹) := by
  have hn : 0<((n+2:ℕ):ℝ) := by positivity
  have hs := sqrt_pos.mpr hn
  unfold meanBalance avg
  conv_rhs => rw [←mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro t _
  simp only [L,normS,inv_div]
  let N : ℝ := (n+2 : ℕ)
  change N*(log N/log 2)/(sackin t:ℝ)=(log N/log 2/sqrt N)*(N*sqrt N/(sackin t:ℝ))
  have sq : sqrt N≠0 := hs.ne'
  calc
    _ = (N*(log N/log 2)/(sackin t:ℝ))*(sqrt N*(sqrt N)⁻¹) := by rw [mul_inv_cancel₀ sq,mul_one]
    _ = _ := by ring

theorem scale_pos (n : ℕ) : 0<L (n+2) :=
  div_pos (div_pos (log_pos (by exact_mod_cast (show 1<n+2 by omega))) (log_pos (by norm_num)))
    (sqrt_pos.mpr (by positivity))
theorem scale_zero : Tendsto (fun n : ℕ => L (n+2)) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (tendsto_add_atTop_nat 2))).div_const (log 2)
  simpa only [Function.comp_def,zero_div,←sqrt_eq_rpow] using
    h.congr (fun n => by change (log ((n+2:ℕ):ℝ)/(((n+2:ℕ):ℝ)^(1/2:ℝ)))/log 2=L (n+2); unfold L; rw [sqrt_eq_rpow]; ring)

structure Literature (A : ProbabilityMeasure ℝ) where
  positive : ∀ᵐ x ∂(A : Measure ℝ), 0<x
  weakLimit : Tendsto law atTop (𝓝 A)
  firstMoment : Tendsto (fun n => ∫ x, x ∂(law n : Measure ℝ)) atTop (𝓝 (sqrt π))
  width : ∃ C c : ℝ, 0≤C ∧ 0<c ∧ ∀ n u, 0<u →
    (uniform n : Measure (Samples n)).real {t | u≤(Catalan.width t:ℝ)} ≤ C*exp (-c*u^2/(2*(n+2:ℕ)-1:ℝ))

def normalizedConstant (A : ProbabilityMeasure ℝ) := ∫ x : ℝ, x⁻¹ ∂(A : Measure ℝ)

theorem balance_limits {A : ProbabilityMeasure ℝ} [NoAtoms (A : Measure ℝ)] (lit : Literature A) :
    Tendsto (fun n => meanBalance n/L (n+2)) atTop (𝓝 (normalizedConstant A)) ∧
    Tendsto (fun n => gap n/L (n+2)) atTop (𝓝 (normalizedConstant A-(sqrt π)⁻¹)) ∧
    Tendsto gap atTop (𝓝 0) := by
  obtain ⟨C,c,hC,hc,hw⟩ := lit.width
  have hi := (all_inverse_moments A lit.positive lit.weakLimit hC hc hw (q:=1) zero_lt_one).2
  have K : Tendsto (fun n => avg (fun t : Samples n => (normS t)⁻¹)) atTop (𝓝 (normalizedConstant A)) := by
    simpa only [normalizedConstant,Real.rpow_neg_one,law_avg _ _ measurable_inv] using hi
  have M : Tendsto (fun n => avg (normS (n:=n))) atTop (𝓝 (sqrt π)) := by
    exact lit.firstMoment.congr (fun n => law_avg n (fun x => x) measurable_id)
  have H := K.sub (M.inv₀ (sqrt_pos.mpr pi_pos).ne')
  refine ⟨K.congr (fun n => ?_),H.congr (fun n => ?_),?_⟩
  · rw [meanBalance_eq]; field_simp [(scale_pos n).ne']
  · dsimp; rw [gap]; field_simp [(scale_pos n).ne']
  · simpa only [gap,zero_mul] using scale_zero.mul H

/-- Translation of the Flajolet--Louchard result from standard excursion area
to the normalized Sackin index. -/
def gammaConstant := sqrt π/2*(3-16*π^3*sqrt 3/(Gamma (1/3))^6)
theorem normalized_gamma {P : ProbabilityMeasure ℝ}
    (excursionFormula : (∫ x : ℝ, x⁻¹ ∂(P : Measure ℝ)) =
      sqrt 8 * (sqrt π/2)*(3-16*π^3*sqrt 3/(Gamma (1/3))^6)) :
    normalizedConstant (P.map (measurable_const_mul (sqrt 8)).aemeasurable) = gammaConstant := by
  unfold normalizedConstant gammaConstant
  change (∫ x : ℝ, x⁻¹ ∂Measure.map (fun x => sqrt 8*x) (P : Measure ℝ))=_
  rw [integral_map (measurable_const_mul _).aemeasurable measurable_inv.aestronglyMeasurable]
  simp_rw [mul_inv_rev, mul_comm _ (sqrt 8)⁻¹]; rw [integral_const_mul,excursionFormula]
  field_simp; ring

end Research.Airy
