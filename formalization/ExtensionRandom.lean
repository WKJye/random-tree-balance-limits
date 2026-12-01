import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic

/-! Finite variational arguments shared by E05-1 and the critical
negative-moment integral for the sampled CRT subtree length in E05. -/
namespace Research.RandomBalance
open Finset Real MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Entropy in nats, with the usual zero-mass convention. -/
def entropy (p : ι → ℝ) : ℝ := -(∑ i, p i * log (p i))

def meanDepth (p d : ι → ℝ) : ℝ := ∑ i, p i * d i

def partition (d : ι → ℝ) (β : ℝ) : ℝ := ∑ i, exp (β * d i)

def tilted (d : ι → ℝ) (β : ℝ) (i : ι) : ℝ := exp (β * d i) / partition d β

private theorem partition_pos [Nonempty ι] (d : ι → ℝ) (β : ℝ) : 0 < partition d β :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem tilted_sum [Nonempty ι] (d : ι → ℝ) (β : ℝ) : ∑ i, tilted d β i = 1 := by
  simp only [tilted, ← Finset.sum_div]
  exact div_self (partition_pos d β).ne'

private theorem log_tilted [Nonempty ι] (d : ι → ℝ) (β : ℝ) (i : ι) :
    log (tilted d β i) = β * d i - log (partition d β) := by
  rw [tilted, log_div (exp_pos _).ne' (partition_pos d β).ne', log_exp]

private theorem log_tilted_average [Nonempty ι] (p d : ι → ℝ) (β : ℝ)
    (hp : ∑ i, p i = 1) :
    ∑ i, p i * log (tilted d β i) = β * meanDepth p d - log (partition d β) := by
  simp_rw [log_tilted, mul_sub, mul_left_comm (p _) β]
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, hp, one_mul, meanDepth]

private theorem entropy_cross_bound (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 < q i) (hsum : ∑ i, p i = ∑ i, q i) :
    entropy p ≤ -(∑ i, p i * log (q i)) := by
  have hterm (i : ι) :
      p i * log (q i) - p i * log (p i) ≤ q i - p i := by
    rcases (hp i).eq_or_lt with hi | hi
    · rw [← hi]; simpa using (hq i).le
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hq i) hi)) hi.le
    rwa [log_div (hq i).ne' hi.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hi.ne', mul_one] at h
  have h := sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  simp only [sum_sub_distrib, hsum, sub_self] at h
  unfold entropy
  linarith

/-- The Gibbs variational bound applies even when some of the candidate weights vanish. -/
theorem entropy_le_gibbs [Nonempty ι] (p d : ι → ℝ) (β : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) :
    entropy p ≤ log (partition d β) - β * meanDepth p d := by
  have h := entropy_cross_bound p (tilted d β) hp
    (fun i => div_pos (exp_pos _) (partition_pos _ _)) (hpsum.trans (tilted_sum _ _).symm)
  rw [log_tilted_average _ _ _ hpsum] at h
  linarith

/-- A normalized clipped exponential tilt maximizes H(p) − t L(p) over the capped
simplex. The tree's leaf depths may repeat. The competitor may have zero mass on leaves. -/
theorem clipped_gibbs_optimal (p d : ι → ℝ) (c cap t : ℝ)
    (hc : 0 < c) (hu : 0 < cap) (hp : ∀ i, 0 ≤ p i) (hcap : ∀ i, p i ≤ cap)
    (hsum : ∑ i, p i = ∑ i, min cap (c * exp (-t * d i))) :
    let q := fun i => min cap (c * exp (-t * d i))
    entropy p - t * meanDepth p d ≤ entropy q - t * meanDepth q d := by
  let q := fun i => min cap (c * exp (-t * d i))
  change entropy p - t * meanDepth p d ≤ entropy q - t * meanDepth q d
  have hq i : 0 < q i := lt_min hu (mul_pos hc (exp_pos _))
  have hsum' : ∑ i, p i = ∑ i, q i := hsum
  have hterm (i : ι) : 0 ≤ (p i - q i) * (log (q i) + t * d i - log c) := by
    have heq : log (c * exp (-t * d i)) = log c - t*d i := by
      rw [log_mul hc.ne' (exp_pos _).ne', log_exp]
      ring
    by_cases h : cap ≤ c * exp (-t * d i)
    · have hlog := log_le_log hu h
      rw [heq] at hlog
      simp only [q, min_eq_left h]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hcap i)) (by linarith)
    · simp only [q, min_eq_right (le_of_not_ge h), heq]
      ring_nf
      exact le_rfl
  have h := sum_nonneg (fun i (_ : i ∈ Finset.univ) => hterm i)
  simp_rw [mul_sub, mul_add, sub_mul, mul_left_comm (p _) t, mul_left_comm (q _) t] at h
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hsum'] at h
  have hcross := entropy_cross_bound p q hp hq hsum'
  unfold entropy meanDepth at *
  linarith

/-- Entropy of the exponential depth tilt, used for both Yule and PDA. -/
theorem entropy_tilted [Nonempty ι] (d : ι → ℝ) (β : ℝ) :
    entropy (tilted d β) = log (partition d β) - β * meanDepth (tilted d β) d := by
  rw [entropy, log_tilted_average _ _ _ (tilted_sum _ _)]
  ring

/-- The shallow-first fill minimizes mean depth with a coordinatewise cap.
Ties at the threshold permit fractional allocations. -/
theorem shallow_fill_minimizes (p fill d : ι → ℝ) (cap threshold : ℝ)
    (hpos : ∀ i, 0 ≤ p i) (hcap : ∀ i, p i ≤ cap)
    (hsum : ∑ i, p i = ∑ i, fill i)
    (hbelow : ∀ i, d i < threshold → fill i = cap)
    (habove : ∀ i, threshold < d i → fill i = 0) :
    meanDepth fill d ≤ meanDepth p d := by
  have hterm (i : ι) : 0 ≤ (p i - fill i) * (d i - threshold) := by
    rcases lt_trichotomy (d i) threshold with h|h|h
    · rw [hbelow i h]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hcap i)) (sub_nonpos.mpr h.le)
    · simp [h]
    · rw [habove i h, sub_zero]
      exact mul_nonneg (hpos i) (sub_nonneg.mpr h.le)
  have h := sum_nonneg (fun i (_ : i ∈ Finset.univ) => hterm i)
  simp_rw [mul_sub, sub_mul] at h
  simp only [sum_sub_distrib, ← sum_mul, hsum] at h
  unfold meanDepth
  linarith

/-- Apart from its positive normalizing constant, the marked CRT subtree
length has density x^(2k-1) exp(-x²/4). This identifies its exact moment
threshold including divergence at the endpoint. -/
theorem reduced_length_moment_iff (k : ℕ) (r : ℝ) :
    IntegrableOn (fun x : ℝ => x ^ (-r) * (x ^ (2*(k:ℝ)-1) * exp (-(1/4:ℝ)*x^2)))
      (Ioi 0) ↔ r < 2*(k:ℝ) := by
  let s := 2*(k:ℝ)-1-r
  let f := fun x : ℝ => x^s * exp (-(1/4:ℝ)*x^2)
  have hfun (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
      x ^ (-r) * (x ^ (2*(k:ℝ)-1) * exp (-(1/4:ℝ)*x^2)) = f x := by
    rw [← mul_assoc, ← Real.rpow_add (show 0 < x from hx)]
    dsimp [f,s]
    congr 2
    ring
  rw [integrableOn_congr_fun hfun measurableSet_Ioi]
  constructor
  · intro hi
    have hsmall := hi.mono_set (Ioo_subset_Ioi_self : Ioo (0:ℝ) 1 ⊆ Ioi 0)
    have hpow : IntegrableOn (fun x : ℝ => x^s) (Ioo (0:ℝ) 1) := by
      apply (hsmall.const_mul (exp (1/4:ℝ))).mono'
        (measurable_id.pow_const s).aestronglyMeasurable
      filter_upwards [self_mem_ae_restrict (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with x hx
      change ‖x ^ s‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
      change x ^ s ≤ exp (1/4:ℝ) * (x ^ s * exp (-(1/4:ℝ) * x^2))
      have hh : (1:ℝ) ≤ exp (1/4:ℝ) * exp (-(1/4:ℝ)*x^2) := by
        rw [← exp_add, one_le_exp_iff]
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.2.le) (show 0 ≤ 1+x by linarith [hx.1])]
      nlinarith [mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hx.1.le s)]
    have hs := (intervalIntegral.integrableOn_Ioo_rpow_iff (show (0:ℝ)<1 by norm_num)).mp hpow
    dsimp [s] at hs
    linarith
  · intro hr
    exact integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) (by dsimp [s]; linarith)

/-- Lower and upper comparisons between the weighted sum of marked path
lengths and the number of edges in their union. All marked paths may overlap. -/
theorem marked_path_bounds {E : Type*} [DecidableEq E] (paths : ι → Finset E)
    (w : ι → ℝ) {m : ℝ} (hm : 0 ≤ m) (hw : ∀ i, m ≤ w i) (hsum : ∑ i, w i = 1) :
    let R := ((Finset.univ.biUnion paths).card : ℝ)
    m*R ≤ meanDepth w (fun i => (paths i).card) ∧
      meanDepth w (fun i => (paths i).card) ≤ R := by
  let R : ℝ := (Finset.univ.biUnion paths).card
  have hunion : R ≤ ∑ i, ((paths i).card : ℝ) := by
    dsimp [R]
    exact_mod_cast (Finset.card_biUnion_le (s := Finset.univ) (t := paths))
  constructor
  · exact (mul_le_mul_of_nonneg_left hunion hm).trans (by
      rw [Finset.mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (Nat.cast_nonneg _))
  · calc
      meanDepth w (fun i => (paths i).card) ≤ ∑ i, w i * R := by
        apply sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left
          (by dsimp [R]; exact_mod_cast card_le_card (subset_biUnion_of_mem paths (mem_univ i)))
          (hm.trans (hw i))
      _ = R := by rw [← sum_mul, hsum, one_mul]

/-- Negative moments transmit in both directions under the path-length comparison.
This statement acts on the joint law, without an independence assumption. -/
theorem comparable_inverse_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {R L : Ω → ℝ} (hR : Measurable R) (hL : Measurable L) {m r : ℝ}
    (hm : 0 < m) (hr : 0 ≤ r)
    (h : ∀ᵐ ω ∂μ, 0 < R ω ∧ m * R ω ≤ L ω ∧ L ω ≤ R ω) :
    Integrable (fun ω => L ω ^ (-r)) μ ↔ Integrable (fun ω => R ω ^ (-r)) μ := by
  constructor
  · intro hI
    apply hI.mono' (hR.pow_const _).aestronglyMeasurable
    filter_upwards [h] with ω hω
    have hp := (mul_pos hm hω.1).trans_le hω.2.1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hω.1.le _)]
    exact Real.rpow_le_rpow_of_nonpos hp hω.2.2 (neg_nonpos.mpr hr)
  · intro hI
    apply (hI.const_mul (m^(-r))).mono' (hL.pow_const _).aestronglyMeasurable
    filter_upwards [h] with ω hω
    have hp := (mul_pos hm hω.1).trans_le hω.2.1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
    simpa only [Real.mul_rpow hm.le hω.1.le] using
      Real.rpow_le_rpow_of_nonpos (mul_pos hm hω.1) hω.2.1 (neg_nonpos.mpr hr)

/-- The weighted depth of k positive-mass marks has the sharp 2k inverse
moment cutoff if the scaled reduced length has its CRT radial law. Only the
law of the reduced length and path comparisons enter as probabilistic inputs. -/
theorem marked_inverse_moment_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {R L : Ω → ℝ} (hR : Measurable R) (hL : Measurable L) {m r C : ℝ}
    (hm : 0 < m) (hr : 0 ≤ r) (hC : 0 < C) (k : ℕ)
    (h : ∀ᵐ ω ∂μ, 0 < R ω ∧ m * R ω ≤ L ω ∧ L ω ≤ R ω)
    (hlaw : Measure.map R μ = (volume.restrict (Ioi (0:ℝ))).withDensity
      (fun x => ENNReal.ofReal (C * (x ^ (2*(k:ℝ)-1) * exp (-(1/4:ℝ)*x^2))))) :
    Integrable (fun ω => L ω ^ (-r)) μ ↔ r < 2*(k:ℝ) := by
  rw [comparable_inverse_moments μ hR hL hm hr h]
  let g := fun x : ℝ => x^(-r)
  have hg : Measurable g := measurable_id.pow_const _
  change Integrable (g ∘ R) μ ↔ _
  rw [← integrable_map_measure hg.aestronglyMeasurable hR.aemeasurable, hlaw,
    integrable_withDensity_iff (by fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have he : (fun x : ℝ => g x * (ENNReal.ofReal
      (C * (x ^ (2*(k:ℝ)-1) * exp (-(1/4:ℝ)*x^2)))).toReal)
      =ᵐ[volume.restrict (Ioi (0:ℝ))] fun x => C * (x^(-r) *
        (x ^ (2*(k:ℝ)-1) * exp (-(1/4:ℝ)*x^2))) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    rw [ENNReal.toReal_ofReal (mul_nonneg hC.le
      (mul_nonneg (Real.rpow_nonneg (show 0 ≤ x from (show 0 < x from hx).le) _) (exp_pos _).le))]
    dsimp [g]; ring
  rw [integrable_congr he]
  constructor
  · intro hI
    apply (reduced_length_moment_iff k r).mp
    simpa [← mul_assoc, hC.ne'] using hI.const_mul C⁻¹
  · intro hlt
    exact ((reduced_length_moment_iff k r).mpr hlt).const_mul C

/-- Mean decrement in the sum of squared leaf masses when a leaf is selected
uniformly and split in a random proportion independent of that selection.
The finite mark distribution may assign zero weight to individual marks. -/
theorem cascade_square_drift {κ : Type*} [Fintype κ] (p : ι → ℝ)
    (markProb q : κ → ℝ) :
    let a := ∑ j, markProb j * (2*q j*(1-q j))
    (∑ i, ∑ j, markProb j *
        ((p i*q j)^2 + (p i*(1-q j))^2 - (p i)^2)) / Fintype.card ι =
      -a * ((∑ i, p i^2) / Fintype.card ι) := by
  dsimp
  have hrow i : (∑ j, markProb j * ((p i*q j)^2 + (p i*(1-q j))^2 - (p i)^2)) =
      -(∑ j, markProb j * (2*q j*(1-q j))) * p i^2 := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [hrow]
  rw [← Finset.mul_sum]
  ring

/-- s(n) is expected summed squared leaf mass after n splits, so the current
tree has n+1 leaves. The recurrence needs only the mean split loss a. -/
def cascadeSquare (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (1 - a / (n+1)) * cascadeSquare a n

private theorem cascadeSquare_bounds (a : ℝ) (ha1 : a ≤ 1) (n : ℕ) :
    0 ≤ cascadeSquare a n ∧
    cascadeSquare a n ≤ exp (-(a*(∑ i ∈ Finset.range n, (1/((i:ℝ)+1))))) := by
  induction n with
  | zero => simp [cascadeSquare]
  | succ n ih =>
    have hn : 0 < (n:ℝ)+1 := by positivity
    have hnon : 0 ≤ 1 - a/((n:ℝ)+1) := sub_nonneg.mpr ((div_le_one hn).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
    constructor
    · exact mul_nonneg hnon ih.1
    · rw [cascadeSquare, sum_range_succ, mul_add, neg_add, exp_add, mul_comm]
      apply mul_le_mul ih.2 _ hnon (exp_pos _).le
      have h := Real.add_one_le_exp (-(a/((n:ℝ)+1)))
      convert h using 1 <;> ring

/-- The variance budget of the cascade is 1/a. This derives convergence
from the recurrence, with no assumption of uniform integrability or a
postulated limiting variance. -/
theorem cascade_variance_budget (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    HasSum (fun i : ℕ => cascadeSquare a i / ((i:ℝ)+1)) (1/a) := by
  let H : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, (1/((i:ℝ)+1))
  have hH : Tendsto H atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hs : Tendsto (cascadeSquare a) atTop (𝓝 0) :=
    squeeze_zero (fun n => (cascadeSquare_bounds a ha1 n).1)
      (fun n => (cascadeSquare_bounds a ha1 n).2)
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hH.const_mul_atTop ha))
  have hsum (n : ℕ) :
      a*(∑ i ∈ Finset.range n, cascadeSquare a i / ((i:ℝ)+1)) + cascadeSquare a n = 1 := by
    induction n with
    | zero => simp [cascadeSquare]
    | succ n ih =>
      rw [sum_range_succ, cascadeSquare]
      linear_combination ih
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun i => div_nonneg (cascadeSquare_bounds a ha1 i).1 (by positivity)) _).mpr
  have hlim := (tendsto_const_nhds (x:= (1:ℝ))).sub hs
  have hh := hlim.div_const a
  apply (show Tendsto (fun n => (1-cascadeSquare a n)/a) atTop (𝓝 (1/a)) by simpa using hh).congr
  intro n
  apply (div_eq_iff ha.ne').mpr
  linarith [hsum n]

/-- Exact centering conversion for the Yule second-order law along any
coupling on which the centered path statistic converges. -/
theorem reciprocal_second_order {a l X : ℕ → ℝ} {Q c : ℝ} (hc : c ≠ 0)
    (ha : ∀ n, a n ≠ 0) (hden : ∀ n, a n + X n ≠ 0)
    (hscale : Tendsto (fun n => l n / a n) atTop (𝓝 (1/2:ℝ)))
    (hinv : Tendsto (fun n => (a n)⁻¹) atTop (𝓝 0))
    (hx : Tendsto X atTop (𝓝 Q)) :
    Tendsto (fun n => l n * (l n / (c*(a n+X n)) - l n / (c*a n)))
      atTop (𝓝 (-Q / (4*c))) := by
  have hd : Tendsto (fun n => 1 + X n * (a n)⁻¹) atTop (𝓝 (1:ℝ)) := by
    simpa using (hx.mul hinv).const_add 1
  have h := (((hscale.mul hscale).mul hx).neg).div (hd.const_mul c) (by simpa using hc)
  convert h using 1
  · ext n
    field_simp [hc, ha n, hden n]
    ring
  · ring

end
end Research.RandomBalance
