import ExtensionRandomMomentTransfer
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

/-! The hypersimplex step for diffuse leaf abundances. In a uniform
permutation experiment, any capped abundance table is dominated in convex
expectation by equal mass on a fixed number of distinct labels. -/
namespace Research.Diffuse
open Finset Matrix Set
noncomputable section
open Classical
variable {α : Type*} [Fintype α] [DecidableEq α]

private def completion (S : Finset α) (w : α → ℝ) : Matrix α α ℝ :=
  fun i j => if i∈S then w j else (1-(S.card:ℝ)*w j)/((Fintype.card α:ℝ)-S.card)

private theorem completion_stochastic (S : Finset α) (hS : S.card < Fintype.card α)
    (w : α → ℝ) (hw : ∀ i, 0≤w i) (hc : ∀ i, (S.card:ℝ)*w i≤1) (hs : ∑ i,w i=1) :
    completion S w ∈ doublyStochastic ℝ α := by
  have hn : 0 < (Fintype.card α:ℝ)-S.card := sub_pos.mpr (by exact_mod_cast hS)
  apply mem_doublyStochastic_iff_sum.mpr
  refine ⟨fun i j => ?_,fun i => ?_,fun j => ?_⟩
  · dsimp [completion]
    split
    · exact hw j
    · exact div_nonneg (sub_nonneg.mpr (hc j)) hn.le
  · by_cases hi : i∈S
    · simpa [completion,hi] using hs
    · simp [completion,hi,←Finset.sum_div,Finset.sum_sub_distrib,←Finset.mul_sum,hs,hn.ne']
  · rw [←sum_add_sum_compl S (fun i => completion S w i j)]
    have hf : ∀ i∈Sᶜ, i∉S := fun _ hi => Finset.mem_compl.mp hi
    have h1 : (∑ i∈S, completion S w i j) = ∑ _i∈S, w j :=
      sum_congr rfl (fun i hi => if_pos hi)
    have h2 : (∑ i∈Sᶜ, completion S w i j) =
      ∑ _i∈Sᶜ, (1-(S.card:ℝ)*w j)/((Fintype.card α:ℝ)-S.card) :=
      sum_congr rfl (fun i hi => if_neg (hf i hi))
    rw [h1,h2]
    simp only [sum_const,nsmul_eq_mul,Finset.card_compl,Nat.cast_sub hS.le]
    field_simp

/-- A vector in the capped simplex is a convex combination of the uniform
vectors on permuted copies of S. The same mixing weights work for all
test depth tables d. -/
theorem capped_mixture (S : Finset α) (hpos : 0<S.card) (hS : S.card<Fintype.card α)
    (w : α → ℝ) (hw : ∀ i, 0≤w i) (hc : ∀ i, (S.card:ℝ)*w i≤1) (hs : ∑ i,w i=1) :
    ∃ mix : Equiv.Perm α → ℝ, (∀ σ, 0≤mix σ) ∧ ∑ σ, mix σ=1 ∧
      ∀ d : α → ℝ, ∑ i,w i*d i = ∑ σ, mix σ*((∑ i∈S, d (σ i))/(S.card:ℝ)) := by
  obtain ⟨p,hp,hsum,hmat⟩ := exists_eq_sum_perm_of_mem_doublyStochastic
    (completion_stochastic S hS w hw hc hs)
  refine ⟨p,hp,hsum,?_⟩
  intro d
  have e (i : α) (hi : i∈S) (j : α) : w j = ∑ σ, p σ*σ.permMatrix ℝ i j := by
    have h := congrArg (fun M : Matrix α α ℝ => M i j) hmat
    simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,completion,if_pos hi] using h.symm
  have row (i : α) (hi : i∈S) : ∑ j,w j*d j = ∑ σ, p σ*d (σ i) := by
    simp_rw [e i hi,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro σ _
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    simp [PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,Option.mem_def,mul_assoc]
  have hc' : (S.card:ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div,eq_div_iff hc']
  calc
    _ = ∑ _i∈S, ∑ j,w j*d j := by simp [mul_comm]
    _ = ∑ i∈S, ∑ σ,p σ*d (σ i) := sum_congr rfl row
    _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]

/-- Jensen's inequality with a uniformly random permutation of all
positions. This comparison has no independence assumption between the
entries of the depth table. It applies to the table of any fixed tree. -/
theorem permutation_convex_bound (S : Finset α) (hpos : 0<S.card) (hS : S.card<Fintype.card α)
    (w d : α → ℝ) (hw : ∀ i, 0≤w i) (hc : ∀ i, (S.card:ℝ)*w i≤1) (hs : ∑ i,w i=1)
    (hd : ∀ i, 0<d i) (f : ℝ → ℝ) (hf : ConvexOn ℝ (Ioi 0) f) :
    (∑ τ : Equiv.Perm α, f (∑ i,w i*d (τ i))) ≤
      ∑ τ : Equiv.Perm α, f ((∑ i∈S,d (τ i))/(S.card:ℝ)) := by
  obtain ⟨p,hp,hone,he⟩ := capped_mixture S hpos hS w hw hc hs
  let A := fun τ : Equiv.Perm α => (∑ i∈S,d (τ i))/(S.card:ℝ)
  have hA (τ : Equiv.Perm α) : 0<A τ := by
    exact div_pos (sum_pos (fun i _ => hd (τ i)) (Finset.card_pos.mp hpos)) (by exact_mod_cast hpos)
  have row (τ : Equiv.Perm α) : f (∑ i,w i*d (τ i)) ≤ ∑ σ,p σ*f (A (σ.trans τ)) := by
    have h := hf.map_sum_le (p:=fun σ : Equiv.Perm α => A (σ.trans τ))
      (fun σ (_ : σ∈Finset.univ) => hp σ) hone (fun σ _ => hA (σ.trans τ))
    rw [he (fun i => d (τ i))]
    exact h
  calc
    _ ≤ ∑ τ : Equiv.Perm α, ∑ σ,p σ*f (A (σ.trans τ)) := sum_le_sum (fun τ _ => row τ)
    _ = ∑ σ, p σ*(∑ τ : Equiv.Perm α, f (A τ)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro σ _
      rw [← mul_sum]
      congr 1
      exact Equiv.sum_comp (Equiv.mulRight σ) (fun τ => f (A τ))
    _ = _ := by simp [← sum_mul,hone,A]

theorem convex_inverse_power {q : ℝ} (hq : 0<q) :
    ConvexOn ℝ (Ioi 0) (fun x : ℝ => x^(-q)) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb hab
  have hxy : 0 < a • x + b • y := (convex_Ioi (0:ℝ)) hx hy ha hb hab
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  have hh := mul_le_mul_of_nonpos_right hlog (neg_nonpos.mpr hq.le)
  dsimp only
  rw [Real.rpow_def_of_pos hxy,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hy]
  apply (Real.exp_le_exp.mpr hh).trans
  simp only [smul_eq_mul,add_mul,mul_assoc]
  exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

theorem permutation_inverse_bound (S : Finset α) (hpos : 0<S.card) (hS : S.card<Fintype.card α)
    (w d : α → ℝ) (hw : ∀ i, 0≤w i) (hc : ∀ i, (S.card:ℝ)*w i≤1) (hs : ∑ i,w i=1)
    (hd : ∀ i, 0<d i) (q : ℝ) (hq : 0<q) :
    (∑ τ : Equiv.Perm α, (∑ i,w i*d (τ i))^(-q)) ≤
      ∑ τ : Equiv.Perm α, ((∑ i∈S,d (τ i))/(S.card:ℝ))^(-q) :=
  permutation_convex_bound S hpos hS w d hw hc hs hd _ (convex_inverse_power hq)

abbrev Subsets (α : Type*) [Fintype α] (m : ℕ) := {s : Finset α // s.card=m}

private def permuteSubset (m : ℕ) (σ : Equiv.Perm α) : Subsets α m ≃ Subsets α m :=
  (Equiv.finsetCongr σ).subtypeEquiv (fun s => by simp [Equiv.finsetCongr])

/-- The average of a convex function of a uniformly permuted capped depth
table is bounded by the mean over every m-element subset. Clearing the
two positive sample counts makes the inequality exact in finite sums. -/
theorem subset_convex_bound (m : ℕ) (hm : 0<m) (hn : m<Fintype.card α)
    (w d : α → ℝ) (hw : ∀ i, 0≤w i) (hc : ∀ i, (m:ℝ)*w i≤1) (hs : ∑ i,w i=1)
    (hd : ∀ i, 0<d i) (f : ℝ → ℝ) (hf : ConvexOn ℝ (Ioi 0) f) :
    (Fintype.card (Subsets α m):ℝ)*(∑ τ : Equiv.Perm α, f (∑ i,w i*d (τ i))) ≤
      (Fintype.card (Equiv.Perm α):ℝ) * ∑ s : Subsets α m, f ((∑ i∈s.val,d i)/(m:ℝ)) := by
  let A := fun s : Subsets α m => f ((∑ i∈s.val,d i)/(m:ℝ))
  have row (s : Subsets α m) :
      (∑ τ : Equiv.Perm α, f (∑ i,w i*d (τ i))) ≤
      ∑ τ : Equiv.Perm α, A (permuteSubset m τ s) := by
    have e := permutation_convex_bound s.val (s.2.symm ▸ hm) (s.2.symm ▸ hn) w d hw
      (by simpa [s.2] using hc) hs hd f hf
    simpa [A,permuteSubset,Equiv.finsetCongr,Finset.sum_map,s.2] using e
  have h := sum_le_sum (fun s (_ : s ∈ Finset.univ) => row s)
  simp only [sum_const,card_univ,nsmul_eq_mul] at h
  refine h.trans_eq ?_
  rw [sum_comm]
  simp only [Equiv.sum_comp _ A,sum_const,card_univ,nsmul_eq_mul,A]

open Research.Catalan Research.CatalanGap Research.MultiMarked MeasureTheory

abbrev Shapes (k u : ℕ) := {t : Tree // t.leaves = k+1+u}

private instance (k u : ℕ) : Fintype (Shapes k u) := by
  unfold Shapes
  rw [show k+1+u=k+u+1 by omega]
  exact inferInstanceAs (Fintype (Level (k+u)))

def originalShape {k u : ℕ} (p : SampleSpace k u) : Shapes k u := ⟨p.val.tree,p.2.1⟩

def leafDepth {k u : ℕ} (t : Shapes k u) (i : Leaf t.val) : ℝ :=
  LeafContour.depth t.val i / Real.sqrt (k+1+u:ℕ)

private theorem leafDepth_pos {k u : ℕ} (hu : 0<u) (t : Shapes k u) (i : Leaf t.val) :
    0<leafDepth t i := by
  have h : 0<LeafContour.depth t.val i := by
    rcases t with ⟨t,he⟩
    cases t with
    | leaf => change 1=k+1+u at he; omega
    | branch a b => rcases i with i|i <;> exact Nat.zero_lt_succ _
  exact div_pos (by exact_mod_cast h) (Real.sqrt_pos.2 (by exact_mod_cast (show 0<k+1+u by omega)))

/-- Conditional on an ordinary tree, all bijections assigning the abundance
table to its distinct leaf positions are equiprobable. -/
def permutedMoment {k u : ℕ} (t : Shapes k u) (w : Leaf t.val → ℝ) (q : ℝ) : ℝ :=
  (∑ τ : Equiv.Perm (Leaf t.val), (∑ i,w i*leafDepth t (τ i))^(-q)) /
    (Fintype.card (Equiv.Perm (Leaf t.val)):ℝ)

private theorem uniform_mean (k u : ℕ) (f : SampleSpace k u → ℝ) :
    (∫ p, f p ∂(uniform k u:Measure _)) =
      (∑ p, f p)/(Fintype.card (SampleSpace k u):ℝ) := by
  rw [integral_fintype f Integrable.of_finite,Finset.sum_div]
  apply sum_congr rfl
  intro p _
  have he : (uniform k u:Measure _).real {p} = 1/(Fintype.card (SampleSpace k u):ℝ) := by
    rw [measureReal_def]
    change ((PMF.uniformOfFintype _).toMeasure ({p}:Set (SampleSpace k u))).toReal = _
    rw [PMF.toMeasure_uniformOfFintype_apply _ (measurableSet_singleton p),ENNReal.toReal_div]
    simp
  simp [he,div_eq_mul_inv,mul_comm]

private def equalMarks {k u : ℕ} (p : SampleSpace k u) (i : Leaf p.val.tree) : ℝ :=
  if p.val.flags i then 1/(k+1:ℝ) else 0

private theorem equalMarks_mean {k u : ℕ} (p : SampleSpace k u) :
    weightedNormalized equalMarks p =
      (∑ i∈(sampleSubset _ _ p).2.val,leafDepth (originalShape p) i)/(k+1:ℝ) := by
  let S := (sampleSubset _ _ p).2.val
  have hm (i : Leaf p.val.tree) : i∈S ↔ p.val.flags i=true := by
    simp only [S,sampleSubset_marks,Finset.mem_filter,Finset.mem_univ,true_and]
  simp only [weightedNormalized,weightedDepth,leafDepth,originalShape,Finset.sum_div]
  let f := fun i => equalMarks p i * (Research.LeafContour.depth p.val.tree i:ℝ) / Real.sqrt (k+1+u:ℕ)
  change (∑ i,f i) = ∑ i∈S, _
  calc
    _ = ∑ i∈S,f i := (sum_subset (Finset.subset_univ S) (fun i _ hi => by
      have hf := mt (hm i).mpr hi
      simp [f,equalMarks,hf])).symm
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      simp [f,equalMarks,(hm i).mp hi,div_eq_mul_inv]; ring

/-- The actual Catalan tree can carry any normalized abundance table before
its uniform placement. If each mass is ≤1/m, its qth inverse depth moment
is uniformly bounded for q<2m. Here m=k+1 and N=m+u≥2m. The redundant
uniformly marked subset in the integral leaves the ordinary tree uniform,
since every tree of size N has the same number of m-element subsets. -/
theorem diffuse_inverse_moments (k : ℕ) (q : ℝ) (hq : 0<q) (hqk : q<(2*k+2:ℕ)) :
    ∃ B : ℝ, ∀ (u : ℕ) (_ : k+1 ≤ u) (w : (t : Shapes k u) → Leaf t.val → ℝ)
      (_ : ∀ t i, 0≤w t i) (_ : ∀ t i, (k+1:ℝ)*w t i≤1) (_ : ∀ t, ∑ i,w t i=1),
      (∫ p : SampleSpace k u, permutedMoment (originalShape p) (w (originalShape p)) q
        ∂(uniform k u:Measure _)) ≤ B := by
  have hcap : 0 < 1/(k+1:ℝ) := by positivity
  obtain ⟨B,hB⟩ := weighted_subcritical k q (1/(k+1:ℝ)) hq hqk hcap
  refine ⟨B,?_⟩
  intro u hu w hw hc hs
  have h := hB u hu equalMarks (fun p i => by dsimp [equalMarks]; split <;> positivity)
    (fun p i hp => by simp [equalMarks,hp])
  apply le_trans _ h
  change (∫ p : SampleSpace k u, permutedMoment (originalShape p) (w (originalShape p)) q
     ∂(uniform k u:Measure _)) ≤ ∫ p : SampleSpace k u, (weightedNormalized equalMarks p)^(-q) ∂(uniform k u:Measure _)
  rw [uniform_mean,uniform_mean]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let e := sampleSubset (k+1+u) (k+1)
  let F := fun t : Shapes k u => permutedMoment t (w t) q
  let G := fun (z : Σ t : Shapes k u, Subsets (Leaf t.val) (k+1)) =>
    ((∑ i∈z.2.val,leafDepth z.1 i)/(k+1:ℝ))^(-q)
  change (∑ p : SampleSpace k u,F (e p).1) ≤ _
  simp_rw [equalMarks_mean]
  change (∑ p : SampleSpace k u,(fun z => F z.1) (e p)) ≤ ∑ p : SampleSpace k u, G (e p)
  rw [Equiv.sum_comp e (fun z => F z.1),Equiv.sum_comp e G,Fintype.sum_sigma,Fintype.sum_sigma]
  apply sum_le_sum
  intro t _
  have hn : k+1 < Fintype.card (Leaf t.val) := by rw [leaf_count,t.2]; omega
  have h' := subset_convex_bound (k+1) (by omega) hn (w t) (leafDepth t) (hw t)
    (by simpa using hc t) (hs t) (leafDepth_pos (by omega) t) _ (convex_inverse_power hq)
  simp only [sum_const,card_univ,nsmul_eq_mul,F,permutedMoment,mul_div_assoc']
  apply (div_le_iff₀ (by exact_mod_cast (Fintype.card_pos : 0<Fintype.card (Equiv.Perm (Leaf t.val))))).2
  simpa [G,mul_comm] using h'

/-- A diffuse component of total mass ≥b suffices even if the remaining
abundances include arbitrarily heavy labels. The normalized component v
has each entry at most 1/(k+1). -/
theorem diffuse_component_moments (k : ℕ) (q b : ℝ) (hq : 0<q) (hqk : q<(2*k+2:ℕ))
    (hb : 0<b) :
    ∃ B : ℝ, ∀ (u : ℕ) (_ : k+1≤u) (w v : (t : Shapes k u) → Leaf t.val → ℝ)
      (_ : ∀ t i, 0≤v t i) (_ : ∀ t i, (k+1:ℝ)*v t i≤1) (_ : ∀ t, ∑ i,v t i=1)
      (_ : ∀ t i, b*v t i ≤ w t i),
      (∫ p : SampleSpace k u, permutedMoment (originalShape p) (w (originalShape p)) q
        ∂(uniform k u:Measure _)) ≤ B := by
  obtain ⟨M,hM⟩ := diffuse_inverse_moments k q hq hqk
  refine ⟨b^(-q)*M,?_⟩
  intro u hu w v hv hcap hs hle
  let U := (uniform k u:Measure (SampleSpace k u))
  have hpoint (t : Shapes k u) :
      permutedMoment t (w t) q ≤ b^(-q)*permutedMoment t (v t) q := by
    unfold permutedMoment
    rw [←mul_div_assoc,Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro τ _
    have hd := leafDepth_pos (show 0<u by omega) t
    have hpositive : 0<∑ i,v t i*leafDepth t (τ i) := by
      have he : ∃ i,0<v t i := by
        by_contra! h
        have hz : ∑ i,v t i=0 := sum_eq_zero (fun i _ => le_antisymm (h i) (hv t i))
        linarith [hs t]
      obtain ⟨i,hi⟩ := he
      exact sum_pos' (fun j _ => mul_nonneg (hv t j) (hd _).le) ⟨i,mem_univ i,mul_pos hi (hd _)⟩
    have low : b*(∑ i,v t i*leafDepth t (τ i)) ≤ ∑ i,w t i*leafDepth t (τ i) := by
      rw [Finset.mul_sum]
      exact sum_le_sum (fun i _ => by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (hle t i) (hd _).le)
    simpa only [Real.mul_rpow hb.le hpositive.le] using
      Real.rpow_le_rpow_of_nonpos (mul_pos hb hpositive) low (neg_nonpos.mpr hq.le)
  calc
    _ ≤ ∫ p : SampleSpace k u, b^(-q)*permutedMoment (originalShape p) (v (originalShape p)) q ∂U :=
      integral_mono Integrable.of_finite Integrable.of_finite (fun p => hpoint (originalShape p))
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hM u hu v hv hcap hs) (Real.rpow_nonneg hb.le _)

end
end Research.Diffuse
