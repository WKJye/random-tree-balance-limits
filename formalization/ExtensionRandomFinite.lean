import CatalanCounts

/-! Exact finite Yule laws obtained by growing at each leaf. An ordered
tree occurs once per growth history; histories ending in the same shape are
retained with multiplicity. We use the same plane trees and Sackin statistic
as the PDA code in CatalanCounts. The final namespace proves the complete
PDA integer convolution directly from the finite uniform sample space. -/
namespace Research.YuleFinite

open Research.Catalan Research.CatalanGap

/-- One successor for each choice of leaf in left-to-right order. -/
def grow : Tree → List Tree
  | .leaf => [.branch .leaf .leaf]
  | .branch l r => ((grow l).map fun t => .branch t r) ++ ((grow r).map fun t => .branch l t)

theorem grow_length (t : Tree) : (grow t).length = t.leaves := by
  induction t <;> simp_all [grow, Tree.leaves]

theorem leaves_grow (t u : Tree) (hu : u ∈ grow t) : u.leaves = t.leaves + 1 := by
  induction t generalizing u with
  | leaf =>
    simp only [grow, List.mem_singleton] at hu
    subst u
    rfl
  | branch l r ihl ihr =>
    simp only [grow, List.mem_append, List.mem_map] at hu
    rcases hu with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
    · simp [Tree.leaves, ihl v hv, Nat.add_right_comm]
    · simp [Tree.leaves, ihr v hv, Nat.add_assoc]

/-- Starting with a single leaf, take n splits; there are n+1 terminal leaves. -/
def histories : ℕ → List Tree
  | 0 => [.leaf]
  | n+1 => (histories n).flatMap grow

theorem histories_leaves (n : ℕ) (t : Tree) (ht : t ∈ histories n) : t.leaves = n+1 := by
  induction n generalizing t with
  | zero => simpa [histories, Tree.leaves] using congrArg Tree.leaves (List.mem_singleton.mp ht)
  | succ n ih =>
    obtain ⟨u,hu,hut⟩ := List.mem_flatMap.mp ht
    rw [leaves_grow u t hut, ih u hu]

private theorem length_flatMap_fixed {α β : Type*} (f : α → List β) (xs : List α) (m : ℕ)
    (h : ∀ x ∈ xs, (f x).length = m) : (xs.flatMap f).length = xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy])), Nat.add_mul]
    omega

/-- Each history has probability 1/n!, since there are 1,2,...,n uniform
choices at the successive splits. This is the denominator of the Yule law. -/
theorem histories_length (n : ℕ) : (histories n).length = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [histories, length_flatMap_fixed grow _ (n+1), ih, Nat.factorial_succ, Nat.mul_comm]
    intro t ht
    rw [grow_length, histories_leaves n t ht]

/-- Number of histories producing an external path length of s. -/
def atomCount (n s : ℕ) : ℕ := ((histories n).map path).count s

/-- Complete nonzero numerators for six leaves (the denominator is 120).
The five counts already sum to the total number of histories. -/
theorem six_leaf_counts :
    ([16,17,18,19,20].map (atomCount 5)) = [40,32,24,8,16] := by decide

/-- Internal path length relative to the root of the full binary tree. -/
def internalPath : Tree → ℕ
  | .leaf => 0
  | .branch l r => internalPath l + internalPath r + (l.leaves - 1) + (r.leaves - 1)

private theorem leaves_positive (t : Tree) : 0 < t.leaves := by
  induction t <;> simp_all [Tree.leaves]

/-- The external path length differs from the internal path length by twice
the number of internal nodes, so the BST/QuickSort key count is n−1 for n leaves. -/
theorem external_internal_shift (t : Tree) :
    path t = internalPath t + 2*(t.leaves-1) := by
  induction t with
  | leaf => rfl
  | branch l r ihl ihr =>
    simp only [path, internalPath, Tree.leaves, ihl, ihr]
    have hl := leaves_positive l
    have hr := leaves_positive r
    omega

/-- Equal-weight J¹ on a full binary tree with at least two leaves. -/
noncomputable def balance (t : Tree) : ℝ :=
  (t.leaves : ℝ) * (Real.log t.leaves / Real.log 2) / path t

/-- Equal-weight score CDF from the exact Yule growth histories. -/
noncomputable def scoreCDF (n : ℕ) (x : ℝ) : ℝ :=
  ((histories (n+1)).countP (fun t => decide (balance t ≤ x)) : ℝ) / (n+1).factorial

/-- Calculate the CDF at an atom by including all histories at or above that
path sum. The theorem covers every positive integer cutoff, including ties. -/
theorem scoreCDF_at_atom (n s : ℕ) (hs : 0 < s) :
    scoreCDF n (((n+2 : ℕ) : ℝ) * (Real.log (n+2 : ℕ) / Real.log 2) / s)
      = ((histories (n+1)).countP (fun t => decide (s ≤ path t)) : ℝ) / (n+1).factorial := by
  unfold scoreCDF
  congr 2
  apply List.countP_congr
  intro t ht
  have hleaves : t.leaves = n+2 := histories_leaves (n+1) t ht
  have hpath : 0 < path t := by
    cases t with
    | leaf => simp [Tree.leaves] at hleaves
    | branch l r =>
      simp only [path]
      have := leaves_positive l
      omega
  let c := ((n+2 : ℕ) : ℝ) * (Real.log (n+2 : ℕ) / Real.log 2)
  have hc : 0 < c := by
    dsimp [c]
    exact mul_pos (by positivity) (div_pos (Real.log_pos (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n])) (Real.log_pos (by norm_num)))
  unfold balance
  rw [hleaves]
  simp only [decide_eq_true_eq]
  change c / (path t : ℝ) ≤ c / (s : ℝ) ↔ s ≤ path t
  have hp : (0 : ℝ) < path t := by exact_mod_cast hpath
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [div_le_div_iff₀ hp hs', mul_le_mul_left hc]
  exact Nat.cast_le

/-- External depth generating polynomial, evaluated at z. -/
def profile (z : ℝ) : Tree → ℝ
  | .leaf => 1
  | .branch l r => z * (profile z l + profile z r)

private theorem sum_affine {α : Type*} (xs : List α) (f : α → ℝ) (a b : ℝ) :
    (xs.map (fun x => a*f x + b)).sum = a*(xs.map f).sum + xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

/-- Evaluating the recursive profile is summation of z^depth over actual
leaf slots, also when the subtree begins below the root. -/
theorem sum_depth_powers (t : Tree) (z : ℝ) (h : ℕ) :
    ((t.depths h).map (fun d => z^d)).sum = z^h * profile z t := by
  induction t generalizing h with
  | leaf => simp [Tree.depths,profile]
  | branch l r ihl ihr =>
    simp only [Tree.depths, List.map_append, List.sum_append, ihl, ihr, profile, pow_succ]
    ring

/-- At z = 1/2, the weights 2^(-depth) on every full binary tree already sum to one. -/
theorem profile_half (t : Tree) : profile (1/2:ℝ) t = 1 := by
  induction t with
  | leaf => rfl
  | branch l r ihl ihr => norm_num [profile, ihl, ihr]

private theorem sum_flatMap {α β : Type*} (xs : List α) (g : α → List β) (f : β → ℝ) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  induction xs <;> simp_all

/-- Summing over the possible positions of a split counts each current leaf
once, including leaves at the same depth. -/
theorem grow_profile (t : Tree) (z : ℝ) :
    ((grow t).map (profile z)).sum = ((t.leaves : ℝ) + 2*z - 1) * profile z t := by
  induction t with
  | leaf => simp [grow, profile, Tree.leaves]; ring
  | branch l r ihl ihr =>
    simp only [grow, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      profile, mul_add]
    have hr :
        ((grow r).map fun x => z * profile z l + z * profile z x).sum =
          z * ((grow r).map (profile z)).sum + (grow r).length * (z*profile z l) := by
      simpa only [add_comm (z * profile z l) (z * profile z _)] using
        sum_affine (grow r) (profile z) z (z*profile z l)
    rw [sum_affine, hr, ihl, ihr, grow_length, grow_length, Tree.leaves, Nat.cast_add]
    ring

/-- Summed depth profile over all Yule histories. Dividing by n! gives
E[Z] after n splits, equivalent to the Gamma-ratio normalization in E05-1. -/
theorem history_profile_sum (n : ℕ) (z : ℝ) :
    ((histories n).map (profile z)).sum = ∏ i ∈ Finset.range n, ((i:ℝ) + 2*z) := by
  induction n with
  | zero => simp [histories,profile]
  | succ n ih =>
    rw [histories, sum_flatMap, Finset.prod_range_succ]
    have h : ((histories n).map fun t => ((grow t).map (profile z)).sum) =
        ((histories n).map fun t => ((n:ℝ)+2*z)*profile z t) := by
      apply List.map_congr_left
      intro t ht
      rw [grow_profile, histories_leaves n t ht, Nat.cast_add, Nat.cast_one]
      ring
    rw [h]
    have hsum := sum_affine (histories n) (profile z) ((n:ℝ)+2*z) 0
    simp only [add_zero, mul_zero] at hsum
    rw [hsum, ih, mul_comm]

end Research.YuleFinite


/-! Coefficient form of the PDA root decomposition on the actual finite
type of full plane binary trees. The parameter n counts internal nodes. -/
namespace Research.PDAFinite
open Finset Research.Catalan Research.CatalanGap

noncomputable section

/-- Histograms of the uniform finite sample space, not an assumed recurrence. -/
def histogram (n s : ℕ) : ℕ :=
  ∑ t : Level n, if path t.val = s then 1 else 0

theorem histogram_zero (s : ℕ) : histogram 0 s = if s = 0 then 1 else 0 := by
  rw [histogram, zeroFamily]
  simp [path, eq_comm]

private theorem split_atom (a b s : ℕ) :
    (if a+b=s then 1 else 0 : ℕ) = ∑ k ∈ range (s+1),
      (if a=k then 1 else 0 : ℕ) * (if b=s-k then 1 else 0) := by
  by_cases ha : a ≤ s
  · rw [Finset.sum_eq_single a]
    · have hadd : a+b=s ↔ b=s-a := by omega
      simp [hadd]
    · intro j _ hja
      simp [Ne.symm hja]
    · intro hnot
      simp only [mem_range] at hnot
      omega
  · have hadd : a+b ≠ s := by omega
    rw [if_neg hadd]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp [show a ≠ j by omega]

private theorem convolution {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℕ) (g : β → ℕ) (s : ℕ) :
    (∑ a, ∑ b, if f a+g b=s then 1 else 0 : ℕ) =
    ∑ k ∈ range (s+1), (∑ a, if f a=k then 1 else 0 : ℕ) *
      (∑ b, if g b=s-k then 1 else 0 : ℕ) := by
  simp_rw [split_atom (f _) (g _)]
  calc
    _ = ∑ a, ∑ k ∈ range (s+1), ∑ b,
        (if f a=k then 1 else 0 : ℕ)*(if g b=s-k then 1 else 0) := by
      apply sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul, Finset.mul_sum]

private theorem root_count (n s : ℕ) :
    histogram (n+1) s = ∑ i : Fin (n+1), ∑ a : Level i, ∑ b : Level (n-i),
      if path a.val + path b.val + (n+2) = s then 1 else 0 := by
  let equiv := Equiv.ofBijective (makeBranch n) (makeBranch_bijective n)
  unfold histogram
  rw [← Equiv.sum_comp equiv, Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  change (if path a.val + path b.val + a.val.leaves + b.val.leaves = s then _ else _) = _
  have hab : a.val.leaves + b.val.leaves = n+2 := by
    rw [a.property, b.property]
    have hi := i.isLt
    omega
  rw [Nat.add_assoc (path a.val+path b.val), hab]

/-- Every bin is computed from strictly smaller subtree sizes. The roots
account for exactly n+2 extra units of external path length on n+2 leaves.
Bins below that offset vanish. -/
theorem histogram_succ (n s : ℕ) :
    histogram (n+1) s = if n+2 ≤ s then
      ∑ i : Fin (n+1), ∑ k ∈ range (s-(n+2)+1),
        histogram i k * histogram (n-i) (s-(n+2)-k)
      else 0 := by
  rw [root_count]
  split_ifs with hs
  · apply sum_congr rfl
    intro i _
    have hoff (a b : ℕ) : a+b+(n+2)=s ↔ a+b=s-(n+2) := by omega
    simp_rw [hoff]
    exact convolution _ _ _
  · have hlow (a b : ℕ) : a+b+(n+2)≠s := by omega
    simp [hlow]

/-- Uniqueness turns the two proved recurrences into an algorithm correctness
criterion for any implementation of the same integer recurrence. -/
theorem histogram_unique (A : ℕ → ℕ → ℕ)
    (base : ∀ s, A 0 s = if s=0 then 1 else 0)
    (step : ∀ n s, A (n+1) s = if n+2 ≤ s then
      ∑ i : Fin (n+1), ∑ k ∈ range (s-(n+2)+1),
        A i k * A (n-i) (s-(n+2)-k) else 0) :
    ∀ n s, A n s = histogram n s := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s
    cases n with
    | zero => rw [base,histogram_zero]
    | succ m =>
      rw [step, histogram_succ]
      split_ifs
      · apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro k _
        rw [ih i i.isLt, ih (m-i) (by omega)]
      · rfl

/-- Lower path sums give the strict complementary tail of the inclusive
balance CDF; this counts the true sample space even when atoms tie. -/
theorem histogram_cumulative (n s : ℕ) :
    ∑ k ∈ range s, histogram n k =
      ∑ t : Level n, if path t.val < s then 1 else 0 := by
  unfold histogram
  rw [Finset.sum_comm]
  simp

/-- Numerator of the CDF of binary equal-weight J¹ at c/s, computed
from the true uniform sample. Index n=0 denotes two leaves. -/
def scoreCdfCount (n s : ℕ) : ℕ :=
  ∑ t : Level (n+1), if Research.YuleFinite.balance t.val ≤
    ((n+2:ℕ):ℝ)*(Real.log (n+2:ℕ)/Real.log 2)/s then 1 else 0

theorem scoreCdfCount_eq (n s : ℕ) (hs : 0 < s) :
    scoreCdfCount n s = catalan (n+1) - ∑ k ∈ range s, histogram (n+1) k := by
  rw [histogram_cumulative, ← level_count]
  have hboth : scoreCdfCount n s + (∑ t : Level (n+1), if path t.val < s then 1 else 0)
      = Fintype.card (Level (n+1)) := by
    rw [scoreCdfCount, ← Finset.sum_add_distrib, ← Finset.card_univ, Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro t _
    have hleaves : t.val.leaves = n+2 := t.property
    have hp : 0 < path t.val := by
      obtain ⟨u,hu⟩ := t
      cases u with
      | leaf => simp [Tree.leaves] at hu
      | branch a b =>
        change 0 < path a + path b + a.leaves + b.leaves
        have hl := Research.YuleFinite.leaves_positive a
        omega
    let c := ((n+2 : ℕ):ℝ) * (Real.log (n+2:ℕ)/Real.log 2)
    have hc : 0 < c := by
      dsimp [c]
      exact mul_pos (by positivity) (div_pos (Real.log_pos (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n])) (Real.log_pos (by norm_num)))
    have iff' : Research.YuleFinite.balance t.val ≤ c/s ↔ s ≤ path t.val := by
      unfold Research.YuleFinite.balance
      rw [hleaves]
      change c/(path t.val:ℝ) ≤ c/(s:ℝ) ↔ _
      rw [div_le_div_iff₀ (by exact_mod_cast hp) (by exact_mod_cast hs), mul_le_mul_left hc]
      exact Nat.cast_le
    change (if Research.YuleFinite.balance t.val ≤ c/s then 1 else 0) +
        (if path t.val < s then 1 else 0) = 1
    rw [if_congr iff' rfl rfl]
    split_ifs <;> omega
  omega

end
end Research.PDAFinite
