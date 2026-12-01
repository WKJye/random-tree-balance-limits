import MarkedExpect
noncomputable section
open Real Finset
namespace Research.CatalanGap
open Research.Catalan Research.MarkedProfile

theorem marked_gap (n:ℕ) :
    gap n ≤ (log (n+2:ℕ)/log 2)*(R (n+1)/(2*(n+1))-1/(R (n+1)-1)) := by
  let N : ℝ := (n+2:ℕ)
  let X (t:Samples n) : ℝ := (sackin t:ℝ)/N
  have Xpos (t:Samples n) : 0<X t := by
    unfold X N
    have o : 0 < sackin t := (depth_pos t (0:Fin (n+2))).trans_le
      (single_le_sum (f:=depth t) (fun _ _=>Nat.zero_le _) (mem_univ _))
    positivity
  have J (t:Samples n) : (X t)⁻¹≤avg (fun i:Fin (n+2)=>(depth t i:ℝ)⁻¹) := by
    have := avg_sq_nonneg (fun i:Fin (n+2)=>(depth t i:ℝ)) (fun i=>by change (0:ℝ)<(depth t i:ℝ); exact_mod_cast depth_pos t i)
    simpa [avg,X,N,sackin] using this
  obtain ⟨h1,h2⟩ := mean_marked n
  have e : avg X = R (n+1)-1 := by simpa [X,N] using h2
  have ub := (avg_mono J).trans h1.le
  have raw : gap n=(log (n+2:ℕ)/log 2)*(avg (fun t=>(X t)⁻¹)-(avg X)⁻¹) := by
    rw [raw_gap]
    simp only [X,avg,inv_div,div_eq_mul_inv,←mul_sum,←sum_mul,mul_inv_rev,inv_inv]
    unfold denominator
    ring
  rw [raw,e,one_div]
  apply mul_le_mul_of_nonneg_left (sub_le_sub_right ub _)
  exact div_nonneg (log_nonneg (by exact_mod_cast (show 1≤n+2 by omega))) (log_nonneg (by norm_num))

/-- Every leaf count at or beyond 2^17 lies below the sharp small-n winners. -/
theorem true_large_tail {n:ℕ} (hn:2^17≤n+2) : gap n < 17082/1000000 := by
  have e := (mean_marked n).2
  have hp : 0<avg (fun t:Samples n=>(sackin t:ℝ)/(n+2)) := by
    apply avg_pos; intro t
    have o : 0<sackin t := (depth_pos t (0:Fin (n+2))).trans_le
      (single_le_sum (f:=depth t) (fun _ _=>Nat.zero_le _) (mem_univ _))
    positivity
  rw [e] at hp
  have bound := depth_upper (m:=n+1) (by norm_num at hn;omega) (by linarith)
  have logp : 0 < log (n+2:ℕ)/log 2 := div_pos
    (log_pos (by exact_mod_cast (show 1<n+2 by omega))) (log_pos (by norm_num))
  have cutoff:=large_cutoff hn
  apply (marked_gap n).trans_lt
  calc
    _ < (log (n+2:ℕ)/log 2)*((31/90:ℝ)/sqrt (n+1:ℕ)) := by
      push_cast at bound logp ⊢; exact mul_lt_mul_of_pos_left bound logp
    _ = (31/90:ℝ)*(log (n+2:ℕ)/log 2)/sqrt ((n+2:ℕ)-1:ℝ) := by
      push_cast;rw [show (n:ℝ)+2-1=n+1 by ring]; ring
    _ < _ := cutoff
end Research.CatalanGap
