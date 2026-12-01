import RankModel
open Real Finset
namespace Research.CatalanGap
set_option maxRecDepth 5000
open Research.Catalan Research.RankCompute

def steps : ℕ := 262144
def lo (N e C D Q : ℕ) : ℚ := N*((e:ℚ)/steps)*(Q/((scale:ℚ)*C)-(C:ℚ)/D)
def hi (N e C D Q : ℕ) : ℚ := N*(((e:ℚ)+1)/steps)*(((Q:ℚ)+32768)/((scale:ℚ)*C)-(C:ℚ)/D)

theorem log_enclose (N e : ℕ) (hn : 0<N)
    (h₁ : 2^e ≤ N^steps) (h₂ : N^steps < 2^(e+1)) :
    (e:ℝ)/steps ≤ log N/log 2 ∧ log N/log 2 ≤ ((e:ℝ)+1)/steps := by
  have ps : (0:ℝ)<steps := by norm_num [steps]
  have c := log_pos (by norm_num : (1:ℝ)<2)
  have L := log_le_log (pow_pos (by norm_num : (0:ℝ)<2) e)
    (by exact_mod_cast h₁ : (2:ℝ)^e ≤ (N:ℝ)^steps)
  have H := log_lt_log (pow_pos (by exact_mod_cast hn : 0<(N:ℝ)) steps)
    (by exact_mod_cast h₂ : (N:ℝ)^steps<(2:ℝ)^(e+1))
  simp only [log_pow, Nat.cast_add,Nat.cast_one] at L H
  exact ⟨(div_le_div_iff₀ ps c).mpr (by linarith only [L]),
    (div_le_div_iff₀ c ps).mpr (by linarith only [H])⟩

theorem enclose {n e C D Q : ℕ} (hn : n+2≤199) (spec : exactStats n = ⟨C,D,Q⟩)
    (h₁ : 2^e≤(n+2)^steps) (h₂ : (n+2)^steps<2^(e+1)) :
    (lo (n+2) e C D Q:ℝ)≤gap n ∧ gap n ≤ (hi (n+2) e C D Q:ℝ) := by
  let N : ℝ := (n+2:ℕ)
  let Z := ∑ u:Samples n,(sackin u:ℝ)⁻¹
  have posN : 0<N := Nat.cast_pos.mpr (by omega)
  have positive (u:Samples n) : 0<sackin u :=
    (depth_pos u (0:Fin (n+2))).trans_le (single_le_sum (f:=depth u) (fun _ _ => Nat.zero_le _) (mem_univ _))
  have b := sound_small hn
  rw [spec] at b
  obtain ⟨c,d,l,u⟩ := b
  change C=Fintype.card (Samples n) at c
  change D=∑ u:Samples n,sackin u at d
  have dc : denominator n=(C:ℝ) := by unfold denominator; rw [←c]
  have dd : (∑ u:Samples n,(sackin u:ℝ))=(D:ℝ) := by rw [d]; push_cast; rfl
  have cpos : (0:ℝ)<C := by rw [c]; exact_mod_cast Fintype.card_pos
  have dpos : (0:ℝ)<D := by rw [←dd]; exact sum_pos (fun u _ => by exact_mod_cast positive u) univ_nonempty
  have scale0 : (0:ℝ)<scale := by norm_num [scale]
  have step0 : (0:ℝ)<steps := by norm_num [steps]
  have bound := log_enclose (n+2) e (by omega) h₁ h₂
  change (e:ℝ)/steps≤log N/log 2 ∧ log N/log 2≤((e:ℝ)+1)/steps at bound
  have eqs : (∑ u:Samples n,(scale:ℝ)/(sackin u:ℝ))=(scale:ℝ)*Z := by
    simp [Z,div_eq_mul_inv,Finset.mul_sum]
  rw [eqs] at l u
  have l' : (Q:ℝ)/((scale:ℝ)*C) ≤ Z/C := by
    rw [←div_div]; exact div_le_div_of_nonneg_right ((div_le_iff₀ scale0).mpr (by linarith only [l])) cpos.le
  have u' : Z/C≤((Q:ℝ)+32768)/((scale:ℝ)*C) := by
    rw [←div_div]; apply div_le_div_of_nonneg_right _ cpos.le
    rw [le_div_iff₀ scale0]; linarith only [u]
  have raw := raw_gap n; rw [dc,dd] at raw
  change gap n=N*(log N/log 2)*(Z/C-C/D) at raw
  have logp : 0<log N/log 2 := div_pos (log_pos (by dsimp [N]; exact_mod_cast (show 1<n+2 by omega)))
    (log_pos (by norm_num))
  have rate : 0≤Z/C-C/D := by
    have q := gap_nonneg n; rw [raw] at q
    exact nonneg_of_mul_nonneg_right q (mul_pos posN logp)
  have du : 0≤((e:ℝ)+1)/steps := div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) step0.le
  unfold lo hi
  push_cast
  rw [raw]
  have N_eq : (n:ℝ)+2=N := by dsimp [N]; push_cast; rfl
  rw [N_eq]
  constructor
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub_right l' _) (mul_nonneg posN.le (div_nonneg (Nat.cast_nonneg _) step0.le))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound.1 posN.le) rate)
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound.2 posN.le) rate).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right u' _) (mul_nonneg posN.le du))
end Research.CatalanGap
