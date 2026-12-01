import RankThresholds
import PhaseScore
noncomputable section
open Real Finset
namespace Research.CatalanGap
open Research.Catalan Research.RankCompute BroomPhase
set_option maxRecDepth 50000

private theorem precise {n C D Q : ℕ} (hn : n+2≤199) (spec : exactStats n = ⟨C,D,Q⟩)
    (a b : ℝ) (ha : 0≤a)
    (bounds : a≤log ((n+2:ℕ):ℝ)/log 2 ∧ log ((n+2:ℕ):ℝ)/log 2≤b) :
    ((n+2:ℕ):ℝ)*a*((Q:ℝ)/((scale:ℝ)*C)-(C:ℝ)/D)≤gap n ∧
    gap n≤((n+2:ℕ):ℝ)*b*(((Q:ℝ)+32768)/((scale:ℝ)*C)-(C:ℝ)/D) := by
  let N : ℝ := (n+2:ℕ)
  let Z := ∑ u:Samples n,(sackin u:ℝ)⁻¹
  have posN : 0<N := Nat.cast_pos.mpr (by omega)
  have positive (u:Samples n) : 0<sackin u :=
    (depth_pos u (0:Fin (n+2))).trans_le (single_le_sum (f:=depth u) (fun _ _ => Nat.zero_le _) (mem_univ _))
  have counting := sound_small hn
  rw [spec] at counting
  obtain ⟨c,d,l,u⟩ := counting
  change C=Fintype.card (Samples n) at c
  change D=∑ u:Samples n,sackin u at d
  have dc : denominator n=(C:ℝ) := by unfold denominator; rw [←c]
  have dd : (∑ u:Samples n,(sackin u:ℝ))=(D:ℝ) := by rw [d]; push_cast; rfl
  have cpos : (0:ℝ)<C := by rw [c]; exact_mod_cast Fintype.card_pos
  have dpos : (0:ℝ)<D := by rw [←dd]; exact sum_pos (fun u _ => by exact_mod_cast positive u) univ_nonempty
  have scale0 : (0:ℝ)<scale := by norm_num [scale]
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
  have hb := ha.trans (bounds.1.trans bounds.2)
  rw [raw]
  constructor
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub_right l' _) (mul_nonneg posN.le ha)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bounds.1 posN.le) rate)
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bounds.2 posN.le) rate).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right u' _) (mul_nonneg posN.le hb))

private lemma log_scaled {N : ℕ} (hN : 1≤N) :
    Holds (logs N 1) (log N*unit) := by
  simpa using logs_ok (q:=1) (by decide) hN
private lemma ratio_bounds {N : ℕ} {l u a b : ℕ} (hN : 1≤N)
    (hn : logs N 1=⟨l,u⟩) (hc : logs 2 1=⟨a,b⟩) (ha : 0<a) :
    (l:ℝ)/b≤log N/log 2 ∧ log N/log 2≤(u:ℝ)/a := by
  have M := log_scaled hN
  have C := log_scaled (by decide : 1≤2)
  rw [hn] at M;rw [hc] at C
  change (l:ℝ)≤log N*unit ∧ log N*unit≤u at M
  change (a:ℝ)≤log (2:ℕ)*unit ∧ log (2:ℕ)*unit≤b at C
  norm_num only [Nat.cast_ofNat] at C
  have p : (0:ℝ)<a := by exact_mod_cast ha
  have bpos := (p.trans_le C.1).trans_le C.2
  have sp : (0:ℝ)<unit := by norm_num [unit]
  have lp := log_pos (by norm_num : (1:ℝ)<2)
  have LN : 0≤log N := log_nonneg (by exact_mod_cast hN)
  constructor
  · apply (div_le_div_iff₀ bpos lp).mpr
    apply le_of_mul_le_mul_right (a:=(unit:ℝ)) _ sp
    nlinarith only [mul_le_mul_of_nonneg_right M.1 lp.le,mul_le_mul_of_nonneg_left C.2 LN]
  · apply (div_le_div_iff₀ lp p).mpr
    apply le_of_mul_le_mul_right (a:=(unit:ℝ)) _ sp
    nlinarith only [mul_le_mul_of_nonneg_right M.2 lp.le,mul_le_mul_of_nonneg_left C.1 LN]

private theorem log2 : logs 2 1=⟨878668439483319573618263538043,878668439483319573618263538055⟩ := by rfl
private theorem log53 : logs 53 1=⟨5032942927295632721523538058987,5032942927295632721523538059015⟩ := by rfl
private theorem log54 : logs 54 1=⟨5056638020928033802466193946983,5056638020928033802466193947011⟩ := by rfl

/-- Strict outward-rounded endpoints for the exact error at 54 leaves. -/
theorem peak_decimal_of_stats (h : exactStats 52=(row (52+2)).1) :
    0.01713540527727142137609890<gap 52 ∧ gap 52<0.01713540527727142137610202 := by
  change exactStats 52=⟨116157871455782434250553845880,74857113355994430246259097466544,266396226095238905166457873399718233482749412016550625476889196247878205⟩ at h
  have logBounds := ratio_bounds (by decide : 1≤54) log54 log2 (by decide)
  have bound := precise (by decide : 52+2≤199) h _ _ (by positivity) logBounds
  refine ⟨lt_of_lt_of_le ?_ bound.1,lt_of_le_of_lt bound.2 ?_⟩ <;> norm_num [scale]

/-- Strict outward-rounded endpoints for the exact error at 53 leaves. -/
theorem runner_decimal_of_stats (h : exactStats 51=(row (51+2)).1) :
    0.01713532562038532742730879<gap 51 ∧ gap 51<0.01713532562038532742731184 := by
  change exactStats 51=⟨29869166945772625950142417512,18699343755525721248589703157880,70501880912128008357248711814018414006364057416887686733614885048982235⟩ at h
  have logBounds := ratio_bounds (by decide : 1≤53) log53 log2 (by decide)
  have bound := precise (by decide : 51+2≤199) h _ _ (by positivity) logBounds
  refine ⟨lt_of_lt_of_le ?_ bound.1,lt_of_le_of_lt bound.2 ?_⟩ <;> norm_num [scale]
end Research.CatalanGap
