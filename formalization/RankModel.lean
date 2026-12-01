import RankDigits
import Mathlib.Data.Nat.Choose.Bounds

noncomputable section
open Finset Real Set
namespace Research.CatalanGap
open Research.Catalan Research.RankCompute

theorem max_sackin (t : Tree) : 2*path t+2 ≤ t.leaves^2+t.leaves := by
  have p (u : Tree) : 1≤u.leaves := by induction u <;> simp_all [Tree.leaves] <;> omega
  induction t with
  | leaf => simp [path,Tree.leaves]
  | branch a b ia ib =>
    simp only [path,Tree.leaves]
    have pa := p a
    have pb := p b
    have c : a.leaves*b.leaves+1 ≥ a.leaves+b.leaves := by
      obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le pa
      obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le pb
      rw [hx,hy]; nlinarith
    nlinarith

/-- The bounded binary polynomial actually used by the certificate. An index
n=0 corresponds to two leaves. -/
def exactStats (n : ℕ) := chunks 15 0 (countWeight base (n+1))

theorem sound_small {n : ℕ} (hn : n+2≤199) :
    let v := exactStats n
    v.count = Fintype.card (Samples n) ∧
    v.depth = ∑ t : Samples n, sackin t ∧
    (v.recip:ℝ) ≤ ∑ t : Samples n, (scale:ℝ)/(sackin t:ℝ) ∧
    (∑ t : Samples n,(scale:ℝ)/(sackin t:ℝ)) < (v.recip:ℝ)+32768 := by
  have hcard : (univ : Finset (Level (n+1))).card<base := by
    rw [card_univ,level_count,catalan_eq_centralBinom_div]
    apply (Nat.div_le_self _ _).trans_lt
    have cc := Nat.choose_le_two_pow (2*(n+1)) (n+1) (by omega)
    exact cc.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2*(n+1)≤400))
  have ran (u : Level (n+1)) (_ : u∈Finset.univ) :
      0≤path u.val ∧ path u.val<0+2^15 := by
    have h := max_sackin u.val
    rw [u.property] at h
    have hN : n+1+1 ≤ 199 := by omega
    have ub := Nat.pow_le_pow_left hN 2
    constructor
    · omega
    · norm_num at ub ⊢; omega
  have X := chunks_sound (fun t : Level (n+1) => path t.val) 15 0 univ hcard ran
  change _ at X
  have p : code (fun t : Level (n+1) => path t.val) univ 0=countWeight base (n+1) := by
    simp [code,countWeight]
  rw [p] at X
  simpa only [exactStats, real_sackin, card_univ, show (2:ℝ)^15=32768 by norm_num] using X

private theorem positive_sackin {n : ℕ} (t : Samples n) : 0<sackin t := by
  exact (Research.Catalan.depth_pos t (0 : Fin (n+2))).trans_le
    (single_le_sum (f:=depth t) (fun _ _ => Nat.zero_le _) (mem_univ _))

def denominator (n : ℕ) : ℝ := ↑(Fintype.card (Samples n))

/-- Change from the normalized statistic to the raw sums certified by chunks. -/
theorem raw_gap (n : ℕ) :
    gap n=((n+2:ℕ):ℝ)*(log (n+2:ℕ)/log 2)*
      (((∑ t : Samples n, (sackin t:ℝ)⁻¹)/denominator n)-
       denominator n/(∑ t : Samples n,(sackin t:ℝ))) := by
  let N : ℝ := (n+2:ℕ)
  have p : 0<N := by dsimp [N]; positivity
  let U := N*sqrt N
  have u : 0<U := mul_pos p (sqrt_pos.mpr p)
  have c : 0<denominator n := by unfold denominator; exact_mod_cast (Fintype.card_pos (α:=Samples n))
  have tpos : 0<∑ t : Samples n,(sackin t:ℝ) := sum_pos
    (fun t _ => by exact_mod_cast positive_sackin t) univ_nonempty
  have X : avg (normS (n:=n))=(∑ t:Samples n,(sackin t:ℝ))/(U*denominator n) := by
    unfold avg normS; simp only [←Finset.sum_div]; rw [div_div]; rfl
  have Y : avg (fun t:Samples n=>(normS t)⁻¹)=U*(∑ t:Samples n,(sackin t:ℝ)⁻¹)/denominator n := by
    unfold avg normS
    simp only [inv_div, div_eq_mul_inv, mul_inv_rev, inv_inv, ← Finset.mul_sum]
    rfl
  unfold gap; rw [X,Y]; unfold L
  change log N/log 2/sqrt N * (U*_/denominator n-(_/(U*denominator n))⁻¹)=_
  dsimp [U,N]
  field_simp [c.ne',tpos.ne',(sqrt_pos.mpr p).ne',p.ne']; ring

end Research.CatalanGap
