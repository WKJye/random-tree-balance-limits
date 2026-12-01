import RankCompute
import CatalanCounts

noncomputable section
open Finset
namespace Research.RankCompute
set_option exponentiation.threshold 512

def base : ℕ := 2^400
def scale : ℕ := 2^150

def code {α : Type*} (f : α→ℕ) (s : Finset α) (d : ℕ) :=
  ∑ i ∈ s, base^(f i-d)

private theorem code_bound {α : Type*} (f : α→ℕ) (s : Finset α) {d w : ℕ}
    (hw : 0<w) (hc : s.card < base) (hf : ∀ i∈s, f i<d+w) :
    code f s d < base^w := by
  have hB : 0<base := by decide
  calc
    _ ≤ ∑ _i ∈ s,base^(w-1) := Finset.sum_le_sum fun i hi =>
      Nat.pow_le_pow_right hB (by have := hf i hi; omega)
    _ = s.card * base^(w-1) := by simp
    _ < base * base^(w-1) := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos hB)
    _ = _ := by rw [←pow_succ']; congr 1; omega

private theorem div_bounds (n d : ℕ) :
    ((n/d:ℕ):ℝ)≤(n:ℝ)/d ∧ (n:ℝ)/d<((n/d:ℕ):ℝ)+1 := by
  by_cases hd : d=0
  · simp [hd]
  · have h : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero hd
    constructor
    · rw [le_div_iff₀ h]; exact_mod_cast Nat.div_mul_le_self n d
    · rw [div_lt_iff₀ h]; exact_mod_cast (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hd)).mp (Nat.lt_succ_self (n/d))

private theorem submove (d w v : ℕ) (hh : d+w≤v) : v-d=v-(d+w)+w := by omega

private theorem empty_code {α : Type*} (f : α→ℕ) {s : Finset α} {d : ℕ}
    (z : code f s d=0) : s=∅ := by
  by_contra hne
  have hB : 0<base := by decide
  have hh : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  have hp : 0 < code f s d := sum_pos (fun i (_:i∈s) => pow_pos hB (f i-d)) hh
  exact hp.ne' z

theorem chunks_sound {α : Type*} (f : α→ℕ) (k d : ℕ) (s : Finset α)
    (hc : s.card<base) (hf : ∀ i∈s, d≤f i ∧ f i<d+2^k) :
    let v := chunks k d (code f s d)
    v.count=s.card ∧ v.depth=∑ i∈s,f i ∧
    (v.recip:ℝ)≤∑ i∈s, (scale:ℝ)/(f i:ℝ) ∧
    (∑ i∈s,(scale:ℝ)/(f i:ℝ))<(v.recip:ℝ)+2^k := by
  classical
  induction k generalizing d s with
  | zero =>
    have each (i : α) (hi : i∈s) : f i=d := by have := hf i hi; simp at this; omega
    have code0 : code f s d=s.card := by
      unfold code; apply Eq.trans (sum_congr rfl (fun i hi => by rw [each i hi, Nat.sub_self,pow_zero]))
      simp
    have sum0 : ∑ i∈s,f i=s.card*d := by
      rw [sum_congr rfl (fun i hi => each i hi)]; simp
    have sumR : ∑ i∈s,(scale:ℝ)/(f i:ℝ)=s.card*(scale:ℝ)/d := by
      rw [sum_congr rfl (fun i hi => by rw [each i hi])]; simp; ring
    simp only [chunks,code0,sum0,sumR,pow_zero]
    have h := div_bounds (s.card*scale) d
    rw [Nat.shiftLeft_eq,show (2:ℕ)^150=scale from rfl]
    push_cast at h
    exact ⟨True.intro,Nat.mul_comm _ _,h⟩
  | succ k ih =>
    let w := 2^k
    let A := s.filter (fun i => f i<d+w)
    let B := s.filter (fun i => ¬ f i<d+w)
    have low (i : α) (hi : i∈A) : d≤f i ∧ f i<d+2^k :=
      ⟨(hf i (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
    have high (i : α) (hi : i∈B) : d+w≤f i ∧ f i<d+w+2^k := by
      have HH := hf i (mem_filter.mp hi).1
      have H' := (mem_filter.mp hi).2
      rw [pow_succ] at HH; change ¬f i<d+w at H'; dsimp [w] at *; omega
    have boundA : A.card<base := (card_le_card (filter_subset _ _)).trans_lt hc
    have boundB : B.card<base := (card_le_card (filter_subset _ _)).trans_lt hc
    have vA := ih d A boundA low
    have vB := ih (d+w) B boundB high
    have P : code f s d=code f A d + code f B (d+w)*base^w := by
      unfold code
      rw [Finset.sum_mul]
      calc
        _ = (∑ i∈A, base^(f i-d)) + ∑ i∈B, base^(f i-d) :=
          (sum_filter_add_sum_filter_not s (fun _ => _) _).symm
        _ = _ := by
          congr 1
          apply sum_congr rfl
          intro i hi
          exact (congrArg (fun e => base^e) (submove d w (f i) (high i hi).1)).trans (pow_add base _ _)
    have Bound := code_bound f A (w:=w) (by dsimp [w]; positivity) boundA (fun i hi => (low i hi).2)
    have PB : 0<base^w := pow_pos (by decide : 0<base) _
    have eqB : (1:ℕ)<<<(400*2^k)=base^w := by simp [base,w,Nat.shiftLeft_eq,pow_mul]
    have eqA : code f s d % (base^w) = code f A d := by
      rw [P,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt Bound]
    have eqH : code f s d >>> (400*2^k)=code f B (d+w) := by
      rw [Nat.shiftRight_eq_div_pow]
      change code f s d / (2^(400*2^k))=_
      rw [show (2:ℕ)^(400*2^k)= base^w by simp [base,w,pow_mul],P,
        Nat.add_mul_div_right _ _ PB,Nat.div_eq_of_lt Bound,zero_add]
    have cnt : A.card+B.card=s.card := by
      dsimp [A,B]; exact Finset.filter_card_add_filter_neg_card_eq_card _
    have de : (∑ i∈A,f i)+(∑ i∈B,f i)=∑ i∈s,f i :=
      sum_filter_add_sum_filter_not _ _ _
    have rc : (∑ i∈A,(scale:ℝ)/(f i:ℝ))+(∑ i∈B,(scale:ℝ)/(f i:ℝ))=∑ i∈s,(scale:ℝ)/(f i:ℝ) :=
      sum_filter_add_sum_filter_not _ _ _
    by_cases z : code f s d=0
    · have emp := empty_code f z
      subst s; simp [chunks,z]
    · simp only [chunks,if_neg z,eqB,eqA,eqH,join,Nat.cast_add,pow_succ]
      exact ⟨by rw [vA.1,vB.1,cnt],by rw [vA.2.1,vB.2.1,de],
        by linarith only [rc,vA.2.2.1,vB.2.2.1],
        by linarith only [rc,vA.2.2.2,vB.2.2.2]⟩
end Research.RankCompute
