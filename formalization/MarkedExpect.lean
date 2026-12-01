import MarkedProfile
import CatalanTail
import RankModel
noncomputable section
open Finset Real PowerSeries
namespace Research.MarkedProfile
open Research.Catalan Research.CatalanGap Research.MarkedSeries

private theorem bound_depths (t:Tree) (j d:ℕ) (h:d∈t.depths j) : d<j+t.leaves := by
  have pos (v:Tree) : 0<v.leaves := by induction v <;> simp_all [Tree.leaves]
  induction t generalizing j with
  | leaf => simp [Tree.depths] at h; simp [h,Tree.leaves]
  | branch a b ia ib =>
    simp only [Tree.depths,List.mem_append] at h
    change d<j+(a.leaves+b.leaves)
    rcases h with h|h
    · have:=ia (j+1) h; have:=pos b; omega
    · have:=ib (j+1) h; have:=pos a; omega

private theorem counts_sum (l:List ℕ) (k:ℕ) (f:ℕ→ℝ) (h:∀d∈l,d<k) :
    (l.map f).sum=∑ d∈range k, f d*(l.count d:ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih (fun d hd=>h _ (List.mem_cons_of_mem _ hd))]
    simp only [List.count_cons,Nat.cast_add,mul_add,sum_add_distrib]
    have ha : a∈range k := mem_range.mpr (h a (List.mem_cons_self))
    simp only [beq_iff_eq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos ha, add_comm]

theorem by_depth (n:ℕ) (f:ℕ→ℝ) :
    (∑ t:Samples n,∑ i:Fin (n+2),f (depth t i)) =
    ∑ d∈range (n+2),f d*(marked (n+1) d:ℝ) := by
  simp only [marked,Nat.cast_sum,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro t _
  have hlist : List.ofFn (depth t)=t.val.depths 0 := by
    apply List.ext_getElem
    · simp [depth_length,t.property]
    · intro i h₁ h₂; rw [List.getElem_ofFn];rfl
  have he := counts_sum (t.val.depths 0) (n+2) f (fun d hd=>by
    have e:=bound_depths t.val 0 d hd
    simpa [t.property] using e)
  rw [←hlist,List.map_ofFn,List.sum_ofFn] at he
  change (∑ i,f (depth t i))=∑ d∈range (n+2),f d*((t.val.depths 0).count d:ℝ)
  rw [←hlist]
  exact he

theorem total_recip (n:ℕ) :
    (∑ t:Samples n,∑ i:Fin (n+2),(depth t i:ℝ)⁻¹) =
      (4:ℝ)^(n+1)/(2*((n:ℝ)+1)) := by
  rw [by_depth n (fun d=>(d:ℝ)⁻¹)]
  simp_rw [coefficients]
  rw [Finset.sum_range_succ']
  simpa [←div_eq_inv_mul] using recip_coeff n

theorem total_length (n:ℕ) :
    (∑ t:Samples n, (sackin t:ℝ))+(n+2:ℕ)*Fintype.card (Samples n)=(4:ℝ)^(n+1) := by
  have h:=by_depth n (fun d=>(d:ℝ)+1)
  simp_rw [coefficients] at h
  rw [linear_coeff] at h
  calc
    _ = ∑ t:Samples n,∑ i:Fin (n+2),((depth t i:ℝ)+1) := by
      simp [sackin,sum_add_distrib,mul_comm];ring
    _ = _ := h

theorem total_marks (n:ℕ) : (n+2)*(Fintype.card (Samples n))=(n+1).centralBinom := by
  change (n+2)*Fintype.card (Level (n+1))=_
  rw [level_count]; exact succ_mul_catalan_eq_centralBinom _

theorem mean_marked (n:ℕ) :
    avg (fun t:Samples n=>avg (fun i:Fin (n+2)=>(depth t i:ℝ)⁻¹)) =
       R (n+1)/(2*(n+1)) ∧
    avg (fun t:Samples n=>(sackin t:ℝ)/(n+2))=R (n+1)-1 := by
  have c : (0:ℝ)<Fintype.card (Samples n) := by exact_mod_cast Fintype.card_pos
  have N : (0:ℝ)<(n:ℝ)+2 := by positivity
  have m : (0:ℝ)<(n:ℝ)+1 := by positivity
  have eq' : ((n:ℝ)+2)*Fintype.card (Samples n)=((n+1).centralBinom:ℝ) := by
    exact_mod_cast total_marks n
  have s:=total_length n
  push_cast at s
  constructor
  · unfold avg R
    simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat,←sum_div]
    rw [total_recip,←eq']
    field_simp; ring
  · unfold avg R
    simp only [←sum_div,Nat.cast_succ]
    rw [←eq']
    field_simp
    nlinarith only [s]
end Research.MarkedProfile
