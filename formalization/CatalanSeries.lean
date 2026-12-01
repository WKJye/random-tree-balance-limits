import CatalanCounts
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

open Finset PowerSeries
open scoped PowerSeries BigOperators
noncomputable section
namespace Research.CatalanSeries
open Catalan CatalanGap

abbrev PS := ℚ⟦X⟧
def r (k m : ℕ) : ℚ := ∑ t : Level m, (path t.val:ℚ)^k
def u (k m : ℕ) : ℚ := ∑ t : Level m, ((path t.val:ℚ)+(m+1:ℕ))^k
def M (k : ℕ) : PS := X*mk (r k)
def U (k : ℕ) : PS := X*mk (u k)
def D (f : PS) : PS := X * (derivative ℚ f)

@[simp] theorem r_zero (k : ℕ) : r k 0 = if k=0 then 1 else 0 := by
  have eq (t : Level 0) : path t.val=0 := by
    obtain ⟨t,ht⟩ := t
    cases t with
    | leaf => rfl
    | branch a b =>
      have hp (v : Tree) : 0<v.leaves := by induction v <;> simp_all [Tree.leaves]
      change a.leaves+b.leaves=1 at ht
      have := hp a; have := hp b; omega
  have card : Fintype.card (Level 0)=1 := by rw [level_count,catalan_zero]
  by_cases h : k=0 <;> simp [r,eq,h,zero_pow,card]

theorem root_moments (k m : ℕ) :
    r k (m+1) = ∑ j ∈ range (k+1), (k.choose j:ℚ) *
      ∑ i : Fin (m+1), u j i*u (k-j) (m-i) := by
  let e := Equiv.ofBijective (makeBranch m) (makeBranch_bijective m)
  unfold r
  rw [←Equiv.sum_comp e,Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]
  have term (i : Fin (m+1)) (a : Level i) (b : Level (m-i)) :
      (path (e ⟨i,a,b⟩).val:ℚ)^k =
      ∑ j ∈ range (k+1), (k.choose j:ℚ)*
        (((path a.val:ℚ)+(i+1:ℕ))^j)*(((path b.val:ℚ)+(m-i+1:ℕ))^(k-j)) := by
    change ((path a.val + path b.val + a.val.leaves+b.val.leaves:ℕ):ℚ)^k=_
    rw [a.property,b.property]; push_cast
    rw [show (path a.val:ℚ)+path b.val+((i:ℚ)+1)+((↑(m-i:ℕ):ℚ)+1) =
      ((path a.val:ℚ)+((i:ℚ)+1))+((path b.val:ℚ)+((↑(m-i:ℕ):ℚ)+1)) by ring,add_pow]
    apply sum_congr rfl; intro j _; push_cast;ring
  simp_rw [term]
  simp_rw [Finset.sum_comm (t:=range (k+1))]
  apply sum_congr rfl; intro j _
  unfold u
  simp_rw [mul_sum, sum_mul, mul_sum]
  apply sum_congr rfl; intro i _
  rw [sum_comm]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _; ring

private lemma coeffConv (m i j : ℕ) :
    coeff ℚ m (mk (u i)*mk (u j))=∑ h : Fin (m+1), u i h*u j (m-h) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp [coeff_mk,Finset.sum_fin_eq_sum_range]
  apply sum_congr rfl;intro x hx; rw [if_pos (mem_range.mp hx)]

theorem moments_equation (k : ℕ) :
    M k = (if k=0 then X else 0)+∑ j ∈ range (k+1), C ℚ (k.choose j:ℚ)*U j*U (k-j) := by
  have hh (m : ℕ) : coeff ℚ m (mk (r k)) =
      coeff ℚ m ((if k=0 then 1 else 0)+X*∑ j ∈ range (k+1), C ℚ (k.choose j:ℚ)*(mk (u j)*mk (u (k-j)))) := by
    cases m with
    | zero => by_cases h : k=0 <;> simp [coeff_mk,h,coeff_zero_eq_constantCoeff_apply]
    | succ m =>
      rw [coeff_mk,root_moments,map_add,coeff_succ_X_mul,map_sum]
      simp only [coeff_C_mul,coeffConv]
      by_cases h : k=0 <;> simp [h,coeff_one]
  have h := PowerSeries.ext hh
  unfold M U; rw [h,mul_add,←mul_assoc X X,Finset.mul_sum]
  congr 1
  · split_ifs <;> simp
  · apply sum_congr rfl; intro j _; ring

theorem coeff_D (f : PS) (n : ℕ) : coeff ℚ n (D f)=n*coeff ℚ n f := by
  cases n with
  | zero => simp [D,coeff_zero_eq_constantCoeff_apply]
  | succ n => rw [D, coeff_succ_X_mul,coeff_derivative]; push_cast;ring

theorem coeff_iterD (f : PS) (n p : ℕ) : coeff ℚ n ((D^[p]) f)=(n:ℚ)^p*coeff ℚ n f := by
  induction p with
  | zero => simp
  | succ p ih => rw [Function.iterate_succ_apply',coeff_D,ih,pow_succ];ring

theorem lift_moments (k : ℕ) :
    U k = ∑ i ∈ range (k+1), C ℚ (k.choose i:ℚ)*(D^[k-i]) (M i) := by
  ext n
  rw [map_sum]; simp_rw [coeff_C_mul,coeff_iterD]
  cases n with
  | zero => simp [M,U,coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp only [M,U,coeff_succ_X_mul,coeff_mk,u,r]
    simp_rw [add_pow,Finset.mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl;intro t _; ring

end Research.CatalanSeries
