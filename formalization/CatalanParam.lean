import CatalanSeries
import Mathlib.RingTheory.Localization.FractionRing
open PowerSeries
open scoped PowerSeries
noncomputable section
namespace Research.CatalanSeries
def Z : PS := 1-2*M 0
def Y : PS := Z⁻¹
theorem ZY : Z*Y=1 := by
  apply PowerSeries.mul_inv_cancel; simp [Z,M]
theorem M0eq : M 0=X+M 0*M 0 := by
  have h:=moments_equation 0; have u0:=lift_moments 0
  simpa [show U 0=M 0 by simpa using u0] using h
theorem Zsq : Z^2=1-4*X := by unfold Z;linear_combination -4*M0eq
theorem D_mul (f g : PS) : D (f*g)=D f*g+f*D g := by
  unfold D;rw [Derivation.leibniz];simp only [smul_eq_mul];ring
theorem D_add (f g : PS) : D (f+g)=D f+D g := by unfold D;rw [map_add,mul_add]
theorem D_sub (f g : PS) : D (f-g)=D f-D g := by unfold D;rw [map_sub,mul_sub]
theorem D_C (a : ℚ) : D (C ℚ a)=0 := by simp [D]
theorem D_pow (f : PS) (k : ℕ) : D (f^k)=k*f^(k-1)*D f := by
  unfold D; rw [Derivation.leibniz_pow]; simp only [nsmul_eq_mul, smul_eq_mul];ring
theorem D_Z : 2*D Z=Z-Y := by
  have h:=congrArg D Zsq
  have h4 : D (4:PS)=0 := by change D ((C ℚ) 4)=0;exact D_C _
  have h1 : D (1:PS)=0 := by simp [D]
  have hX : D (X:PS)=X := by simp [D]
  rw [D_pow,D_sub,D_mul,h4,h1,hX] at h
  norm_num at h
  calc
    _ = (2*Z*D Z)*Y := by linear_combination (-2*D Z)*ZY
    _ = (-4*X)*Y := by rw [h];ring
    _ = Z-Y := by linear_combination -Y*Zsq+Z*ZY
theorem D_Y : 2*D Y=Y^3-Y := by
  have h:=congrArg D ZY
  rw [D_mul,show D (1:PS)=0 by simp [D]] at h
  linear_combination (2*Y)*h-Y^2*D_Z-(2*D Y+Y)*ZY

instance psCharZero : CharZero PS := (constantCoeff ℚ).charZero
abbrev FF := FractionRing PS
abbrev emb : PS →+* FF := algebraMap PS FF
theorem inj : Function.Injective emb := IsFractionRing.injective _ _
lemma co_rat (q : ℚ) : emb (C ℚ q)=(q:FF) := map_ratCast (emb.comp (C ℚ)) q
lemma y_nz : emb Y≠0 := by
  have h:=congrArg emb ZY;rw [map_mul,map_one] at h; exact right_ne_zero_of_mul_eq_one h
lemma z_inv : emb Z=(emb Y)⁻¹ := by
  have h:=congrArg emb ZY;rw [map_mul,map_one] at h
  exact eq_inv_of_mul_eq_one_left h
lemma dzF : emb (D Z)=((emb Y)⁻¹-emb Y)/2 := by
  have h:=congrArg emb D_Z; simp only [map_mul,map_ofNat,map_sub,z_inv] at h; apply (eq_div_iff (by norm_num : (2:FF)≠0)).mpr; linear_combination h
lemma dyF : emb (D Y)=(emb Y^3-emb Y)/2 := by
  have h:=congrArg emb D_Y; simp only [map_mul,map_ofNat,map_sub,map_pow] at h;apply (eq_div_iff (by norm_num : (2:FF)≠0)).mpr; linear_combination h
lemma cancel_y (a b : ℕ) (h : b≤a) :
    emb Y ^ a*(emb Y)⁻¹ ^ b = emb Y ^ (a-b) := by
  conv_lhs => rw [←Nat.sub_add_cancel h, pow_add, mul_assoc, ←mul_pow, mul_inv_cancel₀ y_nz,one_pow,mul_one]
lemma cancel_y_one (a : ℕ) (h : 1≤a) : emb Y^a*(emb Y)⁻¹=emb Y^(a-1) := by simpa using cancel_y a 1 h
end Research.CatalanSeries
