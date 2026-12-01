import CatalanParam
open Finset PowerSeries
open scoped PowerSeries
noncomputable section
namespace Research.CatalanSeries
set_option maxHeartbeats 4000000
lemma algebra_y_zero : M 0 = ((C ℚ (1/2:ℚ))*1 + (C ℚ (-1/2:ℚ))*Z) := by
  have h : 2*M 0=1-Z := by unfold Z;ring
  apply inj; have e:=congrArg emb h
  simp only [map_mul,map_sub,map_one,map_ofNat] at e
  simp only [map_add,map_mul,co_rat,map_one]; push_cast; field_simp; linear_combination e
lemma moment_0_1 : D (M 0) = ((C ℚ (1/4:ℚ))*Y^1 + (C ℚ (-1/4:ℚ))*Z) := by
  change D (M 0) = _
  rw [algebra_y_zero]
  simp only [D_add,D_mul,D_pow,D_C,show D (1:PS)=0 by simp [D]]
  all_goals apply inj; simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_natCast,map_ofNat,co_rat,z_inv,dzF,dyF]; push_cast; ring_nf <;> (try simp only [←inv_pow]) <;> field_simp [y_nz] <;> ring_nf <;> simp (disch := decide) only [cancel_y,cancel_y_one,pow_one,pow_zero] <;> ring
lemma moment_0_2 : D (D (M 0)) = ((C ℚ (1/8:ℚ))*Y^3 + (C ℚ (-1/8:ℚ))*Z) := by
  change D (D (M 0)) = _
  rw [moment_0_1]
  simp only [D_add,D_mul,D_pow,D_C,show D (1:PS)=0 by simp [D]]
  all_goals apply inj; simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_natCast,map_ofNat,co_rat,z_inv,dzF,dyF]; push_cast; ring_nf <;> (try simp only [←inv_pow]) <;> field_simp [y_nz] <;> ring_nf <;> simp (disch := decide) only [cancel_y,cancel_y_one,pow_one,pow_zero] <;> ring
lemma moment_0_3 : D (D (D (M 0))) = ((C ℚ (3/16:ℚ))*Y^5 + (C ℚ (-3/16:ℚ))*Y^3 + (C ℚ (1/16:ℚ))*Y^1 + (C ℚ (-1/16:ℚ))*Z) := by
  change D (D (D (M 0))) = _
  rw [moment_0_2]
  simp only [D_add,D_mul,D_pow,D_C,show D (1:PS)=0 by simp [D]]
  all_goals apply inj; simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_natCast,map_ofNat,co_rat,z_inv,dzF,dyF]; push_cast; ring_nf <;> (try simp only [←inv_pow]) <;> field_simp [y_nz] <;> ring_nf <;> simp (disch := decide) only [cancel_y,cancel_y_one,pow_one,pow_zero] <;> ring
lemma moment_0_4 : D (D (D (D (M 0)))) = ((C ℚ (15/32:ℚ))*Y^7 + (C ℚ (-3/4:ℚ))*Y^5 + (C ℚ (5/16:ℚ))*Y^3 + (C ℚ (-1/32:ℚ))*Z) := by
  change D (D (D (D (M 0)))) = _
  rw [moment_0_3]
  simp only [D_add,D_mul,D_pow,D_C,show D (1:PS)=0 by simp [D]]
  all_goals apply inj; simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_natCast,map_ofNat,co_rat,z_inv,dzF,dyF]; push_cast; ring_nf <;> (try simp only [←inv_pow]) <;> field_simp [y_nz] <;> ring_nf <;> simp (disch := decide) only [cancel_y,cancel_y_one,pow_one,pow_zero] <;> ring
lemma up_0 : U 0 = ((C ℚ (1/2:ℚ))*1 + (C ℚ (-1/2:ℚ))*Z) := by
  have e:=lift_moments 0; norm_num [Finset.sum_range_succ,Nat.choose,Function.iterate_zero] at e
  rw [e,algebra_y_zero]
  all_goals apply inj; simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_natCast,map_ofNat,co_rat,z_inv,dzF,dyF]; push_cast; ring_nf <;> (try simp only [←inv_pow]) <;> field_simp [y_nz] <;> ring_nf <;> simp (disch := decide) only [cancel_y,cancel_y_one,pow_one,pow_zero] <;> ring
theorem moment_1_0 : M 1=((C ℚ (1/4:ℚ))*Y^2 + (C ℚ (-1/4:ℚ))*Y^1 + (C ℚ (-1/4:ℚ))*1 + (C ℚ (1/4:ℚ))*Z) := by
  have ueq : U 1=M 1+(1*(D (M 0))) := by
    have e:=lift_moments 1; norm_num [Finset.sum_range_succ,Nat.choose,Function.iterate_zero] at e
    linear_combination e
  have u0 : U 0=M 0 := by simpa using lift_moments 0
  have h : Z*M 1=2*M 0*(1*(D (M 0))) := by
    have e:=moments_equation 1; norm_num [Finset.sum_range_succ,Nat.choose,Function.iterate_zero] at e
    rw [ueq,u0] at e; unfold Z; linear_combination e
  have un : M 1 = Y*(2*M 0*(1*(D (M 0)))) := by rw [←h];linear_combination (-M 1)*ZY
  rw [un,moment_0_1,algebra_y_zero]
  all_goals apply inj; simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_natCast,map_ofNat,co_rat,z_inv,dzF,dyF]; push_cast; ring_nf <;> (try simp only [←inv_pow]) <;> field_simp [y_nz] <;> ring_nf <;> simp (disch := decide) only [cancel_y,cancel_y_one,pow_one,pow_zero] <;> ring
lemma moment_1_1 : D (M 1) = ((C ℚ (1/4:ℚ))*Y^4 + (C ℚ (-1/8:ℚ))*Y^3 + (C ℚ (-1/4:ℚ))*Y^2 + (C ℚ (1/8:ℚ))*Z) := by
  change D (M 1) = _
  rw [moment_1_0]
  simp only [D_add,D_mul,D_pow,D_C,show D (1:PS)=0 by simp [D]]
  all_goals apply inj; simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_natCast,map_ofNat,co_rat,z_inv,dzF,dyF]; push_cast; ring_nf <;> (try simp only [←inv_pow]) <;> field_simp [y_nz] <;> ring_nf <;> simp (disch := decide) only [cancel_y,cancel_y_one,pow_one,pow_zero] <;> ring
lemma moment_1_2 : D (D (M 1)) = ((C ℚ (1/2:ℚ))*Y^6 + (C ℚ (-3/16:ℚ))*Y^5 + (C ℚ (-3/4:ℚ))*Y^4 + (C ℚ (3/16:ℚ))*Y^3 + (C ℚ (1/4:ℚ))*Y^2 + (C ℚ (-1/16:ℚ))*Y^1 + (C ℚ (1/16:ℚ))*Z) := by
  change D (D (M 1)) = _
  rw [moment_1_1]
  simp only [D_add,D_mul,D_pow,D_C,show D (1:PS)=0 by simp [D]]
  all_goals apply inj; simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_natCast,map_ofNat,co_rat,z_inv,dzF,dyF]; push_cast; ring_nf <;> (try simp only [←inv_pow]) <;> field_simp [y_nz] <;> ring_nf <;> simp (disch := decide) only [cancel_y,cancel_y_one,pow_one,pow_zero] <;> ring
lemma moment_1_3 : D (D (D (M 1))) = ((C ℚ (3/2:ℚ))*Y^8 + (C ℚ (-15/32:ℚ))*Y^7 + (C ℚ (-3/1:ℚ))*Y^6 + (C ℚ (3/4:ℚ))*Y^5 + (C ℚ (7/4:ℚ))*Y^4 + (C ℚ (-5/16:ℚ))*Y^3 + (C ℚ (-1/4:ℚ))*Y^2 + (C ℚ (1/32:ℚ))*Z) := by
  change D (D (D (M 1))) = _
  rw [moment_1_2]
  simp only [D_add,D_mul,D_pow,D_C,show D (1:PS)=0 by simp [D]]
  all_goals apply inj; simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_natCast,map_ofNat,co_rat,z_inv,dzF,dyF]; push_cast; ring_nf <;> (try simp only [←inv_pow]) <;> field_simp [y_nz] <;> ring_nf <;> simp (disch := decide) only [cancel_y,cancel_y_one,pow_one,pow_zero] <;> ring
lemma up_1 : U 1 = ((C ℚ (1/4:ℚ))*Y^2 + (C ℚ (-1/4:ℚ))*1) := by
  have e:=lift_moments 1; norm_num [Finset.sum_range_succ,Nat.choose,Function.iterate_zero] at e
  rw [e,moment_0_1,moment_1_0]
  all_goals apply inj; simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_natCast,map_ofNat,co_rat,z_inv,dzF,dyF]; push_cast; ring_nf <;> (try simp only [←inv_pow]) <;> field_simp [y_nz] <;> ring_nf <;> simp (disch := decide) only [cancel_y,cancel_y_one,pow_one,pow_zero] <;> ring
theorem moment_2_0 : M 2=((C ℚ (5/8:ℚ))*Y^5 + (C ℚ (-5/8:ℚ))*Y^4 + (C ℚ (-5/8:ℚ))*Y^3 + (C ℚ (1/2:ℚ))*Y^2 + (C ℚ (1/8:ℚ))*Y^1 + (C ℚ (1/8:ℚ))*1 + (C ℚ (-1/8:ℚ))*Z) := by
  have ueq : U 2=M 2+(1*(D (D (M 0))) + 2*(D (M 1))) := by
    have e:=lift_moments 2; norm_num [Finset.sum_range_succ,Nat.choose,Function.iterate_zero] at e
    linear_combination e
  have u0 : U 0=M 0 := by simpa using lift_moments 0
  have h : Z*M 2=2*M 0*(1*(D (D (M 0))) + 2*(D (M 1))) + 2*U 1*U 1 := by
    have e:=moments_equation 2; norm_num [Finset.sum_range_succ,Nat.choose,Function.iterate_zero] at e
    rw [ueq,u0] at e; unfold Z; linear_combination e
  have un : M 2 = Y*(2*M 0*(1*(D (D (M 0))) + 2*(D (M 1))) + 2*U 1*U 1) := by rw [←h];linear_combination (-M 2)*ZY
  rw [un,moment_0_2,moment_1_1,algebra_y_zero,up_1]
  all_goals apply inj; simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_natCast,map_ofNat,co_rat,z_inv,dzF,dyF]; push_cast; ring_nf <;> (try simp only [←inv_pow]) <;> field_simp [y_nz] <;> ring_nf <;> simp (disch := decide) only [cancel_y,cancel_y_one,pow_one,pow_zero] <;> ring
lemma moment_2_1 : D (M 2) = ((C ℚ (25/16:ℚ))*Y^7 + (C ℚ (-5/4:ℚ))*Y^6 + (C ℚ (-5/2:ℚ))*Y^5 + (C ℚ (7/4:ℚ))*Y^4 + (C ℚ (1/1:ℚ))*Y^3 + (C ℚ (-1/2:ℚ))*Y^2 + (C ℚ (-1/16:ℚ))*Z) := by
  change D (M 2) = _
  rw [moment_2_0]
  simp only [D_add,D_mul,D_pow,D_C,show D (1:PS)=0 by simp [D]]
  all_goals apply inj; simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_natCast,map_ofNat,co_rat,z_inv,dzF,dyF]; push_cast; ring_nf <;> (try simp only [←inv_pow]) <;> field_simp [y_nz] <;> ring_nf <;> simp (disch := decide) only [cancel_y,cancel_y_one,pow_one,pow_zero] <;> ring
lemma moment_2_2 : D (D (M 2)) = ((C ℚ (175/32:ℚ))*Y^9 + (C ℚ (-15/4:ℚ))*Y^8 + (C ℚ (-375/32:ℚ))*Y^7 + (C ℚ (29/4:ℚ))*Y^6 + (C ℚ (31/4:ℚ))*Y^5 + (C ℚ (-4/1:ℚ))*Y^4 + (C ℚ (-3/2:ℚ))*Y^3 + (C ℚ (1/2:ℚ))*Y^2 + (C ℚ (1/32:ℚ))*Y^1 + (C ℚ (-1/32:ℚ))*Z) := by
  change D (D (M 2)) = _
  rw [moment_2_1]
  simp only [D_add,D_mul,D_pow,D_C,show D (1:PS)=0 by simp [D]]
  all_goals apply inj; simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_natCast,map_ofNat,co_rat,z_inv,dzF,dyF]; push_cast; ring_nf <;> (try simp only [←inv_pow]) <;> field_simp [y_nz] <;> ring_nf <;> simp (disch := decide) only [cancel_y,cancel_y_one,pow_one,pow_zero] <;> ring
lemma up_2 : U 2 = ((C ℚ (5/8:ℚ))*Y^5 + (C ℚ (-1/8:ℚ))*Y^4 + (C ℚ (-3/4:ℚ))*Y^3 + (C ℚ (1/8:ℚ))*Y^1 + (C ℚ (1/8:ℚ))*1) := by
  have e:=lift_moments 2; norm_num [Finset.sum_range_succ,Nat.choose,Function.iterate_zero] at e
  rw [e,moment_0_2,moment_1_1,moment_2_0]
  all_goals apply inj; simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_natCast,map_ofNat,co_rat,z_inv,dzF,dyF]; push_cast; ring_nf <;> (try simp only [←inv_pow]) <;> field_simp [y_nz] <;> ring_nf <;> simp (disch := decide) only [cancel_y,cancel_y_one,pow_one,pow_zero] <;> ring
theorem moment_3_0 : M 3=((C ℚ (45/8:ℚ))*Y^8 + (C ℚ (-57/8:ℚ))*Y^7 + (C ℚ (-123/16:ℚ))*Y^6 + (C ℚ (177/16:ℚ))*Y^5 + (C ℚ (27/16:ℚ))*Y^4 + (C ℚ (-63/16:ℚ))*Y^3 + (C ℚ (7/16:ℚ))*Y^2 + (C ℚ (-1/16:ℚ))*Y^1 + (C ℚ (-1/16:ℚ))*1 + (C ℚ (1/16:ℚ))*Z) := by
  have ueq : U 3=M 3+(1*(D (D (D (M 0)))) + 3*(D (D (M 1))) + 3*(D (M 2))) := by
    have e:=lift_moments 3; norm_num [Finset.sum_range_succ,Nat.choose,Function.iterate_zero] at e
    linear_combination e
  have u0 : U 0=M 0 := by simpa using lift_moments 0
  have h : Z*M 3=2*M 0*(1*(D (D (D (M 0)))) + 3*(D (D (M 1))) + 3*(D (M 2))) + 3*U 1*U 2 + 3*U 2*U 1 := by
    have e:=moments_equation 3; norm_num [Finset.sum_range_succ,Nat.choose,Function.iterate_zero] at e
    rw [ueq,u0] at e; unfold Z; linear_combination e
  have un : M 3 = Y*(2*M 0*(1*(D (D (D (M 0)))) + 3*(D (D (M 1))) + 3*(D (M 2))) + 3*U 1*U 2 + 3*U 2*U 1) := by rw [←h];linear_combination (-M 3)*ZY
  rw [un,moment_0_3,moment_1_2,moment_2_1,algebra_y_zero,up_1,up_2]
  all_goals apply inj; simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_natCast,map_ofNat,co_rat,z_inv,dzF,dyF]; push_cast; ring_nf <;> (try simp only [←inv_pow]) <;> field_simp [y_nz] <;> ring_nf <;> simp (disch := decide) only [cancel_y,cancel_y_one,pow_one,pow_zero] <;> ring
lemma moment_3_1 : D (M 3) = ((C ℚ (45/2:ℚ))*Y^10 + (C ℚ (-399/16:ℚ))*Y^9 + (C ℚ (-729/16:ℚ))*Y^8 + (C ℚ (1683/32:ℚ))*Y^7 + (C ℚ (423/16:ℚ))*Y^6 + (C ℚ (-537/16:ℚ))*Y^5 + (C ℚ (-47/16:ℚ))*Y^4 + (C ℚ (47/8:ℚ))*Y^3 + (C ℚ (-7/16:ℚ))*Y^2 + (C ℚ (1/32:ℚ))*Z) := by
  change D (M 3) = _
  rw [moment_3_0]
  simp only [D_add,D_mul,D_pow,D_C,show D (1:PS)=0 by simp [D]]
  all_goals apply inj; simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_natCast,map_ofNat,co_rat,z_inv,dzF,dyF]; push_cast; ring_nf <;> (try simp only [←inv_pow]) <;> field_simp [y_nz] <;> ring_nf <;> simp (disch := decide) only [cancel_y,cancel_y_one,pow_one,pow_zero] <;> ring
lemma up_3 : U 3 = ((C ℚ (45/8:ℚ))*Y^8 + (C ℚ (-39/16:ℚ))*Y^7 + (C ℚ (-159/16:ℚ))*Y^6 + (C ℚ (51/16:ℚ))*Y^5 + (C ℚ (75/16:ℚ))*Y^4 + (C ℚ (-9/16:ℚ))*Y^3 + (C ℚ (-5/16:ℚ))*Y^2 + (C ℚ (-3/16:ℚ))*Y^1 + (C ℚ (-1/16:ℚ))*1) := by
  have e:=lift_moments 3; norm_num [Finset.sum_range_succ,Nat.choose,Function.iterate_zero] at e
  rw [e,moment_0_3,moment_1_2,moment_2_1,moment_3_0]
  all_goals apply inj; simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_natCast,map_ofNat,co_rat,z_inv,dzF,dyF]; push_cast; ring_nf <;> (try simp only [←inv_pow]) <;> field_simp [y_nz] <;> ring_nf <;> simp (disch := decide) only [cancel_y,cancel_y_one,pow_one,pow_zero] <;> ring
theorem moment_4_0 : M 4=((C ℚ (3315/32:ℚ))*Y^11 + (C ℚ (-651/4:ℚ))*Y^10 + (C ℚ (-5391/32:ℚ))*Y^9 + (C ℚ (11193/32:ℚ))*Y^8 + (C ℚ (1029/32:ℚ))*Y^7 + (C ℚ (-459/2:ℚ))*Y^6 + (C ℚ (727/16:ℚ))*Y^5 + (C ℚ (671/16:ℚ))*Y^4 + (C ℚ (-407/32:ℚ))*Y^3 + (C ℚ (1/2:ℚ))*Y^2 + (C ℚ (1/32:ℚ))*Y^1 + (C ℚ (1/32:ℚ))*1 + (C ℚ (-1/32:ℚ))*Z) := by
  have ueq : U 4=M 4+(1*(D (D (D (D (M 0))))) + 4*(D (D (D (M 1)))) + 6*(D (D (M 2))) + 4*(D (M 3))) := by
    have e:=lift_moments 4; norm_num [Finset.sum_range_succ,Nat.choose,Function.iterate_zero] at e
    linear_combination e
  have u0 : U 0=M 0 := by simpa using lift_moments 0
  have h : Z*M 4=2*M 0*(1*(D (D (D (D (M 0))))) + 4*(D (D (D (M 1)))) + 6*(D (D (M 2))) + 4*(D (M 3))) + 4*U 1*U 3 + 6*U 2*U 2 + 4*U 3*U 1 := by
    have e:=moments_equation 4; norm_num [Finset.sum_range_succ,Nat.choose,Function.iterate_zero] at e
    rw [ueq,u0] at e; unfold Z; linear_combination e
  have un : M 4 = Y*(2*M 0*(1*(D (D (D (D (M 0))))) + 4*(D (D (D (M 1)))) + 6*(D (D (M 2))) + 4*(D (M 3))) + 4*U 1*U 3 + 6*U 2*U 2 + 4*U 3*U 1) := by rw [←h];linear_combination (-M 4)*ZY
  rw [un,moment_0_4,moment_1_3,moment_2_2,moment_3_1,algebra_y_zero,up_1,up_2,up_3]
  all_goals apply inj; simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_natCast,map_ofNat,co_rat,z_inv,dzF,dyF]; push_cast; ring_nf <;> (try simp only [←inv_pow]) <;> field_simp [y_nz] <;> ring_nf <;> simp (disch := decide) only [cancel_y,cancel_y_one,pow_one,pow_zero] <;> ring
lemma up_4 : U 4 = ((C ℚ (3315/32:ℚ))*Y^11 + (C ℚ (-291/4:ℚ))*Y^10 + (C ℚ (-7533/32:ℚ))*Y^9 + (C ℚ (4833/32:ℚ))*Y^8 + (C ℚ (2733/16:ℚ))*Y^7 + (C ℚ (-369/4:ℚ))*Y^6 + (C ℚ (-641/16:ℚ))*Y^5 + (C ℚ (211/16:ℚ))*Y^4 + (C ℚ (27/32:ℚ))*Y^3 + (C ℚ (3/4:ℚ))*Y^2 + (C ℚ (7/32:ℚ))*Y^1 + (C ℚ (1/32:ℚ))*1) := by
  have e:=lift_moments 4; norm_num [Finset.sum_range_succ,Nat.choose,Function.iterate_zero] at e
  rw [e,moment_0_4,moment_1_3,moment_2_2,moment_3_1,moment_4_0]
  all_goals apply inj; simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_natCast,map_ofNat,co_rat,z_inv,dzF,dyF]; push_cast; ring_nf <;> (try simp only [←inv_pow]) <;> field_simp [y_nz] <;> ring_nf <;> simp (disch := decide) only [cancel_y,cancel_y_one,pow_one,pow_zero] <;> ring
end Research.CatalanSeries
