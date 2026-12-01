import RangeBox
import RangeEnvelope

open Real
noncomputable section
namespace Research.CatalanRange
set_option maxHeartbeats 1200000

private lemma normalized_square {n r : ℝ} (hn : 0<n)
    (lower : lowA*(core n+1/32)≤r^2) (upper : r^2≤highA*core n) :
    let t := 1/sqrt n
    let X := r/(n*sqrt n)
    lowA*(1-3*t^2/4+t^4/32)≤ X^2 ∧ X^2 ≤ highA*(1-3*t^2/4+t^4/32) := by
  dsimp only
  have u := sqrt_pos.mpr hn
  have sq := Real.sq_sqrt hn.le
  have form : (1-3*(1/sqrt n)^2/4+(1/sqrt n)^4/32)*n^3=core n := by
    rw [show (1/sqrt n)^4=((1/sqrt n)^2)^2 by ring,div_pow,sq]
    dsimp [core];field_simp [hn.ne'] <;> ring
  have id : (r/(n*sqrt n))^2*n^3=r^2 := by
    rw [div_pow,mul_pow,sq,show n^2*n=n^3 by ring]; exact div_mul_cancel₀ _ (pow_ne_zero 3 hn.ne')
  constructor
  · apply (le_of_mul_le_mul_right _ (pow_pos hn 3))
    rw [mul_assoc,form,id]
    dsimp [lowA] at lower ⊢;linarith only [lower]
  · apply (le_of_mul_le_mul_right _ (pow_pos hn 3))
    rw [mul_assoc,form,id]; exact upper

theorem certified_bound {r : ℕ → ℝ} (rr : Rec r) {n : ℕ} (hn : 200≤n) (b : Box)
    (inside : b.first ≤ n ∧ n ≤ b.stop) (cb : certified b) :
    gapExpr (n:ℝ) (r n)<17082/1000000 := by
  have nz : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have root := sqrt_pos.mpr nz
  let t := 1/sqrt (n:ℝ)
  let x := r n/((n:ℝ)*sqrt n)-7
  let y := log n/log 2/sqrt n
  have t0 : 0<t := by dsimp [t]; positivity
  have tp : t^2*(n:ℝ)=1 := by
    dsimp [t];rw [div_pow,sq_sqrt nz.le];field_simp [nz.ne']
  have st : 0<(S:ℝ) := by norm_num [S]
  have non (a : ℕ) : 0≤v a := div_nonneg (Nat.cast_nonneg a) st.le
  have x7 : 0<x+7 := by dsimp [x];rw [sub_add_cancel];exact div_pos (rpos rr (by omega)) (mul_pos nz root)
  have A : (v b.tl)^2*(b.stop:ℝ)≤1 := by
    rw [←cast_qr];exact_mod_cast cb.1
  have B : 1≤(v b.tu)^2*(b.first:ℝ) := by
    rw [←cast_qr];exact_mod_cast cb.2.1
  have nmin : (b.first:ℝ)≤n := by exact_mod_cast inside.1
  have nmax : (n:ℝ)≤b.stop := by exact_mod_cast inside.2
  have TL : v b.tl≤t := by
    apply le_of_sq_le_sq _ t0.le
    apply (le_of_mul_le_mul_right _ nz)
    exact (mul_le_mul_of_nonneg_left nmax (sq_nonneg _)).trans (A.trans_eq tp.symm)
  have TU : t≤v b.tu := by
    apply le_of_sq_le_sq _ (non _)
    apply (le_of_mul_le_mul_right _ nz)
    rw [tp];exact B.trans (mul_le_mul_of_nonneg_left nmin (sq_nonneg _))
  have xlo : (v b.xl+7)^2 ≤ lowA*(1-3*(v b.tu)^2/4+(v b.tl)^4/32) := by
    have q := (Rat.cast_le (K:=ℝ)).mpr cb.2.2.2.1
    push_cast at q
    simpa only [cast_qr,lowA] using q
  have xhi : highA*(1-3*(v b.tl)^2/4+(v b.tu)^4/32) ≤ (v b.xu+7)^2 := by
    have q := (Rat.cast_le (K:=ℝ)).mpr cb.2.2.2.2.1
    push_cast at q
    simpa only [cast_qr,highA] using q
  have ee := envelope rr hn
  have ys := normalized_square nz ee.1 ee.2
  change lowA*(1-3*t^2/4+t^4/32)≤(r n/((n:ℝ)*sqrt n))^2 ∧ _ at ys
  have xx : x+7=r n/((n:ℝ)*sqrt n) := sub_add_cancel _ _
  rw [←xx] at ys
  have low : v b.xl≤x := by
    have h : (v b.xl+7)^2≤(x+7)^2 := by
      apply xlo.trans; apply _root_.le_trans _ ys.1
      apply mul_le_mul_of_nonneg_left _ (by norm_num [lowA])
      linarith only [pow_le_pow_left₀ t0.le TU 2,pow_le_pow_left₀ (non _) TL 4]
    linarith only [le_of_sq_le_sq h x7.le]
  have high : x≤v b.xu := by
    have h : (x+7)^2 ≤ (v b.xu+7)^2 := by
      apply ys.2.trans;apply _root_.le_trans _ xhi
      apply mul_le_mul_of_nonneg_left _ (by norm_num [highA])
      linarith only [pow_le_pow_left₀ (non _) TL 2,pow_le_pow_left₀ t0.le TU 4]
    linarith only [le_of_sq_le_sq h (show 0≤v b.xu+7 by linarith [non b.xu])]
  have powers : (n:ℝ)^64 ≤ (2:ℝ)^b.lg := by
    exact_mod_cast (Nat.pow_le_pow_left inside.2 64).trans cb.2.2.2.2.2.1
  have l := log_le_log (pow_pos nz 64) powers
  rw [log_pow,log_pow] at l
  have cp : 0<log 2 := log_pos (by norm_num)
  have l1 : log n/log 2≤(b.lg:ℝ)/64 := by
    apply (div_le_iff₀ cp).mpr;push_cast at l;linarith only [l]
  have l0 : 0≤log (n:ℝ)/log 2 := div_nonneg (log_nonneg (by exact_mod_cast (show 1≤n by omega))) cp.le
  have hy : 0≤y ∧ y≤(b.lg:ℝ)/64*v b.tu := by
    change 0≤log n/log 2/sqrt n ∧ _
    constructor
    · exact div_nonneg l0 root.le
    · change log n/log 2/sqrt n≤_
      rw [div_eq_mul_one_div]
      exact mul_le_mul l1 TU t0.le (by positivity)
  obtain ⟨e1,e2,e3,e4⟩ := normalized_moments (r:=r n) nz
  unfold gapExpr
  rw [e1,e2,e3,e4]
  exact poly_box cb ⟨TL,TU⟩ ⟨low,high⟩ hy

end Research.CatalanRange
