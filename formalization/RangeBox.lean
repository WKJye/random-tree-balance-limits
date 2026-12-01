import RangePoly

open Real
namespace Research.CatalanRange
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

def S : ℕ := 10^12
def qr (a : ℕ) : ℚ := (a:ℚ)/S
def v (a : ℕ) : ℝ := (a:ℝ)/S

lemma cast_qr (a : ℕ) : (qr a:ℝ) = v a := by simp [qr,v]

def iv : List Term → ℕ → ℕ → ℕ
  | [],_,_ => 0
  | (i,j,c)::p,t,x => c*t^i*x^j*S^(14-i-j)+iv p t x

lemma iv_spec {p : List Term} (hp : ∀ e∈p, e.1+e.2.1≤14) (t x : ℕ) :
    val p (v t) (v x)*(S:ℝ)^14=(iv p t x:ℝ) := by
  induction p with
  | nil => simp [iv,val]
  | cons e p ih =>
    obtain ⟨i,j,c⟩ := e
    have ij : i+j≤14 := hp (i,j,c) (by simp)
    have step := ih (fun e he => hp e (by simp [he]))
    simp only [val,iv,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,add_mul,step]
    congr 1
    have n : (S:ℝ)≠0 := by norm_num [S]
    have k : 14=(14-i-j)+i+j := by omega
    conv_lhs => rw [k,pow_add,pow_add]
    dsimp [v]; rw [div_pow,div_pow]
    field_simp [n] <;> ring

lemma val_mono (p : List Term) {a b x y : ℝ}
    (ha : 0≤a) (hx : 0≤x) (hab : a≤b) (hxy : x≤y) :
    val p a x ≤ val p b y := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    obtain ⟨i,j,c⟩ := e
    simp only [val]
    have hb := ha.trans hab
    gcongr <;> positivity

structure Box where
  first : ℕ
  stop : ℕ
  tl : ℕ
  tu : ℕ
  xl : ℕ
  xu : ℕ
  lg : ℕ
  deriving Repr

def cu (b : Box) : ℤ := (iv Cp b.tu b.xu:ℤ)-(iv Cm b.tl b.xl:ℤ)
def du (b : Box) : ℤ := (iv Dp b.tu b.xu:ℤ)-(iv Dm b.tl b.xl:ℤ)

def certified (b : Box) : Prop :=
  (qr b.tl)^2*b.stop≤1 ∧ 1≤(qr b.tu)^2*b.first ∧ b.tu≤S ∧
  (qr b.xl+7)^2 ≤ (50265482408/1000000000:ℚ)*(1-3*(qr b.tu)^2/4+(qr b.tl)^4/32) ∧
  (50265482606/1000000000:ℚ)*(1-3*(qr b.tl)^2/4+(qr b.tu)^4/32) ≤ (qr b.xu+7)^2 ∧
  b.stop^64≤2^b.lg ∧ 0≤cu b ∧
  du b*(64*S:ℕ)+cu b*(b.lg*b.tu:ℕ)<0

instance (b : Box) : Decidable (certified b) := by unfold certified; infer_instance

lemma poly_box {b : Box} (cert : certified b) {t x y : ℝ}
    (ht : v b.tl≤t ∧ t≤v b.tu) (hx : v b.xl≤x ∧ x≤v b.xu)
    (hy : 0≤y ∧ y≤(b.lg:ℝ)/64*v b.tu) :
    gapAt y (m1 t x) (m2 t x) (m3 t x) (m4 t x)<17082/1000000 := by
  have sp : 0<(S:ℝ) := by norm_num [S]
  have vpos (n : ℕ) : 0≤v n := div_nonneg (Nat.cast_nonneg _) sp.le
  have t0 := (vpos _).trans ht.1
  have x0 := (vpos _).trans hx.1
  have mm : 0<m1 t x := by
    have le1 : v b.tu ≤ 1 := (div_le_one sp).mpr (by exact_mod_cast cert.2.2.1)
    dsimp [m1];norm_num1;linarith only [x0,ht.2,le1]
  have eq := poly_identity t x y mm.ne'
  have big (p : List Term) : val p t x ≤ val p (v b.tu) (v b.xu) := val_mono _ t0 x0 ht.2 hx.2
  have little (p : List Term) : val p (v b.tl) (v b.xl) ≤ val p t x := val_mono _ (vpos _) (vpos _) ht.1 hx.1
  have bd (p q : List Term) (hp : ∀ e∈p,e.1+e.2.1≤14) (hq : ∀ e∈q,e.1+e.2.1≤14) :
      (val p t x-val q t x)*(S:ℝ)^14 ≤ (iv p b.tu b.xu:ℝ)-(iv q b.tl b.xl:ℝ) := by
    rw [←iv_spec hp,←iv_spec hq,←sub_mul]
    exact mul_le_mul_of_nonneg_right (sub_le_sub (big _) (little _)) (pow_nonneg sp.le _)
  have d : (val Dp t x-val Dm t x)*(S:ℝ)^14 ≤ (du b:ℝ) := by
    push_cast [du];apply bd <;> decide
  have c : (val Cp t x-val Cm t x)*(S:ℝ)^14 ≤ (cu b:ℝ) := by
    push_cast [cu];apply bd <;> decide
  have hc : 0≤(cu b:ℝ) := by exact_mod_cast cert.2.2.2.2.2.2.1
  have neg : (du b:ℝ)*(64*(S:ℝ))+(cu b:ℝ)*(b.lg*b.tu:ℕ)<0 := by exact_mod_cast cert.2.2.2.2.2.2.2
  have f : (du b:ℝ)+(b.lg:ℝ)/64*v b.tu*(cu b:ℝ)<0 := by
    apply neg_of_mul_neg_left (b:=64*(S:ℝ)) _ (by positivity)
    have e : ((du b:ℝ)+(b.lg:ℝ)/64*v b.tu*(cu b:ℝ))*(64*(S:ℝ))=
        (du b:ℝ)*(64*(S:ℝ))+(cu b:ℝ)*(b.lg*b.tu:ℕ) := by
      dsimp [v]; push_cast; field_simp [sp.ne'] <;> ring
    rw [e]; exact neg
  have bound := mul_le_mul_of_nonneg_left c hy.1
  have lim := mul_le_mul_of_nonneg_right hy.2 hc
  have sign : ((val Dp t x-val Dm t x)+y*(val Cp t x-val Cm t x))*(S:ℝ)^14<0 := by
    linarith only [d,bound,lim,f]
  rw [←eq] at sign
  have neg2 := neg_of_mul_neg_left sign (pow_nonneg sp.le 14)
  exact sub_neg.mp (neg_of_mul_neg_right neg2 (mul_nonneg (by norm_num [bigK]) mm.le))

end
end Research.CatalanRange
