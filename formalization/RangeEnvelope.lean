import RangeModel

open Real
noncomputable section
namespace Research.CatalanRange
set_option maxRecDepth 4000
set_option maxHeartbeats 1400000

def Rec (r : ℕ → ℝ) := r 1 = 4 ∧ ∀ n : ℕ, 1 ≤ n →
  r (n+1) = r n * (2*((n:ℝ)+1))/(2*(n:ℝ)-1)

def aa : ℕ → ℕ
  | 0 => 4
  | k+1 => aa k * (2*(k+2))
def bb : ℕ → ℕ
  | 0 => 1
  | k+1 => bb k * (2*k+1)

lemma bbpos (k : ℕ) : 0<bb k := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.mul_pos ih (by omega)

lemma exactR {r : ℕ → ℝ} (h : Rec r) (k : ℕ) :
    r (k+1)=(aa k:ℝ)/(bb k:ℝ) := by
  induction k with
  | zero => simpa [aa,bb] using h.1
  | succ k ih =>
    rw [h.2 _ (by omega),ih,aa,bb]
    push_cast
    have p : (bb k:ℝ)≠0 := by exact_mod_cast (bbpos k).ne'
    have q : 0≤(k:ℝ) := by positivity
    have d : 2*((k:ℝ)+1)-1=2*k+1 := by ring
    rw [d];field_simp [p,show 2*(k:ℝ)+1≠0 by linarith] <;> ring_nf <;> simp

def lowA : ℝ := 50265482408/1000000000
def highA : ℝ := 50265482606/1000000000
def core (n : ℝ) := n^3-3*n^2/4+n/32

lemma envelope {r : ℕ → ℝ} (h : Rec r) {n : ℕ} (hn : 200 ≤ n) :
    lowA*(core n+1/32) ≤ (r n)^2 ∧ (r n)^2 ≤ highA*core n := by
  induction n,hn using Nat.le_induction with
  | base =>
    have f := exactR h 199
    change r 200=(aa 199:ℝ)/(bb 199:ℝ) at f
    rw [f]
    have lo : 50265482408*(32*200^3+200+1-24*200^2)*bb 199^2 ≤ 32000000000*aa 199^2 := by decide
    have hi : 32000000000*aa 199^2 ≤ 50265482606*(32*200^3+200-24*200^2)*bb 199^2 := by decide
    norm_num1 at lo hi
    have ho : (50265482408:ℝ)*(255040201:ℝ)*(bb 199:ℝ)^2 ≤ 32000000000*(aa 199:ℝ)^2 := by
      exact_mod_cast lo
    have hhi : (32000000000:ℝ)*(aa 199:ℝ)^2 ≤ 50265482606*(255040200:ℝ)*(bb 199:ℝ)^2 := by
      exact_mod_cast hi
    have p : 0<(bb 199:ℝ) := by exact_mod_cast bbpos 199
    unfold lowA highA core
    rw [div_pow]
    constructor
    · apply (le_div_iff₀ (sq_pos_of_pos p)).mpr
      norm_num1
      linarith only [ho]
    · apply (div_le_iff₀ (sq_pos_of_pos p)).mpr
      norm_num1
      linarith only [hhi]
  | succ n hn ih =>
    have np : (200:ℝ)≤n := by exact_mod_cast hn
    have d : 0<2*(n:ℝ)-1 := by linarith
    have lo := mul_le_mul_of_nonneg_right ih.1 (sq_nonneg (2*((n:ℝ)+1)))
    have hi := mul_le_mul_of_nonneg_right ih.2 (sq_nonneg (2*((n:ℝ)+1)))
    rw [h.2 _ (by omega),div_pow,mul_pow]
    push_cast
    constructor
    · apply (le_div_iff₀ (sq_pos_of_pos d)).mpr
      apply _root_.le_trans _ lo
      dsimp [lowA,core]
      linarith only [np]
    · apply (div_le_iff₀ (sq_pos_of_pos d)).mpr
      apply hi.trans
      dsimp [highA,core]
      linarith only [np]

lemma rpos {r : ℕ → ℝ} (h : Rec r) {n : ℕ} (hn : 1 ≤ n) : 0 < r n := by
  induction n,hn using Nat.le_induction with
  | base => rw [h.1]; norm_num
  | succ n hn ih =>
    have np : (1:ℝ)≤n := by exact_mod_cast hn
    rw [h.2 _ hn];exact div_pos (mul_pos ih (by positivity)) (by linarith)

end Research.CatalanRange
