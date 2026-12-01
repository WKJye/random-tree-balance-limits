import Mathlib.Data.Nat.Basic

namespace Research.RankCompute

/-- Accumulate counts, Sackin sums and lower bounds on reciprocal sums from
a balanced binary decomposition of an integer's base-2^400 digits. -/
structure Stats where
  count : ℕ
  depth : ℕ
  recip : ℕ
  deriving DecidableEq, Repr

def join (a b : Stats) : Stats :=
  ⟨a.count+b.count, a.depth+b.depth, a.recip+b.recip⟩

def chunks : ℕ → ℕ → ℕ → Stats
  | 0, d, p => ⟨p, d*p, (p<<<150)/d⟩
  | k+1,d,p => if p=0 then ⟨0,0,0⟩ else
    let width := 2^k
    let bits := 400*width
    join (chunks k d (p % (1<<<bits))) (chunks k (d+width) (p>>>bits))

end Research.RankCompute
