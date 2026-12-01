import RankDigitsLookup
import RankVerified
open Research.RankCompute Research.ExactRank
namespace Research.CatalanGap
set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem stats_given {n:ℕ} (hn:n+2≤199) : exactStats n=(row (n+2)).1 := by
  unfold exactStats
  rw [table_sound (m:=n+1) (by omega)]
  exact data_lookup hn

theorem classified {n:ℕ} (hn:n+2≤199) :
    (n+2=54 → (1713540/100000000:ℝ)<gap n ∧ gap n < 18171/1000000) ∧
    (n+2=53 → (1713530/100000000:ℝ)<gap n ∧ gap n < 1713540/100000000) ∧
    (n+2≠54 → n+2≠53 → gap n < 1713530/100000000) := classified_of_stats hn (stats_given hn)

/-- Two through 199 leaves. The model index is leaf count minus two. -/
theorem sharp_small {n:ℕ} (hn:n+2≤199) (h53:n+2≠53) (h54:n+2≠54) :
    gap n < gap 51 ∧ gap 51 < gap 52 := by
  have i := (classified (n:=51) (by decide)).2.1 rfl
  have j := (classified (n:=52) (by decide)).1 rfl
  exact ⟨((classified hn).2.2 h54 h53).trans i.1,i.2.trans j.1⟩
end Research.CatalanGap
