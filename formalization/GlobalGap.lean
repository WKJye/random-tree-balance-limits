import RankSmall
import PaperGap
import PeakDecimals
import MarkedTail
import CatalanMiddle
import RangeVerified

namespace Research.CatalanGap
open CatalanSeries
noncomputable section

theorem tail_from_two_hundred {i : ℕ} (hi : 200 ≤ i + 2) : gap i < 17082/1000000 := by
  by_cases h : 2 ^ 17 ≤ i + 2
  · exact true_large_tail h
  · exact (actual_gap_le i).trans_lt (CatalanRange.middle_range ⟨coefR_one,coefR_next⟩ hi (by norm_num at h; omega))

/-- i counts leaves minus two. The two exceptional indices 52 and 51 correspond
to 54 and 53 leaves, respectively. -/
theorem global_ranking {i : ℕ} (h54 : i + 2 ≠ 54) (h53 : i + 2 ≠ 53) :
    gap i<gap 51 ∧ gap 51<gap 52 := by
  by_cases h : i + 2 ≤ 199
  · exact sharp_small h h53 h54
  · have t:=tail_from_two_hundred (i:=i) (by omega)
    have r:=(classified (n:=51) (by decide)).2.1 rfl
    have g:=(classified (n:=52) (by decide)).1 rfl
    exact ⟨t.trans ((by norm_num : (17082/1000000:ℝ)<1713530/100000000).trans r.1),r.2.trans g.1⟩

/-- Every leaf count other than 54 has smaller error, and every leaf
count other than 54 and 53 has smaller error than at 53. -/
theorem peak_and_runner :
    (∀ i : ℕ, i ≠ 52 → gap i < gap 52) ∧
    (∀ i : ℕ, i ≠ 52 → i ≠ 51 → gap i < gap 51) := by
  have near := (global_ranking (i:=0) (by decide) (by decide)).2
  constructor
  · intro i ne
    by_cases h : i=51
    · simpa [h] using near
    · exact ((global_ranking (i:=i) (by omega) (by omega)).1).trans near
  · intro i ne54 ne53
    exact (global_ranking (i:=i) (by omega) (by omega)).1

/-- Run the ranking directly on the original entropy score with any common
positive leaf weight. The sample index is the leaf count minus two. -/
theorem paper_ranking {w : ℝ} (hw : 0<w) :
    (∀ i : ℕ, i ≠ 52 → PaperGap.paperGap i w < PaperGap.paperGap 52 w) ∧
    (∀ i : ℕ, i ≠ 52 → i ≠ 51 → PaperGap.paperGap i w < PaperGap.paperGap 51 w) := by
  simpa only [PaperGap.paperGap_eq _ hw] using peak_and_runner

theorem peak_decimal :
    0.01713540527727142137609890 < gap 52 ∧ gap 52 < 0.01713540527727142137610202 :=
  peak_decimal_of_stats (stats_given (by decide))

theorem runner_decimal :
    0.01713532562038532742730879 < gap 51 ∧ gap 51 < 0.01713532562038532742731184 :=
  runner_decimal_of_stats (stats_given (by decide))

theorem universal_gap_bound (i : ℕ) : 0 ≤ gap i ∧ gap i<18171/1000000 := by
  refine ⟨gap_nonneg i,?_⟩
  by_cases h54 : i + 2=54
  · have eq : i=52 := by omega
    subst i; exact ((classified (n:=52) (by decide)).1 rfl).2
  by_cases h53 : i + 2=53
  · have eq : i=51 := by omega
    subst i; exact ((classified (n:=51) (by decide)).2.1 rfl).2.trans (by norm_num)
  exact (global_ranking h54 h53).1.trans ((global_ranking h54 h53).2.trans
    ((classified (n:=52) (by decide)).1 rfl).2)

end
end Research.CatalanGap
