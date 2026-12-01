import RankThresholds
namespace Research.CatalanGap
theorem classified_of_stats {n:ℕ} (hn:n+2≤199) (hs : exactStats n=(row (n+2)).1) :
    (n+2=54 → (1713540/100000000:ℝ)<gap n ∧ gap n < 18171/1000000) ∧
    (n+2=53 → (1713530/100000000:ℝ)<gap n ∧ gap n < 1713540/100000000) ∧
    (n+2≠54 → n+2≠53 → gap n < 1713530/100000000) := by
  rcases E:row (n+2) with ⟨⟨C,D,Q⟩,e⟩
  rw [E] at hs
  have h := inner_spec (i:=n) (by omega)
  unfold inner at h
  rw [E] at h
  dsimp only at h
  obtain ⟨ha,hb,h54,h53,other⟩ := h
  obtain ⟨hl,hu⟩ := enclose (e:=e) hn hs ha hb
  refine ⟨fun hN => ⟨lt_of_lt_of_le ?_ hl,lt_of_le_of_lt hu ?_⟩,
    fun hN => ⟨lt_of_lt_of_le ?_ hl,lt_of_le_of_lt hu ?_⟩,
    fun ha hb => lt_of_le_of_lt hu ?_⟩
  · have z := (Rat.cast_lt (K:=ℝ)).2 ((h54 hN).1)
    push_cast at z
    exact z
  · have z := (Rat.cast_lt (K:=ℝ)).2 ((h54 hN).2)
    push_cast at z
    exact z
  · have z := (Rat.cast_lt (K:=ℝ)).2 ((h53 hN).1)
    push_cast at z
    exact z
  · have z := (Rat.cast_lt (K:=ℝ)).2 ((h53 hN).2)
    push_cast at z
    exact z
  · have z := (Rat.cast_lt (K:=ℝ)).2 (other ha hb)
    push_cast at z
    exact z

end Research.CatalanGap
