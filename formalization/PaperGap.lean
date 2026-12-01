import Airy
import RankModel
import Broom.Paper

noncomputable section
open Finset Real
namespace Research.PaperGap
open Catalan CatalanGap

/-- Regard a sampled ordered binary tree as a tree to which the paper score applies. -/
def embed : Catalan.Tree → Broom.Tree
  | .leaf => .leaf
  | .branch a b => .node 0 (fun i => if i.val=0 then embed a else embed b)

@[simp] theorem leaves_embed (t : Catalan.Tree) : (embed t).leaves=t.leaves := by
  induction t <;> simp_all [embed,Catalan.Tree.leaves,Fin.sum_univ_two]

theorem scores_embed (t : Catalan.Tree) :
    (embed t).A=Broom.h t.leaves / log 2 ∧ (embed t).B=path t := by
  induction t with
  | leaf => simp [embed,Catalan.Tree.leaves,path]
  | branch a b ia ib =>
    constructor
    · simp [embed,Broom.rootCost,Catalan.Tree.leaves,Fin.sum_univ_two,ia.1,ib.1]
      ring
    · simp [embed,path,Fin.sum_univ_two,ia.2,ib.2]
      ring

theorem paper_sample {n : ℕ} (t : Samples n) {w : ℝ} (hw : 0<w) :
    (embed t.val).paperJ w=((n+2:ℕ):ℝ)*(log (n+2:ℕ)/log 2)/(sackin t:ℝ) := by
  rw [Broom.Tree.paperJ_eq _ hw,Broom.Tree.J,(scores_embed t.val).1,(scores_embed t.val).2,
    ←real_sackin t,t.property,Broom.h];ring

/-- The error computed with the original node-entropy/weighted-depth score. -/
def paperGap (n : ℕ) (w : ℝ) :=
  avg (fun t : Samples n => (embed t.val).paperJ w) -
  ((n+2:ℕ):ℝ)*(log (n+2:ℕ)/log 2)/avg (fun t : Samples n => (sackin t:ℝ))

theorem paperGap_eq (n : ℕ) {w : ℝ} (hw : 0<w) : paperGap n w=gap n := by
  unfold paperGap
  simp_rw [paper_sample _ hw]
  rw [raw_gap]
  simp only [avg,denominator,div_eq_mul_inv,←mul_sum,mul_inv_rev,inv_inv]
  ring

end Research.PaperGap
