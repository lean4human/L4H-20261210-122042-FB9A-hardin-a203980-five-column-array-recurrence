-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects.HardinA203980Strip

open D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects.HardinA203980Strip (a result)
open D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects.HardinA203980StripData
  (horizontal between)
open D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer
open D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical (Canonical)

open private hardin203980Between hardin203980BondDefects hardin203980TailDefects
  hardin203980Defects hardin203980Canonical from Target

private theorem hardin203980_tail_eq (row : Fin 5 → Fin 3) (rows : List (Fin 5 → Fin 3)) :
    hardin203980TailDefects ∅ between row rows = tailDefects ∅ between row rows := by
  induction rows generalizing row with
  | nil => simp only [hardin203980TailDefects, tailDefects]
  | cons next rest ih =>
    simp only [hardin203980TailDefects, tailDefects, hardin203980BondDefects, bondDefects,
      Finset.filter_empty, Finset.card_empty, Nat.zero_add, Nat.add_zero, ih next]

private theorem hardin203980_defects_eq (rows : List (Fin 5 → Fin 3)) :
    hardin203980Defects ∅ between rows = defects ∅ between rows := by
  cases rows with
  | nil => simp only [hardin203980Defects, defects]
  | cons row rest =>
    simp only [hardin203980Defects, defects, hardin203980BondDefects, bondDefects,
      Finset.filter_empty, Finset.card_empty, Nat.zero_add, hardin203980_tail_eq]

private theorem hardin203980_count_eq (n : ℕ) : hardin203980Count n = a n := by
  have edges_eq : hardin203980Between = between := by decide +kernel
  have horizontal_eq : horizontal = (∅ : Finset (Fin 5 × Fin 5)) := by decide +kernel
  unfold hardin203980Count a
  apply congrArg Finset.card
  apply Finset.ext
  intro f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, edges_eq, horizontal_eq,
    hardin203980_defects_eq, hardin203980Canonical, Canonical]

theorem wishpool_solution : wishpool_target_prop := by
  intro t
  simpa only [hardin203980_count_eq] using result t
