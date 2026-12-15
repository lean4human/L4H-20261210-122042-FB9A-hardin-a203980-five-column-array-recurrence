-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects.HardinA203980Strip

open D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects.HardinA203980Strip (a result)
open D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects.HardinA203980StripData
  (horizontal between)
open D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer
open D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical (Canonical)

open private hardin203980Between hardin203980Defects hardin203980Canonical
  from hardin203980Count
open private hardin203980BondDefects hardin203980TailDefects from hardin203980Defects

set_option backward.isDefEq.respectTransparency false in
private theorem hardin203980_defects_eq (rows : List (Fin 5 → Fin 3)) :
    hardin203980Defects ∅ between rows = defects ∅ between rows := by
  first
  | rfl
  | cases rows with
    | nil => rfl
    | cons row rows =>
      induction rows generalizing row with
      | nil => rfl
      | cons next rest ih =>
        have target_step :
            hardin203980Defects ∅ between (row :: next :: rest) =
              bondDefects between row next + hardin203980Defects ∅ between (next :: rest) := by
          simp only [hardin203980Defects, hardin203980TailDefects, hardin203980BondDefects,
            bondDefects, Finset.filter_empty, Finset.card_empty, Nat.zero_add, Nat.add_zero]
        have upstream_step :
            defects ∅ between (row :: next :: rest) =
              bondDefects between row next + defects ∅ between (next :: rest) := by
          have add_empty (b d : ℕ) : 0 + (b + 0 + d) = b + (0 + d) := by
            simp only [Nat.zero_add, Nat.add_zero]
          first
          | exact add_empty (bondDefects between row next) _
          | rfl
          | simp [defects, tailDefects, bondDefects, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        rw [target_step, upstream_step, ih next]

private theorem hardin203980_count_eq (n : ℕ) : hardin203980Count n = a n := by
  have edges_eq : hardin203980Between = between := by decide +kernel
  have horizontal_eq : horizontal = (∅ : Finset (Fin 5 × Fin 5)) := by decide +kernel
  unfold hardin203980Count a
  apply congrArg Finset.card
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, edges_eq, horizontal_eq,
    hardin203980_defects_eq, hardin203980Canonical, Canonical] <;> aesop

theorem wishpool_solution : wishpool_target_prop := by
  intro t
  simpa only [hardin203980_count_eq, Nat.cast_mul, Nat.cast_ofNat] using result t
