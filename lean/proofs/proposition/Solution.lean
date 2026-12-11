-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects.HardinA203980Strip

open D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects.HardinA203980Strip (a result)

private theorem hardin203980_count_eq (n : ℕ) : hardin203980Count n = a n := by
  unfold hardin203980Count a
  apply congrArg Finset.card
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro t
  simpa only [hardin203980_count_eq, Nat.cast_mul, Nat.cast_ofNat] using result t
