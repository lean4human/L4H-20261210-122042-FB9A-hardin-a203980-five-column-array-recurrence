import Mathlib

private def hardin203980Between : Finset (Fin 5 × Fin 5) :=
  {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3)}

private def hardin203980BondDefects {q k : ℕ} (edges : Finset (Fin k × Fin k))
    (r t : Fin k → Fin q) : ℕ :=
  (edges.filter fun e => r e.1 = t e.2).card

private def hardin203980TailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    (Fin k → Fin q) → List (Fin k → Fin q) → ℕ
  | _, [] => 0
  | r, t :: ts =>
      hardin203980BondDefects V r t + hardin203980BondDefects H t t +
        hardin203980TailDefects H V t ts

private def hardin203980Defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (Fin k → Fin q) → ℕ
  | [] => 0
  | r :: rs => hardin203980BondDefects H r r + hardin203980TailDefects H V r rs

private def hardin203980Canonical {C : Type*} [LT C] {q : ℕ} (f : C → Fin q) : Prop :=
  ∀ i b, b < f i → ∃ j, j < i ∧ f j = b

/-- Count arrays with both diagonal pairs unequal in each adjacent square and with row-major first occurrences. -/
def hardin203980Count (n : ℕ) : ℕ :=
  letI : DecidablePred (fun f : Fin (n + 1) × Fin 5 → Fin 3 =>
    @hardin203980Canonical (Fin (n + 1) × Fin 5)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 f) :=
    fun _ => by unfold hardin203980Canonical; infer_instance
  (Finset.univ.filter fun f : Fin (n + 1) × Fin 5 → Fin 3 =>
    hardin203980Defects ∅ hardin203980Between (List.ofFn fun i j => f (i, j)) = 0 ∧
    (@hardin203980Canonical (Fin (n + 1) × Fin 5)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 f)).card

/-- The recurrence at index t + 5, with subtraction in the integers. -/
def wishpool_target_prop : Prop :=
  ∀ t : ℕ, (hardin203980Count (t + 5) : ℤ) =
    15 * (hardin203980Count (t + 4) : ℤ) - 270 * (hardin203980Count (t + 2) : ℤ) +
      324 * (hardin203980Count (t + 1) : ℤ)
