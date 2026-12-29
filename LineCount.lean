import LineCount.Sharp
import LineCount.SmallCases

/-!
# The sharp simplex constant for counting affine lines

The real-valued inequality is quantified over all tuples in the Euclidean
space of dimension q and all replacement points. Natural number division in
the formula for the constant implements the floor.
-/

namespace KMLine

/-- Theorem 1, with the constant expanded. -/
theorem optimal_lines {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) (K : ℝ) :
    Valid n q K ↔
      ((n : ℝ) - 2 + min (2 / (n : ℝ)) (4 / ((↑(n*n/4 : ℕ) : ℝ) + 2)))⁻¹ ≤ K := by
  rw [valid_iff hn hq, best_formula hn]

/-- The infimum over admissible constants is attained. -/
theorem optimal_isLeast {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) :
    IsLeast {K : ℝ | Valid n q K} (best n) :=
  ⟨(valid_iff hn hq _).mpr le_rfl, fun K hK => (valid_iff hn hq K).mp hK⟩

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- Distinct entries on two lines through z, split as evenly as possible,
with z absent. -/
def Balanced (X : Fin n → E) (z : E) : Prop :=
  Function.Injective X ∧ (∀ i, X i ≠ z) ∧ (radial X z).card = 2 ∧
    ∀ l ∈ radial X z, (grp X z l).card = n/2 ∨ (grp X z l).card = (n+1)/2

/-- Theorem 4, including both extremal families at n = 7. -/
theorem equality_iff (X : Fin n → E) (z : E) (hn : 2 ≤ n) (hd : 0 < (lines X).card) :
    ((lines X).card : ℝ) = best n * ∑ i, ((lines (Function.update X i z)).card : ℝ) ↔
    (n ≤ 7 ∧ Ordinary X z) ∨ (7 ≤ n ∧ Balanced X z) := by
  let T := ∑ i, (lines (Function.update X i z)).card
  let D := (lines X).card
  let A := (n - 2) * W n + 4
  have ha : 0 < (A : ℝ) := by unfold A; positivity
  have hc : (D : ℝ) = best n * (T : ℝ) ↔ W n * T = A * D := by
    change (D : ℝ) = (W n : ℝ) / (A : ℝ) * (T : ℝ) ↔ _
    rw [div_mul_eq_mul_div, eq_div_iff ha.ne', mul_comm (D : ℝ), eq_comm]
    exact_mod_cast Iff.rfl
  rw [← Nat.cast_sum, hc]
  by_cases hs : n ≤ 7
  · rw [small_rigidity_iff X z hn hs hd]
    have h : 7 ≤ n ↔ n = 7 := by omega
    simp only [hs, true_and, h, Balanced]
  · have hl : 8 ≤ n := by omega
    rw [rigidity_iff X z hl hd]
    simp only [hs, false_and, false_or, show 7 ≤ n by omega, true_and, Balanced]

/-- The remaining equality case when the tuple determines no lines. -/
theorem zero_equality_iff (X : Fin n → E) (z : E) (hn : 2 ≤ n) (hd : (lines X).card = 0) :
    ((lines X).card : ℝ) = best n * ∑ i, ((lines (Function.update X i z)).card : ℝ) ↔
    ∀ i, X i = z := by
  have hw : 0 < W n := lt_of_lt_of_le (by omega : 0 < 2*n) (le_max_left _ _)
  have hb : 0 < best n := by unfold best; positivity
  constructor
  · intro he i
    by_contra hi
    obtain ⟨j, hj⟩ : ∃ j : Fin n, i ≠ j := by
      by_cases h : i = ⟨0, by omega⟩
      · refine ⟨⟨1, by omega⟩, ?_⟩
        rw [h]
        exact fun he => Nat.zero_ne_one (congrArg Fin.val he)
      · exact ⟨_, h⟩
    have hl : line[ℝ, X i, z] ∈ lines (Function.update X j z) := by
      refine (mem_lines _).mpr ⟨i, j, ?_⟩
      rw [Function.update_of_ne hj, Function.update_self]
      exact ⟨hi, rfl⟩
    have hp : 0 < ∑ k, (lines (Function.update X k z)).card :=
      lt_of_lt_of_le (Finset.card_pos.mpr ⟨_, hl⟩)
        (Finset.single_le_sum (f := fun k => (lines (Function.update X k z)).card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    rw [hd, Nat.cast_zero, ← Nat.cast_sum] at he
    exact (mul_pos hb (Nat.cast_pos.mpr hp)).ne' he.symm
  · intro h
    have hu (i : Fin n) : Function.update X i z = X := by
      funext j
      by_cases hij : j = i
      · subst j
        rw [Function.update_self, h]
      · rw [Function.update_of_ne hij]
    simp [hu, hd]

end KMLine

#print axioms KMLine.optimal_lines
#print axioms KMLine.optimal_isLeast
#print axioms KMLine.equality_iff
#print axioms KMLine.zero_equality_iff
#print axioms KMLine.conjecture_iff
#print axioms KMLine.line_bound
#print axioms KMLine.euclidean_sharp
#print axioms KMLine.count_agrees
#print axioms EightPoints.lines_counterexample
