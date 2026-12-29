import LineCount.SmallSharp
import LineCount.LargeSharp
import LineCount.Embed
import Mathlib.Tactic.FieldSimp

/-! Exact optimal multiplier for the number of distinct affine lines.
Both implications quantify over the full ambient space. -/
namespace KMLine
open Finset
open scoped Classical
noncomputable section
variable {n q : ℕ}

theorem count_agrees (X : Fin n → ℝ × ℝ) :
    EightPoints.lineCount X = (lines X).card := by
  let f : Line (ℝ × ℝ) → Set (ℝ × ℝ) := fun l => ↑l
  have hf : Function.Injective f := SetLike.coe_injective
  rw [← card_image_of_injective (lines X) hf]
  unfold EightPoints.lineCount EightPoints.determined lines
  rw [image_image]
  apply congrArg Finset.card
  ext l
  simp [EightPoints.spanLine, f]

lemma threshold (hn : 8 ≤ n) : 2*n < n*n/4+2 := by
  have := Nat.mul_le_mul_right n hn
  omega

theorem plane_sharp (hn : 2 ≤ n) :
    ∃ (X : Fin n → ℝ × ℝ) (z : ℝ × ℝ), 0 < (lines X).card ∧
      W n * (∑ i, (lines (Function.update X i z)).card) =
        ((n - 2) * W n + 4) * (lines X).card := by
  by_cases hs : n ≤ 7
  · exact small_sharp hn hs
  have hl : 8 ≤ n := by omega
  have h := EightPoints.large_sharp n hl
  simp only [count_agrees] at h
  rw [W, max_eq_right (threshold hl).le]
  exact h

theorem euclidean_sharp (hn : 2 ≤ n) (hq : 2 ≤ q) :
    ∃ (X : Fin n → EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin q)),
    0 < (lines X).card ∧ W n * (∑ i, (lines (Function.update X i z)).card) =
      ((n - 2) * W n + 4) * (lines X).card := by
  obtain ⟨X,z,hX,h⟩ := plane_sharp hn
  obtain ⟨f,_,hc,hu⟩ := euclidean_embedding hq
  refine ⟨f ∘ X, f z, ?_⟩
  simp only [hc, hu]
  exact ⟨hX,h⟩

def Valid (n q : ℕ) (K : ℝ) : Prop :=
  ∀ (X : Fin n → EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin q)),
    ((lines X).card : ℝ) ≤ K * ∑ i, ((lines (Function.update X i z)).card : ℝ)

def best (n : ℕ) : ℝ := (W n : ℝ) / (((n - 2) * W n + 4 : ℕ) : ℝ)

theorem valid_iff (hn : 2 ≤ n) (hq : 2 ≤ q) (K : ℝ) :
    Valid n q K ↔ best n ≤ K := by
  let A := (n - 2) * W n + 4
  have hp : 0 < (A : ℝ) := by unfold A; positivity
  have hw : 0 < (W n : ℝ) := by
    have h : 2*n ≤ W n := le_max_left _ _
    exact_mod_cast (show 0 < W n by omega)
  constructor
  · intro h
    obtain ⟨X,z,hX,he⟩ := euclidean_sharp hn hq
    have hb := h X z
    let T := ∑ i, (lines (Function.update X i z)).card
    let D := (lines X).card
    have e : (W n : ℝ) * T = A * (D : ℝ) := by exact_mod_cast he
    have b : (D : ℝ) ≤ K * T := by simpa only [T, D, Nat.cast_sum] using hb
    have hd : 0 < (D : ℝ) := by exact_mod_cast hX
    refine (div_le_iff₀ hp).mpr ((mul_le_mul_iff_left₀ hd).mp ?_)
    rw [mul_assoc, ← e, mul_left_comm K]
    exact mul_le_mul_of_nonneg_left b hw.le
  · intro h X z
    let T := ∑ i, (lines (Function.update X i z)).card
    have e : (A : ℝ) * (lines X).card ≤ (W n : ℝ) * T := by
      exact_mod_cast line_bound X z hn
    have b : ((lines X).card : ℝ) ≤ best n * T := by
      change _ ≤ (W n : ℝ) / (A : ℝ) * (T : ℝ)
      rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
      exact e
    have h' := b.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg T))
    simpa only [T, Nat.cast_sum] using h'

theorem best_formula (hn : 2 ≤ n) :
    best n = ((n : ℝ) - 2 + min (2 / (n : ℝ)) (4 / ((↑(n*n/4 : ℕ) : ℝ) + 2)))⁻¹ := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hw : (0:ℝ) < W n := by
    have h : 2*n ≤ W n := le_max_left _ _
    exact_mod_cast (show 0 < W n by omega)
  have hm : min (2 / (n : ℝ)) (4 / ((↑(n*n/4 : ℕ) : ℝ) + 2)) = 4 / (W n : ℝ) := by
    have h2 : 2 / (n : ℝ) = 4 / (2 * (n : ℝ)) := by field_simp; ring
    rw [h2, W, Nat.cast_max, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    rcases le_total (2 * (n : ℝ)) ((↑(n*n/4 : ℕ) : ℝ) + 2) with h | h
    · rw [max_eq_right h,min_eq_right (div_le_div_of_nonneg_left (by norm_num) (by positivity) h)]
    · rw [max_eq_left h,min_eq_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) h)]
  rw [hm, best, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_ofNat, Nat.cast_ofNat,
    add_div_eq_mul_add_div _ _ hw.ne', inv_div]

/-- The proposed multiplier works precisely through n = 7. -/
theorem conjecture_iff (hn : 2 ≤ n) (hq : 2 ≤ q) :
    Valid n q (((n : ℝ) - 2 + 2 / (n : ℝ))⁻¹) ↔ n ≤ 7 := by
  let B : ℝ := (↑(n*n/4 : ℕ) : ℝ) + 2
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hb : 0 < B := by unfold B; positivity
  have h2 : 0 ≤ (n : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hn)
  have hp₁ : 0 < (n : ℝ) - 2 + min (2 / (n : ℝ)) (4 / B) :=
    add_pos_of_nonneg_of_pos h2 (lt_min (by positivity) (by positivity))
  have hp₂ : 0 < (n : ℝ) - 2 + 2 / (n : ℝ) :=
    add_pos_of_nonneg_of_pos h2 (by positivity)
  rw [valid_iff hn hq, best_formula hn, inv_le_inv₀ hp₁ hp₂,
    add_le_add_iff_left, le_min_iff, and_iff_right le_rfl, div_le_div_iff₀ hp hb]
  constructor
  · intro h
    by_contra! h'
    have hlt : 2 * (n : ℝ) < B := by
      unfold B
      exact_mod_cast (threshold h')
    linarith
  · intro h
    have he : n*n/4+2 ≤ 2*n := by
      have : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hh : B ≤ 2 * (n : ℝ) := by unfold B; exact_mod_cast he
    linarith

end
end KMLine
