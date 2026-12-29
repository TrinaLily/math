import LineCount.LineBound
import Mathlib.Algebra.Module.Prod

/-!
# Sharp examples from a parabola

The construction works for every n ≥ 2, and it attains the universal bound
when 2 ≤ n ≤ 7.  All line counts use the affine subspaces in KMLine.lines.
-/

namespace KMLine
open Finset
open scoped Classical
noncomputable section

namespace Parabola

variable {n : ℕ}

def t (i : Fin n) : ℝ := (i.val : ℝ)

def point (i : Fin n) : ℝ × ℝ := (t i, (t i)^2)

theorem t_inj : Function.Injective (t (n := n)) := by
  intro i j hij
  exact Fin.ext (Nat.cast_inj.mp hij)

theorem point_inj : Function.Injective (point (n := n)) := by
  intro i j hij
  exact t_inj (congrArg Prod.fst hij)

/-- A secant contains no third point from this parametrization. -/
theorem intersection {i j k : Fin n}
    (h : point k ∈ line[ℝ, point i, point j]) : k = i ∨ k = j := by
  have he := vadd_left_mem_affineSpan_pair (k := ℝ)
    (p₁ := point i) (p₂ := point j) (v := point k -ᵥ point i)
  rw [vsub_vadd] at he
  obtain ⟨a, ha⟩ := he.mp h
  have hx : a * (t j - t i) = t k - t i := congrArg Prod.fst ha
  have hy : a * ((t j)^2 - (t i)^2) = (t k)^2 - (t i)^2 := congrArg Prod.snd ha
  have hz : (t k - t i) * (t k - t j) = 0 := by
    calc
      _ = (t k)^2 - (t i)^2 - (t k - t i) * (t i + t j) := by ring
      _ = 0 := by rw [← hx, ← hy]; ring
  rcases mul_eq_zero.mp hz with hi | hj
  · exact Or.inl (t_inj (sub_eq_zero.mp hi))
  · exact Or.inr (t_inj (sub_eq_zero.mp hj))

def secant (p : Fin n × Fin n) : Line (ℝ × ℝ) :=
  line[ℝ, point p.1, point p.2]

/-- A relabeling may repeat entries, so use the set of distinct labels. -/
theorem lines_eq (f : Fin n → Fin n) :
    lines (point ∘ f) = (univ.image f).offDiag.image secant := by
  ext l
  rw [mem_lines, mem_image]
  constructor
  · rintro ⟨i, j, hne, rfl⟩
    exact ⟨(f i, f j), mem_offDiag.mpr
      ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _),
        fun h => hne (congrArg point h)⟩, rfl⟩
  · rintro ⟨⟨a,b⟩, h, rfl⟩
    simp only [mem_offDiag, mem_image, mem_univ, true_and] at h
    obtain ⟨⟨i,rfl⟩, ⟨j,rfl⟩, hne⟩ := h
    exact ⟨i, j, fun he => hne (point_inj he), rfl⟩

/-- Every line has precisely two ordered representations. -/
theorem fiber_card (S : Finset (Fin n)) {l : Line (ℝ × ℝ)}
    (hl : l ∈ S.offDiag.image secant) :
    (S.offDiag.filter fun p => secant p = l).card = 2 := by
  obtain ⟨⟨i,j⟩, hij, rfl⟩ := mem_image.mp hl
  have hs : i ∈ S ∧ j ∈ S ∧ i ≠ j := mem_offDiag.mp hij
  have heq : (S.offDiag.filter fun p => secant p = secant (i,j)) = {(i,j), (j,i)} := by
    ext ⟨a,b⟩
    rw [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h, e⟩
      have hab : a ≠ b := (mem_offDiag.mp h).2.2
      have ha : point a ∈ secant (i,j) := by
        rw [← e]
        exact left_mem_affineSpan_pair ℝ (point a) (point b)
      have hb : point b ∈ secant (i,j) := by
        rw [← e]
        exact right_mem_affineSpan_pair ℝ (point a) (point b)
      rcases intersection (i := i) (j := j) ha with ha' | ha' <;>
        rcases intersection (i := i) (j := j) hb with hb' | hb'
      · exact (hab (ha'.trans hb'.symm)).elim
      · exact Or.inl (Prod.ext ha' hb')
      · exact Or.inr (Prod.ext ha' hb')
      · exact (hab (ha'.trans hb'.symm)).elim
    · rintro (he | he)
      · rw [he]
        exact ⟨hij, rfl⟩
      · rw [he]
        refine ⟨mem_offDiag.mpr ⟨hs.2.1, hs.1, hs.2.2.symm⟩, ?_⟩
        change line[ℝ, point j, point i] = line[ℝ, point i, point j]
        rw [Set.pair_comm]
  rw [heq]
  exact card_pair (fun e => hs.2.2 (congrArg Prod.fst e))

theorem twice_count (f : Fin n → Fin n) :
    2 * (lines (point ∘ f)).card = (univ.image f).card * ((univ.image f).card - 1) := by
  rw [lines_eq]
  let S := univ.image f
  have hf : (S.offDiag.filter fun p => secant p ∈ S.offDiag.image secant) = S.offDiag :=
    filter_true_of_mem (fun p hp => mem_image_of_mem _ hp)
  calc
    _ = ∑ _l ∈ S.offDiag.image secant, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ = ∑ l ∈ S.offDiag.image secant, (S.offDiag.filter fun p => secant p = l).card :=
      sum_congr rfl (fun _ hl => (fiber_card S hl).symm)
    _ = S.offDiag.card :=
      (sum_card_fiberwise_eq_card_filter S.offDiag (S.offDiag.image secant) secant).trans
        (congrArg Finset.card hf)
    _ = _ := by rw [offDiag_card, Nat.mul_sub, Nat.mul_one]

theorem original :
    2 * (lines (point (n := n))).card = n * (n - 1) := by
  simpa using twice_count (id : Fin n → Fin n)

theorem replaced (i k : Fin n) (hne : i ≠ k) :
    2 * (lines (Function.update point i (point k))).card = (n - 1) * (n - 2) := by
  let f := Function.update (id : Fin n → Fin n) i k
  have him : univ.image f = univ.erase i := by
    ext j
    rw [mem_image, mem_erase]
    constructor
    · rintro ⟨a, _, rfl⟩
      refine ⟨?_, mem_univ _⟩
      by_cases ha : a = i
      · subst a
        simpa [f] using hne.symm
      · simpa [f, Function.update_of_ne ha] using ha
    · rintro ⟨h, _⟩
      exact ⟨j, mem_univ _, Function.update_of_ne h _ _⟩
  have hu : Function.update point i (point k) = point ∘ f := by
    funext j
    by_cases h : j = i
    · subst j
      simp [f]
    · simp [f, Function.update_of_ne h]
  rw [hu, twice_count, him, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin, Nat.sub_sub]

theorem total (k : Fin n) :
    2 * (∑ i : Fin n, (lines (Function.update point i (point k))).card) =
      n * (n - 1) + (n - 1) * ((n - 1) * (n - 2)) := by
  rw [Finset.mul_sum, ← add_sum_erase _ _ (mem_univ k), Function.update_eq_self, original]
  congr 1
  calc
    _ = ∑ _i ∈ univ.erase k, (n - 1) * (n - 2) := by
      exact sum_congr rfl fun i hi => replaced i k (mem_erase.mp hi).1
    _ = _ := by
      rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

end Parabola

/-- The constant proposed by Kiss and Marichal is attained for every n ≥ 2. -/
theorem parabola_sharp {n : ℕ} (hn : 2 ≤ n) :
    ∃ (X : Fin n → ℝ × ℝ) (z : ℝ × ℝ), 0 < (lines X).card ∧
      n * (∑ i, (lines (Function.update X i z)).card) =
        (n * (n - 2) + 2) * (lines X).card := by
  let k : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hn⟩
  refine ⟨Parabola.point, Parabola.point k, ?_, ?_⟩
  · have h := Parabola.original (n := n)
    have : 0 < n * (n-1) := Nat.mul_pos (by omega) (by omega)
    omega
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [mul_left_comm 2 n, Parabola.total, mul_left_comm 2 (n * (n - 2) + 2), Parabola.original]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    rw [hm, show 2 + m - 1 = m + 1 by omega, show 2 + m - 2 = m by omega]
    ring

theorem small_sharp {n : ℕ} (hn : 2 ≤ n) (hs : n ≤ 7) :
    ∃ (X : Fin n → ℝ × ℝ) (z : ℝ × ℝ), 0 < (lines X).card ∧
      W n * (∑ i, (lines (Function.update X i z)).card) =
        ((n - 2) * W n + 4) * (lines X).card := by
  obtain ⟨X, z, hX, h⟩ := parabola_sharp hn
  have hw : W n = 2 * n := by
    have : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨X, z, hX, ?_⟩
  rw [hw, mul_assoc, h]
  ring

end
end KMLine
