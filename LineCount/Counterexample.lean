import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-!
# Eight points refute the proposed best constant for the number of lines

The geometric objects counted below are the actual affine spans of distinct pairs in
the real plane. For a finite computation we prove that axis intercepts give *injective*
keys for these lines. No use of numerical approximation or native evaluation is needed.
-/

namespace EightPoints

abbrev Plane := ℝ × ℝ

/-- A geometric line as a set of real points, with no identification of parallel lines. -/
def spanLine (p q : Plane) : Set Plane :=
  ↑(affineSpan ℝ ({p,q} : Set Plane))

theorem spanLine_swap (p q : Plane) : spanLine q p = spanLine p q := by
  unfold spanLine
  rw [Set.pair_comm q p]

theorem mem_spanLine (p q w : Plane) :
    w ∈ spanLine p q ↔
      ∃ t : ℝ, t * (q.1 - p.1) = w.1 - p.1 ∧ t * (q.2 - p.2) = w.2 - p.2 := by
  have h := vadd_left_mem_affineSpan_pair (k := ℝ) (p₁ := p) (p₂ := q) (v := w -ᵥ p)
  rw [vsub_vadd] at h
  change w ∈ affineSpan ℝ ({p,q} : Set Plane) ↔ _
  rw [h]
  exact exists_congr (fun _ => Prod.ext_iff)

theorem span_x (a b : ℝ) (h : a ≠ b) :
    spanLine (a,0) (b,0) = {w | w.2 = 0} := by
  ext w
  rw [mem_spanLine]
  simp only [Set.mem_setOf_eq, sub_zero, mul_zero]
  constructor
  · rintro ⟨_, _, e⟩
    exact e.symm
  · intro e
    exact ⟨(w.1 - a) / (b - a), div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm), e.symm⟩

theorem span_y (a b : ℝ) (h : a ≠ b) :
    spanLine (0,a) (0,b) = {w | w.1 = 0} := by
  ext w
  rw [mem_spanLine]
  simp only [Set.mem_setOf_eq, sub_zero, mul_zero]
  constructor
  · rintro ⟨_, e, _⟩
    exact e.symm
  · intro e
    exact ⟨(w.2 - a) / (b - a), e.symm, div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)⟩

inductive Point where
  | origin
  | x (i : ℕ)
  | y (i : ℕ)
  deriving DecidableEq

inductive Key where
  | horizontal
  | vertical
  | cross (i j : ℕ)
  deriving DecidableEq

noncomputable def pos (i : ℕ) : ℝ := ↑(i+1 : ℕ)

@[simp] theorem pos_ne (i : ℕ) : pos i ≠ 0 := by
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)

@[simp] theorem zero_ne_pos (i : ℕ) : 0 ≠ pos i := (pos_ne i).symm

@[simp] theorem pos_inj {i j : ℕ} : pos i = pos j ↔ i = j := by
  unfold pos
  rw [Nat.cast_inj, Nat.add_right_cancel_iff]

noncomputable def place : Point → Plane
  | .origin => (0,0)
  | .x i => (pos i,0)
  | .y i => (0,pos i)

theorem place_inj : Function.Injective place := by
  intro p q h
  cases p <;> cases q <;> simp [place] at h ⊢ <;> assumption

def key : Point → Point → Key
  | .x i, .y j | .y j, .x i => .cross i j
  | .y _, _ | _, .y _ => .vertical
  | _, _ => .horizontal

def decode : Key → Set Plane
  | .horizontal => {w | w.2 = 0}
  | .vertical => {w | w.1 = 0}
  | .cross i j => spanLine (pos i,0) (0,pos j)

theorem key_correct {p q : Point} (h : p ≠ q) :
    decode (key p q) = spanLine (place p) (place q) := by
  cases p with
  | origin =>
    cases q with
    | origin => exact (h rfl).elim
    | x j => exact (span_x 0 (pos j) (pos_ne j).symm).symm
    | y j => exact (span_y 0 (pos j) (pos_ne j).symm).symm
  | x i =>
    cases q with
    | origin => exact (span_x (pos i) 0 (pos_ne i)).symm
    | x j =>
      exact (span_x (pos i) (pos j) (fun e => h (congrArg Point.x (pos_inj.mp e)))).symm
    | y j => rfl
  | y j =>
    cases q with
    | origin => exact (span_y (pos j) 0 (pos_ne j)).symm
    | x i => exact spanLine_swap _ _
    | y i =>
      exact (span_y (pos j) (pos i) (fun e => h (congrArg Point.y (pos_inj.mp e)))).symm

theorem cross_x (a : ℝ) (i j : ℕ) :
    (a,0) ∈ decode (.cross i j) ↔ a = pos i := by
  change (a,0) ∈ spanLine _ _ ↔ _
  rw [mem_spanLine]
  simp only [sub_zero, mul_eq_zero, pos_ne, or_false]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [zero_mul] at ht
    exact sub_eq_zero.mp ht.symm
  · intro e
    exact ⟨0, by rw [zero_mul, e, sub_self], rfl⟩

theorem cross_y (b : ℝ) (i j : ℕ) :
    (0,b) ∈ decode (.cross i j) ↔ b = pos j := by
  change (0,b) ∈ spanLine _ _ ↔ _
  rw [spanLine_swap, mem_spanLine]
  simp only [sub_zero, mul_eq_zero, pos_ne, or_false]
  constructor
  · rintro ⟨t, rfl, ht⟩
    rw [zero_mul] at ht
    exact sub_eq_zero.mp ht.symm
  · intro e
    exact ⟨0, rfl, by rw [zero_mul, e, sub_self]⟩

theorem cross_not_origin (i j : ℕ) : (0,0) ∉ decode (.cross i j) :=
  fun h => pos_ne i ((cross_x 0 i j).mp h).symm

theorem decode_inj : Function.Injective decode := by
  intro k l h
  have ho := Set.ext_iff.mp h ((0,0) : Plane)
  have hu := Set.ext_iff.mp h ((1,0) : Plane)
  cases k <;> cases l
  · rfl
  · simp [decode] at hu
  · exact (cross_not_origin _ _ (ho.mp rfl)).elim
  · simp [decode] at hu
  · rfl
  · exact (cross_not_origin _ _ (ho.mp rfl)).elim
  · exact (cross_not_origin _ _ (ho.mpr rfl)).elim
  · exact (cross_not_origin _ _ (ho.mpr rfl)).elim
  · rename_i i j a b
    have hx := Set.ext_iff.mp h (pos i,0)
    have hy := Set.ext_iff.mp h (0,pos j)
    rw [cross_x, cross_x] at hx
    rw [cross_y, cross_y] at hy
    exact congrArg₂ Key.cross (pos_inj.mp (hx.mp rfl)) (pos_inj.mp (hy.mp rfl))

/-- Lines in an indexed configuration, excluding pairs of equal points. -/
def determined {P L : Type} [DecidableEq P] [DecidableEq L] {n : ℕ}
    (lineFn : P → P → L) (x : Fin n → P) : Finset L :=
  (((Finset.univ : Finset (Fin n)).product Finset.univ).filter
    (fun p => x p.1 ≠ x p.2)).image (fun p => lineFn (x p.1) (x p.2))

noncomputable def lineCount {n : ℕ} (x : Fin n → Plane) : ℕ := by
  classical
  exact (determined spanLine x).card

theorem count_eq {n : ℕ} (x : Fin n → Point) :
    lineCount (place ∘ x) = (determined key x).card := by
  classical
  have image_eq : determined spanLine (place ∘ x) = (determined key x).image decode := by
    unfold determined
    rw [Finset.image_image]
    simp only [Function.comp_apply, ne_eq, place_inj.eq_iff]
    apply Finset.image_congr
    intro p hp
    exact (key_correct (Finset.mem_filter.mp hp).2).symm
  unfold lineCount
  rw [image_eq, Finset.card_image_of_injective _ decode_inj]

def configuration (i : Fin 8) : Point :=
  if i.val < 4 then .x i.val else .y (i.val - 4)

set_option maxHeartbeats 2000000 in
theorem initial_count : lineCount (place ∘ configuration) = 18 := by
  rw [count_eq]
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem replaced_count (i : Fin 8) :
    lineCount (Function.update (place ∘ configuration) i (0,0)) = 14 := by
  have eq : Function.update (place ∘ configuration) i (0,0) =
      place ∘ (Function.update configuration i Point.origin) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [place]
    · simp [Function.update_of_ne h]
  rw [eq, count_eq]
  clear eq
  revert i
  decide +kernel

/-- The claimed constant for n = 8 is 1 / (8 - 2 + 2/8) = 4/25. -/
theorem lines_counterexample :
    ∃ (x : Fin 8 → Plane) (z : Plane),
      (1 / ((8:ℝ) - 2 + 2/8)) *
        (∑ i : Fin 8, (lineCount (Function.update x i z) : ℝ)) < lineCount x := by
  refine ⟨place ∘ configuration, (0,0), ?_⟩
  simp only [replaced_count, initial_count, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

end EightPoints
