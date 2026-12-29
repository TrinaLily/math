import LineCount.Counterexample
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Sharpness for n ≥ 8

Split the indices at a = ⌊n/2⌋ between the two positive coordinate axes.
The replacement point is the origin. All counts use real affine spans as in
Counterexample.lean. Both before and after any replacement at least two
nonzero points remain on each axis.
-/

namespace EightPoints

private theorem cross_iff (p q : Point) (i j : ℕ) :
    key p q = .cross i j ↔
      (p = .x i ∧ q = .y j) ∨ (q = .x i ∧ p = .y j) := by
  cases p <;> cases q <;> simp [key]

private theorem key_mem {n : ℕ} (x : Fin n → Point) (k : Key) :
    k ∈ determined key x ↔ ∃ i j, x i ≠ x j ∧ key (x i) (x j) = k := by
  simp [determined, Finset.mem_image]

private def crossKey (p : ℕ × ℕ) := Key.cross p.1 p.2

private theorem axis_count {n : ℕ} (p : Fin n → Point) (A B : Finset ℕ)
    (hx : ∀ i, (∃ u, p u = .x i) ↔ i ∈ A)
    (hy : ∀ j, (∃ v, p v = .y j) ↔ j ∈ B)
    (ha : 1 < A.card) (hb : 1 < B.card) :
    lineCount (place ∘ p) = A.card * B.card + 2 := by
  let S := (A ×ˢ B).image crossKey
  have eh : Key.horizontal ∈ determined key p := by
    obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp ha
    obtain ⟨u, hu⟩ := (hx i).mpr hi
    obtain ⟨v, hv⟩ := (hx j).mpr hj
    exact (key_mem _ _).mpr ⟨u, v, by simp [hu, hv, hne, key]⟩
  have ev : Key.vertical ∈ determined key p := by
    obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp hb
    obtain ⟨u, hu⟩ := (hy i).mpr hi
    obtain ⟨v, hv⟩ := (hy j).mpr hj
    exact (key_mem _ _).mpr ⟨u, v, by simp [hu, hv, hne, key]⟩
  have es : determined key p = insert .horizontal (insert .vertical S) := by
    ext k
    cases k with
    | horizontal => simp [eh]
    | vertical => simp [ev]
    | cross i j =>
      have mem : Key.cross i j ∈ S ↔ i ∈ A ∧ j ∈ B := by
        simp [S, crossKey]
      simp only [Finset.mem_insert, reduceCtorEq, false_or, mem, key_mem]
      constructor
      · rintro ⟨u, v, _, e⟩
        rcases (cross_iff _ _ _ _).mp e with ⟨hu,hv⟩ | ⟨hv,hu⟩
        · exact ⟨(hx i).mp ⟨u,hu⟩, (hy j).mp ⟨v,hv⟩⟩
        · exact ⟨(hx i).mp ⟨v,hv⟩, (hy j).mp ⟨u,hu⟩⟩
      · rintro ⟨hi, hj⟩
        obtain ⟨u, hu⟩ := (hx i).mpr hi
        obtain ⟨v, hv⟩ := (hy j).mpr hj
        exact ⟨u, v, by simp [hu,hv,key]⟩
  have hhor : Key.horizontal ∉ insert Key.vertical S := by simp [S, crossKey]
  have hver : Key.vertical ∉ S := by simp [S, crossKey]
  have hinj : Function.Injective crossKey := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simpa [crossKey] using h
  rw [count_eq, es, Finset.card_insert_of_notMem hhor, Finset.card_insert_of_notMem hver]
  unfold S
  rw [Finset.card_image_of_injective _ hinj, Finset.card_product]

/-- If d = n, no point is replaced. If d < n, send index d to the origin. -/
private def axes (n a d : ℕ) (u : Fin n) : Point :=
  if u.val = d then .origin else if u.val < a then .x u.val else .y u.val

private theorem axes_count (n a d : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ n - a) :
    lineCount (place ∘ axes n a d) =
      ((Finset.range a).erase d).card * ((Finset.Ico a n).erase d).card + 2 := by
  apply axis_count
  · intro i
    rw [Finset.mem_erase, Finset.mem_range]
    constructor
    · rintro ⟨u,hu⟩
      unfold axes at hu
      split at hu
      · contradiction
      split at hu
      · have := Point.x.inj hu
        omega
      · contradiction
    · rintro ⟨ne, lt⟩
      exact ⟨⟨i, by omega⟩, by simp [axes, ne, lt]⟩
  · intro j
    rw [Finset.mem_erase, Finset.mem_Ico]
    constructor
    · rintro ⟨v,hv⟩
      unfold axes at hv
      split at hv
      · contradiction
      split at hv
      · contradiction
      · have := Point.y.inj hv
        omega
    · rintro ⟨ne, ge, lt⟩
      exact ⟨⟨j,lt⟩, by simp [axes, ne, not_lt.mpr ge]⟩
  · by_cases h : d ∈ Finset.range a
    · rw [Finset.card_erase_of_mem h, Finset.card_range]
      omega
    · rw [Finset.erase_eq_of_notMem h, Finset.card_range]
      omega
  · by_cases h : d ∈ Finset.Ico a n
    · rw [Finset.card_erase_of_mem h, Nat.card_Ico]
      omega
    · rw [Finset.erase_eq_of_notMem h, Nat.card_Ico]
      omega

private theorem axes_replaced (n a : ℕ) (i : Fin n) (ha : 4 ≤ a) (hb : 4 ≤ n - a) :
    lineCount (Function.update (place ∘ axes n a n) i (0,0)) =
      if i.val < a then (a-1)*(n-a)+2 else a*(n-a-1)+2 := by
  have h : Function.update (place ∘ axes n a n) i (0,0) = place ∘ axes n a i.val := by
    funext j
    by_cases e : j = i
    · subst j
      simp [axes,place]
    · have hji : j.val ≠ i.val := fun eq => e (Fin.ext eq)
      simp [Function.update_of_ne e, axes, hji, j.isLt.ne]
  rw [h, axes_count n a i.val ha hb]
  split
  next hi =>
    have h₁ : i.val ∈ Finset.range a := Finset.mem_range.mpr hi
    have h₂ : i.val ∉ Finset.Ico a n := fun h' => (not_le.mpr hi) (Finset.mem_Ico.mp h').1
    rw [Finset.card_erase_of_mem h₁, Finset.erase_eq_of_notMem h₂, Finset.card_range,
      Nat.card_Ico]
  next hi =>
    have h₁ : i.val ∉ Finset.range a := fun h' => hi (Finset.mem_range.mp h')
    have h₂ : i.val ∈ Finset.Ico a n := Finset.mem_Ico.mpr ⟨le_of_not_gt hi,i.isLt⟩
    rw [Finset.erase_eq_of_notMem h₁, Finset.card_erase_of_mem h₂, Finset.card_range,
      Nat.card_Ico]

private theorem split_sum (n a c d : ℕ) (h : a ≤ n) :
    (∑ i : Fin n, if i.val < a then c else d) = a*c + (n-a)*d := by
  let f := fun j : ℕ => if j < a then c else d
  calc
    _ = ∑ j ∈ Finset.range (a + (n-a)), f j := by
      rw [Nat.add_sub_of_le h]
      exact Fin.sum_univ_eq_sum_range f n
    _ = (∑ _j ∈ Finset.range a, c) + (∑ _j ∈ Finset.range (n-a), d) := by
      rw [Finset.sum_range_add]
      congr 1
      · exact Finset.sum_congr rfl fun _ hj => if_pos (Finset.mem_range.mp hj)
      · exact Finset.sum_congr rfl fun j _ => if_neg (show ¬ a+j < a by omega)
    _ = _ := by simp

private theorem balanced_product (n : ℕ) : n/2 * (n-n/2) = n*n/4 := by
  let a := n/2
  change a * (n-a) = _
  have h : n = a+a ∨ n = a+a+1 := by unfold a; omega
  rcases h with h | h
  · rw [show n-a = a by omega, h]
    symm
    apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega
  · rw [show n-a = a+1 by omega, h]
    symm
    apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega

private theorem axes_sum_algebra (a b : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b) :
    a*((a-1)*b+2) + b*(a*(b-1)+2) = (a+b-2)*(a*b+2)+4 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [show 4+u-1 = 3+u by omega, show 4+v-1 = 3+v by omega,
    show 4+u+(4+v)-2 = 6+u+v by omega]
  ring

theorem large_sharp (n : ℕ) (hn : 8 ≤ n) :
    ∃ (x : Fin n → Plane) (z : Plane), 0 < lineCount x ∧
      (n*n/4+2) * (∑ i : Fin n, lineCount (Function.update x i z)) =
        ((n-2)*(n*n/4+2)+4) * lineCount x := by
  let a := n/2
  have ha : 4 ≤ a := by unfold a; omega
  have hb : 4 ≤ n - a := by unfold a; omega
  have hap : a * (n-a) = n*n/4 := balanced_product n
  have he : a + (n-a) = n := by omega
  have hcount : lineCount (place ∘ axes n a n) = n*n/4+2 := by
    have h₁ : n ∉ Finset.range a := fun h => by have := Finset.mem_range.mp h; omega
    have h₂ : n ∉ Finset.Ico a n := fun h => (lt_irrefl _) (Finset.mem_Ico.mp h).2
    rw [axes_count n a n ha hb, Finset.erase_eq_of_notMem h₁, Finset.erase_eq_of_notMem h₂,
      Finset.card_range, Nat.card_Ico, hap]
  refine ⟨place ∘ axes n a n, (0,0), by rw [hcount]; omega, ?_⟩
  simp only [axes_replaced n a _ ha hb, hcount]
  rw [split_sum n a _ _ (by omega), axes_sum_algebra a (n-a) ha hb, he, hap, mul_comm]

end EightPoints
