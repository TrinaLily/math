import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A general bound for the number of affine lines determined by a tuple.
    W = max (2*n) (floor(n^2/4)+2) is four times the constant C in the paper.
    The final inequality is stated with denominators cleared. -/
namespace KMLine
open Finset
open scoped Classical
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
abbrev Line (E : Type*) [AddCommGroup E] [Module ℝ E] := AffineSubspace ℝ E

/-- All distinct affine lines spanned by pairs of distinct entries. -/
def lines (X : Fin n → E) : Finset (Line E) :=
  ((univ : Finset (Fin n × Fin n)).filter fun p => X p.1 ≠ X p.2).image
    fun p => line[ℝ, X p.1, X p.2]

def W (n : ℕ) : ℕ := max (2*n) (n*n/4+2)

variable (X : Fin n → E) (z : E)

/-- Indices with values different from the replacement point. -/
def active := univ.filter (fun i => X i ≠ z)

/-- Radial lines include those first created by a replacement. -/
def radial := (active X z).image (fun i => line[ℝ, X i, z])

/-- A group contains indices, so entries with the same value retain their multiplicity. -/
def grp (l : Line E) := (active X z).filter (fun i => line[ℝ, X i, z] = l)

/-- The indices whose replacement gives a tuple determining the specified line. -/
def hits (l : Line E) :=
  univ.filter (fun i => l ∈ lines (Function.update X i z))

/-- The indicator δ of membership in the original line set. -/
def orig (l : Line E) : ℕ := if l ∈ lines X then 1 else 0

/-- For a radial line this is the quantity e in Lemma 2. -/
def credit (l : Line E) : ℕ := if (grp X z l).card = 1 then 1 else 2

lemma mem_lines {l : Line E} :
    l ∈ lines X ↔ ∃ i j, X i ≠ X j ∧ line[ℝ, X i, X j] = l := by
  simp [lines, Prod.exists]

lemma unique {a b u v : E} (hu : u ∈ line[ℝ, a, b]) (hv : v ∈ line[ℝ, a, b])
    (hab : a ≠ b) (huv : u ≠ v) : line[ℝ, u, v] = line[ℝ, a, b] := by
  have hc := collinear_insert_insert_of_mem_affineSpan_pair hu hv
  exact (hc.affineSpan_eq_of_ne (by simp) (by simp) huv).trans
    (hc.affineSpan_eq_of_ne (by simp) (by simp) hab).symm

lemma through {l : Line E} (hl : l ∈ radial X z) :
    z ∈ l ∧ ∀ i, X i ≠ z → X i ∈ l → i ∈ grp X z l := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hl
  have hn := (mem_filter.mp hk).2
  have hz := right_mem_affineSpan_pair ℝ (X k) z
  refine ⟨hz, fun i hi hil => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩, ?_⟩⟩
  exact unique hil hz hn hi

lemma group_nonempty {l : Line E} (hl : l ∈ radial X z) : (grp X z l).Nonempty := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hl
  exact ⟨k,mem_filter.mpr ⟨hk,rfl⟩⟩

lemma hit_of_other {l : Line E} {i j : Fin n} (hj : j ∈ grp X z l) (hne : j ≠ i) :
    i ∈ hits X z l := by
  obtain ⟨ha,he⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨mem_univ _, (mem_lines _).mpr ⟨j,i,?_⟩⟩
  rw [Function.update_of_ne hne, Function.update_self]
  exact ⟨(mem_filter.mp ha).2,he⟩

lemma radial_hits (hn : 2 ≤ n) {l : Line E} (hl : l ∈ radial X z) :
    (n-2)*orig X l + credit X z l ≤ (hits X z l).card := by
  obtain ⟨j,hj⟩ := group_nonempty X z hl
  have ho : orig X l ≤ 1 := by unfold orig; split <;> omega
  have hb := Nat.mul_le_mul_left (n-2) ho
  simp only [mul_one] at hb
  unfold credit
  split
  · have sub : univ.erase j ⊆ hits X z l := by
      intro i hi
      exact hit_of_other X z hj (mem_erase.mp hi).1.symm
    have h := card_le_card sub
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
    omega
  · have htwo : 1 < (grp X z l).card := by
      have := card_pos.mpr (show (grp X z l).Nonempty from ⟨j,hj⟩)
      omega
    obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp htwo
    have sub : univ ⊆ hits X z l := by
      intro i _
      by_cases hi : p = i
      · exact hit_of_other X z hq (hi ▸ hpq.symm : q ≠ i)
      exact hit_of_other X z hp hi
    have h := card_le_card sub
    rw [card_univ,Fintype.card_fin] at h
    omega

lemma off_hits {l : Line E} (hl : l ∈ lines X) : n - 2 ≤ (hits X z l).card := by
  obtain ⟨i,j,hne,rfl⟩ := (mem_lines X).mp hl
  have sub : (univ.erase i).erase j ⊆ hits X z (line[ℝ, X i, X j]) := by
    intro k hk
    obtain ⟨hkj,hki⟩ := mem_erase.mp hk
    refine mem_filter.mpr ⟨mem_univ _,(mem_lines _).mpr ⟨i,j,?_⟩⟩
    rw [Function.update_of_ne (mem_erase.mp hki).1.symm, Function.update_of_ne hkj.symm]
    exact ⟨hne,rfl⟩
  have h := card_le_card sub
  have hji : j ≠ i := fun h => hne (congrArg X h.symm)
  rw [card_erase_of_mem (mem_erase.mpr ⟨hji,mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h
  omega

def crossing (l : Line E) := grp X z l ×ˢ (active X z \ grp X z l)
def pool := (radial X z).biUnion (crossing X z)
def key (p : Fin n × Fin n) := line[ℝ, X p.1, X p.2]

lemma off_pair {i j : Fin n} (hne : X i ≠ X j)
    (hoff : line[ℝ, X i, X j] ∉ radial X z) : (i,j) ∈ pool X z := by
  have ha : X i ≠ z := by
    intro e
    apply hoff
    refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,fun he => hne (e.trans he.symm)⟩,?_⟩
    rw [e, Set.pair_comm]
  have hb : X j ≠ z := by
    intro e
    exact hoff (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ha⟩,by rw [e]⟩)
  have hi : i ∈ active X z := mem_filter.mpr ⟨mem_univ _,ha⟩
  have hr : line[ℝ, X i, z] ∈ radial X z := mem_image.mpr ⟨i,hi,rfl⟩
  refine mem_biUnion.mpr ⟨_,hr,mem_product.mpr
    ⟨mem_filter.mpr ⟨hi,rfl⟩,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb⟩,?_⟩⟩⟩
  intro h
  have e := (mem_filter.mp h).2
  have hm : X j ∈ line[ℝ, X i, z] := by rw [← e]; exact left_mem_affineSpan_pair ℝ _ _
  apply hoff
  rw [unique (left_mem_affineSpan_pair ℝ (X i) z) hm ha hne]
  exact hr

/-- The ordered pair count in Lemma 3. -/
lemma cross_bound :
    2 * (lines X \ radial X z).card ≤ ∑ l ∈ radial X z, (crossing X z l).card := by
  have ht : ∀ l ∈ lines X \ radial X z,
      2 ≤ ((pool X z).filter (fun p => key X p = l)).card := by
    intro l hl
    obtain ⟨ho,hr⟩ := mem_sdiff.mp hl
    obtain ⟨i,j,hne,rfl⟩ := (mem_lines X).mp ho
    have es : line[ℝ, X j, X i] = line[ℝ, X i, X j] := by rw [Set.pair_comm]
    have hs : line[ℝ, X j, X i] ∉ radial X z := by rw [es]; exact hr
    refine one_lt_card.mpr ⟨(i,j),mem_filter.mpr ⟨off_pair X z hne hr,rfl⟩,
      (j,i),mem_filter.mpr ⟨off_pair X z hne.symm hs,es⟩,?_⟩
    exact fun e => hne (congrArg X (congrArg Prod.fst e))
  have h := sum_le_sum ht
  rw [sum_const, smul_eq_mul, mul_comm, sum_card_fiberwise_eq_card_filter _ _ (key X)] at h
  exact h.trans ((card_filter_le _ _).trans card_biUnion_le)

/-- The local inequality (7) with denominators cleared. -/
lemma group_bound {l : Line E} (hl : l ∈ radial X z) :
    2 * (crossing X z l).card + 4 * orig X l ≤ W n * credit X z l := by
  have hm : (active X z).card ≤ n := by
    simpa only [Fintype.card_fin] using card_le_univ (active X z)
  have h1 : 2*n ≤ W n := le_max_left _ _
  have h2 : n*n/4 + 2 ≤ W n := le_max_right _ _
  have ho : orig X l ≤ 1 := by unfold orig; split <;> omega
  have hg : grp X z l ⊆ active X z := filter_subset _ _
  rw [crossing,card_product,card_sdiff_of_subset hg,credit]
  split
  next he =>
    rw [he,one_mul,mul_one]
    by_cases hor : l ∈ lines X
    · have hlt : (active X z).card < n := by
        obtain ⟨i,j,hne,hij⟩ := (mem_lines X).mp hor
        have hm' : active X z ≠ univ := by
          intro h
          have ha : ∀ k, X k ≠ z := by
            intro k
            have hk : k ∈ active X z := by rw [h]; exact mem_univ _
            exact (mem_filter.mp hk).2
          have hi := (through X z hl).2 i (ha i) (hij ▸ left_mem_affineSpan_pair ℝ (X i) (X j))
          have hj := (through X z hl).2 j (ha j) (hij ▸ right_mem_affineSpan_pair ℝ (X i) (X j))
          exact hne (congrArg X (card_le_one.mp he.le i hi j hj))
        simpa only [card_univ,Fintype.card_fin] using card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hm'⟩)
      have := card_le_card hg
      omega
    · rw [orig,if_neg hor]
      omega
  next =>
    have h : (grp X z l).card + ((active X z).card - (grp X z l).card) ≤ n := by
      have := card_le_card hg
      omega
    have hh : ∀ a b : ℕ, a + b ≤ n → 4 * (a*b) ≤ n*n := by
      intro a b hab
      have hsq : 4*(a*b) ≤ (a+b)*(a+b) := by
        rcases le_total a b with h | h
        · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
          nlinarith
        · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
          nlinarith
      exact hsq.trans (Nat.mul_le_mul hab hab)
    have := hh _ _ h
    omega

lemma hits_sum :
    (∑ l ∈ lines X \ radial X z, (hits X z l).card) +
    (∑ l ∈ radial X z, (hits X z l).card) ≤
    ∑ i, (lines (Function.update X i z)).card := by
  rw [← sum_union sdiff_disjoint]
  let S := (lines X \ radial X z) ∪ radial X z
  change (∑ l ∈ S, (univ.filter (fun i => l ∈ lines (Function.update X i z))).card) ≤ _
  have count (p : Fin n → Prop) [DecidablePred p] :
      (univ.filter p).card = ∑ i, if p i then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
  simp_rw [count]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_boole, Nat.cast_id]
  exact card_le_card fun l hl => (mem_filter.mp hl).2

lemma total :
    (lines X \ radial X z).card + ∑ l ∈ radial X z, orig X l = (lines X).card := by
  unfold orig
  rw [sum_boole,Nat.cast_id,filter_mem_eq_inter,inter_comm,card_sdiff_add_card_inter]

theorem line_bound (hn : 2 ≤ n) :
    ((n-2)*W n + 4) * (lines X).card ≤
      W n * ∑ i, (lines (Function.update X i z)).card := by
  have hc := cross_bound X z
  have hg := sum_le_sum (s := radial X z) (fun _ hl => group_bound X z hl)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hg
  have he : 4 * (lines X).card ≤ W n * ∑ l ∈ radial X z, credit X z l := by
    rw [← total X z]
    omega
  have ho := sum_le_sum (s := lines X \ radial X z)
    (fun _ hl => off_hits X z (mem_sdiff.mp hl).1)
  rw [sum_const,smul_eq_mul,mul_comm] at ho
  have hr := sum_le_sum (s := radial X z) (fun _ hl => radial_hits X z hn hl)
  rw [sum_add_distrib,← mul_sum] at hr
  have hh := (Nat.add_le_add ho hr).trans (hits_sum X z)
  rw [← add_assoc,← mul_add,total] at hh
  calc
    _ = W n * ((n-2)*(lines X).card) + 4 * (lines X).card := by ring
    _ ≤ W n * ((n-2)*(lines X).card) + W n * ∑ l ∈ radial X z, credit X z l :=
      Nat.add_le_add_left he _
    _ ≤ _ := by rw [← mul_add]; exact Nat.mul_le_mul_left _ hh

end
end KMLine
