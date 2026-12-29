import LineCount.Rigidity
import LineCount.SmallSharp
import Mathlib.Tactic.Choose

/-! The extremal configurations up to and including the transition at seven. -/

namespace KMLine
open Finset
open scoped Classical
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- The entries are distinct, one of them is the replacement point, and
no three of them are collinear. -/
def Ordinary (X : Fin n → E) (z : E) : Prop :=
  Function.Injective X ∧ (∃ i, X i = z) ∧
    ∀ i j k, i ≠ j → X k ∈ line[ℝ, X i, X j] → k = i ∨ k = j

namespace SmallCases
variable {X : Fin n → E} {z : E}

lemma weight (hn : 2 ≤ n) (hs : n ≤ 7) : W n = 2*n := by
  have : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma local_eq (hn : 2 ≤ n) (hs : n ≤ 7) {l : Line E}
    (eq : 2 * (crossing X z l).card + 4 * orig X l = W n * credit X z l) :
    ((active X z).card = n-1 ∧ (grp X z l).card = 1) ∨
    (n = 7 ∧ (active X z).card = n ∧
      ((grp X z l).card = n/2 ∨ (grp X z l).card = (n+1)/2)) := by
  have hm : (active X z).card ≤ n := by
    simpa only [Fintype.card_fin] using card_le_univ (active X z)
  have hg : grp X z l ⊆ active X z := filter_subset _ _
  have hga := card_le_card hg
  rw [crossing, card_product, card_sdiff_of_subset hg, weight hn hs, credit] at eq
  split at eq
  next he =>
    rw [he, one_mul, mul_one] at eq
    refine Or.inl ⟨?_,he⟩
    unfold orig at eq
    split at eq <;> omega
  next =>
    have ho : orig X l ≤ 1 := by unfold orig; split <;> omega
    let a := (grp X z l).card
    let b := (active X z).card - a
    have hab : a + b = (active X z).card := by unfold b a; omega
    have hp : 2*n-2 ≤ a*b := by unfold b a; omega
    have hu : 4*(a*b) ≤ n*n := by
      have h := Nat.mul_le_mul (hab.le.trans hm) (hab.le.trans hm)
      refine le_trans ?_ h
      rcases le_total a b with h | h
      · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
        rw [hd]
        nlinarith
      · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
        rw [hd]
        nlinarith
    have h7 : n = 7 := by
      have : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hp' : n*n/4 ≤ a*b := by rw [h7] at hp ⊢; omega
    obtain ⟨he,hb⟩ := Rigidity.balanced h7.ge (hab.le.trans hm) hp'
    exact Or.inr ⟨h7,hab.symm.trans he,hb⟩

lemma singleton_case (hn : 2 ≤ n) (hm : (active X z).card = n-1)
    (hg : ∀ l ∈ radial X z, (grp X z l).card = 1)
    (hoff : ∀ l ∈ lines X \ radial X z, (hits X z l).card = n-2) :
    Ordinary X z := by
  have hc : (univ \ active X z).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hm]
    omega
  have hz (i : Fin n) : i ∈ univ \ active X z ↔ X i = z := by simp [active]
  have same {l : Line E} (hl : l ∈ radial X z) (i j : Fin n)
      (hil : X i ∈ l) (hjl : X j ∈ l) (hi : X i ≠ z) (hj : X j ≠ z) : i = j :=
    card_le_one.mp (hg l hl).le i ((through X z hl).2 i hi hil)
      j ((through X z hl).2 j hj hjl)
  have hi : Function.Injective X := by
    intro i j e
    by_cases h : X i = z
    · exact card_le_one.mp hc.le i ((hz i).mpr h) j ((hz j).mpr (e.symm.trans h))
    have hl : line[ℝ, X i, z] ∈ radial X z :=
      mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    have hm' := left_mem_affineSpan_pair ℝ (X i) z
    exact same hl i j hm' (e ▸ hm' : X j ∈ line[ℝ, X i, z]) h (e ▸ h)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (univ \ active X z).card by omega)
  refine ⟨hi, ⟨a,(hz a).mp ha⟩, ?_⟩
  intro i j k hij hk
  by_contra! h
  obtain ⟨hki,hkj⟩ := h
  have l := left_mem_affineSpan_pair ℝ (X i) (X j)
  have r := right_mem_affineSpan_pair ℝ (X i) (X j)
  by_cases hr : line[ℝ, X i, X j] ∈ radial X z
  · by_cases hiz : X i = z
    · have hjz : X j ≠ z := by rw [← hiz]; exact hi.ne hij.symm
      have hkz : X k ≠ z := by rw [← hiz]; exact hi.ne hki
      exact hkj (same hr k j hk r hkz hjz)
    by_cases hjz : X j = z
    · have hkz : X k ≠ z := by rw [← hjz]; exact hi.ne hkj
      exact hki (same hr k i hk l hkz hiz)
    exact hij (same hr i j l r hiz hjz)
  have hline : line[ℝ, X i, X j] ∈ lines X :=
    (mem_lines X).mpr ⟨i,j,hi.ne hij,rfl⟩
  have hh := hoff _ (mem_sdiff.mpr ⟨hline,hr⟩)
  have sub : univ.erase i ⊆ hits X z (line[ℝ, X i, X j]) := by
    intro u hu
    have hiu := (mem_erase.mp hu).1.symm
    refine mem_filter.mpr ⟨mem_univ _,(mem_lines _).mpr ?_⟩
    by_cases e : j = u
    · subst u
      refine ⟨i,k,?_⟩
      rw [Function.update_of_ne hij, Function.update_of_ne hkj]
      exact ⟨hi.ne hki.symm,unique l hk (hi.ne hij) (hi.ne hki.symm)⟩
    · refine ⟨i,j,?_⟩
      rw [Function.update_of_ne hiu, Function.update_of_ne e]
      exact ⟨hi.ne hij,rfl⟩
  have h := card_le_card sub
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,hh] at h
  omega

end SmallCases

theorem small_rigidity (X : Fin n → E) (z : E) (hn : 2 ≤ n) (hs : n ≤ 7)
    (hd : 0 < (lines X).card)
    (eq : W n * (∑ i, (lines (Function.update X i z)).card) =
      ((n - 2) * W n + 4) * (lines X).card) :
    Ordinary X z ∨
      (n = 7 ∧ Function.Injective X ∧ (∀ i, X i ≠ z) ∧ (radial X z).card = 2 ∧
        ∀ l ∈ radial X z, (grp X z l).card = n/2 ∨ (grp X z l).card = (n+1)/2) := by
  obtain ⟨hr,ho⟩ := Rigidity.tight hn eq
  have ht := fun l hl => SmallCases.local_eq hn hs (hr l hl)
  by_cases hm : (active X z).card = n-1
  · refine Or.inl (SmallCases.singleton_case hn hm (fun l hl => ?_) ho)
    rcases ht l hl with h | h
    · exact h.2
    · omega
  have ha : n = 7 ∧ (active X z).card = n := by
    obtain ⟨l,hl⟩ := card_pos.mp hd
    obtain ⟨i,j,he,_⟩ := (mem_lines X).mp hl
    have hex : ∃ k, X k ≠ z := by
      by_contra! h
      exact he ((h i).trans (h j).symm)
    obtain ⟨k,hk⟩ := hex
    have h := (ht _ (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩)).resolve_left
      (fun h => hm h.1)
    exact ⟨h.1,h.2.1⟩
  have hb := fun l hl => ((ht l hl).resolve_left (fun h => hm h.1)).2.2
  have hne : ∀ i, X i ≠ z := by
    have hu : active X z = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_univ,Fintype.card_fin,ha.2])
    intro i
    have hi : i ∈ active X z := by rw [hu]; exact mem_univ _
    exact (mem_filter.mp hi).2
  have h2 := Rigidity.two ha.1.ge ha.2 hb
  exact Or.inr ⟨ha.1,Rigidity.distinct ha.1.ge hne h2 ho,hne,h2,hb⟩

namespace SmallCases

/-- Distinct secants of any configuration remain distinct when their
endpoints are mapped into a configuration with no collinear triples. -/
lemma compare {F : Type*} [AddCommGroup F] [Module ℝ F]
    {X : Fin n → E} {z : E} (h : Ordinary X z)
    (Y : Fin n → F) (f : Fin n → Fin n) :
    (lines (Y ∘ f)).card ≤ (lines (X ∘ f)).card := by
  have rep : ∀ l ∈ lines (Y ∘ f), ∃ i j, Y (f i) ≠ Y (f j) ∧ line[ℝ, Y (f i), Y (f j)] = l :=
    fun l hl => (mem_lines _).mp hl
  obtain ⟨i,_⟩ := h.2.1
  letI : Nonempty (Fin n) := ⟨i⟩
  choose! a b hd he using rep
  let g := fun l => line[ℝ, X (f (a l)), X (f (b l))]
  have distinct : ∀ l ∈ lines (Y ∘ f), f (a l) ≠ f (b l) :=
    fun l hl e => hd l hl (congrArg Y e)
  refine card_le_card_of_injOn g (fun l hl =>
    (mem_lines _).mpr ⟨a l,b l,h.1.ne (distinct l hl),rfl⟩) ?_
  intro l hl m hm e
  have ha : X (f (a l)) ∈ g m := by rw [← e]; exact left_mem_affineSpan_pair ℝ _ _
  have hb : X (f (b l)) ∈ g m := by rw [← e]; exact right_mem_affineSpan_pair ℝ _ _
  rw [← he l hl,← he m hm]
  rcases h.2.2 _ _ _ (distinct m hm) ha with eq₁ | eq₁ <;>
    rcases h.2.2 _ _ _ (distinct m hm) hb with eq₂ | eq₂
  · exact (distinct l hl (eq₁.trans eq₂.symm)).elim
  · rw [eq₁,eq₂]
  · rw [eq₁,eq₂,Set.pair_comm]
  · exact (distinct l hl (eq₁.trans eq₂.symm)).elim

lemma counts {X : Fin n → E} {z : E} (h : Ordinary X z) (f : Fin n → Fin n) :
    (lines (X ∘ f)).card = (lines (Parabola.point ∘ f)).card := by
  obtain ⟨i,_⟩ := h.2.1
  have hp : Ordinary Parabola.point (Parabola.point i) :=
    ⟨Parabola.point_inj,⟨i,rfl⟩,fun _ _ _ _ hk => Parabola.intersection hk⟩
  exact le_antisymm (compare hp X f) (compare h _ f)

lemma update_comp {F : Type*} (X : Fin n → F) (i k : Fin n) :
    Function.update X i (X k) = X ∘ Function.update id i k := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h]

end SmallCases

theorem ordinary_sharp (X : Fin n → E) (z : E) (hn : 2 ≤ n) (hs : n ≤ 7)
    (h : Ordinary X z) :
    W n * (∑ i, (lines (Function.update X i z)).card) =
      ((n - 2) * W n + 4) * (lines X).card := by
  obtain ⟨k,rfl⟩ := h.2.1
  have hc : (lines X).card = (lines (Parabola.point (n := n))).card :=
    SmallCases.counts h id
  have ht : ∀ i, (lines (Function.update X i (X k))).card =
      (lines (Function.update Parabola.point i (Parabola.point k))).card := by
    intro i
    rw [SmallCases.update_comp,SmallCases.update_comp,SmallCases.counts h]
  simp_rw [ht,hc,SmallCases.weight hn hs]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [mul_left_comm 2 (2*n),Parabola.total,mul_left_comm 2 ((n-2)*(2*n)+4),Parabola.original]
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
  rw [hm, show 2 + m - 1 = m + 1 by omega, show 2 + m - 2 = m by omega]
  ring

/-- There is one family through six entries and two families at seven. -/
theorem small_rigidity_iff (X : Fin n → E) (z : E) (hn : 2 ≤ n) (hs : n ≤ 7)
    (hd : 0 < (lines X).card) :
    W n * (∑ i, (lines (Function.update X i z)).card) =
      ((n - 2) * W n + 4) * (lines X).card ↔
    Ordinary X z ∨
      (n = 7 ∧ Function.Injective X ∧ (∀ i, X i ≠ z) ∧ (radial X z).card = 2 ∧
        ∀ l ∈ radial X z, (grp X z l).card = n/2 ∨ (grp X z l).card = (n+1)/2) := by
  refine ⟨small_rigidity X z hn hs hd, ?_⟩
  rintro (h | ⟨h7,hi,ha,ht,hb⟩)
  · exact ordinary_sharp X z hn hs h
  · exact balanced_sharp X z h7.ge hi ha ht hb

end
end KMLine
