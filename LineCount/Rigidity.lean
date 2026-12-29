import LineCount.LineBound

/-! Equality cases above the transition at eight points. -/

namespace KMLine
open Finset
open scoped Classical
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

namespace Rigidity

/-- Equality in the global bound forces equality of the individual radial
and off-radial estimates. -/
lemma tight {X : Fin n → E} {z : E} (hn : 2 ≤ n)
    (eq : W n * (∑ i, (lines (Function.update X i z)).card) =
      ((n - 2) * W n + 4) * (lines X).card) :
    (∀ l ∈ radial X z, 2 * (crossing X z l).card + 4 * orig X l = W n * credit X z l) ∧
    (∀ l ∈ lines X \ radial X z, (hits X z l).card = n - 2) := by
  have hc := cross_bound X z
  have hg := sum_le_sum (s := radial X z) (fun _ hl => group_bound X z hl)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hg
  have he : 4 * (lines X).card ≤ W n * ∑ l ∈ radial X z, credit X z l := by
    rw [← total X z]
    omega
  have ho := sum_le_sum (s := lines X \ radial X z)
    (fun _ hl => off_hits X z (mem_sdiff.mp hl).1)
  rw [sum_const,smul_eq_mul,mul_comm] at ho
  have hr := sum_le_sum (s := radial X z) (fun _ hl => radial_hits X z (by omega) hl)
  rw [sum_add_distrib,← mul_sum] at hr
  have hh := (Nat.add_le_add ho hr).trans (hits_sum X z)
  rw [← add_assoc,← mul_add,total] at hh
  have hw : 0 < W n := lt_of_lt_of_le (by omega : 0 < 2*n) (le_max_left _ _)
  have ht := Nat.mul_le_mul_left (W n) hh
  rw [eq, mul_add, ← mul_assoc, mul_comm (W n) (n-2), add_mul] at ht
  constructor
  · intro l hl
    refine le_antisymm (group_bound X z hl) (le_of_not_gt fun h => ?_)
    have hs := sum_lt_sum (s := radial X z) (fun _ hm => group_bound X z hm) ⟨l,hl,h⟩
    rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hs
    have ht' : W n * ∑ i ∈ radial X z, credit X z i ≤ 4 * (lines X).card := by omega
    rw [← total X z] at ht'
    omega
  · intro l hl
    refine le_antisymm (le_of_not_gt fun h => ?_) (off_hits X z (mem_sdiff.mp hl).1)
    have hs := sum_lt_sum (s := lines X \ radial X z)
      (fun _ hm => off_hits X z (mem_sdiff.mp hm).1) ⟨l,hl,h⟩
    rw [sum_const,smul_eq_mul,mul_comm] at hs
    have hh' := (Nat.add_lt_add_of_lt_of_le hs hr).trans_le (hits_sum X z)
    rw [← add_assoc,← mul_add,total] at hh'
    have ht' := Nat.mul_lt_mul_of_pos_left hh' hw
    rw [eq, mul_add, ← mul_assoc, mul_comm (W n) (n-2), add_mul] at ht'
    omega

lemma balanced {a b : ℕ} (hn : 7 ≤ n) (h : a + b ≤ n)
    (hprod : n*n/4 ≤ a*b) : a + b = n ∧ (a = n/2 ∨ a = (n+1)/2) := by
  have hu : 4 * (a*b) ≤ (a+b)*(a+b) := by
    rcases le_total a b with hab | hab
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
      nlinarith
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
      nlinarith
  have he : a + b = n := by
    by_contra hne
    have hh : a + b + 1 ≤ n := by omega
    have hk := Nat.mul_le_mul hh hh
    have hsn : n*n ≤ 4*(a*b)+3 := by omega
    have := Nat.mul_le_mul_left n hh
    nlinarith
  subst n
  refine ⟨rfl, ?_⟩
  by_contra hne
  have hsn : (a+b)*(a+b) ≤ 4*(a*b)+3 := by omega
  have : a+2 ≤ b ∨ b+2 ≤ a := by omega
  rcases this with ha | hb
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ha
    nlinarith
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
    nlinarith

lemma size {X : Fin n → E} {z : E} (hn : 8 ≤ n) {l : Line E} (hl : l ∈ radial X z)
    (eq : 2 * (crossing X z l).card + 4 * orig X l = W n * credit X z l) :
    (active X z).card = n ∧ ((grp X z l).card = n/2 ∨ (grp X z l).card = (n+1)/2) := by
  have hm : (active X z).card ≤ n := by
    simpa only [Fintype.card_fin] using card_le_univ (active X z)
  have h1 : 2*n < W n := by
    have := Nat.mul_le_mul_right n hn
    unfold W
    omega
  have h2 : n*n/4 + 2 ≤ W n := le_max_right _ _
  have ho : orig X l ≤ 1 := by unfold orig; split <;> omega
  have hg : grp X z l ⊆ active X z := filter_subset _ _
  rw [crossing,card_product,card_sdiff_of_subset hg,credit] at eq
  split at eq
  next he =>
    rw [he,one_mul,mul_one] at eq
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
    · rw [orig,if_neg hor] at eq
      omega
  next =>
    have ha : (grp X z l).card + ((active X z).card - (grp X z l).card) =
        (active X z).card := by
      have := card_le_card hg
      omega
    have hp : n*n/4 ≤ (grp X z l).card * ((active X z).card - (grp X z l).card) := by
      omega
    obtain ⟨ht,hb⟩ := balanced (by omega) (ha.le.trans hm) hp
    exact ⟨ha.symm.trans ht,hb⟩

lemma two {X : Fin n → E} {z : E} (hn : 7 ≤ n) (ha : (active X z).card = n)
    (hb : ∀ l ∈ radial X z, (grp X z l).card = n/2 ∨ (grp X z l).card = (n+1)/2) :
    (radial X z).card = 2 := by
  have ht : ∑ l ∈ radial X z, (grp X z l).card = n := by
    unfold grp
    rw [sum_card_fiberwise_eq_card_filter _ _ (fun i => line[ℝ, X i, z])]
    have h : (active X z).filter (fun i => line[ℝ, X i, z] ∈ radial X z) = active X z :=
      filter_true_of_mem fun i hi => mem_image.mpr ⟨i,hi,rfl⟩
    rw [h,ha]
  have lo : ∑ _l ∈ radial X z, n/2 ≤ ∑ l ∈ radial X z, (grp X z l).card := by
    exact sum_le_sum fun l hl => by have := hb l hl; omega
  have hi : ∑ l ∈ radial X z, (grp X z l).card ≤ ∑ _l ∈ radial X z, (n+1)/2 := by
    exact sum_le_sum fun l hl => by have := hb l hl; omega
  rw [sum_const,smul_eq_mul,ht] at lo hi
  by_contra h
  have : (radial X z).card ≤ 1 ∨ 3 ≤ (radial X z).card := by omega
  rcases this with h₁ | h₃
  · have := Nat.mul_le_mul_right ((n+1)/2) h₁
    omega
  · have := Nat.mul_le_mul_right (n/2) h₃
    omega

/-- Repeating an endpoint of a transverse line forces that line to survive
at least one more substitution than equality permits. -/
lemma distinct {X : Fin n → E} {z : E} (hn : 7 ≤ n) (ha : ∀ i, X i ≠ z)
    (ht : (radial X z).card = 2)
    (hoff : ∀ l ∈ lines X \ radial X z, (hits X z l).card = n-2) :
    Function.Injective X := by
  intro i j he
  by_contra hne
  have hex : ∃ k, line[ℝ, X k, z] ≠ line[ℝ, X i, z] := by
    by_contra! h
    have sub : radial X z ⊆ {line[ℝ, X i, z]} := by
      intro l hl
      obtain ⟨k,_,rfl⟩ := mem_image.mp hl
      exact mem_singleton.mpr (h k)
    have := card_le_card sub
    rw [card_singleton, ht] at this
    omega
  obtain ⟨k,hk⟩ := hex
  have hik : X i ≠ X k := by intro h; apply hk; rw [h]
  have htr : line[ℝ, X i, X k] ∉ radial X z := by
    intro h
    have hm := (through X z h).2
    have h₁ := (mem_filter.mp (hm i (ha i) (left_mem_affineSpan_pair ℝ _ _))).2
    have h₂ := (mem_filter.mp (hm k (ha k) (right_mem_affineSpan_pair ℝ _ _))).2
    exact hk (h₂.trans h₁.symm)
  have hline : line[ℝ, X i, X k] ∈ lines X := (mem_lines _).mpr ⟨i,k,hik,rfl⟩
  have hcard := hoff _ (mem_sdiff.mpr ⟨hline,htr⟩)
  have sub : univ.erase k ⊆ hits X z (line[ℝ, X i, X k]) := by
    intro u hu
    refine mem_filter.mpr ⟨mem_univ _,(mem_lines _).mpr ?_⟩
    have hku := (mem_erase.mp hu).1.symm
    by_cases hi : i = u
    · subst u
      refine ⟨j,k,?_⟩
      rw [Function.update_of_ne (Ne.symm hne), Function.update_of_ne hku, ← he]
      exact ⟨hik,rfl⟩
    · refine ⟨i,k,?_⟩
      rw [Function.update_of_ne hi, Function.update_of_ne hku]
      exact ⟨hik,rfl⟩
  have := card_le_card sub
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,hcard] at this
  omega

end Rigidity

/-- For at least eight entries, equality with positive line count forces
distinct points on two lines through the replacement point. The two
groups differ in size by at most one and neither contains the center. -/
theorem rigidity (X : Fin n → E) (z : E) (hn : 8 ≤ n) (hd : 0 < (lines X).card)
    (eq : W n * (∑ i, (lines (Function.update X i z)).card) =
      ((n - 2) * W n + 4) * (lines X).card) :
    Function.Injective X ∧ (∀ i, X i ≠ z) ∧ (radial X z).card = 2 ∧
      ∀ l ∈ radial X z, (grp X z l).card = n/2 ∨ (grp X z l).card = (n+1)/2 := by
  obtain ⟨hr,ho⟩ := Rigidity.tight (by omega) eq
  have hsize := fun l hl => Rigidity.size hn hl (hr l hl)
  have hb := fun l hl => (hsize l hl).2
  have hac : (active X z).card = n := by
    obtain ⟨l,hl⟩ := card_pos.mp hd
    obtain ⟨i,j,he,_⟩ := (mem_lines X).mp hl
    have hex : ∃ k, X k ≠ z := by
      by_contra! h
      exact he ((h i).trans (h j).symm)
    obtain ⟨k,hk⟩ := hex
    exact (hsize _ (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩)).1
  have ha : ∀ i, X i ≠ z := by
    have hu : active X z = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_univ,Fintype.card_fin,hac])
    intro i
    have hi : i ∈ active X z := by rw [hu]; exact mem_univ _
    exact (mem_filter.mp hi).2
  have ht := Rigidity.two (by omega) hac hb
  exact ⟨Rigidity.distinct (by omega) ha ht ho,ha,ht,hb⟩

namespace Rigidity
variable {X : Fin n → E} {z : E} {l m : Line E}

/-- Two different entries of one group determine the group line. -/
lemma same (hi : Function.Injective X) {i j : Fin n}
    (h₁ : i ∈ grp X z l) (h₂ : j ∈ grp X z l) (hne : i ≠ j) :
    line[ℝ, X i, X j] = l := by
  obtain ⟨ha,he⟩ := mem_filter.mp h₁
  have hj : X j ∈ l := by
    rw [← (mem_filter.mp h₂).2]
    exact left_mem_affineSpan_pair ℝ _ _
  rw [← he] at hj ⊢
  exact unique (left_mem_affineSpan_pair ℝ _ _) hj (mem_filter.mp ha).2 (hi.ne hne)

lemma original (hi : Function.Injective X) (h : 1 < (grp X z l).card) : l ∈ lines X := by
  obtain ⟨i,hi',j,hj,hne⟩ := one_lt_card.mp h
  exact (mem_lines _).mpr ⟨i,j,hi.ne hne,same hi hi' hj hne⟩

lemma across {i j : Fin n} (h₁ : i ∈ grp X z l) (h₂ : j ∈ grp X z m)
    (hne : l ≠ m) : line[ℝ, X i, X j] ∉ radial X z := by
  intro h
  have hm := (through X z h).2
  have e₁ := (mem_filter.mp (hm i (mem_filter.mp (mem_filter.mp h₁).1).2
    (left_mem_affineSpan_pair ℝ _ _))).2
  have e₂ := (mem_filter.mp (hm j (mem_filter.mp (mem_filter.mp h₂).1).2
    (right_mem_affineSpan_pair ℝ _ _))).2
  exact hne (((mem_filter.mp h₁).2.symm.trans e₁).trans (e₂.symm.trans (mem_filter.mp h₂).2))

lemma separated {i j : Fin n} (h₁ : i ∈ grp X z l) (h₂ : j ∈ grp X z m)
    (hne : l ≠ m) : X i ≠ X j := by
  intro e
  have h := (mem_filter.mp h₁).2
  rw [e] at h
  exact hne (h.symm.trans (mem_filter.mp h₂).2)

lemma transverse_inj (hi : Function.Injective X) (hne : l ≠ m) (hl : l ∈ radial X z)
    (hm : m ∈ radial X z) : Set.InjOn (key X) ↑(grp X z l ×ˢ grp X z m) := by
  rintro ⟨i,j⟩ hp ⟨k,u⟩ hq he
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  obtain ⟨h₃,h₄⟩ := mem_product.mp hq
  change line[ℝ, X i, X j] = line[ℝ, X k, X u] at he
  have hk : X k ∈ line[ℝ, X i, X j] := by rw [he]; exact left_mem_affineSpan_pair ℝ _ _
  have hu : X u ∈ line[ℝ, X i, X j] := by rw [he]; exact right_mem_affineSpan_pair ℝ _ _
  have hd : X i ≠ X j := separated h₁ h₂ hne
  have off : line[ℝ, X i, X j] ∉ radial X z := across h₁ h₂ hne
  refine Prod.ext ?_ ?_
  · change i = k
    by_contra h
    apply off
    rw [← unique (left_mem_affineSpan_pair ℝ _ _) hk hd (hi.ne h),same hi h₁ h₃ h]
    exact hl
  · change j = u
    by_contra h
    apply off
    rw [← unique (right_mem_affineSpan_pair ℝ _ _) hu hd (hi.ne h),same hi h₂ h₄ h]
    exact hm

lemma classify (ha : ∀ i, X i ≠ z) (hr : radial X z = {l,m}) (i : Fin n) :
    i ∈ grp X z l ∨ i ∈ grp X z m := by
  have h : i ∈ active X z := mem_filter.mpr ⟨mem_univ _,ha i⟩
  have e : line[ℝ, X i, z] ∈ radial X z := mem_image.mpr ⟨i,h,rfl⟩
  rw [hr,mem_insert,mem_singleton] at e
  exact e.imp (fun hl => mem_filter.mpr ⟨h,hl⟩) (fun hm => mem_filter.mpr ⟨h,hm⟩)

lemma lower (hi : Function.Injective X) (hne : l ≠ m) (hr : radial X z = {l,m})
    (hl : 1 < (grp X z l).card) (hm : 1 < (grp X z m).card) :
    (grp X z l).card * (grp X z m).card + 2 ≤ (lines X).card := by
  have h₁ : l ∈ radial X z := by simp [hr]
  have h₂ : m ∈ radial X z := by simp [hr]
  let P := grp X z l ×ˢ grp X z m
  have hd : Disjoint (P.image (key X)) (radial X z) := by
    refine disjoint_left.mpr ?_
    intro s hs
    obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp hs
    exact across (mem_product.mp hp).1 (mem_product.mp hp).2 hne
  have hs : P.image (key X) ∪ radial X z ⊆ lines X := by
    intro s hs
    rcases mem_union.mp hs with h | h
    · obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp h
      exact (mem_lines _).mpr ⟨i,j,separated (mem_product.mp hp).1 (mem_product.mp hp).2 hne,rfl⟩
    · rw [hr,mem_insert,mem_singleton] at h
      rcases h with rfl | rfl
      · exact original hi hl
      · exact original hi hm
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd,card_image_of_injOn (transverse_inj hi hne h₁ h₂),
    card_product,hr,card_insert_of_notMem (by simp [hne]),card_singleton] at hc
  exact hc

/-- Only the radial lines and the transverse pairs that avoid the
replaced index can contribute after a replacement. -/
lemma upper (hi : Function.Injective X) (ha : ∀ i, X i ≠ z)
    (hr : radial X z = {l,m}) (i : Fin n) :
    (lines (Function.update X i z)).card ≤
      ((grp X z l ×ˢ grp X z m).filter (fun p => p.1 ≠ i ∧ p.2 ≠ i)).card +
      (radial X z).card := by
  let P := (grp X z l ×ˢ grp X z m).filter (fun p => p.1 ≠ i ∧ p.2 ≠ i)
  have hrad (k : Fin n) : line[ℝ, X k, z] ∈ radial X z :=
    mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,ha k⟩,rfl⟩
  have hs : lines (Function.update X i z) ⊆ P.image (key X) ∪ radial X z := by
    intro s h
    obtain ⟨j,k,hjk,rfl⟩ := (mem_lines _).mp h
    have hne : j ≠ k := fun e => hjk (congrArg _ e)
    by_cases hj : j = i
    · subst j
      rw [Function.update_self,Function.update_of_ne hne.symm,Set.pair_comm]
      exact mem_union_right _ (hrad k)
    by_cases hk : k = i
    · subst k
      rw [Function.update_self,Function.update_of_ne hj]
      exact mem_union_right _ (hrad j)
    rw [Function.update_of_ne hj,Function.update_of_ne hk]
    rcases classify ha hr j with h₁ | h₁ <;> rcases classify ha hr k with h₂ | h₂
    · rw [same hi h₁ h₂ hne]
      exact mem_union_right _ (by simp [hr])
    · exact mem_union_left _ (mem_image.mpr ⟨(j,k),mem_filter.mpr
        ⟨mem_product.mpr ⟨h₁,h₂⟩,hj,hk⟩,rfl⟩)
    · rw [Set.pair_comm]
      exact mem_union_left _ (mem_image.mpr ⟨(k,j),mem_filter.mpr
        ⟨mem_product.mpr ⟨h₂,h₁⟩,hk,hj⟩,rfl⟩)
    · rw [same hi h₁ h₂ hne]
      exact mem_union_right _ (by simp [hr])
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))

lemma survival (P : Finset (Fin n × Fin n)) (hs : ∀ p ∈ P, p.1 ≠ p.2) :
    (∑ i : Fin n, (P.filter (fun p => p.1 ≠ i ∧ p.2 ≠ i)).card) = P.card * (n-2) := by
  have hc (i : Fin n) : (P.filter (fun p => p.1 ≠ i ∧ p.2 ≠ i)).card =
      ∑ p ∈ P, if p.1 ≠ i ∧ p.2 ≠ i then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
  simp_rw [hc]
  rw [sum_comm,← smul_eq_mul,← sum_const]
  refine sum_congr rfl ?_
  intro p hp
  have he : (univ.filter (fun i => p.1 ≠ i ∧ p.2 ≠ i)) = (univ.erase p.1).erase p.2 := by
    ext j
    simp [ne_comm, and_comm]
  rw [sum_boole,Nat.cast_id,he,card_erase_of_mem (mem_erase.mpr ⟨(hs p hp).symm,mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

lemma product {a b : ℕ} (hs : a + b = n) (ha : a = n/2 ∨ a = (n+1)/2) :
    a*b = n*n/4 := by
  have h : a = b ∨ a = b+1 ∨ b = a+1 := by omega
  subst n
  rcases h with rfl | rfl | rfl <;> symm <;>
    apply Nat.div_eq_of_lt_le <;> ring_nf <;> omega

end Rigidity

/-- All configurations of distinct points split evenly, up to parity, between
two lines through the replacement point attain the optimum for n ≥ 7. -/
theorem balanced_sharp (X : Fin n → E) (z : E) (hn : 7 ≤ n)
    (hi : Function.Injective X) (ha : ∀ i, X i ≠ z)
    (ht : (radial X z).card = 2)
    (hb : ∀ l ∈ radial X z, (grp X z l).card = n/2 ∨ (grp X z l).card = (n+1)/2) :
    W n * (∑ i, (lines (Function.update X i z)).card) =
      ((n - 2) * W n + 4) * (lines X).card := by
  obtain ⟨l,m,hne,hr⟩ := card_eq_two.mp ht
  have hl := hb l (by simp [hr])
  have hm := hb m (by simp [hr])
  have hsum : (grp X z l).card + (grp X z m).card = n := by
    have he : grp X z l ∪ grp X z m = univ := by
      exact eq_univ_of_forall fun i => mem_union.mpr (Rigidity.classify ha hr i)
    have hd : Disjoint (grp X z l) (grp X z m) := by
      refine disjoint_left.mpr fun i hil him => ?_
      exact Rigidity.separated hil him hne rfl
    rw [← card_union_of_disjoint hd,he,card_univ,Fintype.card_fin]
  have hp := Rigidity.product hsum hl
  have hw : W n = n*n/4+2 := by
    unfold W
    by_cases h : n = 7
    · subst n
      decide
    have := Nat.mul_le_mul_right n (show 8 ≤ n by omega)
    omega
  have hlo : W n ≤ (lines X).card := by
    rw [hw,← hp]
    exact Rigidity.lower hi hne hr (by omega) (by omega)
  have hu : ∑ i, (lines (Function.update X i z)).card ≤ (n-2)*W n+4 := by
    have hs := sum_le_sum (s := univ) fun i _ => Rigidity.upper hi ha hr i
    have hpairs : ∀ p ∈ grp X z l ×ˢ grp X z m, p.1 ≠ p.2 := by
      intro p hp h
      exact Rigidity.separated (mem_product.mp hp).1 (mem_product.mp hp).2 hne (congrArg X h)
    rw [sum_add_distrib,Rigidity.survival _ hpairs,card_product,hp,ht,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul] at hs
    refine hs.trans ?_
    rw [hw,mul_add,mul_comm (n*n/4)]
    omega
  refine le_antisymm ?_ (line_bound X z (by omega))
  exact (Nat.mul_le_mul_left _ hu).trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hlo)

/-- For n ≥ 8 the balanced two-line configurations are precisely the
equality cases with positive line count. -/
theorem rigidity_iff (X : Fin n → E) (z : E) (hn : 8 ≤ n) (hd : 0 < (lines X).card) :
    W n * (∑ i, (lines (Function.update X i z)).card) =
      ((n - 2) * W n + 4) * (lines X).card ↔
    Function.Injective X ∧ (∀ i, X i ≠ z) ∧ (radial X z).card = 2 ∧
      ∀ l ∈ radial X z, (grp X z l).card = n/2 ∨ (grp X z l).card = (n+1)/2 := by
  refine ⟨rigidity X z hn hd, ?_⟩
  rintro ⟨hi,ha,ht,hb⟩
  exact balanced_sharp X z (by omega) hi ha ht hb

end
end KMLine
