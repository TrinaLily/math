import LineCount.LineBound
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A planar configuration keeps all of its line counts under a linear embedding,
including each count after replacing one point. -/

namespace KMLine
open scoped Classical
noncomputable section

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {n q : ℕ}

theorem lines_card_map (f : E →ₗ[ℝ] F) (hf : Function.Injective f) (X : Fin n → E) :
    (lines (f ∘ X)).card = (lines X).card := by
  have hmap : lines (f ∘ X) = (lines X).image (AffineSubspace.map f.toAffineMap) := by
    unfold lines
    rw [Finset.image_image]
    simp only [Function.comp_def, ne_eq, hf.eq_iff, AffineSubspace.map_span,
      Set.image_insert_eq, Set.image_singleton, LinearMap.coe_toAffineMap]
  rw [hmap]
  apply Finset.card_image_of_injective
  intro A B h
  ext x
  have hinj : Function.Injective f.toAffineMap := hf
  rw [← AffineSubspace.mem_map_iff_mem_of_injective hinj, h,
    AffineSubspace.mem_map_iff_mem_of_injective hinj]

theorem updated_lines_card_map (f : E →ₗ[ℝ] F) (hf : Function.Injective f)
    (X : Fin n → E) (z : E) (i : Fin n) :
    (lines (Function.update (f ∘ X) i (f z))).card =
      (lines (Function.update X i z)).card := by
  have he : Function.update (f ∘ X) i (f z) = f ∘ Function.update X i z := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]
  rw [he, lines_card_map f hf]

/-- Embed the two coordinates into the first two entries and append zeros. -/
def planeMap (q : ℕ) : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin q) where
  toFun p := WithLp.toLp 2 (fun i : Fin q =>
    if i.val = 0 then p.1 else if i.val = 1 then p.2 else 0)
  map_add' p r := by
    ext i
    by_cases h : i.val = 0 <;> by_cases g : i.val = 1 <;> simp [h, g]
  map_smul' a p := by
    ext i
    by_cases h : i.val = 0 <;> by_cases g : i.val = 1 <;> simp [h, g]

theorem planeMap_injective (hq : 2 ≤ q) : Function.Injective (planeMap q) := by
  intro p r h
  apply Prod.ext
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin q) => v ⟨0, by omega⟩) h
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin q) => v ⟨1, by omega⟩) h

theorem euclidean_embedding (hq : 2 ≤ q) :
    ∃ f : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin q), Function.Injective f ∧
      (∀ {m : ℕ} (X : Fin m → ℝ × ℝ), (lines (f ∘ X)).card = (lines X).card) ∧
      (∀ {m : ℕ} (X : Fin m → ℝ × ℝ) (z : ℝ × ℝ) (i : Fin m),
        (lines (Function.update (f ∘ X) i (f z))).card =
          (lines (Function.update X i z)).card) :=
  ⟨planeMap q, planeMap_injective hq,
    fun X => lines_card_map _ (planeMap_injective hq) X,
    fun X z i => updated_lines_card_map _ (planeMap_injective hq) X z i⟩

end
end KMLine
