module

public import P.ExistsBoundAfterMatrixMap_M80787

@[expose] public section

open Matrix
noncomputable section
namespace Ari_102
universe u
variable {K : Type} [Field K] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

private lemma matrix_ext_mul_vec_5 {m n : Type} [Fintype n] {A B : Matrix m n K}
    (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B := by
  classical
  exact Matrix.ext_of_mulVec_single fun i => h _

theorem exists_matrix_inner_inverse (t : Matrix μ κ K) : ∃ b : Matrix κ μ K, t * b * t = t := by
  classical
  set f := Matrix.mulVecLin t
  obtain ⟨g₁, hg₁⟩ :=
    f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g₂, hg₂⟩ :=
    f.range.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨LinearMap.toMatrix' (g₁ ∘ₗ g₂), matrix_ext_mul_vec_5 fun x => ?_⟩
  have e : g₂ (f x) = f.rangeRestrict x := LinearMap.congr_fun hg₂ (f.rangeRestrict x)
  simp [← Matrix.mulVec_mulVec]
  exact e ▸ congrArg Subtype.val (LinearMap.congr_fun hg₁ _)

theorem exists_uniform_indep_residue_pair [DecidableEq κ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) :
    ∃ (a : Matrix ι κ K) (b : Matrix κ μ K), s * a + b * t = 1 := by
  obtain ⟨a, ha⟩ := exists_matrix_inner_inverse s
  obtain ⟨b, hb⟩ := exists_matrix_inner_inverse t
  refine ⟨a * (1 - b * t), b, eq_sub_iff_add_eq.mp (matrix_ext_mul_vec_5 fun x => ?_)⟩
  obtain ⟨y, hy⟩ := h ((1 - b * t) *ᵥ x) (by
    simp [Matrix.mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, hb])
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hy]
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ha]

namespace int_102.Sub
variable {M : int_102.{u} K}

theorem kernel_eq_image_of_exact {s : Matrix κ ι K} {t : Matrix μ κ K} (h₀ : t * s = 0)
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) : exi_108 t (⊥ : M.Sub μ) = map s ⊤ := by
  classical
  obtain ⟨a, b, hab⟩ := exists_uniform_indep_residue_pair h
  ext x
  simp
  refine ⟨fun hx => ⟨arithmeticAction_1 M.W a x, ?_⟩, by rintro ⟨y, rfl⟩; rw [matrix_action_comp_1, h₀, zero_matrix_action]⟩
  rw [matrix_action_comp_1, eq_sub_of_add_eq hab, matrix_action_sub, one_matrix_action, matrix_mul_action_eq_comp_apply, hx, map_zero, sub_zero]

theorem comap_bot_of_trivial_kernel {t : Matrix μ κ K} (h : ∀ x, t *ᵥ x = 0 → x = 0) :
    exi_108 t (⊥ : M.Sub μ) = ⊥ := by
  rw [kernel_eq_image_of_exact (s := (0 : Matrix κ κ K)) (Matrix.mul_zero t)
    fun x hx => ⟨0, by rw [h x hx, Matrix.zero_mulVec]⟩, map_zero_matrix]

theorem map_top_of_surjective_1 {s : Matrix κ ι K} (h : Function.Surjective s.mulVec) :
    map s (⊤ : M.Sub ι) = ⊤ := by
  rw [← kernel_eq_image_of_exact (t := (0 : Matrix κ κ K)) (Matrix.zero_mul s) fun x _ => h x,
    matrix_preimage_zero]

end int_102.Sub
end Ari_102
