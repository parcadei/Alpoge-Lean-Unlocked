module

public import P.ExistsBoundAfterMatrixMap_M80787

@[expose] public section

open Matrix
noncomputable section
namespace Ari_102
universe u
variable {K : Type} [Field K] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem exists_matrix_inner_inverse (t : Matrix μ κ K) : ∃ b : Matrix κ μ K, t * b * t = t := by
  classical
  obtain ⟨g, hg⟩ := t.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g', hg'⟩ := g.exists_extend
  refine ⟨LinearMap.toMatrix' g', Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  have h₁ := congrArg Subtype.val (LinearMap.congr_fun hg (t.mulVecLin.rangeRestrict x))
  have h₂ := LinearMap.congr_fun hg' (t.mulVecLin.rangeRestrict x)
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  exact (congrArg t.mulVecLin h₂).trans h₁

theorem exists_uniform_indep_residue_pair [DecidableEq κ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) : ∃ (a : Matrix ι κ K) (b : Matrix κ μ K), s * a + b * t = 1 := by
  obtain ⟨b, hb⟩ := exists_matrix_inner_inverse t
  have h₀ : t * (1 - b * t) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hb, sub_self]
  choose a ha using fun j => h (fun i => (1 - b * t : Matrix κ κ K) i j) (funext fun m => congrFun₂ h₀ m j)
  refine ⟨Matrix.of fun i j => a j i, b, eq_sub_iff_add_eq.1 ?_⟩
  ext i j
  exact congrFun (ha j) i

namespace int_102.Sub
variable {M : int_102.{u} K}

theorem kernel_eq_image_of_exact {s : Matrix κ ι K} {t : Matrix μ κ K} (h₀ : t * s = 0)
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) : exi_108 t (⊥ : M.Sub μ) = map s ⊤ := by
  classical
  obtain ⟨a, b, hab⟩ := exists_uniform_indep_residue_pair h
  refine le_antisymm (fun x hx => ?_) ?_
  · have hx' : arithmeticAction_1 M.W t x = 0 := hx
    have := one_matrix_action (R := K) x
    rw [← hab, witt_action_add, matrix_mul_action_eq_comp_apply, matrix_mul_action_eq_comp_apply, hx', map_zero, add_zero] at this
    exact ⟨_, trivial, this⟩
  · rintro _ ⟨y, -, rfl⟩
    change arithmeticAction_1 M.W t (arithmeticAction_1 M.W s y) = 0
    rw [matrix_action_comp_1, h₀, zero_matrix_action]

theorem comap_bot_of_trivial_kernel {t : Matrix μ κ K} (h : ∀ x, t *ᵥ x = 0 → x = 0) : exi_108 t (⊥ : M.Sub μ) = ⊥ := by
  rw [kernel_eq_image_of_exact (s := (0 : Matrix κ Unit K)) (Matrix.mul_zero t) fun x hx => ⟨0, by simp [h x hx]⟩,
    map_zero_matrix]

theorem map_top_of_surjective_1 {s : Matrix κ ι K} (h : Function.Surjective s.mulVec) : map s (⊤ : M.Sub ι) = ⊤ := by
  rw [← kernel_eq_image_of_exact (t := (0 : Matrix Unit κ K)) (Matrix.zero_mul s) fun x _ => h x, matrix_preimage_zero]

end int_102.Sub
end Ari_102
