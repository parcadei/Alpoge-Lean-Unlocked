import P.ExistsGluedResidueData_M63090

set_option autoImplicit false
noncomputable section

namespace SmoothHypersurfaces_1.centralizes_rational_vector

namespace constraint_indicator_product
variable {κ V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (w : ℕ → κ → ℝ) (hw : ∀ j a, 0 ≤ w j a)

def square_summable_submodule : Submodule ℂ (lp (fun _ : κ => V) 2) where
  carrier := {u | ∀ j, Summable fun a => w j a * ‖u a‖ ^ 2}
  zero_mem' := fun j => by simp [summable_zero]
  add_mem' := fun {u v} hu wed_100 j => by
    refine Summable.of_nonneg_of_le (fun a => mul_nonneg (hw j a) (sq_nonneg _)) (fun a => ?_) (((hu j).add (wed_100 j)).mul_left 2)
    have h1 : ‖(u + v) a‖ ≤ ‖u a‖ + ‖v a‖ := norm_add_le (u a) (v a)
    have h2 : ‖(u + v) a‖ ^ 2 ≤ 2 * (‖u a‖ ^ 2 + ‖v a‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (by nlinarith [sq_nonneg (‖u a‖ - ‖v a‖)])
    exact (mul_le_mul_of_nonneg_left h2 (hw j a)).trans_eq (by ring)
  smul_mem' := fun c u hu j => by
    refine ((hu j).mul_left (‖c‖ ^ 2)).congr fun a => ?_
    have : ‖(c • u) a‖ = ‖c‖ * ‖u a‖ := norm_smul c (u a)
    rw [this]
    ring

def co : square_summable_submodule (V := V) w hw →ₗ[ℂ] κ → V where
  toFun u := fun a => u.1 a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end constraint_indicator_product

theorem norm_bound_finite_family : submodule_norm_condition_2 := by
  intro ι V _ _ _ _
  have hw : ∀ (j : ℕ) (α : ι → ℕ), 0 ≤ (1 + ∑ i, (α i : ℝ)) ^ j := fun j α => by positivity
  refine ⟨constraint_indicator_product.square_summable_submodule (V := V) _ hw, inferInstance, inferInstance, constraint_indicator_product.co _ hw, fun u v => lp.hasSum_inner u.1 v.1, fun f => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨u, rfl⟩
    exact u.2
  · have m : Memℓp f 2 := memℓp_gen (by simpa using h 0)
    exact ⟨⟨⟨f, m⟩, h⟩, rfl⟩

end SmoothHypersurfaces_1.centralizes_rational_vector
