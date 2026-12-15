module
public import P.FieldExtensionCondition_M12133

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith
open Ari_102 NumberField

theorem four_mul_cube_le_primitive_constant (d : ℕ) : 4 * ((d : ℝ) + 1) ^ 3 ≤ (primitiveElementConstant_1 d : ℝ) := by
  unfold primitiveElementConstant_1
  push_cast
  have : 0 ≤ ((d : ℝ) + 1) ^ 3 := by positivity
  linarith

theorem twice_succ_le_primitive_constant (d : ℕ) : 2 * ((d : ℝ) + 1) ≤ (primitiveElementConstant_1 d : ℝ) := by
  unfold primitiveElementConstant_1
  push_cast
  have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h2 : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith

theorem exists_monic_field_presentation : arithmetic_evaluation_bound_1 := by
  intro h_loc_20957 hMin h_le_8653 h_loc_21030 F _ _ d hd
  have hX : 0 ≤ fueter_polya_constant_1 F := zero_le_one.trans (one_le_fueter_polya_constant F)
  obtain ⟨θ, exists_weighted_homogeneous_monic_relation, hθ⟩ := h_loc_20957 F d hd
  obtain ⟨f, h_monic_17, hfd, scaled_root_bound, hind, h_arg_8995⟩ := hMin F d θ hd exists_weighted_homogeneous_monic_relation hθ
  obtain ⟨Δ, eva_108, h_loc_9115, h_le_6381, h_loc_18213⟩ := h_le_8653 F d θ f hd h_monic_17 hfd scaled_root_bound hind hθ
  choose c hc using h_loc_18213
  have huniq : ∀ v w : Fin d → ℤ,
      ∑ a : Fin d, v a • θ ^ (a : ℕ) = ∑ a : Fin d, w a • θ ^ (a : ℕ) → v = w := by
    intro v w h
    have h0 : ∑ a : Fin d, (v - w) a • θ ^ (a : ℕ) = 0 := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self]
    funext a
    have := Fintype.linearIndependent_iff.1 hind (v - w) h0 a
    simpa [sub_eq_zero] using this
  have log_height_add_le_of_finrank_le : ∀ x y : 𝓞 F, c (x + y) = c x + c y := by
    intro x y
    apply huniq
    rw [← hc (x + y)]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [← hc x, ← hc y, mul_add]
  let co : 𝓞 F →+ (Fin d → ℤ) := AddMonoidHom.mk' c log_height_add_le_of_finrank_le
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ x, co x = c x := fun _ => rfl
  refine ⟨θ, f, Δ, co, ?_⟩
  exact
    { rank := hd
      monic := h_monic_17
      nat_degree_eq_1 := hfd
      root := scaled_root_bound
      indep := hind
      exists_integer_of_power_basis_exists_root := h_loc_9115
      ne := eva_108
      derivation_prod_le_log_bound := le_trans h_le_6381 (mul_le_mul_of_nonneg_right (four_mul_cube_le_primitive_constant d) hX)
      coeff_le_log_bound := h_arg_8995
      hθ := le_trans hθ (mul_le_mul_of_nonneg_right (twice_succ_le_primitive_constant d) hX)
      coord := fun x => by rw [co_mul_vec_eq_map_of_real_mul_vec]; exact hc x
      coeff_le_log_house_add := fun x a => by
        rw [co_mul_vec_eq_map_of_real_mul_vec]
        exact h_loc_21030 F d θ f Δ hd h_monic_17 hfd scaled_root_bound hind hθ eva_108 h_le_6381 x (c x) (hc x) a }

end w_arith
