import P.IntegralConditionOfDvd_M96529
import P.ExistsUniformTraceBound_M06476

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix

open NumberField Height Module ArithmeticAnalysis

variable {g N M : ℕ}

theorem theta_product_of_orbit_approximation (hP : local_factor_finite_matrix_condition) (hC : exists_congruent_nonzero_automorphic_value) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    {c : ℕ} (h : ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ) l χ u w (α β : ℂ),
      Adj_101 Ω → relation_map_condition χ → α ≠ 0 → theta_coordinate_products N M (torsion_card_le_degree_pow M l) χ (exists_glued_residue_data Ω) ∘ .inr ∘ .inl = α • (i ∘ u) →
      theta_coordinate_products N M (torsion_card_le_degree_pow M l) χ (exists_glued_residue_data Ω) ∘ .inr ∘ .inr = β • (i ∘ w) → logHeight u ≤ logHeight w + c * finrank ℚ L) :
    uniform_dimension_bound_2 g N M c := by
  rintro L _ _ z l w ⟨μ, -, hw⟩
  obtain ⟨κ, h_ne_zero_319, hy⟩ := z.torsion_subgroup_reduction
  obtain ⟨χ, m, n⟩ := holomorphic_norm_ne_zero hP hC hM h₄ z.exi_130
  have exists_rational_intertwiner_of_weight_vanishing (b) : EvenAutomorphicFunctionConditions z.Ω (field_range_le_of_ratios_generate b) = κ * z.i (z.y b) := congrFun hy b
  have tendsto_diagonal_of_uniform (b) : exists_glued_residue_data z.Ω (field_range_le_of_ratios_generate b) none = κ * z.i (z.y b) := (hP g _ z.exi_130 _).1.trans (exists_rational_intertwiner_of_weight_vanishing b)
  have ne (c) : z.y (χ c) ≠ 0 := fun o => n c (by rw [exists_rational_intertwiner_of_weight_vanishing, o, map_zero, mul_zero])
  have padic_field_derivation : matrix_index_size g ≠ 0 := by
    unfold matrix_index_size
    positivity
  have k := h L z.i z.Ω l χ (z.y ^ ((g + 2) * matrix_index_size g + 1)) (fun x => (w ^ matrix_index_size g) x.1 * z.y x.2)
    ((∏ c, EvenAutomorphicFunctionConditions z.Ω (field_range_le_of_ratios_generate (χ c))) ^ 4 * κ ^ ((g + 2) * matrix_index_size g + 1)) ((M ^ g * μ) ^ matrix_index_size g * κ) z.exi_130 m
    (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => n c)) (pow_ne_zero _ h_ne_zero_319))
    (funext fun b => by simp [theta_coordinate_products, tendsto_diagonal_of_uniform, exists_rational_intertwiner_of_weight_vanishing, mul_pow, mul_assoc]) (funext fun ⟨I, b⟩ => by
      change (M ^ g * tangent_1 N z.Ω (torsion_card_le_degree_pow M l) I) ^ matrix_index_size g * exists_glued_residue_data z.Ω (field_range_le_of_ratios_generate b) none = _
      simp only [hw, tendsto_diagonal_of_uniform, Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, Pi.pow_apply, map_pow, mul_pow]
      ring)
  have frame_residual := logHeight_nonneg z.y
  have u : logHeight (fun x : _ × _ => (w ^ matrix_index_size g) x.1 * z.y x.2) ≤ matrix_index_size g * logHeight w + logHeight z.y := by
    rw [← logHeight_pow]
    rcases eq_or_ne (w ^ matrix_index_size g) 0 with o | o
    · rw [o]
      simpa [← Pi.zero_def] using frame_residual
    · exact (logHeight_fun_mul_eq o (Function.ne_iff.2 ⟨_, ne (0, 0)⟩)).le
  have D1 : (1 : ℝ) ≤ matrix_index_size g := Nat.one_le_cast.2 padic_field_derivation.bot_lt
  rw [logHeight_pow] at k
  push_cast at k
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le D1)
  nlinarith [mul_le_mul_of_nonneg_right D1 (by positivity : (0 : ℝ) ≤ c * finrank ℚ L)]

theorem computable_matrix_size_bound_1 {α : Type} [Primcodable α] {g M R : α → ℕ} (hg : Computable g) (hM : Computable M)
    (hR : Computable R) : Computable fun x => three_parameter_matrix_size_bound (g x) (M x) (R x) := by
  unfold three_parameter_matrix_size_bound matrix_level_bound matrix_dimension_bound_3 iterated_degree_bound matrix_dimension matrix_index_size
  fun_prop

end NumberFieldEmbeddings_1
