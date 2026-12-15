module
public import P.ExistsChainApproximationExponent_M37773
public import P.SumSqNormInnerMatrixMulVecEq_M43688
public import P.IndexedValueRestrict_M91168
public import P.CardGaloisEqCardIndex_M53327
import P.ExistsMaximalIdealOfValuation_M25131
import P.UniformBasisCoordinates_M00621
import P.BackwardLiftEqRecursive_M16660

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.IntegralBasisPrimeParameters
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_projective_chain_exponent (hR : com_125.Field.Quantitative_1.galois_number_field_condition_4 L) : ∃ c : ℕ, ∀ (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset)
    (p₀ : PadicComplexValuation L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset)
    (C : ProjectiveKobayashiChain g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.AuxiliarySizeBounds w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    ∀ (ExtendedLieSubalgebraData : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.EquivariantApproximation sc.ω τ' (G.MonotoneOrbitBounds k) sc.n (C.S r τ').concatenate_intervals G₀ G₀ e₀ sc.τ ε₀)
      (coordinate_relation_set : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.EquivariantApproximation sc.ω τ' (G.M k) sc.n (C.S r τ').concatenate_intervals G₀ G₀ e₀ sc.τ ε₀),
      dist ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • G.galois_approximation_vector w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set))
          ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData)) ≤
        G.n * g.β / sc.T := by
  obtain ⟨c, hc⟩ := exists_chain_approximation_exponent hR
  exact ⟨c, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF ExtendedLieSubalgebraData coordinate_relation_set => tower_approximation_of_size_bounds w G C hF G.exi_138 G.M ExtendedLieSubalgebraData coordinate_relation_set
    (fun j hj => G.uniform_basis_coordinates hj.le) (fun j hj => G.reconstruct_basis_coordinates_mod hj.le)
    (fun k hk => (hc w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk).1)⟩

theorem exists_galois_chain_bound (hR : com_125.Field.Quantitative_1.galois_number_field_condition_4 L) : ∃ c : ℕ, ∀ (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset)
    (p₀ : PadicComplexValuation L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset)
    (C : ProjectiveKobayashiChain g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.AuxiliarySizeBounds w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    ∀ (ExtendedLieSubalgebraData : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.EquivariantApproximation sc.ω τ' (G.MonotoneOrbitBounds k) sc.n (C.S r τ').concatenate_intervals G₀ G₀ e₀ sc.τ ε₀)
      (γ : residue_coordinate_space),
      (∀ k < G.n, prime_power_lift_condition_reindex γ (G.X k) = w.galois_translate 1 (G.X k) fun o => G.scaled_coordinate_measure k * w.conjugate_integer_family 1 G.R o) →
      dist ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • (γ • G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData)))
          ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData)) ≤
        2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := exists_chain_approximation_exponent hR
  refine ⟨c, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF ExtendedLieSubalgebraData γ hγ => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos G.n with form_nonneg_of_mem | hnpos
  · have h0 : G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData = 0 := by simp [point_x_coord, form_nonneg_of_mem, prime_power_fiber_scaling_finset_sum]
    rw [h0, pri_109]
    simp [form_nonneg_of_mem]
  obtain ⟨γ₀, h_arg_1800, -, -, -, h_arg_3217⟩ := G.reindex_admissible_parameter_pair
  let ν : w.W.M.F → (w.exists_alg_closed_valuation_extension p₀).T.toCommensurableSublatticeFamily.X := fun y => (w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • y)
  have h_loc_17816 : ∀ (h : residue_coordinate_space) (y : w.W.M.F), ν (h • y) = (w.exists_universal_polynomial_system p₀).ordered_iso_apply_mem h (ν y) := by
    intro h y
    show (w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • h • y) = (w.exists_universal_polynomial_system p₀).ordered_iso_apply_mem h ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • y))
    rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, ← NormalizedMeasureAction.permutation_smul]
    exact w.toMaskedCoefficientBounds.equivariant_permutation p₀ h (g.β.toNNReal • y)
  let x₀ := G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData
  let S₀ := prime_power_fiber_scaling_finset_sum (Finset.range G.n ×ˢ Finset.univ) fun h_arg_3102 : ℕ × (L ≃ₐ[ℚ] L) =>
    (ExtendedLieSubalgebraData (G.n - h_arg_3102.1) h_arg_3102.1 h_arg_3102.2).Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.MonotoneOrbitBounds h_arg_3102.1) (G.small (G.witt_root_polynomial_bounds 0) h_arg_3102.1 o)
  let S₁ := prime_power_fiber_scaling_finset_sum (Finset.range G.n ×ˢ Finset.univ) fun h_arg_3102 : ℕ × (L ≃ₐ[ℚ] L) =>
    (ExtendedLieSubalgebraData (G.n - h_arg_3102.1) h_arg_3102.1 h_arg_3102.2).Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.MonotoneOrbitBounds h_arg_3102.1) (G.small (G.witt_root_polynomial_bounds 1) h_arg_3102.1 o)
  let P₁ := prime_power_fiber_scaling_finset_sum (Finset.range G.n ×ˢ Finset.univ) fun h_arg_3102 : ℕ × (L ≃ₐ[ℚ] L) =>
    (ExtendedLieSubalgebraData (G.n - h_arg_3102.1) h_arg_3102.1 h_arg_3102.2).Y (prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (G.X h_arg_3102.1)))
  have h_ne_zero_8 : G.small (G.witt_root_polynomial_bounds 0) = G.small (fun _ => 0) := by
    congr 1
    funext o
    simp [witt_root_polynomial_bounds]
  have h_loc_5334 : γ₀ • x₀ = S₀ := by
    show γ₀ • prime_power_fiber_scaling_finset_sum _ _ = _
    rw [smul_finset_sum_character_1]
    refine finset_sum_character_congr_1 fun h_arg_3102 h_ne_zero_831 => ?_
    have hk' : h_arg_3102.1 < G.n := Finset.mem_range.1 (Finset.mem_product.1 h_ne_zero_831).1
    rw [(ExtendedLieSubalgebraData (G.n - h_arg_3102.1) h_arg_3102.1 h_arg_3102.2).eqv γ₀ (G.X h_arg_3102.1) (G.siegel_uniformization_coordinate_2 hk'), h_arg_1800 h_arg_3102.1 hk', h_ne_zero_8]
  have hP₁ : γ₀ • γ • x₀ = P₁ := by
    show γ₀ • γ • prime_power_fiber_scaling_finset_sum _ _ = _
    rw [smul_finset_sum_character_1, smul_finset_sum_character_1]
    refine finset_sum_character_congr_1 fun h_arg_3102 h_ne_zero_831 => ?_
    have hu := G.siegel_uniformization_coordinate_2 (Finset.mem_range.1 (Finset.mem_product.1 h_ne_zero_831).1)
    rw [(ExtendedLieSubalgebraData (G.n - h_arg_3102.1) h_arg_3102.1 h_arg_3102.2).eqv γ (G.X h_arg_3102.1) hu, (ExtendedLieSubalgebraData (G.n - h_arg_3102.1) h_arg_3102.1 h_arg_3102.2).eqv γ₀ _ (hu.prime_power_lift_condition_reindex γ)]
  have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := by
    rw [← hP₁, ← h_loc_5334, h_loc_17816 γ₀ (γ • x₀), h_loc_17816 γ₀ x₀]
    exact (((w.exists_universal_polynomial_system p₀).isometry_action γ₀).dist_eq _ _).symm
  have h_loc_18716 : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (prime_power_fiber_scaling_finset_sum (Finset.range G.n ×ˢ Finset.univ) fun h_arg_3102 : ℕ × (L ≃ₐ[ℚ] L) =>
        (ExtendedLieSubalgebraData (G.n - h_arg_3102.1) h_arg_3102.1 h_arg_3102.2).Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.MonotoneOrbitBounds h_arg_3102.1) (G.small (G.witt_root_polynomial_bounds c') h_arg_3102.1 o)))
        (ν x₀) ≤ G.n * g.β / sc.T := by
    intro c' hc'
    let v : ℕ → characteristic_locus → 𝓞 L := fun j =>
      if j = G.n then fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (G.R o) else G.small (G.witt_root_polynomial_bounds c') j
    have wed_100 : ∀ j < G.n, v j = G.small (G.witt_root_polynomial_bounds c') j := fun j hj => if_neg (by omega)
    have key := tower_approximation_of_size_bounds w G C hF v G.MonotoneOrbitBounds ExtendedLieSubalgebraData ExtendedLieSubalgebraData
      (fun j hj => by rw [wed_100 j hj]; exact G.small_basis_coordinates_mod hc' hj)
      (fun j hj => by rw [wed_100 j hj]; exact G.small_set_preimage hc' hj)
      (fun k hk x x' h1 h2 => (hc w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk).2 c' hc' x x' h1
        (by rw [wed_100 k hk] at h2; exact h2))
    rwa [finset_sum_character_congr_1 fun h_arg_3102 h_ne_zero_831 => by
      rw [wed_100 h_arg_3102.1 (Finset.mem_range.1 (Finset.mem_product.1 h_ne_zero_831).1)]] at key
  have h_loc_21451 : ∀ y : w.W.M.F, y = P₁ ∨ y = S₁ → (g.β.toNNReal • y).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rintro y (rfl | rfl) <;> rw [Mri_100.residue_weight_eq_succ, projection_finset_sum_eq_zero _ _ fun h_arg_3102 h_ne_zero_831 => ?_, mul_zero]
    · exact (ExtendedLieSubalgebraData _ _ _).mul_volume_ball_le_lintegral_of_circle_average w (((G.siegel_uniformization_coordinate_2 (Finset.mem_range.1 (Finset.mem_product.1 h_ne_zero_831).1)).prime_power_lift_condition_reindex γ).prime_power_lift_condition_reindex γ₀)
    · exact (ExtendedLieSubalgebraData _ _ _).mul_volume_ball_le_lintegral_of_circle_average w (G.small_basis_coordinates_mod (Or.inr rfl) (Finset.mem_range.1 (Finset.mem_product.1 h_ne_zero_831).1))
  have hβ : (g.β.toNNReal : ℝ) = g.β := Real.coe_toNNReal _ g.beta_condition.le
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by
    have := (w.is_transcendence_basis_sum_elim 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have h_lt_327 : ∀ k < G.n, thi_100 (fun o => w.conjugate_integer_family 1 (prime_power_lift_condition_reindex γ₀ (w.galois_translate 1 (G.X k) fun o => G.scaled_coordinate_measure k * w.conjugate_integer_family 1 G.R o)) o ≠
      G.small (w.conjugate_integer_family 1 G.R) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ) := by
    intro k hk
    refine (h_arg_3217 k hk).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have : (0 : ℝ) ≤ 2 * G.n := by positivity
    nlinarith
  have h_loc_6260 : dist (ν P₁) (ν S₁) ≤ g.β * (20 * sc.e) := by
    have h1 := ((w.exists_alg_closed_valuation_extension p₀).filtration_projection_properties (g.β.toNNReal • P₁) (g.β.toNNReal • S₁)).1
    have h_mem_2130 : ∀ y : w.W.M.F, y.mul_volume_ball_le_lintegral_of_circle_average = 0 → y.exists_maximal_ideal_of_valuation = y := fun y hy => by
      unfold Mri_100.exists_maximal_ideal_of_valuation
      rw [hy, neg_zero, Mri_100.scalar_action_zero]
    rw [h_mem_2130 _ (h_loc_21451 _ (Or.inl rfl)), h_mem_2130 _ (h_loc_21451 _ (Or.inr rfl)), MetricCone.dist_smul_smul, hβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (equivariant_approximation_truncation w G C hF hnpos ExtendedLieSubalgebraData γ γ₀ hγ h_lt_327) g.beta_condition.le)
  have h1 := h_loc_18716 1 (Or.inr rfl)
  have h0 := h_loc_18716 0 (Or.inl rfl)
  have hn1 : (1 : ℝ) ≤ G.n := by exact_mod_cast hnpos
  have he : 0 ≤ sc.e := sc.ramification_index_pos.le
  have h_lt_186 : 0 ≤ g.β := g.beta_condition.le
  calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := iso
    _ ≤ dist (ν P₁) (ν S₁) + dist (ν S₁) (ν x₀) + dist (ν x₀) (ν S₀) := dist_triangle4 _ _ _ _
    _ ≤ g.β * (20 * sc.e) + G.n * g.β / sc.T + G.n * g.β / sc.T := by
        rw [dist_comm (ν x₀) (ν S₀)]
        gcongr
    _ ≤ 2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
        have : g.β * (20 * sc.e) ≤ 20 * G.n * sc.e * g.β := by nlinarith [mul_nonneg he h_lt_186]
        have e2 : 2 * G.n * g.β / sc.T = G.n * g.β / sc.T + G.n * g.β / sc.T := by ring
        linarith

end com_125.Field.IntegralBasisPrimeParameters
