module
public import P.EquivariantChainEstimate_M17621
public import P.BilinearDifferenceLeNormMulDist_M33987
import P.CardBasisEqFinrank_M72526
import P.NormKroneckerEqMul_M07387
import P.DistNormalizeLeOfZero_M88122
import P.EventFunctionalMono_M01722

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_disagreement_estimate (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) {Γ : Type} [Fintype Γ] [Nonempty Γ] {V Y' : characteristic_locus → Γ}
    (hV : Loc V) (hY : Loc Y') (γ : residue_coordinate_space) (pB elimination_ideal J₀ : w.W.M.F) (β : ℝ≥0) {T τ h_arg_5939 h_loc_8015 K : ℝ}
    (hτ : thi_100 (fun o => prime_power_lift_condition_reindex γ V o ≠ Y' o) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log 2 + Real.log (Fintype.card Γ) ≤ T)
    (blo_104 : (β : ℝ) * matrix_family_bilinear_form (witt_lift_matrix_condition w.W V) J₀ - K ≤ matrix_family_bilinear_form (witt_lift_matrix_condition w.W V) (β • pB))
    (h_loc_15676 : dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • pB)) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) ≤ h_arg_5939)
    (hshift : dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • (γ • elimination_ideal))) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) ≤ h_loc_8015) :
    (β : ℝ) * matrix_family_bilinear_form (witt_lift_matrix_condition w.W V) J₀ - (K + √T * (h_arg_5939 + h_loc_8015) + 2 * exists_uniform_approximation_exponent τ T * (β * isi_100 elimination_ideal)) ≤
      (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W Y') ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) := by
  have hm : Ari_102.paired_integrals_eq_diagonal (w.W.M.Sub Unit) = 1 := Fin_101.weight_integral_eq_double_sum.trans w.W.mass
  have h_loc_5194 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_loc_21451 : ∀ {Z : characteristic_locus → Γ}, Loc Z → (witt_lift_matrix_condition w.W Z).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun int_109 => (w.W.eventual_residue_invariants (eventual_residue_model_of_local int_109)).1
  have h_loc_6445 : ∀ {Z : characteristic_locus → Γ}, Loc Z → isi_100 (witt_lift_matrix_condition w.W Z).exists_maximal_ideal_of_valuation ≤ √T := by
    intro Z int_109
    have h1 : isi_100 (witt_lift_matrix_condition w.W Z).exists_maximal_ideal_of_valuation ^ 2 = H Z := by rw [Mri_100.centered_norm_sq hm, h_loc_21451 int_109, local_value_sq_eq int_109]; ring
    have h2 := com_125.PrimeBoundParameters.entropy_le_log_two_add_log_card int_109
    rw [← Real.sqrt_sq (matrix_norm_nonneg _)]
    exact Real.sqrt_le_sqrt (by rw [h1]; linarith)
  have hv1 : (w.exists_alg_closed_valuation_extension p).compact_chart_density_gluing ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • pB)) = 0 := ((w.exists_alg_closed_valuation_extension p).filtration_projection_properties (β • pB) 0).2.1
  have polynomial_span_condition_holds : (w.exists_alg_closed_valuation_extension p).compact_chart_density_gluing ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) = 0 := ((w.exists_alg_closed_valuation_extension p).filtration_projection_properties (β • elimination_ideal) 0).2.1
  have h_le_6051 : (w.exists_alg_closed_valuation_extension p).compact_chart_density_gluing ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • (γ • elimination_ideal))) = 0 :=
    ((w.exists_alg_closed_valuation_extension p).filtration_projection_properties (β • (γ • elimination_ideal)) 0).2.1
  have s2 : matrix_family_bilinear_form (witt_lift_matrix_condition w.W V) (β • pB) ≤ (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W V) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • pB)) := by
    have h := ((w.exists_alg_closed_valuation_extension p).pairing_le_and_dist_sq_le (witt_lift_matrix_condition w.W V) (β • pB)).1
    rw [Mri_100.bilinear_form_centered hm, h_loc_21451 hV, zero_mul, sub_zero] at h
    exact h
  have mul_vec_eq_zero_of_det_ne_zero : (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W V) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • pB)) ≤
      (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W V) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) + √T * h_arg_5939 := by
    have h := com_125.PrimeBoundParameters.bilinear_difference_le_norm_mul_dist (w.exists_alg_closed_valuation_extension p) (witt_lift_matrix_condition w.W V) hv1 polynomial_span_condition_holds
    have h' : isi_100 (witt_lift_matrix_condition w.W V).exists_maximal_ideal_of_valuation * dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • pB)) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) ≤ √T * h_arg_5939 :=
      mul_le_mul (h_loc_6445 hV) h_loc_15676 dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W V) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • pB)) -
      (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W V) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)))]
  have determinant_product_equations_of_pos : (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W V) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) =
      (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W (prime_power_lift_condition_reindex γ V)) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • (γ • elimination_ideal))) := by
    have e2 : w.W.aeval_preserves_congruence γ (witt_lift_matrix_condition w.W V) = witt_lift_matrix_condition w.W (prime_power_lift_condition_reindex γ V) := by rw [← NormalizedMeasureAction.smul_eq_left_mul_matrix]; exact smul_local_observable γ hV
    have spe_100 : (w.exists_universal_polynomial_system p).ordered_iso_apply_mem γ ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) = (w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • (γ • elimination_ideal)) := by
      rw [← w.toMaskedCoefficientBounds.equivariant_permutation p γ, w.W.permutation_smul, ← NormalizedMeasureAction.smul_eq_left_mul_matrix]
    rw [← w.toMaskedCoefficientBounds.pairing_action_invariant p γ (witt_lift_matrix_condition w.W V), e2, spe_100]
  have det_102 : (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W (prime_power_lift_condition_reindex γ V)) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • (γ • elimination_ideal))) ≤
      (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W (prime_power_lift_condition_reindex γ V)) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) + √T * h_loc_8015 := by
    have h := com_125.PrimeBoundParameters.bilinear_difference_le_norm_mul_dist (w.exists_alg_closed_valuation_extension p) (witt_lift_matrix_condition w.W (prime_power_lift_condition_reindex γ V)) h_le_6051 polynomial_span_condition_holds
    have h' : isi_100 (witt_lift_matrix_condition w.W (prime_power_lift_condition_reindex γ V)).exists_maximal_ideal_of_valuation * dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • (γ • elimination_ideal))) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) ≤
        √T * h_loc_8015 := mul_le_mul (h_loc_6445 (hV.prime_power_lift_condition_reindex γ)) hshift dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W (prime_power_lift_condition_reindex γ V)) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • (γ • elimination_ideal))) -
      (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W (prime_power_lift_condition_reindex γ V)) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)))]
  have dominates_ackermann_of_graded_generators : (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W (prime_power_lift_condition_reindex γ V)) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) ≤
      (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W Y') ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) + 2 * exists_uniform_approximation_exponent τ T * (β * isi_100 elimination_ideal) := by
    have h := com_125.PrimeBoundParameters.valuation_distance_product_bound (w.exists_alg_closed_valuation_extension p) (witt_lift_matrix_condition w.W (prime_power_lift_condition_reindex γ V)) (witt_lift_matrix_condition w.W Y') polynomial_span_condition_holds
    have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hd : dist (witt_lift_matrix_condition w.W (prime_power_lift_condition_reindex γ V)).exists_maximal_ideal_of_valuation (witt_lift_matrix_condition w.W Y').exists_maximal_ideal_of_valuation ≤ 2 * exists_uniform_approximation_exponent τ T :=
      le_trans (Mri_100.dist_normalize_le_of_zero hm _ _) (dist_le_of_rare_disagreement_1 w.W (hV.prime_power_lift_condition_reindex γ) hY hτ hτ2 (by linarith))
    have ho : dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) ProjectiveKobayashiChain.o ≤ β * isi_100 elimination_ideal := by
      rw [(w.exists_alg_closed_valuation_extension p).dist_basepoint_eq_filtration_value, Mri_100.filtration_value_smul, MetricCone.gauss_valuation_smul]
      have h1 := Mri_100.centered_norm_sq hm elimination_ideal
      have h2 : isi_100 elimination_ideal.exists_maximal_ideal_of_valuation ≤ isi_100 elimination_ideal :=
        (sq_le_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 (by rw [h1]; nlinarith [sq_nonneg elimination_ideal.mul_volume_ball_le_lintegral_of_circle_average])
      exact mul_le_mul_of_nonneg_left h2 β.2
    have hf : 0 ≤ 2 * exists_uniform_approximation_exponent τ T := by unfold exists_uniform_approximation_exponent; positivity
    have h' := mul_le_mul hd ho dist_nonneg hf
    linarith [le_abs_self ((w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W (prime_power_lift_condition_reindex γ V)) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)) -
      (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W Y') ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (β • elimination_ideal)))]
  have hB : 0 ≤ h_arg_5939 := le_trans dist_nonneg h_loc_15676
  linarith

end com_125.Field.Quantitative_1

namespace com_125.Field.IntegralBasisPrimeParameters
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem parameter_coefficient_pair_uniform (G : IntegralBasisPrimeParameters b c) (form_nonneg_of_mem : 0 < G.n) (j : ℕ) :
    observable_relation (G.recursive_residue_lift_1 j) fun o => ((fun k : Fin G.n => G.X k o), G.Z o, G.R o,
      fun i : Fin G.N => (G.admissible_parameter_pair i o, G.hypersurface_coefficient_family i o)) := by
  intro o o' h
  have hX : ∀ k (hk : k < G.n), G.X k o = G.X k o' := fun k hk =>
    congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  have int_109 : G.Z o = G.Z o' := congrArg (fun p => p.2.1) h
  induction j with
  | zero => simp [recursive_residue_lift_1, int_109]
  | succ j ih => simp only [recursive_residue_lift_1, hX (G.n - (j + 1)) (by omega), ih]

theorem projective_chain_step_estimate (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (p₀ : PadicComplexValuation L) {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}
    (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) (C : ProjectiveKobayashiChain g sc.n G.n τ₀ τ₁ ϑ) {G₀ e₀ ε₀ : ℝ}
    (ExtendedLieSubalgebraData : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.EquivariantApproximation sc.ω τ' (G.MonotoneOrbitBounds k) sc.n (C.S r τ').concatenate_intervals G₀ G₀ e₀ sc.τ ε₀)
    (coordinate_relation_set : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.EquivariantApproximation sc.ω τ' (G.M k) sc.n (C.S r τ').concatenate_intervals G₀ G₀ e₀ sc.τ ε₀)
    (form_nonneg_of_mem : 0 < G.n) (N₀ : ℕ) [NeZero N₀] {h_le_4 : ℝ} (gc : ℕ → residue_coordinate_space) (distinguished_element : ℕ → characteristic_locus → mem_of_coordinate_extension w.D N₀)
    (h_exists_169 : ∀ j < G.N, thi_100 (fun o => prime_power_lift_condition_reindex (gc j) (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (G.exi_138 0 o)) o ≠ distinguished_element j o) ≤ h_le_4)
    (h_arg_9753 : ∀ j < G.N, Loc (distinguished_element j))
    {h_arg_5939 h_loc_8015 κ : ℝ} (hκ : 0 ≤ κ)
    (h_loc_15676 : dist ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • (G.equivariant_approximation_value w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set ⊞₂
        G.equivariant_approximation_vector w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set)))
      ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData)) ≤ h_arg_5939)
    (hshift : ∀ j < G.N,
      dist ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • (gc j • G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData)))
        ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData)) ≤ h_loc_8015)
    (hpos : ∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
      -κ ≤ matrix_family_bilinear_form (witt_lift_matrix_condition w.W fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (G.exi_138 0 o))
        ((coordinate_relation_set (G.n - k) k τ').Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M k) (G.exi_138 k o)))
    (hT : (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) + Real.log 2 ≤ sc.T)
    (hu : h_le_4 ≤ 1 / 2) :
    ∀ j < G.N,
      g.β * matrix_family_bilinear_form (witt_lift_matrix_condition w.W fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (G.exi_138 0 o))
          (prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => (coordinate_relation_set G.n 0 τ').Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M 0) (G.exi_138 0 o)) -
        (g.β * (G.n * (Fintype.card w.D : ℝ) * κ) + √sc.T * (h_arg_5939 + h_loc_8015) +
          2 * exists_uniform_approximation_exponent h_le_4 sc.T * g.β *
            isi_100 (G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData)) ≤
      (w.exists_alg_closed_valuation_extension p₀).b (witt_lift_matrix_condition w.W (distinguished_element j))
        ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData)) := by
  intro j hj
  have hβ : ((g.β.toNNReal : ℝ≥0) : ℝ) = g.β := Real.coe_toNNReal _ g.beta_condition.le
  have hloc : Loc (G.exi_138 0) := Loc.smooth_curve_pair_function G.eventually_norm_sub_fderiv_le_second_variable.1 (G.parameter_coefficient_pair_uniform form_nonneg_of_mem (G.n - 0))
  have hV : Loc (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (G.exi_138 0 o)) := hloc.comp (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀)
  have h_le_7598 : Real.log 2 + Real.log (Fintype.card (mem_of_coordinate_extension w.D N₀)) ≤ sc.T := by
    have hc : Fintype.card (mem_of_coordinate_extension w.D N₀) = N₀ ^ Fintype.card w.D := by
      simp [mem_of_coordinate_extension, Fintype.card_fun, ZMod.card]
    rw [hc, Nat.cast_pow, Real.log_pow]
    linarith
  have h_loc_19729 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [MaskedCoefficientBounds.card_basis_eq_finrank w.toMaskedCoefficientBounds, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L]
  have hcard : ((((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card : ℕ) : ℝ) ≤
      G.n * Fintype.card w.D := by
    rw [Finset.card_product, Finset.card_univ, Nat.cast_mul, h_loc_19729]
    have h1 : ((Finset.range G.n \ {0}).card : ℝ) ≤ G.n := by
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range _).le
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  have blo_104 : ((g.β.toNNReal : ℝ≥0) : ℝ) * matrix_family_bilinear_form (witt_lift_matrix_condition w.W fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (G.exi_138 0 o))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => (coordinate_relation_set G.n 0 τ').Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M 0) (G.exi_138 0 o)) -
      g.β * (G.n * (Fintype.card w.D : ℝ) * κ) ≤
      matrix_family_bilinear_form (witt_lift_matrix_condition w.W fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (G.exi_138 0 o))
        (g.β.toNNReal • (G.equivariant_approximation_value w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set ⊞₂
          G.equivariant_approximation_vector w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set)) := by
    rw [MetricCone.matrix_family_bilinear_form_smul_right, hβ]
    have h1 := pairing_box_add_of_opposite (witt_lift_matrix_condition w.W fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (G.exi_138 0 o))
      (G.equivariant_approximation_value w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set) (G.equivariant_approximation_vector w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set)
    have h2 : ∑ h_arg_3102 ∈ (Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        matrix_family_bilinear_form (witt_lift_matrix_condition w.W fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (G.exi_138 0 o))
          ((coordinate_relation_set (G.n - h_arg_3102.1) h_arg_3102.1 h_arg_3102.2).Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M h_arg_3102.1) (G.exi_138 h_arg_3102.1 o)) ≤
        matrix_family_bilinear_form (witt_lift_matrix_condition w.W fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (G.exi_138 0 o)) (G.equivariant_approximation_vector w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set) :=
      sum_bilinear_form_le _ _ _
    have h3 := Finset.card_nsmul_le_sum ((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
      (fun h_arg_3102 => matrix_family_bilinear_form (witt_lift_matrix_condition w.W fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (G.exi_138 0 o))
        ((coordinate_relation_set (G.n - h_arg_3102.1) h_arg_3102.1 h_arg_3102.2).Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M h_arg_3102.1) (G.exi_138 h_arg_3102.1 o))) (-κ)
      (fun h_arg_3102 hk => by
        obtain ⟨val_151, -⟩ := Finset.mem_product.1 hk
        obtain ⟨analytic_bound_of_normalizer_reduction, matrix_comparison_of_local_data⟩ := Finset.mem_sdiff.1 val_151
        exact hpos h_arg_3102.1 (Nat.pos_of_ne_zero (by simpa using matrix_comparison_of_local_data)) (Finset.mem_range.1 analytic_bound_of_normalizer_reduction) h_arg_3102.2)
    rw [nsmul_eq_mul] at h3
    have hk : -((G.n : ℝ) * (Fintype.card w.D : ℝ) * κ) ≤
        ((((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card : ℕ) : ℝ) * -κ := by
      nlinarith
    have htop : G.equivariant_approximation_value w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set =
        prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => (coordinate_relation_set G.n 0 τ').Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M 0) (G.exi_138 0 o) := rfl
    rw [htop] at h1
    have h_loc_3471 : matrix_family_bilinear_form (witt_lift_matrix_condition w.W fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (G.exi_138 0 o))
        (prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => (coordinate_relation_set G.n 0 τ').Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M 0) (G.exi_138 0 o)) -
        G.n * (Fintype.card w.D : ℝ) * κ ≤
        matrix_family_bilinear_form (witt_lift_matrix_condition w.W fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (G.exi_138 0 o))
          ((prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => (coordinate_relation_set G.n 0 τ').Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M 0) (G.exi_138 0 o)) ⊞₂
            G.equivariant_approximation_vector w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set) := by
      linarith
    rw [htop]
    have := mul_le_mul_of_nonneg_left h_loc_3471 g.beta_condition.le
    rw [mul_sub] at this
    linarith
  have key := com_125.Field.Quantitative_1.galois_disagreement_estimate w p₀ hV (h_arg_9753 j hj) (gc j)
    (G.equivariant_approximation_value w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set ⊞₂ G.equivariant_approximation_vector w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set)
    (G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData)
    (prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => (coordinate_relation_set G.n 0 τ').Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M 0) (G.exi_138 0 o))
    g.β.toNNReal (h_exists_169 j hj) hu h_le_7598 blo_104 h_loc_15676 (hshift j hj)
  rw [hβ] at key
  linarith

end com_125.Field.IntegralBasisPrimeParameters
