module
public import P.ExistsProjectiveChainExponent_M22348
public import P.GaloisDisagreementEstimate_M10906
public import P.UniformFamilyCardEstimate_M05162
public import P.EquivariantChainEstimate_M17621
public import P.MeasureFinsetUnionLeSum_M09482
public import P.FiniteGroupCoordinateComparison_M65651
public import P.BinEntropyLeThreeMulSqrt_M59044
public import P.LogErrorBound_M82860
public import P.FinsetSumZero_M61436

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.IntegralBasisPrimeParameters
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem projective_chain_induction_estimate (hR : com_125.Field.Quantitative_1.galois_number_field_condition_4 L) : ∃ c : ℕ, ∀ (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) (sc sc' : RationalUltrascale)
    (g : FiniteSetWithZeroAndFinset) (p₀ : PadicComplexValuation L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset)
    (C : ProjectiveKobayashiChain g sc'.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T))) (G₀ e₀ ε₀ : ℝ),
    G.AuxiliarySizeBounds w c sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    sc'.T = sc.T ^ 20 → sc.T ^ 8 ≤ (G.N : ℝ) → (G.N : ℝ) ≤ 2 * sc.T ^ 8 → sc.T ^ 20 ≤ g.β →
    sc'.e ≤ (sc'.T ^ 2)⁻¹ → 0 < G.n →
    (Fintype.card w.D : ℝ) * Real.log (G.M 0 : ℝ) ≤ sc.T →
    ∀ (ExtendedLieSubalgebraData : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.EquivariantApproximation sc'.ω τ' (G.MonotoneOrbitBounds k) sc'.n (C.S r τ').concatenate_intervals G₀ G₀ e₀ sc'.τ ε₀)
      (coordinate_relation_set : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.EquivariantApproximation sc'.ω τ' (G.M k) sc'.n (C.S r τ').concatenate_intervals G₀ G₀ e₀ sc'.τ ε₀),
    (∀ r k τ' (X : characteristic_locus → mem_of_coordinate_extension w.D (G.MonotoneOrbitBounds k)), siegel_uniformization_1 X → isi_100 ((ExtendedLieSubalgebraData r k τ').Y X) ≤ 2 * √sc.T) →
    ∀ (N₀ : ℕ) [NeZero N₀], Nat.Coprime N₀ (G.q₀ : ℕ) → (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) ≤ sc.T →
    (∃ A : ℝ, 0 ≤ A ∧ (Ideal.absNorm (Ideal.span {G.loc_100, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card w.D ∧
      (G.N : ℝ) * w.extension_set_of_finset ^ 2 * A * N₀ * sc.T ^ 40 ≤ G.M 0) →
    ∀ κ : ℝ, 0 ≤ κ → 16 * (G.n : ℝ) * (Fintype.card w.D : ℝ) * κ * sc.T ≤ 1 →
    (∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
      -κ ≤ matrix_family_bilinear_form (witt_lift_matrix_condition w.W fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (G.exi_138 0 o))
        ((coordinate_relation_set (G.n - k) k τ').Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M k) (G.exi_138 k o))) →
    matrix_family_bilinear_form (witt_lift_matrix_condition w.W fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N₀ (G.exi_138 0 o))
             (prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => (coordinate_relation_set G.n 0 τ').Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M 0) (G.exi_138 0 o)) ≤
      1 / (2 * sc.T) := by
  obtain ⟨c₁, h_loc_15676⟩ := exists_projective_chain_exponent hR
  obtain ⟨c₂, h_loc_20222⟩ := exists_galois_chain_bound hR
  refine ⟨max (max c₁ c₂) 4, ?_⟩
  intro w sc sc' g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF hT' hN1 hN2 hβ lie_bracket_eq_zero_of_ne form_nonneg_of_mem first_period_eq ExtendedLieSubalgebraData coordinate_relation_set blo_104 N₀ _ hN₀ h_arg_8670 hA κ hκ h_le_4833 hpos
  obtain ⟨A, h_ne_zero_861, h_mem_463, h_mem_1466⟩ := hA
  have hF₁ : G.AuxiliarySizeBounds w c₁ sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.auxiliary_size_estimate (by omega)
  have hF₂ : G.AuxiliarySizeBounds w c₂ sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.auxiliary_size_estimate (by omega)
  have h_loc_22578 : G.AuxiliarySizeBounds w 4 sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.auxiliary_size_estimate (by omega)
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_23033 : (100 : ℝ) ≤ sc'.T := sc'.hundred_le_thirtieth_power
  have h_ne_zero_1056 : 0 ≤ g.β := le_trans (by positivity) hβ
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by
    rw [hd, w.card_eq_finrank_1]
    exact_mod_cast Module.finrank_pos
  have h_loc_24026 : d ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have h_le_7833 : w.extension_set_of_finset ^ 10 ≤ sc'.T := hF.log_terms_le_fractional_powers.2.2.2
  have h_ne_85 : (1 : ℝ) ≤ w.extension_set_of_finset := le_trans exists_normalized_moment_derivative h_loc_24026
  have h_loc_6340 : w.extension_set_of_finset ≤ sc.T ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
    rw [← pow_mul, show 2 * 10 = 20 by norm_num, ← hT']
    exact h_le_7833
  have h_loc_23732 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = d := by
    rw [hd, w.card_eq_finrank_1]
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast IsGalois.card_aut_eq_finrank ℚ L
  have h_lt_332 : sc'.T ^ 4 ≤ (G.u : ℝ) := h_loc_22578.prime_power_scale_le
  have h_lt_89 : (0 : ℝ) < G.u := lt_of_lt_of_le (by positivity) h_lt_332
  have h_loc_18756 : (G.n : ℝ) ≤ sc'.T := by
    have := hF.card_le
    nlinarith
  have h_loc_6260 : (G.n : ℝ) / G.u ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ h_lt_89]
    have hlo_139 : (sc.T ^ 40)⁻¹ * sc'.T ^ 4 = sc'.T ^ 2 := by
      rw [hT']; field_simp
    have h2 : sc'.T ≤ sc'.T ^ 2 := by nlinarith
    calc (G.n : ℝ) ≤ sc'.T ^ 2 := le_trans h_loc_18756 h2
      _ = (sc.T ^ 40)⁻¹ * sc'.T ^ 4 := hlo_139.symm
      _ ≤ (sc.T ^ 40)⁻¹ * G.u := mul_le_mul_of_nonneg_left h_lt_332 (by positivity)
  have h_loc_20074 : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (G.M 0))
  have h_loc_9475 : (G.N : ℝ) * w.extension_set_of_finset ^ 2 * A * N₀ / G.M 0 ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ h_loc_20074, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact h_mem_1466
  set h_le_4 : ℝ := (G.n : ℝ) / G.u + G.N * w.extension_set_of_finset ^ 2 * A * N₀ / G.M 0 with h_loc_6168
  have h_le_1272 : 0 ≤ h_le_4 := by positivity
  have h_le_5891 : h_le_4 ≤ 2 * (sc.T ^ 40)⁻¹ := by linarith
  have h_loc_11711 : 2 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (4 : ℝ) ≤ sc.T ^ 40 := le_trans (by norm_num) (le_trans h_loc_22210 (le_self_pow₀ pol_110 (by norm_num)))
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hu : h_le_4 ≤ 1 / 2 := le_trans h_le_5891 h_loc_11711
  obtain ⟨gc, distinguished_element, mem_bot_of_is_algebraic, h_mem_1021, h_exists_169⟩ := G.exists_flat_measure_of_even_prime_power hN₀ h_ne_zero_861 h_mem_463
  have hB := h_loc_15676 w sc' g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF₁ ExtendedLieSubalgebraData coordinate_relation_set
  have hsplit := equivariant_chain_estimate w G C hF form_nonneg_of_mem coordinate_relation_set
  have hB' : dist ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • (G.equivariant_approximation_value w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set ⊞₂
        G.equivariant_approximation_vector w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set)))
      ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData)) ≤
      G.n * g.β / sc'.T + 20 * sc'.e * g.β := by
    have h1 : dist ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • (G.equivariant_approximation_value w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set ⊞₂
        G.equivariant_approximation_vector w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set)))
        ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • G.galois_approximation_vector w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set)) ≤ g.β * (20 * sc'.e) := by
      refine (((w.exists_alg_closed_valuation_extension p₀).filtration_projection_properties _ _).1.trans (Mri_100.dist_normalize_le_of_zero (w.exists_alg_closed_valuation_extension p₀).pairing_singleton_eq_integral _ _)).trans ?_
      rw [MetricCone.dist_smul_smul, Real.coe_toNNReal _ h_ne_zero_1056, dist_comm]
      exact mul_le_mul_of_nonneg_left hsplit h_ne_zero_1056
    have h2 := dist_triangle ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • (G.equivariant_approximation_value w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set ⊞₂
        G.equivariant_approximation_vector w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set)))
      ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • G.galois_approximation_vector w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set))
      ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData))
    linarith
  have hS : ∀ j < G.N, dist ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • (gc j • G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData)))
      ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData)) ≤
      2 * G.n * g.β / sc'.T + 20 * G.n * sc'.e * g.β := fun j hj =>
    h_loc_20222 w sc' g p₀ τ₀ τ₁ (G.galois_auxiliary_size_step j hj) C G₀ e₀ ε₀ (hF₂.galois_auxiliary_size_step j hj) ExtendedLieSubalgebraData (gc j) (fun k hk => (mem_bot_of_is_algebraic j hj).1 k hk)
  have hTT' : sc.T + 1 ≤ sc'.T := by
    rw [hT']
    have h2 : sc.T ^ 2 ≤ sc.T ^ 20 := pow_le_pow_right₀ pol_110 (by norm_num)
    nlinarith
  have hme_102 : d * Real.log (N₀ : ℝ) + Real.log 2 ≤ sc'.T := by
    have : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    linarith
  have hcop := projective_chain_step_estimate w sc' g p₀ G C ExtendedLieSubalgebraData coordinate_relation_set form_nonneg_of_mem N₀ gc distinguished_element h_exists_169 (fun j hj => h_mem_1021.1.comp fun x => x ⟨j, hj⟩)
    hκ hB' hS hpos hme_102 hu
  have hvol := ((w.exists_alg_closed_valuation_extension p₀).filtration_projection_properties
    (g.β.toNNReal • G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData) 0).2.1
  have h_loc_13985 : Real.log (Fintype.card (mem_of_coordinate_extension w.D N₀) : ℝ) ≤ sc.T := by
    show Real.log (Fintype.card (w.D → ZMod N₀) : ℝ) ≤ sc.T
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    exact h_arg_8670
  have hε : (0 : ℝ) < (sc.T ^ 3)⁻¹ := by positivity
  have congruent_one_pow : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
  have hsum := com_125.Field.Quantitative_1.uniform_family_card_estimate w p₀ _ hvol (fun (j : Fin G.N) => distinguished_element j) h_mem_1021 adj_101.le h_loc_13985 hε congruent_one_pow (fun j => hcop j j.2)
  have hX : isi_100 (G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData) ≤ (G.n * d) * (2 * √sc.T) := by
    unfold IntegralBasisPrimeParameters.point_x_coord
    have h0 := com_125.finset_sum_zero (X := w.W.M.F) (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
    calc isi_100 (prime_power_fiber_scaling_finset_sum (Finset.range G.n ×ˢ Finset.univ) fun h_arg_3102 => (ExtendedLieSubalgebraData (G.n - h_arg_3102.1) h_arg_3102.1 h_arg_3102.2).Y (G.X h_arg_3102.1))
        = dist (prime_power_fiber_scaling_finset_sum (Finset.range G.n ×ˢ Finset.univ) fun h_arg_3102 => (ExtendedLieSubalgebraData (G.n - h_arg_3102.1) h_arg_3102.1 h_arg_3102.2).Y (G.X h_arg_3102.1))
            (prime_power_fiber_scaling_finset_sum (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))) fun _ => (0 : w.W.M.F)) := by
          rw [h0]; rfl
      _ ≤ ∑ h_arg_3102 ∈ Finset.range G.n ×ˢ Finset.univ, dist ((ExtendedLieSubalgebraData (G.n - h_arg_3102.1) h_arg_3102.1 h_arg_3102.2).Y (G.X h_arg_3102.1)) 0 :=
          dist_finset_sum_le_sum_dist_1 _ _ _
      _ ≤ ∑ h_arg_7595 ∈ Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 2 * √sc.T :=
          Finset.sum_le_sum fun h_arg_3102 h_ne_zero_831 => blo_104 _ _ _ _
            (G.uniformization_of_lt_length (Finset.mem_range.1 (Finset.mem_product.1 h_ne_zero_831).1))
      _ = (G.n * d) * (2 * √sc.T) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
          push_cast
          rw [h_loc_23732]
  have hD : dist ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData)) ProjectiveKobayashiChain.o ≤
      g.β * isi_100 (G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData) := by
    rw [(w.exists_alg_closed_valuation_extension p₀).dist_basepoint_eq_filtration_value]
    calc isi_100 (g.β.toNNReal • G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData).exists_maximal_ideal_of_valuation
        ≤ isi_100 (g.β.toNNReal • G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData) :=
          Mri_100.size_le_of_bounded_filtration (w.exists_alg_closed_valuation_extension p₀).pairing_singleton_eq_integral _
      _ = g.β * isi_100 (G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData) := by
          rw [MetricCone.gauss_valuation_smul, Real.coe_toNNReal _ h_ne_zero_1056]
  have key : ∀ a b : ℕ, a + 1 ≤ b → 2 * (sc.T ^ b)⁻¹ ≤ (sc.T ^ a)⁻¹ := by
    intro a b hab
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    calc 2 * sc.T ^ a ≤ sc.T * sc.T ^ a := by nlinarith [pow_pos adj_101 a]
      _ = sc.T ^ (a + 1) := by ring
      _ ≤ sc.T ^ b := pow_le_pow_right₀ pol_110 hab
  have h_le_8520 : exists_uniform_approximation_exponent h_le_4 sc'.T ≤ 3 * (sc.T ^ 3)⁻¹ := by
    have hx : h_le_4 ≤ ((sc.T ^ 3)⁻¹) ^ 4 := by
      rw [inv_pow, ← pow_mul]; exact le_trans h_le_5891 (key _ _ (by norm_num))
    have h_loc_6446 : h_le_4 * sc'.T ≤ ((sc.T ^ 3)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul]
      have h1 : 2 * (sc.T ^ 40)⁻¹ * sc'.T = 2 * (sc.T ^ 20)⁻¹ := by
        rw [hT']; field_simp; try ring
      calc h_le_4 * sc'.T ≤ 2 * (sc.T ^ 40)⁻¹ * sc'.T := mul_le_mul_of_nonneg_right h_le_5891 (by linarith)
        _ = 2 * (sc.T ^ 20)⁻¹ := h1
        _ ≤ (sc.T ^ (3 * 2))⁻¹ := key _ _ (by norm_num)
    have h2 := GaloisEstimates.approximation_exponent_le_twice h_le_1272 hε.le hu hx h_loc_6446
    linarith
  have hF0 : 0 ≤ exists_uniform_approximation_exponent h_le_4 sc'.T := Real.sqrt_nonneg _
  have h_loc_19533 : (4 : ℝ) ≤ Real.log 100 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h := Real.exp_one_lt_d9
    have h0 := (Real.exp_pos 1).le
    calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 4 := by gcongr
      _ ≤ 100 := by norm_num
  have h_loc_5751 : 12 ≤ Real.log (G.u : ℝ) := by
    have h1 := Real.log_le_log (by positivity) h_lt_332
    have h3 : Real.log (sc'.T ^ 4) = 4 * Real.log sc'.T := by rw [Real.log_pow]; norm_num
    have h2 := Real.log_le_log (by norm_num) h_loc_23033
    linarith
  have h_loc_8730 : ((G.u : ℕ) : ℝ) ^ (2 * G.n) ≤ (G.M 0 : ℝ) := by
    have hB1 : (1 : ℝ) ≤ (G.B₀ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    simp only [IntegralBasisPrimeParameters.M, IntegralBasisPrimeParameters.u, Nat.sub_zero]
    push_cast
    rw [← pow_mul, show G.e * (2 * G.n) = 2 * G.e * G.n by ring]
    nlinarith [pow_pos (show (0 : ℝ) < ((G.q₀ : ℕ) : ℝ) by exact_mod_cast G.q₀.2.pos) (2 * G.e * G.n)]
  have h_le_2254 : 2 * (G.n : ℝ) * Real.log (G.u : ℝ) ≤ Real.log (G.M 0 : ℝ) := by
    have h := Real.log_le_log (by positivity) h_loc_8730
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h
    linarith
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := by linarith
  have h_loc_4055 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  have h_le_4108 : 24 * ((G.n : ℝ) * d) ≤ sc.T := by
    have e1 : 0 ≤ (G.n : ℝ) * d * (2 * Real.log (G.u : ℝ) - 24) := mul_nonneg (mul_nonneg h_loc_4055 has_matrix_derivative_at_ratio) (by linarith)
    have e2 := mul_le_mul_of_nonneg_left h_le_2254 has_matrix_derivative_at_ratio
    have finite_prime_condition_of_max_valuation_diff : (G.n : ℝ) * d * (2 * Real.log (G.u : ℝ) - 24) = d * (2 * (G.n : ℝ) * Real.log (G.u : ℝ)) -
      24 * ((G.n : ℝ) * d) := by ring
    linarith
  have hnm : (G.n : ℝ) ≤ G.n * d := le_mul_of_one_le_right h_loc_4055 exists_normalized_moment_derivative
  have h_loc_23135 : 16 * ((G.n : ℝ) * d) * κ * sc.T ≤ 1 := by
    have e : 16 * ((G.n : ℝ) * d) * κ * sc.T = 16 * G.n * d * κ * sc.T := by ring
    rw [e]; exact h_le_4833
  have h_loc_24386 : 0 ≤ isi_100 (G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData) := dist_nonneg
  exact FieldScaleComparison.log_error_bound_1 (T := sc.T) (T' := sc'.T) (N := (G.N : ℝ)) (β := g.β)
    (n := (G.n : ℝ)) (m := (G.n : ℝ) * d) (κ := κ) (F := exists_uniform_approximation_exponent h_le_4 sc'.T)
    (X := isi_100 (G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData))
    (D := dist ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData)) ProjectiveKobayashiChain.o)
    (h_arg_5939 := G.n * g.β / sc'.T + 20 * sc'.e * g.β) (h_loc_8015 := 2 * G.n * g.β / sc'.T + 20 * G.n * sc'.e * g.β)
    (e' := sc'.e) (c := w.extension_set_of_finset) h_loc_22210 hT' hN1 hN2 hβ lie_bracket_eq_zero_of_ne h_loc_4055 hnm h_le_4108 hκ h_loc_23135 hF0 h_le_8520 h_loc_24386 hX
    dist_nonneg hD le_rfl le_rfl (by linarith) h_loc_6340 hsum

end com_125.Field.IntegralBasisPrimeParameters
