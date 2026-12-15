import P.ConfigurationTranslationFiltrationAndB_M94647
import P.CompactChartDensityGluing_M24585

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds_1.FiniteWeights_6

open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExplicitBounds_1.meromorphic_valuation_condition_2

def prime_matrix_condition_15 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → residue_measure} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : ConfigurationTranslations Z α γ y ρ k N H π') {d : SubspaceDegree A} {n : ℕ}
        (S : PrimeCutoffData d n),
    A.type_a_weight_parity_condition y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.prime_cutoff_weight S) ∧
      ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u →
        let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (m • (k : ℝ≥0)⁻¹ • F.finsum_eq_finsum_fibers (0, 1)))
            ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (m • (k : ℝ≥0)⁻¹ • F.finsum_eq_finsum_fibers ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (isi_100 (F.finsum_eq_finsum_fibers (0, 1)).exists_maximal_ideal_of_valuation / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)

private theorem place_quadratic_estimate {L : Type} [CompleteValuedLattice L] (v : Place_1 L) (x₀ x₁ z : Mri_100 L)
    (m : ℝ≥0) (X c : ℝ) (h_le_5730 : isi_100 x₀.exists_maximal_ideal_of_valuation = X) (hX₁ : isi_100 x₁.exists_maximal_ideal_of_valuation = X) (hz : dist z x₀ ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x₁ (v.exists_fixed_tripotent_of_idempotent (m • z))) :
    dist (v.exists_fixed_tripotent_of_idempotent (m • x₀)) (v.exists_fixed_tripotent_of_idempotent (m • x₁)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have hX : 0 ≤ X := h_le_5730 ▸ matrix_norm_nonneg _
  have hm : (0 : ℝ) ≤ m := m.2
  have mab_100 : dist (v.exists_fixed_tripotent_of_idempotent (m • x₀)) (v.exists_fixed_tripotent_of_idempotent (m • z)) ≤ 2 * m := by
    refine (v.filtration_projection_properties _ _).1.trans ?_
    rw [Mri_100.filtration_value_smul, Mri_100.filtration_value_smul, MetricCone.dist_smul_smul]
    have h : dist x₀.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation ≤ 2 :=
      (Mri_100.dist_normalize_le_of_zero v.pairing_singleton_eq_integral x₀ z).trans ((dist_comm x₀ z).le.trans hz)
    nlinarith
  have e₀ : dist (v.exists_fixed_tripotent_of_idempotent (m • x₀)) ProjectiveKobayashiChain.o = m * X := by
    rw [v.dist_basepoint_eq_filtration_value, Mri_100.filtration_value_smul, MetricCone.gauss_valuation_smul, h_le_5730]
  have ho : dist (v.exists_fixed_tripotent_of_idempotent (m • z)) ProjectiveKobayashiChain.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.exists_fixed_tripotent_of_idempotent (m • z)) (v.exists_fixed_tripotent_of_idempotent (m • x₀)) ProjectiveKobayashiChain.o,
      dist_comm (v.exists_fixed_tripotent_of_idempotent (m • z)) (v.exists_fixed_tripotent_of_idempotent (m • x₀))]
  have modular_matrix_entry := (v.pairing_le_and_dist_sq_le (m • x₁) (m • z)).2 _ (v.filtration_projection_properties (m • z) (m • z)).2.1
  have bs : v.b (m • x₁) (v.exists_fixed_tripotent_of_idempotent (m • z)) = m * v.b x₁ (v.exists_fixed_tripotent_of_idempotent (m • z)) := by
    simpa [Mri_100.scalar_action_zero] using v.bound_smul m 0 x₁ (v.exists_fixed_tripotent_of_idempotent (m • z))
  rw [bs, Mri_100.filtration_value_smul, MetricCone.gauss_valuation_smul, hX₁] at modular_matrix_entry
  have sq : dist (v.exists_fixed_tripotent_of_idempotent (m • z)) ProjectiveKobayashiChain.o ^ 2 ≤ (m * (X + 2)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg ho 2
  have key : dist (v.exists_fixed_tripotent_of_idempotent (m • z)) (v.exists_fixed_tripotent_of_idempotent (m • x₁)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb hm]
  linarith [dist_triangle (v.exists_fixed_tripotent_of_idempotent (m • x₀)) (v.exists_fixed_tripotent_of_idempotent (m • z)) (v.exists_fixed_tripotent_of_idempotent (m • x₁))]

theorem prime_matrix_condition_29 : prime_matrix_condition_15 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have adm : ∀ u : ℤ, 0 ≤ u → F.BoundedAdjointLattice (u, 1) := fun u hu =>
    ⟨isCoprime_one_right, one_ne_zero, fun v h => by have := hN v; rw [mul_one] at h; omega⟩
  have h_loc_23117 := matrix_measure_bound_holds F (0, 1) (adm 0 le_rfl)
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.uniform_box_bounds_1.submodule_le_of_prime_scale F.integral_tuple_of_filtration (by simpa [eventually_bounded_family_relation_of_mem_adjoin] using h_loc_23117)
  have h_loc_4634 : F.integral_tuple_of_filtration.arithmetic_compatibility_of_three_comparisons = k * ρ := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, F.r_eq_of_denominator_ne_zero]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.integral_tuple_of_filtration.z v) = d.D y := fun v => by
      rw [F.point_eq_translation_smul]; exact d.degree_invariant_of_weight_parity _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_loc_4634,
      F.bounded_weight_decomposition, ConfigurationTranslations.prime_cutoff_weight]
    push_cast
    ring
  dsimp only
  obtain ⟨h_loc_2772, bounded_integral_filtration_1, -, -⟩ := configuration_translation_filtration_and_bound F S (0, 1) hy (adm 0 le_rfl)
  obtain ⟨z, finite_of_separating_valuations, -, derivation_eq_on_transcendence_basis, polynomial_index_of_pair⟩ := RealScaleEstimates.exists_nonzero_smul_of_common_image d h_loc_2772 ((k : ℝ≥0)⁻¹)
  have h_loc_15687 : weighted_atlas_transform.is_bounded_integral_filtration z (ρ + 1) := by
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    have h := polynomial_index_of_pair _ bounded_integral_filtration_1
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne')
    (by simpa [eventually_bounded_family_relation_of_mem_adjoin] using matrix_measure_bound_holds F _ (adm u u.cast_nonneg)) finite_of_separating_valuations h_loc_15687
  have matrix_reduction_of_auxiliary_bounds := weighted_atlas_transform.matrix_reduction_of_auxiliary_bounds A.mass F.integral_tuple_of_filtration.toData_1 hk 1 (by simp) (by simpa [eventually_bounded_family_relation_of_mem_adjoin] using h_loc_23117) k (by simp)
    (by positivity) z (ρ + 1) h_loc_15687
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
    neg_zero, NNReal.coe_natCast] at matrix_reduction_of_auxiliary_bounds
  have short := Mri_100.dist_normalize_le_of_zero (A.pl ℓ).pairing_singleton_eq_integral z ((k : ℝ≥0)⁻¹ • F.finsum_eq_finsum_fibers (0, 1))
  rw [Mri_100.filtration_value_smul] at short
  have e₀ : F.finsum_eq_finsum_fibers (0, 1) = F.integral_tuple_of_filtration.exi_113 (0, 1) := by
    simp only [ConfigurationTranslations.finsum_eq_finsum_fibers, eventually_bounded_family_relation_of_mem_adjoin, Int.cast_zero, Int.cast_one]
  have e₁ : F.finsum_eq_finsum_fibers ((u : ℤ), 1) = F.integral_tuple_of_filtration.exi_113 (((u : ℤ) : ℚ), 1) := by
    simp only [ConfigurationTranslations.finsum_eq_finsum_fibers, eventually_bounded_family_relation_of_mem_adjoin, Int.cast_one]
  rw [← e₀] at matrix_reduction_of_auxiliary_bounds
  set X := isi_100 (F.finsum_eq_finsum_fibers (0, 1)).exists_maximal_ideal_of_valuation with hX
  have h_le_5730 : 0 ≤ X := matrix_norm_nonneg _
  clear_value X
  have hQ : X ^ 2 / k - 2 * X ≤
      (F.integral_tuple_of_filtration.h A.mass).matrix_action_weight 1 z (ρ + 1) - z.mul_volume_ball_le_lintegral_of_circle_average * ∑ v, (F.integral_tuple_of_filtration.z v).mul_volume_ball_le_lintegral_of_circle_average := by
    nlinarith [matrix_reduction_of_auxiliary_bounds, mul_le_mul_of_nonneg_right (short.trans derivation_eq_on_transcendence_basis) h_le_5730]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by
    rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((X / k) ^ 2 - 2 * (X / k)) - 2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤
      (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.finsum_eq_finsum_fibers ((u : ℤ), 1)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (m • z)) := by
    have h := (A.pl ℓ).bound_smul (k : ℝ≥0)⁻¹ 0 (F.finsum_eq_finsum_fibers ((u : ℤ), 1)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (m • z))
    rw [Mri_100.scalar_action_zero, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e₁]
    rw [← mm] at G
    have hG := (sub_le_sub_right (mul_le_mul_of_nonneg_left hQ m.coe_nonneg)
      (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le))
    field_simp
  have h_loc_11052 : isi_100 ((k : ℝ≥0)⁻¹ • F.finsum_eq_finsum_fibers (0, 1)).exists_maximal_ideal_of_valuation = X / k := by
    rw [Mri_100.filtration_value_smul, MetricCone.gauss_valuation_smul, ← hX, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX₁ : isi_100 ((k : ℝ≥0)⁻¹ • F.finsum_eq_finsum_fibers ((u : ℤ), 1)).exists_maximal_ideal_of_valuation = X / k := by
    rw [Mri_100.filtration_value_smul, MetricCone.gauss_valuation_smul,
      finite_index_estimate_8 F _ _ (adm u u.cast_nonneg) (adm 0 le_rfl), ← hX,
      NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  refine (place_quadratic_estimate (A.pl ℓ) _ _ z m _ _ h_loc_11052 hX₁ derivation_eq_on_transcendence_basis hb).trans (le_of_eq ?_)
  congr 2
  ring

end ExplicitBounds_1.FiniteWeights_6
