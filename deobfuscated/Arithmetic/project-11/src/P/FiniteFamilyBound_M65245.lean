import P.ResidueSpecializationBilinearBound_M13328
import P.UniformizationCoord_M98738
import P.PairingSingletonEqIntegral_M11882
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
import P.PrimeCutoffConditionHolds_M89334
import P.FiniteSumRealBound_M53846
import P.IntegerTupleProbability_M40564

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds_1.meromorphic_valuation_condition_2

open Ari_102 Ari_102.number_field_zeta_condition MetricCone

def finite_family_condition_40 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (y : A.M.F) (R : ℕ) (g : configuration_permutation_subgroup), A.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y R →
    A.type_a_weight_parity_condition (g • y) ∧ weighted_atlas_transform.is_bounded_integral_filtration (g • y) R ∧ d.D (g • y) = d.D y

theorem finite_sum_bound : finite_family_condition_40 := fun d _ _ g hF hI =>
  ⟨hF.aeval_preserves_congruence g, RealScaleEstimates.bounded_filtration_permute hI g, d.degree_invariant_of_weight_parity g hF⟩

def finite_cover_bound : Prop :=
  ∀ {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (y : A.M.F) (R k : ℕ), A.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y R →
    A.type_a_weight_parity_condition ((k : ℝ≥0) • y) ∧ weighted_atlas_transform.is_bounded_integral_filtration ((k : ℝ≥0) • y) (k * R) ∧ d.D ((k : ℝ≥0) • y) ≤ k * d.D y

theorem finite_cardinality_bound_5 : finite_cover_bound := by
  intro A d y R k hF hI
  refine ⟨hF.smul _, hI.smul k, le_of_eq ?_⟩
  have h := d.density_shift_smul (k : ℝ≥0) 0 y
  rw [Mri_100.scalar_action_zero] at h
  rw [h, NNReal.coe_natCast]

def finite_partition_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (z : σ → ℝ) (π p : ℝ) (α : σ) (j : Fin n) (ξ : ℝ≥0),
    z α ∈ S.sizes → SiegelFamilyBounds (Z α) (z α) π → S.weight_eq_inv_scale_pow + π + p ≤ 1 / 2 →
    ∃ y, A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y (⌈(ξ : ℝ) * S.characteristic_vector⌉₊ + 1) ∧
      d.D y ≤ ξ * ((1 + S.finite_prime_scale) * ((j : ℕ) + 1) * S.κ * z α + S.prime_sum_constant_1) ∧
      ∀ P ∈ S.finite_place_sum_bound, ∀ E, modular_event_bound ((P : ℕ) ^ n) Z E p →
        dist (A.map_105 P y) (S.exists_nonsingular_derivative_matrix P E (Pi.single (α, j) ξ)) ≤ ξ * (S.prime_quadratic_power_scale + S.scaled_sqrt_binary_entropy_with_log_term
            (S.weight_eq_inv_scale_pow + π + p)) + 2

theorem finite_family_bound_10 : finite_partition_condition := by
  intro A d n S σ _ _ Z z π p α j ξ hz int_109 hp
  obtain ⟨g, hg⟩ := finite_set_measure_bound_2 (Z α) (z α) π int_109 (S.nonneg_of_sq_le _ hz)
  obtain ⟨fL, lL, inst_normalized_inverse_data_linear, hL⟩ := S.lift_spec (z α) hz j
  obtain ⟨y, exists_map_of_commuting_action, exists_gl_of_dyadic_inverse, ny, ly⟩ := RealScaleEstimates.exists_nonzero_smul_of_common_image d (fL.aeval_preserves_congruence g) ξ
  refine ⟨y, exists_map_of_commuting_action, ly _ (RealScaleEstimates.bounded_filtration_permute lL g), ?_, fun P hP E hE => ?_⟩
  · rw [d.degree_invariant_of_weight_parity g fL] at exists_gl_of_dyadic_inverse
    exact exists_gl_of_dyadic_inverse.trans (mul_le_mul_of_nonneg_left inst_normalized_inverse_data_linear ξ.coe_nonneg)
  have hζ := S.local_bound P hP
  obtain ⟨E₀, h_loc_16118, h_arg_14141⟩ := hL P hP
  have loc : Loc (PrimeLocalAnalysis.sized_of_auxiliary_bounds (z α) 0) := ⟨_, PrimeLocalAnalysis.depends_on_single_coordinate (z α) 0⟩
  have hoff : residue_family_comparison_1 (permute_configuration_1 g
      fun _ : Unit => PrimeLocalAnalysis.sized_of_auxiliary_bounds (z α) 0) (fun _ : Unit => Z α) π := by
    simpa [residue_family_comparison_1, permute_configuration_1] using hg
  have h_loc_9427 := residue_measure_formula _ _ _ _ _ _ (finite_residue_type_property _ _ _ _ h_loc_16118 (fun _ => loc) g) hoff
  have mab_100 := prime_measure_condition_22 S (fun _ : Unit => Z α) P (fun u => prime_power_lift_condition_reindex g (E₀ u))
    (E ∘ PrimeResidueDistribution.only α) (S.weight_eq_inv_scale_pow + π) p (Pi.single ((), j) 1) hP h_loc_9427
    (finite_residue_measure_bound_1 _ _ _ _ hE (PrimeResidueDistribution.only α)) (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul, ← hζ.modular_action_equivariance E₀ _ g h_loc_16118.1] at mab_100
  have aeval_smul_of_homogeneous_2 : S.exists_nonsingular_derivative_matrix P E (Pi.single (α, j) ξ) = ξ • S.exists_nonsingular_derivative_matrix P E (Pi.single (α, j) 1) := by
    rw [← hζ.smul E ξ _ hE.1, ← Pi.single_smul, smul_eq_mul, mul_one]
  have h_loc_10644 : A.map_105 P (ξ • A.toNormalizedMeasureAction.aeval_preserves_congruence g (S.lift (z α) j)) =
      ξ • (A.res P).aeval_preserves_congruence g (A.map_105 P (S.lift (z α) j)) := by
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, DenseRationalPlaceSystem.residue_map_permute]
  have h_loc_19368 : dist (A.map_105 P y) (A.map_105 P (ξ • A.toNormalizedMeasureAction.aeval_preserves_congruence g (S.lift (z α) j))) ≤ 2 :=
    ((DenseRationalPlaceSystem.dist_map_to_residue_field_le P).dist_le_mul _ _).trans (by simpa using ny)
  have hiso : dist ((A.res P).aeval_preserves_congruence g (A.map_105 P (S.lift (z α) j))) (g • S.exists_nonsingular_derivative_matrix P E₀ (Pi.single ((), j)
      1))
      ≤ S.prime_quadratic_power_scale := by
    rwa [NormalizedMeasureAction.smul_eq_left_mul_matrix, ((A.res P).isometry_configuration_permutation g).dist_eq]
  have h_loc_5629 : dist ((A.res P).aeval_preserves_congruence g (A.map_105 P (S.lift (z α) j))) (S.exists_nonsingular_derivative_matrix P E (Pi.single (α, j) 1))
      ≤ S.prime_quadratic_power_scale + S.scaled_sqrt_binary_entropy_with_log_term (S.weight_eq_inv_scale_pow + π + p) := by
    rw [PrimeResidueDistribution.single_coordinate_reindex hζ hE.1 (α, j) 1]
    exact (dist_triangle _ _ _).trans (add_le_add hiso mab_100)
  calc dist (A.map_105 P y) (S.exists_nonsingular_derivative_matrix P E (Pi.single (α, j) ξ))
      ≤ 2 + ξ * (S.prime_quadratic_power_scale + S.scaled_sqrt_binary_entropy_with_log_term (S.weight_eq_inv_scale_pow + π + p)) := by
        refine (dist_triangle _ (A.map_105 P (ξ • A.toNormalizedMeasureAction.aeval_preserves_congruence g (S.lift (z α) j))) _).trans
          (add_le_add h_loc_19368 ?_)
        rw [h_loc_10644, aeval_smul_of_homogeneous_2, MetricCone.dist_smul_smul]
        exact mul_le_mul_of_nonneg_left h_loc_5629 ξ.coe_nonneg
    _ = ξ * (S.prime_quadratic_power_scale + S.scaled_sqrt_binary_entropy_with_log_term (S.weight_eq_inv_scale_pow + π + p)) + 2 := add_comm _ _

def finite_counting_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (z : σ → ℝ) (π p : ℝ) (a : σ × Fin n → ℝ≥0) (r : ℕ),
    (∀ α, z α ∈ S.sizes ∧ SiegelFamilyBounds (Z α) (z α) π) → (∀ x, ⌈(a x : ℝ) * S.characteristic_vector⌉₊ + 1 ≤ r) →
    Fintype.card (σ × Fin n) * r ≤ S.unimodular_lift_bound_2 → S.weight_eq_inv_scale_pow + π + p ≤ 1 / 2 →
    ∃ y, A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y (Fintype.card (σ × Fin n) * r) ∧
        d.D y ≤ prime_cutoff_sum S z a ∧
      prime_cutoff_bound S Z a y
          ((∑ x, (a x : ℝ)) * (S.prime_quadratic_power_scale + S.scaled_sqrt_binary_entropy_with_log_term (S.weight_eq_inv_scale_pow + π + p)) + Fintype.card (σ ×
              Fin n) *
              (2 + S.residue_constant_2)) p
        (2 * prime_cutoff_sum S z a / S.η)

theorem finite_index_bound_13 : finite_counting_condition := by
  intro A d n S σ _ _ Z z π p a r int_109 hr hcard hπ
  choose y exists_map_of_commuting_action ly derivation_y_eq ry using fun x : σ × Fin n =>
    finite_family_bound_10 S Z z π p x.1 x.2 (a x) (int_109 x.1).1 (int_109 x.1).2 hπ
  obtain ⟨Y, err, prime_power_place_element, hY⟩ := scale_lift_block_sum_laws.exists_bounded_scalar_retraction d y S.uniform_box_bounds_1 (r := r) S.le_floor_1 exists_map_of_commuting_action
    (fun x => (ly x).hei_100 (hr x)) Finset.univ (by rwa [Finset.card_univ])
  rw [Finset.card_univ] at prime_power_place_element
  have hD : ∑ x, d.D (y x) + Fintype.card (σ × Fin n) * (2 * S.combined_degree_bound_4 * (S.unimodular_lift_bound_2 : ℝ) ^
      2) ≤
      prime_cutoff_sum S z a := by
    have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => derivation_y_eq x
    rw [prime_cutoff_sum]
    linarith
  obtain ⟨B, hB, hlo_168⟩ := prime_local_compatibility_holds S err (prime_cutoff_sum S z a) S.η
    hY.error_bound_nonneg S.inv_sq_pos fun s => by
      have := hY.height s
      rw [Finset.card_univ] at this
      linarith [d.degree_nonneg_of_rank_zero hY.fin]
  refine ⟨Y, hY.fin, prime_power_place_element, ?_, B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  · have h0 := hY.height ∅
    simp only [Finset.sum_empty, add_zero, Finset.card_univ] at h0
    linarith
  have hζ := S.local_bound P hP
  have prime_measure_eq_1 : S.exists_nonsingular_derivative_matrix P E 0 = 0 := by
    simpa using hζ.smul E 0 0 hE.1
  have h_loc_10644 := hY.red P (fun w => S.exists_nonsingular_derivative_matrix P E w) (fun x => Pi.single x (a x)) prime_measure_eq_1
    fun u v => hζ.add E u v hE.1
  rw [Finset.univ_sum_single a, Finset.card_univ] at h_loc_10644
  have h_loc_5629 : ∑ x, dist (A.map_105 P (y x)) (S.exists_nonsingular_derivative_matrix P E (Pi.single x (a x))) ≤
      (∑ x, (a x : ℝ)) * (S.prime_quadratic_power_scale + S.scaled_sqrt_binary_entropy_with_log_term (S.weight_eq_inv_scale_pow + π + p)) + Fintype.card (σ × Fin n)
          * 2 := by
    refine (Finset.sum_le_sum fun x _ => ry x P hP E hE).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : √(8 * (S.unimodular_lift_bound_2 : ℝ) * err P) ≤ S.residue_constant_2 :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hlo_168 P hP h_loc_24806) (by positivity))
  calc dist (A.map_105 P Y) (S.exists_nonsingular_derivative_matrix P E a) ≤ _ := h_loc_10644
    _ ≤ _ := add_le_add h_loc_5629 (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
    _ = _ := by ring

end ExplicitBounds_1.meromorphic_valuation_condition_2
