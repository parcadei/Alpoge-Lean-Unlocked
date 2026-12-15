module

public import P.ResidueDerivationData_M44821
public import P.FgAdjoinAndIsTranscendenceBasis_M45585
public import P.PairingActionInvariant_M21962
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.MatrixFamilyPairingComm_M10674
public import P.FiltrationLevelConditionBoundedFiltrat_M52114
public import P.DistNormalizeLeOfZero_M88122

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

namespace NumberFieldGalois_11

section Cone

variable {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X]

theorem radial_value_eq_dist_zero (x : X) : isi_100 x = dist 0 x := by
  have e := dist_add_right_1 (0 : X) x
  rw [zero_box_add_1] at e
  exact e.symm

theorem cone_norm_le_add_dist (x y : X) : isi_100 x ≤ isi_100 y + dist x y := by
  rw [radial_value_eq_dist_zero, radial_value_eq_dist_zero]
  linarith [dist_triangle (0 : X) y x, dist_comm x y]

theorem uniformization_weighted_bound (x y : X) : isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  have e := dist_translate_scaled_sum x y 0 0
  rw [zero_box_add_1, dist_comm (x ⊞₂ y), ← radial_value_eq_dist_zero, dist_comm x, dist_comm y, ← radial_value_eq_dist_zero,
    ← radial_value_eq_dist_zero] at e
  exact e

end Cone
section h_arg_12638

variable {𝔏 : Type*} [CompleteValuedLattice 𝔏] {X : Type*} [MetricSpace X] (S : MetricApproximationData 𝔏 X)

theorem weighted_lower_bound_lipschitz_1 {n m : X} (hn : n ∈ S.Z) (hm : m ∈ S.Z) {y y' : Mri_100 𝔏} (hy : admissible_field_set y)
    (hy' : admissible_field_set y') : |S.local_exponent_sum_sub_correction n y m - S.local_exponent_sum_sub_correction n y' m| ≤ dist y y' * dist m n := by
  have e := S.abs_sub_le_mul_dist m hm n hn y y' hy hy'
  have h1 : S.local_exponent_sum_sub_correction n y m - S.local_exponent_sum_sub_correction n y' m = (S.b y m - S.b y' m) - (S.b y n - S.b y' n) := by
    unfold MetricApproximationData.local_exponent_sum_sub_correction; ring
  rw [h1]
  exact e

theorem weighted_lower_bound_lipschitz {n m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : Mri_100 𝔏} (hy : admissible_field_set y) :
    |S.local_exponent_sum_sub_correction n y m - S.local_exponent_sum_sub_correction n y m'| ≤ isi_100 y * dist m m' := by
  have e := S.abs_sub_le_mul_dist m hm m' hm' y 0 hy Mri_100.projection_eq_zero_of_galois
  rw [S.eq_zero_of_derivation_relation m hm, S.eq_zero_of_derivation_relation m' hm'] at e
  have h1 : S.local_exponent_sum_sub_correction n y m - S.local_exponent_sum_sub_correction n y m' = (S.b y m - 0) - (S.b y m' - 0) := by
    unfold MetricApproximationData.local_exponent_sum_sub_correction; ring
  rw [h1, radial_value_eq_dist_zero, dist_comm 0 y]
  exact e

theorem analytic_parameter_comparison {Λ : X} (hΛ : Λ ∈ S.AnalyticParametrization) {A : ℝ≥0} {ρ θ E : ℝ} (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ)
    {y z u w y' z' u' w' : Mri_100 𝔏} (exists_residue_unit_generator : admissible_field_set y) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : admissible_field_set z) (eventually_one_le_weighted_norm_sq : admissible_field_set u)
    (bounded_weighted_family_estimate : admissible_field_set w) (h_arg_6340 : admissible_field_set y') (h_arg_910 : admissible_field_set z') (h_arg_4542 : admissible_field_set u') (h_loc_20631 : admissible_field_set w')
    (exists_gl_of_dyadic_inverse : dist y y' ≤ θ) (derivation_eq_on_transcendence_basis : dist z z' ≤ θ) (du : dist u u' ≤ θ) (iterated_directional_deriv : dist w w' ≤ θ)
    (ny : isi_100 y' ≤ ρ) (value_group_bound_le : isi_100 u' ≤ ρ) (nz : isi_100 z ≤ ρ) (nhds_within_eq_of_generation_bounds : isi_100 w ≤ ρ)
    (h' : S.local_exponent_sum_sub_correction Λ (y' ⊞₂ z') (S.R Λ (A • (u' ⊞₂ w'))) ≤
      S.local_exponent_sum_sub_correction Λ y' (S.R Λ (A • u')) + S.local_exponent_sum_sub_correction Λ z' (S.R Λ (A • (u' ⊞₂ w'))) + E) :
    S.local_exponent_sum_sub_correction Λ (y ⊞₂ z) (S.R Λ (A • (u ⊞₂ w))) ≤
      S.local_exponent_sum_sub_correction Λ y (S.R Λ (A • u)) + S.local_exponent_sum_sub_correction Λ z (S.R Λ (A • (u ⊞₂ w))) +
        (E + A * θ * (20 * ρ + 10 * θ)) := by
  have int_109 : Λ ∈ S.Z := S.parametrization_subset hΛ
  have valuation_det_le_of_span : ∀ {a b : Mri_100 𝔏}, admissible_field_set a → admissible_field_set b → admissible_field_set (a ⊞₂ b) := fun ha hb => by
    unfold admissible_field_set at *
    rw [Mri_100.filtration_sum_projection, ha, hb, add_zero]
  have cs : ∀ {a : Mri_100 𝔏}, admissible_field_set a → admissible_field_set (A • a) := fun ha => MetricApproximationData.admissible_field_set_smul ha A
  have mem : ∀ {a : Mri_100 𝔏}, admissible_field_set a → S.R Λ a ∈ S.Z := fun ha => S.maps_into_target Λ hΛ _ ha
  have metric_interpolant_self : ∀ {a : Mri_100 𝔏}, admissible_field_set a → dist (S.R Λ (A • a)) Λ = A * isi_100 a := fun ha => by
    rw [S.dist_transform_eq Λ hΛ _ (cs ha), MetricCone.gauss_valuation_smul]
  have h_loc_20693 : ∀ {a b : Mri_100 𝔏}, admissible_field_set a → admissible_field_set b →
      dist (S.R Λ (A • a)) (S.R Λ (A • b)) ≤ A * dist a b := fun ha hb => by
    rw [← MetricCone.dist_smul_smul]
    exact S.nonexpansive_on Λ hΛ _ _ (cs ha) (cs hb)
  have n746359 : (0 : ℝ) ≤ A := A.2
  have h_le_5937 : isi_100 y ≤ ρ + θ := by linarith [cone_norm_le_add_dist y y']
  have h_loc_21373 : isi_100 z' ≤ ρ + θ := by linarith [cone_norm_le_add_dist z' z, dist_comm z z']
  have h_le_5192 : isi_100 (u ⊞₂ w) ≤ 2 * ρ + θ := by
    linarith [uniformization_weighted_bound u w, cone_norm_le_add_dist u u']
  have h_le_885 : isi_100 (u' ⊞₂ w') ≤ 2 * ρ + θ := by
    linarith [uniformization_weighted_bound u' w', cone_norm_le_add_dist w' w, dist_comm w w']
  have h_le_2032 : isi_100 (y' ⊞₂ z') ≤ 2 * ρ + θ := by linarith [uniformization_weighted_bound y' z']
  have h_le_8339 : dist (y ⊞₂ z) (y' ⊞₂ z') ≤ 2 * θ := by linarith [dist_translate_scaled_sum y z y' z']
  have h_le_8842 : dist (u ⊞₂ w) (u' ⊞₂ w') ≤ 2 * θ := by linarith [dist_translate_scaled_sum u w u' w']
  have complex_linear_part_basis := weighted_lower_bound_lipschitz_1 S int_109 (mem (cs (valuation_det_le_of_span eventually_one_le_weighted_norm_sq bounded_weighted_family_estimate))) (valuation_det_le_of_span exists_residue_unit_generator prime_dvd_of_deriv_eq_zero_of_residue_eq_zero) (valuation_det_le_of_span h_arg_6340 h_arg_910)
  rw [metric_interpolant_self (valuation_det_le_of_span eventually_one_le_weighted_norm_sq bounded_weighted_family_estimate)] at complex_linear_part_basis
  have h_loc_7840 := complex_linear_part_basis.trans (mul_le_mul h_le_8339 (mul_le_mul_of_nonneg_left h_le_5192 n746359)
    (mul_nonneg n746359 (matrix_norm_nonneg _)) (by linarith))
  have antilinear_part_eq := weighted_lower_bound_lipschitz S (n := Λ) (mem (cs (valuation_det_le_of_span eventually_one_le_weighted_norm_sq bounded_weighted_family_estimate))) (mem (cs (valuation_det_le_of_span h_arg_4542 h_loc_20631))) (valuation_det_le_of_span h_arg_6340 h_arg_910)
  have h_loc_20585 := antilinear_part_eq.trans (mul_le_mul h_le_2032 ((h_loc_20693 (valuation_det_le_of_span eventually_one_le_weighted_norm_sq bounded_weighted_family_estimate) (valuation_det_le_of_span h_arg_4542 h_loc_20631)).trans
    (mul_le_mul_of_nonneg_left h_le_8842 n746359)) dist_nonneg (by linarith))
  have aeval_tower_eq_eval_map := weighted_lower_bound_lipschitz_1 S int_109 (mem (cs h_arg_4542)) h_arg_6340 exists_residue_unit_generator
  rw [metric_interpolant_self h_arg_4542] at aeval_tower_eq_eval_map
  have h_loc_15637 := aeval_tower_eq_eval_map.trans (mul_le_mul ((dist_comm y' y).trans_le exists_gl_of_dyadic_inverse) (mul_le_mul_of_nonneg_left value_group_bound_le n746359)
    (mul_nonneg n746359 (matrix_norm_nonneg _)) hθ)
  have exists_valuation_witnesses := weighted_lower_bound_lipschitz S (n := Λ) (mem (cs h_arg_4542)) (mem (cs eventually_one_le_weighted_norm_sq)) exists_residue_unit_generator
  have h_loc_22115 := exists_valuation_witnesses.trans (mul_le_mul h_le_5937 ((h_loc_20693 h_arg_4542 eventually_one_le_weighted_norm_sq).trans
    (mul_le_mul_of_nonneg_left ((dist_comm u' u).trans_le du) n746359)) dist_nonneg (by linarith))
  have lie_generators_eq_smul := weighted_lower_bound_lipschitz_1 S int_109 (mem (cs (valuation_det_le_of_span h_arg_4542 h_loc_20631))) h_arg_910 prime_dvd_of_deriv_eq_zero_of_residue_eq_zero
  rw [metric_interpolant_self (valuation_det_le_of_span h_arg_4542 h_loc_20631)] at lie_generators_eq_smul
  have h_loc_13505 := lie_generators_eq_smul.trans (mul_le_mul ((dist_comm z' z).trans_le derivation_eq_on_transcendence_basis) (mul_le_mul_of_nonneg_left h_le_885 n746359)
    (mul_nonneg n746359 (matrix_norm_nonneg _)) hθ)
  have eg := weighted_lower_bound_lipschitz S (n := Λ) (mem (cs (valuation_det_le_of_span h_arg_4542 h_loc_20631))) (mem (cs (valuation_det_le_of_span eventually_one_le_weighted_norm_sq bounded_weighted_family_estimate))) prime_dvd_of_deriv_eq_zero_of_residue_eq_zero
  have h_loc_25228 := eg.trans (mul_le_mul nz ((h_loc_20693 (valuation_det_le_of_span h_arg_4542 h_loc_20631) (valuation_det_le_of_span eventually_one_le_weighted_norm_sq bounded_weighted_family_estimate)).trans
    (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le h_le_8842) n746359)) dist_nonneg hρ)
  have hfin : 2 * θ * (A * (2 * ρ + θ)) + (2 * ρ + θ) * (A * (2 * θ)) + θ * (A * ρ) +
      (ρ + θ) * (A * θ) + θ * (A * (2 * ρ + θ)) + ρ * (A * (2 * θ)) ≤
      A * θ * (20 * ρ + 10 * θ) := by
    nlinarith [mul_nonneg (mul_nonneg n746359 hθ) hρ, mul_nonneg (mul_nonneg n746359 hθ) hθ]
  linarith [(abs_sub_le_iff.1 h_loc_7840).1, (abs_sub_le_iff.1 h_loc_20585).1, (abs_sub_le_iff.1 h_loc_15637).1,
    (abs_sub_le_iff.1 h_loc_22115).1, (abs_sub_le_iff.1 h_loc_13505).1, (abs_sub_le_iff.1 h_loc_25228).1]

end h_arg_12638
section Ext

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem permutation_smul_add (g : configuration_permutation_subgroup prime_measure_index) (x y : h.W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  simp only [NormalizedMeasureAction.smul_eq_left_mul_matrix]
  exact h.W.action_map_add g x y

theorem permutation_smul_comm_1 (g : configuration_permutation_subgroup prime_measure_index) (t : ℝ≥0) (x : h.W.M.F) : g • (t • x) = t • (g • x) := by
  simp only [NormalizedMeasureAction.smul_eq_left_mul_matrix]
  exact h.W.permutation_smul g t x

theorem projection_invariant_smul (g : configuration_permutation_subgroup prime_measure_index) (x : h.W.M.F) : (g • x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := by
  simp only [NormalizedMeasureAction.smul_eq_left_mul_matrix]
  exact h.W.projection_coloring_invariant g x

theorem dist_configuration_smul (g : configuration_permutation_subgroup prime_measure_index) (x y : h.W.M.F) : dist (g • x) (g • y) = dist x y :=
  (h.W.isometry_configuration_permutation g).dist_eq x y

theorem configuration_smul_zero (g : configuration_permutation_subgroup prime_measure_index) : g • (0 : h.W.M.F) = 0 := by
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]
  exact h.W.eventually_bounded_scaled_displacement g

theorem invariant_smul (g : configuration_permutation_subgroup prime_measure_index) (x : h.W.M.F) : isi_100 (g • x) = isi_100 x := by
  rw [radial_value_eq_dist_zero, radial_value_eq_dist_zero]
  conv_lhs => rw [← configuration_smul_zero g]
  exact dist_configuration_smul g 0 x

theorem filtration_level_smul_1 (g : configuration_permutation_subgroup prime_measure_index) {y : h.W.M.F} {R : ℝ} (hy : filtration_level_condition y R) : filtration_level_condition (g • y) R :=
  ⟨by rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, h.W.action_step, hy.1]; simp,
    fun a ha => by rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, h.W.action_step, hy.2 a ha]; simp⟩

theorem supported_on_variables_smul_1 {K : Finset prime_measure_index} {x : h.W.M.F} (hx : supported_on_variables K x) (c : ℝ≥0) :
    supported_on_variables K (c • x) := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix] at e ⊢
  rw [NormalizedMeasureAction.permutation_smul, e]

theorem uniform_bound_on_compact_flats : ∀ l : List h.W.M.F, (∀ z ∈ l, ∃ I : Finset prime_measure_index, supported_on_variables I z) →
    ∃ J : Finset prime_measure_index, ∀ z ∈ l, supported_on_variables J z
  | [], _ => ⟨∅, by simp⟩
  | a :: l, hl => by
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, blo_104⟩ := uniform_bound_on_compact_flats l (fun z hz => hl z (by simp [hz]))
    refine ⟨I ∪ J, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hI.mono Finset.subset_union_left
    · exact (blo_104 z hz).mono Finset.subset_union_right

theorem sum_index_map_add (x y : h.W.M.F) : (sum_index_at h).φ (x ⊞₂ y) = (sum_index_at h).φ x ⊞₂ (sum_index_at h).φ y :=
  Fin_101.map_binary_sum (exists_computable_bound (extension_finite_condition h)) (fun A => computable_bound_measure_preserving (extension_finite_condition h) Unit A) x y

theorem sum_index_smul (t : ℝ≥0) (x : h.W.M.F) : (sum_index_at h).φ (t • x) = t • (sum_index_at h).φ x :=
  Fin_101.map_cone_smul (exists_computable_bound (extension_finite_condition h)) (fun A => computable_bound_measure_preserving (extension_finite_condition h) Unit A) t x

theorem dist_extension_eq (x y : h.W.M.F) : dist ((sum_index_at h).φ x) ((sum_index_at h).φ y) = dist x y :=
  (Fin_101.isometry_cone_map (exists_computable_bound (extension_finite_condition h)) (fun A => computable_bound_measure_preserving (extension_finite_condition h) Unit A)).dist_eq x y

theorem limit_model_reindex_eq : (sum_index_at h).φ 0 = 0 :=
  Fin_101.cone_map_zero (exists_computable_bound (extension_finite_condition h)) (fun A => computable_bound_measure_preserving (extension_finite_condition h) Unit A)

theorem sum_index_preserves_projection (x : h.W.M.F) : ((sum_index_at h).φ x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := by
  have e := Fin_101.map_preserves_theta_level (exists_computable_bound (extension_finite_condition h)) (fun A => computable_bound_measure_preserving (extension_finite_condition h) Unit A) x
  unfold Mri_100.mul_volume_ball_le_lintegral_of_circle_average
  exact congrArg (fun μ => ∫ a, a ∂μ) e

theorem integrality_invariant_under_extension (x : h.W.M.F) : isi_100 ((sum_index_at h).φ x) = isi_100 x := by
  rw [radial_value_eq_dist_zero, radial_value_eq_dist_zero]
  conv_lhs => rw [← limit_model_reindex_eq (h := h)]
  exact dist_extension_eq 0 x

end Ext
section Block

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {p : PadicComplexValuation L}

def exists_rational_matrix_polynomials (h : MaskedCoefficientBounds L) : Fin_101.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index) h.W.M := ⟨h.W.act, h.W.ratio_multiplier_eq⟩

theorem rank_tower_galois_equivariance {Λ : (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.X} (σ : configuration_permutation_subgroup prime_measure_index) (hσ : (h.exists_universal_polynomial_system p).ordered_iso_apply_mem σ Λ = Λ)
    (Y X : h.W.M.F) :
    (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).local_exponent_sum_sub_correction Λ (σ • Y) ((PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R Λ (σ • X)) =
      (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).local_exponent_sum_sub_correction Λ Y ((PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R Λ X) := by
  have hR : (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R Λ (σ • X) =
      (h.exists_universal_polynomial_system p).ordered_iso_apply_mem σ ((PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R Λ X) := by
    show difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) Λ (σ • X) = (h.exists_universal_polynomial_system p).ordered_iso_apply_mem σ (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) Λ X)
    rw [self_pairings_equivariant (h.eval_sum_elim_eq_algebra_map_mul p) (h.exists_universal_polynomial_system p) (exists_rational_matrix_polynomials h) (h.average_equivariant p) σ Λ X, hσ]
    rfl
  have hb : ∀ n, (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).b (σ • Y) ((h.exists_universal_polynomial_system p).ordered_iso_apply_mem σ n) =
      (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).b Y n := fun n => MaskedCoefficientBounds.pairing_action_invariant h p σ Y n
  have h_loc_16297 : (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).b (σ • Y) Λ = (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).b Y Λ := by
    have e := hb Λ
    rwa [hσ] at e
  unfold MetricApproximationData.local_exponent_sum_sub_correction
  rw [hR, hb, h_loc_16297]

theorem extension_polynomial_image (s : RationalShadowApproximation h p) (Y X : h.W.M.F) :
    s.differential_height_of_lattice_pairs.b Y (s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent X) = (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).local_exponent_sum_sub_correction s.field_range_le_of_ratios_generate ((sum_index_at h.toExt).φ Y)
      ((PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R s.field_range_le_of_ratios_generate ((sum_index_at h.toExt).φ X)) := by
  have wed_100 : s.differential_height_of_lattice_pairs.compact_chart_density_gluing (s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent X) = 0 := by
    show s.differential_height_of_lattice_pairs.exists_alg_closed_valuation_extension.compact_chart_density_gluing (s.differential_height_of_lattice_pairs.exists_alg_closed_valuation_extension.filtration_point X.exists_maximal_ideal_of_valuation) = 0
    have hm : paired_integrals_eq_diagonal (h.W.M.Sub Unit) = 1 := h.W.mass
    rw [Place_1.filtration_point_value, Mri_100.filtration_invariant_eq_zero hm]
  rw [s.comap_height_valuation_bound_1 Y wed_100, s.extension_point_image X]
  rfl

end Block
end NumberFieldGalois_11

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {p : PadicComplexValuation L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace ResidueDerivationData

theorem fg_adjoin_and_is_transcendence_basis (U : ResidueDerivationData h p ℓ A ρ o) {γ : ℝ}
    (hγ : (A * (ρ + U.θ) + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + A * U.θ * (20 * ρ + 10 * U.θ) ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ WeightReflectionOrbit h.toExt ℓ o → ∀ z w : h.W.M.F, projective_point_field_condition h.toExt ρ z →
      projective_point_field_condition h.toExt ρ w → quadruple_pair_condition h.toExt {y, u} {z, w} →
        U.s.differential_height_of_lattice_pairs.b (y ⊞₂ z) (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent (A • (u ⊞₂ w))) ≤
          U.s.differential_height_of_lattice_pairs.b y (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent (A • u)) + U.s.differential_height_of_lattice_pairs.b z (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent (A • (u ⊞₂ w))) + A * γ := by
  intro y u h_loc_99 z w hz hw hap
  obtain ⟨hy0, hu0, i, g, hyg, h_loc_1141⟩ := h_loc_99
  obtain ⟨k, I, J, blo_104, -, hA, hB⟩ := finsupp_dual_coordinate_relation h.toExt hap g⁻¹ U.I₀
  obtain ⟨h_loc_646, -⟩ := hA y (by simp)
  obtain ⟨hku, -⟩ := hA u (by simp)
  have h_loc_22265 : supported_on_variables J (k • z) := hB z (by simp)
  have h_le_3285 : supported_on_variables J (k • w) := hB w (by simp)
  have h_lt_505 : 0 ≤ ρ := (matrix_norm_nonneg z).trans hz.2
  have h_ne_zero_1249 : 0 ≤ U.θ := U.theta_pos_3.le
  have h_loc_25116 : ∀ Y X : h.W.M.F,
      U.s.differential_height_of_lattice_pairs.b (k • Y) (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent (k • X)) = U.s.differential_height_of_lattice_pairs.b Y (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent X) := fun Y X => by
    rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.equivariant_permutation, ExtendedRiemannHypothesis_1.EquivariantResidueModel.pairing_action_invariant]
  rw [← h_loc_25116 (y ⊞₂ z), ← h_loc_25116 y, ← h_loc_25116 z]
  simp only [NumberFieldGalois_11.permutation_smul_add, NumberFieldGalois_11.permutation_smul_comm_1]
  rw [NumberFieldGalois_11.extension_polynomial_image, NumberFieldGalois_11.extension_polynomial_image, NumberFieldGalois_11.extension_polynomial_image]
  simp only [NumberFieldGalois_11.sum_index_map_add, NumberFieldGalois_11.sum_index_smul]
  have coordinate_height_bound_one : (k • z).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [NumberFieldGalois_11.projection_invariant_smul]; exact hz.1
  have hw1 : (k • w).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [NumberFieldGalois_11.projection_invariant_smul]; exact hw.1
  obtain ⟨z₂, h_arg_10367, h_arg_12211, h_arg_3185, h_arg_8450⟩ := exists_supported_approximation h.toExt coordinate_height_bound_one h_loc_22265 U.theta_pos_3
  obtain ⟨w₂, h_arg_6175, h_arg_5199, h_arg_6724, h_arg_1451⟩ := exists_supported_approximation h.toExt hw1 h_le_3285 U.theta_pos_3
  obtain ⟨J₀, hJ₀⟩ := NumberFieldGalois_11.uniform_bound_on_compact_flats U.s.bounded_complexity_polynomial_locus (fun z hz => (U.s.nonproportional_of_distinct_unit_residues z hz).imp fun _ hI => hI.2)
  obtain ⟨σ, h_arg_11871, h_arg_10035, invariant_pair_approx, h_le_8549, -, h_le_3401⟩ := exists_permutation_fixing_field_range U.s J₀ hJ₀ blo_104.symm
  obtain ⟨ultrascale_bound_1, h_loc_14347⟩ := (sum_index_at h.toExt).spec J
  have nonproportional_of_distinct_unit_residues : ∀ x : h.W.M.F, supported_on_variables J x → admissible_field_set x → filtration_condition_1 x → isi_100 x ≤ ρ + U.θ →
      admissible_field_set (σ • (sum_index_at h.toExt).φ x) ∧ filtration_condition_1 (σ • (sum_index_at h.toExt).φ x) ∧
        isi_100 (σ • (sum_index_at h.toExt).φ x) ≤ ρ + U.θ ∧
        ∀ c : ℝ≥0, c * (ρ + U.θ) ≤ U.r' → c • (σ • (sum_index_at h.toExt).φ x) ∈ local_field_ball h.toExt U.r' := by
    intro x hxJ hxc hxb hxn
    obtain ⟨a, ha⟩ := hxb
    have complex_of_rooted_direction_system : admissible_field_set (σ • (sum_index_at h.toExt).φ x) := by
      show (σ • (sum_index_at h.toExt).φ x).mul_volume_ball_le_lintegral_of_circle_average = 0
      rw [NumberFieldGalois_11.projection_invariant_smul, NumberFieldGalois_11.sum_index_preserves_projection]
      exact hxc
    have uniform_arithmetic_bounds : filtration_level_condition (σ • (sum_index_at h.toExt).φ x) a := by
      refine NumberFieldGalois_11.filtration_level_smul_1 σ ?_
      rw [h_loc_14347 x hxJ]
      exact NumberFieldGalois_11.filtration_level_smul_1 ultrascale_bound_1 ha
    have mem_succ_of_bounded_iteration : isi_100 (σ • (sum_index_at h.toExt).φ x) ≤ ρ + U.θ := by
      rw [NumberFieldGalois_11.invariant_smul, NumberFieldGalois_11.integrality_invariant_under_extension]
      exact hxn
    refine ⟨complex_of_rooted_direction_system, ⟨a, uniform_arithmetic_bounds⟩, mem_succ_of_bounded_iteration, fun c hc => ⟨MetricApproximationData.admissible_field_set_smul complex_of_rooted_direction_system c, ⟨c * a, uniform_arithmetic_bounds.smul c⟩, ?_, invariant_pair_approx,
      h_le_8549, NumberFieldGalois_11.supported_on_variables_smul_1 (h_le_3401 x hxJ) c⟩⟩
    rw [MetricCone.gauss_valuation_smul]
    exact (mul_le_mul_of_nonneg_left mem_succ_of_bounded_iteration c.2).trans hc
  have h_le_762 : isi_100 z₂ ≤ ρ + U.θ := by
    linarith [NumberFieldGalois_11.cone_norm_le_add_dist z₂ (k • z), NumberFieldGalois_11.invariant_smul k z, hz.2, dist_comm z₂ (k • z)]
  have h_le_1211 : isi_100 w₂ ≤ ρ + U.θ := by
    linarith [NumberFieldGalois_11.cone_norm_le_add_dist w₂ (k • w), NumberFieldGalois_11.invariant_smul k w, hw.2, dist_comm w₂ (k • w)]
  obtain ⟨h_arg_6208, h_arg_8397, h_arg_4498, h_arg_739⟩ := nonproportional_of_distinct_unit_residues z₂ h_arg_3185 h_arg_10367 h_arg_12211 h_le_762
  obtain ⟨h_arg_7117, -, h_arg_11244, h_arg_2947⟩ := nonproportional_of_distinct_unit_residues w₂ h_arg_6724 h_arg_6175 h_arg_5199 h_le_1211
  have h_loc_18504 : admissible_field_set ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1) := (U.presentation_polynomials.1 _ (U.mem i).1).1
  have h_le_4293 : admissible_field_set ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).2) := by
    have e := (U.presentation_polynomials.1 _ (U.mem i).2.1).1
    unfold admissible_field_set at e ⊢
    rw [Mri_100.residue_weight_eq_succ] at e
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast U.le_auxiliary_bound
    have h_ne_zero_861 : (A : ℝ) ≠ 0 := by linarith
    exact (mul_eq_zero.1 e).resolve_left h_ne_zero_861
  have hst := MetricApproximationData.UniformTestBounds.fg_adjoin_and_is_transcendence_basis (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)) U.s.combined_coordinates_mem_range U.der_100 U.presentation_polynomials U.adm
    (ρ := ρ + U.θ) (U.mem i).2.2.1 h_le_4293 h_arg_6208 h_arg_8397 h_arg_4498 h_arg_7117 h_arg_11244 (h_arg_2947 A U.generated_subring_le) U.prime_measure_estimate_pos
    (h_arg_739 U.t U.le_of_maximal_lie_bound) U.linear_count_le_log_cube U.parameter_nonneg_4
  have h_loc_16200 : σ • (sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1 = (sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1 :=
    h_arg_10035 _ (U.support_condition i).1
  have h_loc_24465 : σ • (sum_index_at h.toExt).φ (U.galois_coordinate_eq i).2 = (sum_index_at h.toExt).φ (U.galois_coordinate_eq i).2 :=
    h_arg_10035 _ (U.support_condition i).2
  have e1 : (sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1 ⊞₂ σ • (sum_index_at h.toExt).φ z₂ =
      σ • ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1 ⊞₂ (sum_index_at h.toExt).φ z₂) := by
    rw [NumberFieldGalois_11.permutation_smul_add, h_loc_16200]
  have e2 : A • ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).2 ⊞₂ σ • (sum_index_at h.toExt).φ w₂) =
      σ • (A • ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).2 ⊞₂ (sum_index_at h.toExt).φ w₂)) := by
    rw [NumberFieldGalois_11.permutation_smul_comm_1, NumberFieldGalois_11.permutation_smul_add, h_loc_24465]
  rw [e1, e2, NumberFieldGalois_11.rank_tower_galois_equivariance σ h_arg_11871, NumberFieldGalois_11.rank_tower_galois_equivariance σ h_arg_11871] at hst
  have submodule_size_bound : ∀ x : h.W.M.F, x.mul_volume_ball_le_lintegral_of_circle_average = 0 → admissible_field_set ((sum_index_at h.toExt).φ (k • x)) := fun x hx => by
    show ((sum_index_at h.toExt).φ (k • x)).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [NumberFieldGalois_11.sum_index_preserves_projection, NumberFieldGalois_11.projection_invariant_smul]
    exact hx
  have tot_100 : ∀ x : h.W.M.F, admissible_field_set x → admissible_field_set ((sum_index_at h.toExt).φ x) := fun x hx => by
    show ((sum_index_at h.toExt).φ x).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [NumberFieldGalois_11.sum_index_preserves_projection]
    exact hx
  have lift_radius : dist ((sum_index_at h.toExt).φ (k • y)) ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1) ≤ U.θ := by
    rw [NumberFieldGalois_11.dist_extension_eq, h_loc_646]
    have e : dist (g⁻¹ • y) (ℓ i).1 = dist y (g • (ℓ i).1) := by
      rw [← NumberFieldGalois_11.dist_configuration_smul g, smul_inv_smul]
    linarith [dist_triangle (g⁻¹ • y) (ℓ i).1 (U.galois_coordinate_eq i).1, (U.mab_100 i).1, dist_comm (ℓ i).1 (U.galois_coordinate_eq i).1]
  have matrix_relation_complexity_bound : dist ((sum_index_at h.toExt).φ (k • u)) ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).2) ≤ U.θ := by
    rw [NumberFieldGalois_11.dist_extension_eq, hku]
    have e : dist (g⁻¹ • u) (ℓ i).2 = dist u (g • (ℓ i).2) := by
      rw [← NumberFieldGalois_11.dist_configuration_smul g, smul_inv_smul]
    linarith [dist_triangle (g⁻¹ • u) (ℓ i).2 (U.galois_coordinate_eq i).2, (U.mab_100 i).2, dist_comm (ℓ i).2 (U.galois_coordinate_eq i).2]
  have hermitian_coordinate_derivation : dist ((sum_index_at h.toExt).φ (k • z)) ((sum_index_at h.toExt).φ z₂) ≤ U.θ := by
    rw [NumberFieldGalois_11.dist_extension_eq]; exact h_arg_8450
  have det_scaled_evaluation_matrix : dist ((sum_index_at h.toExt).φ (k • w)) ((sum_index_at h.toExt).φ w₂) ≤ U.θ := by
    rw [NumberFieldGalois_11.dist_extension_eq]; exact h_arg_1451
  have log_growth_bound_1 : isi_100 ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1) ≤ ρ := by
    rw [NumberFieldGalois_11.integrality_invariant_under_extension]; exact (U.norm_le i).1
  have number_field_pair_height : isi_100 ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).2) ≤ ρ := by
    rw [NumberFieldGalois_11.integrality_invariant_under_extension]; exact (U.norm_le i).2
  have h_le_8611 : isi_100 ((sum_index_at h.toExt).φ (k • z)) ≤ ρ := by
    rw [NumberFieldGalois_11.integrality_invariant_under_extension, NumberFieldGalois_11.invariant_smul]; exact hz.2
  have h_loc_20871 : isi_100 ((sum_index_at h.toExt).φ (k • w)) ≤ ρ := by
    rw [NumberFieldGalois_11.integrality_invariant_under_extension, NumberFieldGalois_11.invariant_smul]; exact hw.2
  have ht := NumberFieldGalois_11.analytic_parameter_comparison (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)) U.s.combined_coordinates_mem_range h_lt_505 h_ne_zero_1249 (submodule_size_bound y hy0) (submodule_size_bound z hz.1)
    (submodule_size_bound u hu0) (submodule_size_bound w hw.1) h_loc_18504 (tot_100 z₂ h_arg_10367) h_le_4293 (tot_100 w₂ h_arg_6175) lift_radius hermitian_coordinate_derivation matrix_relation_complexity_bound det_scaled_evaluation_matrix log_growth_bound_1 number_field_pair_height h_le_8611 h_loc_20871 hst
  linarith [ht, hγ]

end ResidueDerivationData
end ExtendedRiemannHypothesis_1.Sub_100
