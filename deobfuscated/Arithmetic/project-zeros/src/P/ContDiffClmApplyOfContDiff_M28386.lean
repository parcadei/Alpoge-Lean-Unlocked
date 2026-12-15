module

public import P.ResidueDerivationData_M44821
public import P.FgAdjoinAndIsTranscendenceBasis_M45585
public import P.PairingActionInvariant_M21962
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.MatrixFamilyPairingComm_M10674
public import P.FiltrationLevelConditionBoundedFiltrat_M52114
public import P.AdjointSubEqSmulImaginaryUnit_M90368
public import P.DistNormalizeLeOfZero_M88122

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

namespace GaloisOrbits_3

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

end h_arg_12638

section Ext

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem permutation_smul_add (g : configuration_permutation_subgroup prime_measure_index) (x y : h.W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  simp only [NormalizedMeasureAction.smul_eq_left_mul_matrix]
  exact h.W.action_map_add g x y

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

theorem valuation_smul_eq (g : configuration_permutation_subgroup prime_measure_index) (x : h.W.M.F) : g • x.exists_maximal_ideal_of_valuation = (g • x).exists_maximal_ideal_of_valuation := by
  simp only [NormalizedMeasureAction.smul_eq_left_mul_matrix]
  unfold Mri_100.exists_maximal_ideal_of_valuation
  rw [h.W.permutation_scalar_action, h.W.projection_coloring_invariant]

theorem residual_independence_action (g : configuration_permutation_subgroup prime_measure_index) (S : h.W.M.Sub Unit) :
    g • Mri_100.algebraic_independent_of_adjoin_eq_top S = Mri_100.algebraic_independent_of_adjoin_eq_top ((h.W.act.hom g).app Unit S) := by
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]
  exact residual_independence_map (h.W.act.hom g) (h.W.ratio_multiplier_eq g Unit) S

theorem step_action_valuation (g : configuration_permutation_subgroup prime_measure_index) (x : h.W.M.F) (a : ℝ) :
    g • (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a)).exists_maximal_ideal_of_valuation = (Mri_100.algebraic_independent_of_adjoin_eq_top ((g • x).step a)).exists_maximal_ideal_of_valuation := by
  rw [valuation_smul_eq, residual_independence_action, NormalizedMeasureAction.smul_eq_left_mul_matrix _ g x, h.W.action_step]

theorem step_valuation_bound {J : Finset prime_measure_index} {x : h.W.M.F} (hx : supported_on_variables J x) (a : ℝ) :
    supported_on_variables J (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a)).exists_maximal_ideal_of_valuation := by
  intro g I' hg hd
  rw [step_action_valuation, hx g I' hg hd]

theorem residual_valuation_le_half (S : h.W.M.Sub Unit) : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top S).exists_maximal_ideal_of_valuation ≤ 1 / 2 := by
  have hm : paired_integrals_eq_diagonal (h.W.M.Sub Unit) = 1 := h.W.mass
  have e1 := Mri_100.centered_norm_sq hm (Mri_100.algebraic_independent_of_adjoin_eq_top S)
  have e2 : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top S) ^ 2 = (Mri_100.algebraic_independent_of_adjoin_eq_top S).mul_volume_ball_le_lintegral_of_circle_average := by rw [Mri_100.sq_eq_val, Mri_100.residual_total_eq_val]
  have h0 := matrix_norm_nonneg (Mri_100.algebraic_independent_of_adjoin_eq_top S).exists_maximal_ideal_of_valuation
  nlinarith [sq_nonneg ((Mri_100.algebraic_independent_of_adjoin_eq_top S).mul_volume_ball_le_lintegral_of_circle_average - 1 / 2)]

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

theorem fixed_tripotent_valuation_eq (s : RationalShadowApproximation h p) (X : h.W.M.F) : s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent X = s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent X.exists_maximal_ideal_of_valuation := by
  have hm : paired_integrals_eq_diagonal (h.W.M.Sub Unit) = 1 := h.W.mass
  show s.differential_height_of_lattice_pairs.exists_alg_closed_valuation_extension.filtration_point X.exists_maximal_ideal_of_valuation = s.differential_height_of_lattice_pairs.exists_alg_closed_valuation_extension.filtration_point X.exists_maximal_ideal_of_valuation.exists_maximal_ideal_of_valuation
  rw [Mri_100.valuation_projection_idem hm]

end Block

end GaloisOrbits_3

namespace GaloisMeasure_10

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {p : PadicComplexValuation L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

theorem con_101 (U : ResidueDerivationData h p ℓ A ρ o) (hρ : 1 ≤ ρ) {c : ℝ}
    (hc : (ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + 9 * U.θ * (ρ + U.θ + 1) ≤ c) :
    ∀ y u : h.W.M.F, (y, u) ∈ WeightReflectionOrbit h.toExt ℓ o → ∀ z v : h.W.M.F, projective_point_field_condition h.toExt ρ z →
      quadruple_pair_condition h.toExt {y} {z, v} → ∀ a : ℝ,
        U.s.differential_height_of_lattice_pairs.b (y ⊞₂ z) (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top (v.step a))) ≤
          U.s.differential_height_of_lattice_pairs.b z (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top (v.step a))) + c := by
  intro y u h_loc_99 z v hz hap a
  obtain ⟨hy0, -, i, g, hyg, -⟩ := h_loc_99
  obtain ⟨k, I, J, blo_104, -, hA, hB⟩ := finsupp_dual_coordinate_relation h.toExt hap g⁻¹ U.I₀
  obtain ⟨h_loc_646, -⟩ := hA y (by simp)
  have h_loc_22265 : supported_on_variables J (k • z) := hB z (by simp)
  have hkv : supported_on_variables J (k • v) := hB v (by simp)
  have hm : paired_integrals_eq_diagonal (h.W.M.Sub Unit) = 1 := h.W.mass
  have h_lt_505 : 0 ≤ ρ := by linarith
  have h_ne_zero_1249 : 0 ≤ U.θ := U.theta_pos_3.le
  have h_loc_25116 : ∀ Y X : h.W.M.F,
      U.s.differential_height_of_lattice_pairs.b (k • Y) (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent (k • X)) = U.s.differential_height_of_lattice_pairs.b Y (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent X) := fun Y X => by
    rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.equivariant_permutation, ExtendedRiemannHypothesis_1.EquivariantResidueModel.pairing_action_invariant]
  rw [GaloisOrbits_3.fixed_tripotent_valuation_eq U.s (Mri_100.algebraic_independent_of_adjoin_eq_top (v.step a)), ← h_loc_25116 (y ⊞₂ z), ← h_loc_25116 z,
    GaloisOrbits_3.permutation_smul_add, GaloisOrbits_3.step_action_valuation, GaloisOrbits_3.extension_polynomial_image,
    GaloisOrbits_3.extension_polynomial_image, GaloisOrbits_3.sum_index_map_add]
  have coordinate_height_bound_one : (k • z).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [GaloisOrbits_3.projection_invariant_smul]; exact hz.1
  have has_lift : supported_on_variables J (Mri_100.algebraic_independent_of_adjoin_eq_top ((k • v).step a)).exists_maximal_ideal_of_valuation := GaloisOrbits_3.step_valuation_bound hkv a
  have bounded_projection_weight : (Mri_100.algebraic_independent_of_adjoin_eq_top ((k • v).step a)).exists_maximal_ideal_of_valuation.mul_volume_ball_le_lintegral_of_circle_average = 0 := Mri_100.filtration_invariant_eq_zero hm _
  have h_loc_20871 : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top ((k • v).step a)).exists_maximal_ideal_of_valuation ≤ 1 / 2 := GaloisOrbits_3.residual_valuation_le_half _
  obtain ⟨z₂, h_arg_10367, h_arg_12211, h_arg_3185, h_arg_8450⟩ := exists_supported_approximation h.toExt coordinate_height_bound_one h_loc_22265 U.theta_pos_3
  obtain ⟨w₂, h_arg_6175, h_arg_5199, h_arg_6724, h_arg_1451⟩ := exists_supported_approximation h.toExt bounded_projection_weight has_lift U.theta_pos_3
  obtain ⟨J₀, hJ₀⟩ := GaloisOrbits_3.uniform_bound_on_compact_flats U.s.bounded_complexity_polynomial_locus
    (fun z hz => (U.s.nonproportional_of_distinct_unit_residues z hz).imp fun _ hI => hI.2)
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
      rw [GaloisOrbits_3.projection_invariant_smul, GaloisOrbits_3.sum_index_preserves_projection]
      exact hxc
    have uniform_arithmetic_bounds : filtration_level_condition (σ • (sum_index_at h.toExt).φ x) a := by
      refine GaloisOrbits_3.filtration_level_smul_1 σ ?_
      rw [h_loc_14347 x hxJ]
      exact GaloisOrbits_3.filtration_level_smul_1 ultrascale_bound_1 ha
    have mem_succ_of_bounded_iteration : isi_100 (σ • (sum_index_at h.toExt).φ x) ≤ ρ + U.θ := by
      rw [GaloisOrbits_3.invariant_smul, GaloisOrbits_3.integrality_invariant_under_extension]
      exact hxn
    refine ⟨complex_of_rooted_direction_system, ⟨a, uniform_arithmetic_bounds⟩, mem_succ_of_bounded_iteration, fun c hc => ⟨MetricApproximationData.admissible_field_set_smul complex_of_rooted_direction_system c, ⟨c * a, uniform_arithmetic_bounds.smul c⟩, ?_, invariant_pair_approx,
      h_le_8549, GaloisOrbits_3.supported_on_variables_smul_1 (h_le_3401 x hxJ) c⟩⟩
    rw [MetricCone.gauss_valuation_smul]
    exact (mul_le_mul_of_nonneg_left mem_succ_of_bounded_iteration c.2).trans hc
  have h_le_762 : isi_100 z₂ ≤ ρ + U.θ := by
    linarith [GaloisOrbits_3.cone_norm_le_add_dist z₂ (k • z), GaloisOrbits_3.invariant_smul k z, hz.2,
      dist_comm z₂ (k • z)]
  have h_le_1211 : isi_100 w₂ ≤ ρ + U.θ := by
    linarith [GaloisOrbits_3.cone_norm_le_add_dist w₂ (Mri_100.algebraic_independent_of_adjoin_eq_top ((k • v).step a)).exists_maximal_ideal_of_valuation,
      dist_comm w₂ (Mri_100.algebraic_independent_of_adjoin_eq_top ((k • v).step a)).exists_maximal_ideal_of_valuation]
  obtain ⟨h_arg_6208, h_arg_8397, h_arg_4498, h_arg_739⟩ := nonproportional_of_distinct_unit_residues z₂ h_arg_3185 h_arg_10367 h_arg_12211 h_le_762
  obtain ⟨h_arg_7117, -, h_arg_11244, h_arg_2947⟩ := nonproportional_of_distinct_unit_residues w₂ h_arg_6724 h_arg_6175 h_arg_5199 h_le_1211
  have bounded_field_representation_one : ((1 : ℝ≥0) : ℝ) * (ρ + U.θ) ≤ U.r' := by
    have h1 : (1 : ℝ) ≤ A := by exact_mod_cast U.le_auxiliary_bound
    rw [NNReal.coe_one, one_mul]
    nlinarith [U.generated_subring_le]
  have hp : ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1, (1 : ℝ≥0) • (0 : h.W.M.F)) ∈ U.IntegralFieldRealization := by
    rw [one_smul]; exact (U.mem i).2.2.2
  have hst := MetricApproximationData.UniformTestBounds.fg_adjoin_and_is_transcendence_basis (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)) U.s.combined_coordinates_mem_range U.der_100 U.presentation_polynomials U.adm
    (ρ := ρ + U.θ) hp Mri_100.projection_eq_zero_of_galois h_arg_6208 h_arg_8397 h_arg_4498 h_arg_7117 h_arg_11244 (h_arg_2947 1 bounded_field_representation_one) U.prime_measure_estimate_pos
    (h_arg_739 U.t U.le_of_maximal_lie_bound) U.linear_count_le_log_cube U.parameter_nonneg_4
  have hlo_118 : (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R U.s.field_range_le_of_ratios_generate ((1 : ℝ≥0) • (0 : h.W.M.F)) = U.s.field_range_le_of_ratios_generate := by
    rw [one_smul]; exact (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).eq_zero_iff_of_rel _ U.s.combined_coordinates_mem_range
  have hg0 : (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).local_exponent_sum_sub_correction U.s.field_range_le_of_ratios_generate ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1) U.s.field_range_le_of_ratios_generate = 0 := by
    unfold MetricApproximationData.local_exponent_sum_sub_correction; ring
  rw [hlo_118, hg0, one_smul, zero_box_add_1, NNReal.coe_one, one_mul] at hst
  have h_loc_16200 : σ • (sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1 = (sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1 :=
    h_arg_10035 _ (U.support_condition i).1
  have e1 : (sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1 ⊞₂ σ • (sum_index_at h.toExt).φ z₂ =
      σ • ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1 ⊞₂ (sum_index_at h.toExt).φ z₂) := by
    rw [GaloisOrbits_3.permutation_smul_add, h_loc_16200]
  rw [e1, GaloisOrbits_3.rank_tower_galois_equivariance σ h_arg_11871, GaloisOrbits_3.rank_tower_galois_equivariance σ h_arg_11871] at hst

  have h_mem_2220 : U.s.field_range_le_of_ratios_generate ∈ (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).Z := (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).parametrization_subset U.s.combined_coordinates_mem_range
  have h_loc_18895 : ∀ {x x' : h.W.M.F}, admissible_field_set x → admissible_field_set x' → admissible_field_set (x ⊞₂ x') := fun hx hx' => by
    unfold admissible_field_set at *
    rw [Mri_100.filtration_sum_projection, hx, hx', add_zero]
  have period_growth_bounds : ∀ {x : h.W.M.F}, x.mul_volume_ball_le_lintegral_of_circle_average = 0 → admissible_field_set ((sum_index_at h.toExt).φ x) := fun hx => by
    show ((sum_index_at h.toExt).φ _).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [GaloisOrbits_3.sum_index_preserves_projection]; exact hx
  have h_loc_20268 : admissible_field_set ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1) := (U.presentation_polynomials.1 _ (U.mem i).1).1
  have h_loc_21844 : admissible_field_set ((sum_index_at h.toExt).φ (k • y)) := period_growth_bounds (by rw [GaloisOrbits_3.projection_invariant_smul]; exact hy0)
  have h_loc_15178 : admissible_field_set ((sum_index_at h.toExt).φ (k • z)) := period_growth_bounds coordinate_height_bound_one
  have h_loc_21915 : admissible_field_set ((sum_index_at h.toExt).φ z₂) := period_growth_bounds h_arg_10367
  have h_loc_23064 : admissible_field_set ((sum_index_at h.toExt).φ (Mri_100.algebraic_independent_of_adjoin_eq_top ((k • v).step a)).exists_maximal_ideal_of_valuation) := period_growth_bounds bounded_projection_weight
  have h_loc_17353 : admissible_field_set ((sum_index_at h.toExt).φ w₂) := period_growth_bounds h_arg_6175
  have hM := (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).maps_into_target _ U.s.combined_coordinates_mem_range _ h_loc_23064
  have hM₂ := (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).maps_into_target _ U.s.combined_coordinates_mem_range _ h_loc_17353
  have matrix_directional_derivative : dist ((PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R U.s.field_range_le_of_ratios_generate
      ((sum_index_at h.toExt).φ (Mri_100.algebraic_independent_of_adjoin_eq_top ((k • v).step a)).exists_maximal_ideal_of_valuation)) U.s.field_range_le_of_ratios_generate ≤ 1 / 2 := by
    rw [(PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).dist_transform_eq _ U.s.combined_coordinates_mem_range _ h_loc_23064, GaloisOrbits_3.integrality_invariant_under_extension]
    exact h_loc_20871
  have h_le_2295 : dist ((PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R U.s.field_range_le_of_ratios_generate ((sum_index_at h.toExt).φ w₂)) U.s.field_range_le_of_ratios_generate ≤
      1 / 2 + U.θ := by
    rw [(PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).dist_transform_eq _ U.s.combined_coordinates_mem_range _ h_loc_17353, GaloisOrbits_3.integrality_invariant_under_extension]
    linarith [GaloisOrbits_3.cone_norm_le_add_dist w₂ (Mri_100.algebraic_independent_of_adjoin_eq_top ((k • v).step a)).exists_maximal_ideal_of_valuation,
      dist_comm w₂ (Mri_100.algebraic_independent_of_adjoin_eq_top ((k • v).step a)).exists_maximal_ideal_of_valuation]
  have h_loc_865 : dist ((PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R U.s.field_range_le_of_ratios_generate
      ((sum_index_at h.toExt).φ (Mri_100.algebraic_independent_of_adjoin_eq_top ((k • v).step a)).exists_maximal_ideal_of_valuation))
      ((PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R U.s.field_range_le_of_ratios_generate ((sum_index_at h.toExt).φ w₂)) ≤ U.θ :=
    ((PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).nonexpansive_on _ U.s.combined_coordinates_mem_range _ _ h_loc_23064 h_loc_17353).trans
      (by rw [GaloisOrbits_3.dist_extension_eq]; exact h_arg_1451)
  have lift_radius : dist ((sum_index_at h.toExt).φ (k • y)) ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1) ≤ U.θ := by
    rw [GaloisOrbits_3.dist_extension_eq, h_loc_646, ← GaloisOrbits_3.dist_configuration_smul g, smul_inv_smul]
    have h1 : dist y (g • (ℓ i).1) ≤ o := hyg
    have h3 : dist (g • (ℓ i).1) (g • (U.galois_coordinate_eq i).1) = dist (U.galois_coordinate_eq i).1 (ℓ i).1 := by
      rw [GaloisOrbits_3.dist_configuration_smul, dist_comm]
    linarith [dist_triangle y (g • (ℓ i).1) (g • (U.galois_coordinate_eq i).1), (U.mab_100 i).1]
  have hermitian_coordinate_derivation : dist ((sum_index_at h.toExt).φ (k • z)) ((sum_index_at h.toExt).φ z₂) ≤ U.θ :=
    (GaloisOrbits_3.dist_extension_eq _ _).trans_le h_arg_8450
  have h_le_6770 : isi_100 ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1) ≤ ρ := by
    rw [GaloisOrbits_3.integrality_invariant_under_extension]; exact (U.norm_le i).1
  have h_le_8076 : isi_100 ((sum_index_at h.toExt).φ (k • z)) ≤ ρ := by
    rw [GaloisOrbits_3.integrality_invariant_under_extension, GaloisOrbits_3.invariant_smul]; exact hz.2
  have h_le_8033 : isi_100 ((sum_index_at h.toExt).φ z₂) ≤ ρ + U.θ := (GaloisOrbits_3.integrality_invariant_under_extension _).trans_le h_le_762
  have uniform_bound_self_adjoint_integral_matrix := (GaloisOrbits_3.weighted_lower_bound_lipschitz_1 (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)) h_mem_2220 hM (h_loc_18895 h_loc_21844 h_loc_15178)
    (h_loc_18895 h_loc_20268 h_loc_21915)).trans (mul_le_mul ((dist_translate_scaled_sum _ _ _ _).trans (add_le_add lift_radius hermitian_coordinate_derivation)) matrix_directional_derivative
      dist_nonneg (by linarith))
  have exists_subst_hom_preserving_constant := (GaloisOrbits_3.weighted_lower_bound_lipschitz (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)) (n := U.s.field_range_le_of_ratios_generate) hM hM₂
    (h_loc_18895 h_loc_20268 h_loc_21915)).trans (mul_le_mul ((GaloisOrbits_3.uniformization_weighted_bound _ _).trans (add_le_add h_le_6770 h_le_8033))
      h_loc_865 dist_nonneg (by linarith))
  have sc := (GaloisOrbits_3.weighted_lower_bound_lipschitz_1 (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)) h_mem_2220 hM₂ h_loc_21915 h_loc_15178).trans
    (mul_le_mul ((dist_comm _ _).le.trans hermitian_coordinate_derivation) h_le_2295 dist_nonneg h_ne_zero_1249)
  have sd := (GaloisOrbits_3.weighted_lower_bound_lipschitz (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)) (n := U.s.field_range_le_of_ratios_generate) hM₂ hM
    h_loc_15178).trans (mul_le_mul h_le_8076 ((dist_comm _ _).le.trans h_loc_865) dist_nonneg h_lt_505)
  have key : (U.θ + U.θ) * (1 / 2) + (ρ + (ρ + U.θ)) * U.θ + U.θ * (1 / 2 + U.θ) + ρ * U.θ ≤
      9 * U.θ * (ρ + U.θ + 1) := by
    nlinarith [mul_nonneg h_ne_zero_1249 h_lt_505, mul_nonneg h_ne_zero_1249 h_ne_zero_1249]
  linarith [(abs_le.1 uniform_bound_self_adjoint_integral_matrix).1, (abs_le.1 uniform_bound_self_adjoint_integral_matrix).2, (abs_le.1 exists_subst_hom_preserving_constant).1, (abs_le.1 exists_subst_hom_preserving_constant).2, (abs_le.1 sc).1,
    (abs_le.1 sc).2, (abs_le.1 sd).1, (abs_le.1 sd).2]

end GaloisMeasure_10
end ExtendedRiemannHypothesis_1.Sub_100
