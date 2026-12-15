module

public import P.ProjectionZeroImp_M08508
public import P.ScaledDistanceComparison_M31661
public import P.FixedTripotentComparison_M71010
public import P.DistLeOfObservableFamilyClose_M80661
public import P.SymplecticSimilitudeProductTransport_M95100
import P.AdjointRelationOfTraceSqEq_M88747
import P.FinsetSumCharacterCongr_M50030
import P.DistTranslateScaledSum_M19375
import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
import P.ExistsColumnChoiceForDetProduct_M70893

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis

variable {A : DenseRationalPlaceSystem}

theorem masked_coefficient_prime_bound (hI : masked_coefficient_condition_1 A) (ℓ : Nat.Primes) {Γ h_arg_9213 h_arg_104 h_arg_1454 h_arg_749 h_arg_9713 : Type} [Fintype Γ] [AddCommGroup Γ]
    [Fintype h_arg_9213] [Fintype h_arg_104] [Fintype h_arg_1454] [Fintype h_arg_749] [Fintype h_arg_9713]
    (m : (characteristic_locus → Γ) → A.M.F) (hm : EquivariantFiltrationAssignment m) {s : ℝ≥0} (hle : Le m fun E => s • witt_lift_matrix_condition A.toNormalizedMeasureAction E)
    (hmp : ∀ E, siegel_uniformization_1 E → satisfies_masked_bounds A (m E)) (four_to_nine_index : (characteristic_locus → Γ) → A.M.F) (h_loc_23063 : Eqv four_to_nine_index)
    (h_ne_zero_772 : ∀ E, siegel_uniformization_1 E → (four_to_nine_index E).mul_volume_ball_le_lintegral_of_circle_average = 0)
    (Z : characteristic_locus → Γ) (G : characteristic_locus → h_arg_9213) (Y₀ : characteristic_locus → h_arg_104) (U : characteristic_locus → h_arg_1454) (upper_half_plane_quadruple : characteristic_locus → h_arg_749) (W : characteristic_locus → h_arg_9713)
    (h_loc_19074 : siegel_uniformization_1 (exi_114 Z (exi_114 G Y₀))) (hZU : siegel_uniformization_1 (exi_114 Z (exi_114 U (exi_114 upper_half_plane_quadruple W)))) (h_le_8723 : observable_relation U G)
    (h_loc_2056 : observable_relation upper_half_plane_quadruple (exi_114 G Y₀)) (hW : observable_relation W (exi_114 G Y₀))
    {log_104 e₀ h_loc_18540 h_loc_17758 h_loc_14096 : A.M.F} (heU : bou_100 U log_104) (he₀ : bou_100 (exi_114 U upper_half_plane_quadruple) e₀) (h_loc_9591 : bou_100 upper_half_plane_quadruple h_loc_18540)
    (h_mem_2401 : bou_100 (exi_114 upper_half_plane_quadruple W) h_loc_17758) (h_loc_15741 : bou_100 G h_loc_14096) (h_loc_21896 : log_104.mul_volume_ball_le_lintegral_of_circle_average = 0) (h_loc_21431 : e₀.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (h_loc_20716 : h_loc_18540.mul_volume_ball_le_lintegral_of_circle_average = 0) (h_loc_2550 : h_loc_17758.mul_volume_ball_le_lintegral_of_circle_average = 0) (h_loc_5196 : h_loc_14096.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (κ : h_arg_1454 × h_arg_749 → Γ) (κ' : h_arg_9213 → Γ) (σ : residue_coordinate_space) (h_loc_12784 : prime_power_lift_condition_reindex σ Z = Z) (h_loc_9466 : prime_power_lift_condition_reindex σ U = U) (h_loc_12284 : prime_power_lift_condition_reindex σ W = W)
    (h_loc_19962 : σ • h_loc_18540 = h_loc_17758) {η γ₁ γ₂ o o' ϱ : ℝ}
    (hη : dist ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (log_104 ⊞₂ h_loc_18540)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (e₀ ⊞₂ h_loc_18540)) ≤ η)
    (h_loc_11100 : γ₁ ≤ matrix_family_bilinear_form (four_to_nine_index fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) ((e₀ ⊞₂ h_loc_18540) ⊞₂ m Z))
    (ho : dist (four_to_nine_index (prime_power_lift_condition_reindex σ fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction W)
      (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction W) ≤ o)
    (ho' : dist h_loc_17758 h_loc_14096 ≤ o') (h_loc_22239 : ∀ B : FilteredNilpotentGenerators, B.Is W → -γ₂ ≤ matrix_family_bilinear_form h_loc_17758 (B.exi_106 A.toNormalizedMeasureAction))
    (h_loc_1054 : isi_100 ((log_104 ⊞₂ h_loc_17758) ⊞₂ m Z) ≤ ϱ) :
    γ₁ - γ₂ - isi_100 (four_to_nine_index fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) * (η + o') - o * ϱ ≤
      (A.pl ℓ).b (four_to_nine_index fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))
        ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (m (fun ω => Z ω + κ' (G ω)) ⊞₂ ((log_104 ⊞₂ h_loc_14096) ⊞₂ s • witt_lift_matrix_condition A.toNormalizedMeasureAction G))) := by
  classical
  obtain ⟨h_loc_8499, h_ne_zero_1022, h_loc_24822⟩ := uniform_pair_iff.1 hZU
  obtain ⟨-, h_loc_23661, h_arg_13491⟩ := uniform_pair_iff.1 h_loc_19074
  obtain ⟨h_loc_17460, -, -⟩ := uniform_pair_iff.1 h_loc_23661
  have h_loc_16995 : observable_relation (exi_114 U upper_half_plane_quadruple) (exi_114 U (exi_114 upper_half_plane_quadruple W)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.1⟩
  have h_loc_9048 : Indep Z (exi_114 U upper_half_plane_quadruple) := h_loc_24822.mono (FiniteMeasureModels.random_variable_relation_refl Z) h_loc_16995
  have h_loc_10675 : Indep Z G := h_arg_13491.mono (FiniteMeasureModels.random_variable_relation_refl Z) (FiniteMeasureModels.observable_relation_prime_power_zero_one G Y₀)
  obtain ⟨-, hYW, h_arg_14688⟩ := uniform_pair_iff.1 h_ne_zero_1022
  obtain ⟨-, -, h_arg_13956⟩ := uniform_pair_iff.1 hYW
  have h_loc_13718 : Indep (exi_114 U upper_half_plane_quadruple) W := (Indep.indep_pair_reassoc h_arg_14688 h_arg_13956).1
  have hfr : observable_relation (exi_114 (exi_114 U upper_half_plane_quadruple) W) (exi_114 U (exi_114 upper_half_plane_quadruple W)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  have h_loc_11955 : Indep Z (exi_114 (exi_114 U upper_half_plane_quadruple) W) := h_loc_24822.mono (FiniteMeasureModels.random_variable_relation_refl Z) hfr
  have h_loc_18238 : Indep (exi_114 Z (exi_114 U upper_half_plane_quadruple)) W := (Indep.indep_pair_reassoc h_loc_11955 h_loc_13718).1
  obtain ⟨-, h_le_4685, -⟩ := uniform_pair_iff.1 hYW
  have h_loc_15840 : Indep W (exi_114 Z (exi_114 U upper_half_plane_quadruple)) := h_loc_18238.symm
  have h_loc_24996 : observable_relation (exi_114 U upper_half_plane_quadruple) (exi_114 G Y₀) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h_le_8723 ω ω' h.1, h_loc_2056 ω ω' (by simp [h.1, h.2])⟩
  let f : h_arg_9213 × h_arg_104 → Γ := fun c => if hc : ∃ ω, (G ω, Y₀ ω) = c then κ (U hc.choose, upper_half_plane_quadruple hc.choose) else 0
  have hf : ∀ ω, κ (U ω, upper_half_plane_quadruple ω) = f (G ω, Y₀ ω) := by
    intro ω
    have hc : ∃ ω', (G ω', Y₀ ω') = (G ω, Y₀ ω) := ⟨ω, rfl⟩
    dsimp only [f]
    rw [dif_pos hc]
    exact (congrArg κ (h_loc_24996 _ _ hc.choose_spec)).symm
  have h_loc_20222 := Indep.finite_polynomial_system_estimate h_loc_8499 h_arg_13491 (fun c => Equiv.addRight (f c))
  have h_loc_13280 : (fun ω => Equiv.addRight (f (G ω, Y₀ ω)) (Z ω)) = (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) := by
    funext ω; simp [hf ω]
  rw [h_loc_13280] at h_loc_20222
  obtain ⟨h_loc_20584, h_arg_1995⟩ := h_loc_20222
  have h_loc_15471 : Indep (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) G := h_arg_1995.mono (FiniteMeasureModels.random_variable_relation_refl (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) (FiniteMeasureModels.observable_relation_prime_power_zero_one G Y₀)
  have h_loc_25071 := Indep.finite_polynomial_system_estimate h_loc_8499 h_loc_10675 (fun c => Equiv.addRight (κ' c))
  obtain ⟨h_loc_19617, h_arg_10937⟩ := h_loc_25071
  have hy0 : (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))).mul_volume_ball_le_lintegral_of_circle_average = 0 := h_ne_zero_772 (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) h_loc_20584
  have h_loc_20036 : bou_100 (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) := h_loc_23063.exists_base_coordinates_of_galois_stable_line h_loc_20584
  have h_loc_17113 : satisfies_masked_bounds A (m Z) := hmp Z h_loc_8499
  have h_loc_22082 : (m Z).mul_volume_ball_le_lintegral_of_circle_average = 0 := h_loc_17113.projection_eq_zero_of_galois
  have h_loc_3655 : bou_100 Z (m Z) := hm.eqv.exists_base_coordinates_of_galois_stable_line h_loc_8499
  have h_loc_16121 : observable_relation (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) (exi_114 Z (exi_114 U upper_half_plane_quadruple)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h; simp [h.1, h.2.1, h.2.2]
  have hvol : ∀ p : A.M.F, (A.pl ℓ).compact_chart_density_gluing ((A.pl ℓ).exists_fixed_tripotent_of_idempotent p) = 0 := fun p => ((A.pl ℓ).filtration_projection_properties p p).2.1
  have h_cont_24 : ∀ a p : A.M.F, a.mul_volume_ball_le_lintegral_of_circle_average = 0 → p.mul_volume_ball_le_lintegral_of_circle_average = 0 → matrix_family_bilinear_form a p ≤ (A.pl ℓ).b a ((A.pl ℓ).exists_fixed_tripotent_of_idempotent p) := fun a p ha hp => by
    have := ((A.pl ℓ).pairing_le_and_dist_sq_le a p).1; rwa [normalize_eq_self_of_zero ha, normalize_eq_self_of_zero hp] at this
  have par_101 : ∀ a b : A.M.F, (a ⊞₂ b).mul_volume_ball_le_lintegral_of_circle_average = a.mul_volume_ball_le_lintegral_of_circle_average + b.mul_volume_ball_le_lintegral_of_circle_average := fun a b => Mri_100.filtration_sum_projection a b
  have tan_101 : ((e₀ ⊞₂ h_loc_18540) ⊞₂ m Z).mul_volume_ball_le_lintegral_of_circle_average = 0 := by simp only [par_101, par_101, h_loc_21431, h_loc_20716, h_loc_22082, add_zero, zero_add]
  have c1 : γ₁ ≤ (A.pl ℓ).b (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((e₀ ⊞₂ h_loc_18540) ⊞₂ m Z)) := h_loc_11100.trans (h_cont_24 _ _ hy0 tan_101)
  have hp0 : (log_104 ⊞₂ h_loc_18540).mul_volume_ball_le_lintegral_of_circle_average = 0 := by simp only [par_101, h_loc_21896, h_loc_20716, add_zero, zero_add]
  have h_ne_zero_691 : (e₀ ⊞₂ h_loc_18540).mul_volume_ball_le_lintegral_of_circle_average = 0 := by simp only [par_101, h_loc_21431, h_loc_20716, add_zero, zero_add]
  have hpf : bou_100 (exi_114 U upper_half_plane_quadruple) (log_104 ⊞₂ h_loc_18540) :=
    (box_cone_and_is_closed_of_bounded_parameters _).1.box _ (heU.mono (FiniteMeasureModels.observable_relation_prime_power_zero_one U upper_half_plane_quadruple)) _ (h_loc_9591.mono (FiniteMeasureModels.coordinate_pair_relation U upper_half_plane_quadruple))
  have h_loc_19118 : bou_100 (exi_114 U upper_half_plane_quadruple) (e₀ ⊞₂ h_loc_18540) :=
    (box_cone_and_is_closed_of_bounded_parameters _).1.box _ he₀ _ (h_loc_9591.mono (FiniteMeasureModels.coordinate_pair_relation U upper_half_plane_quadruple))
  obtain ⟨dependent_pair_germ_bound, hpz, h_arg_938⟩ := h_loc_17113
  have exists_normalized_moment_derivative : local_derivation_defect (A.pl ℓ) (m Z) (log_104 ⊞₂ h_loc_18540) = 0 := by
    rw [← h_arg_938]; exact masked_prime_estimate hI ℓ h_loc_9048 hpz (h_arg_938 ▸ h_loc_3655) hpf hp0
  have has_deriv_at_linear_mul_difference : local_derivation_defect (A.pl ℓ) (m Z) (e₀ ⊞₂ h_loc_18540) = 0 := by
    rw [← h_arg_938]; exact masked_prime_estimate hI ℓ h_loc_9048 hpz (h_arg_938 ▸ h_loc_3655) h_loc_19118 h_ne_zero_691
  have c2 : dist ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((log_104 ⊞₂ h_loc_18540) ⊞₂ m Z)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((e₀ ⊞₂ h_loc_18540) ⊞₂ m Z)) ≤ η :=
    (fixed_tripotent_comparison (A.pl ℓ) hp0 h_ne_zero_691 h_loc_22082 exists_normalized_moment_derivative has_deriv_at_linear_mul_difference).trans hη
  have curve_point_vanishing_of_fiber_hypotheses : γ₁ - isi_100 (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) * η ≤ (A.pl ℓ).b (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((log_104 ⊞₂ h_loc_18540) ⊞₂ m Z)) := by
    have h := pairing_lipschitz_on_zero_fiber (A.pl ℓ) hy0 (hvol ((log_104 ⊞₂ h_loc_18540) ⊞₂ m Z)) (hvol ((e₀ ⊞₂ h_loc_18540) ⊞₂ m Z))
    have hn : 0 ≤ isi_100 (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) := matrix_norm_nonneg (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)))
    have := mul_le_mul_of_nonneg_left c2 hn
    linarith [abs_le.1 h]
  obtain ⟨B, h_mem_1894, h_mem_1976⟩ := h_le_4685.periodic_relation_of_coefficients h_loc_15840
  have h_loc_8308 : B.top A.toNormalizedMeasureAction = witt_lift_matrix_condition A.toNormalizedMeasureAction W := FilteredNilpotentGenerators.Is.top (W := A.toNormalizedMeasureAction) h_mem_1894
  have h_loc_8599 : Mri_100.compatible_ring_filtrations (B.top A.toNormalizedMeasureAction) (B.exi_106 A.toNormalizedMeasureAction) := FilteredNilpotentGenerators.adj_100 (W := A.toNormalizedMeasureAction) B
  have hsum : B.top A.toNormalizedMeasureAction ⊞₂ B.exi_106 A.toNormalizedMeasureAction = 0 := h_loc_8599
  have hsum' : B.exi_106 A.toNormalizedMeasureAction ⊞₂ B.top A.toNormalizedMeasureAction = 0 := by rw [binary_sum_comm]; exact hsum
  have h_loc_3823 : satisfies_masked_bounds A (B.top A.toNormalizedMeasureAction) := h_loc_8308 ▸ valuation_condition_of_local_1 h_mem_1894.exists_column_choice_for_det_product
  have h_loc_2261 : satisfies_masked_bounds A (B.exi_106 A.toNormalizedMeasureAction) := filtered_generators_condition B
  have h_ne_zero_8 : (B.top A.toNormalizedMeasureAction).mul_volume_ball_le_lintegral_of_circle_average = 0 := h_loc_3823.projection_eq_zero_of_galois
  have h_loc_7973 : (B.exi_106 A.toNormalizedMeasureAction).mul_volume_ball_le_lintegral_of_circle_average = 0 := h_loc_2261.projection_eq_zero_of_galois
  have h_loc_6104 := FilteredNilpotentGenerators.preserved_under_nonneg_shift (W := A.toNormalizedMeasureAction) B
  have hon := FilteredNilpotentGenerators.power_series_evaluation_conditions (W := A.toNormalizedMeasureAction) B
  have hoff : ∀ p : A.M.F, bou_100 (exi_114 Z (exi_114 U upper_half_plane_quadruple)) p → B.uniform_polynomial_criterion A.toNormalizedMeasureAction p := fun p hp => bou_100.exists_common_exceptional_integer (W := A.toNormalizedMeasureAction) hp h_mem_1976
  have h_loc_2404 : B.uniform_polynomial_criterion A.toNormalizedMeasureAction (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) := hoff (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) (h_loc_20036.mono h_loc_16121)
  have hyk := pair_vanishing_of_compatible h_loc_8599 ⟨h_loc_6104.1, hon.1⟩ ⟨h_loc_6104.2, hon.2⟩ h_loc_2404
  set pt := (log_104 ⊞₂ h_loc_18540) ⊞₂ m Z with h_arg_6087
  have h_loc_15677 : bou_100 (exi_114 Z (exi_114 U upper_half_plane_quadruple)) pt :=
    (box_cone_and_is_closed_of_bounded_parameters _).1.box _ (hpf.mono (FiniteMeasureModels.coordinate_pair_relation Z (exi_114 U upper_half_plane_quadruple))) _
      (h_loc_3655.mono (FiniteMeasureModels.observable_relation_prime_power_zero_one Z (exi_114 U upper_half_plane_quadruple)))
  have h_le_5898 : pt.mul_volume_ball_le_lintegral_of_circle_average = 0 := by simp only [h_arg_6087, par_101, h_loc_21896, h_loc_20716, h_loc_22082, add_zero, zero_add]
  have h_loc_15103 := pair_vanishing_of_compatible h_loc_8599 ⟨h_loc_6104.1, hon.1⟩ ⟨h_loc_6104.2, hon.2⟩ (hoff pt h_loc_15677)
  have d1 : (A.pl ℓ).b (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent pt) + (A.pl ℓ).b (B.top A.toNormalizedMeasureAction) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent pt) ≤ (A.pl ℓ).b ((four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) ⊞₂ B.top A.toNormalizedMeasureAction) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent pt) :=
    bilinear_distance_estimate_1 (A.pl ℓ) hy0 h_ne_zero_8 h_loc_7973 hsum (h_loc_3823.dist_smul_image hI ℓ h_loc_2261)
      (by rw [matrix_family_pairing_comm, hyk.2.1, matrix_family_pairing_comm, hyk.2.2]; ring) (hvol pt)
  have d2 : 0 ≤ (A.pl ℓ).b (B.top A.toNormalizedMeasureAction) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent pt) := by
    have := h_cont_24 _ _ h_ne_zero_8 h_le_5898; rwa [h_loc_15103.2.1] at this
  have integer_ring_criterion_of_saturation : γ₁ - isi_100 (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) * η ≤ (A.pl ℓ).b ((four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) ⊞₂ B.top A.toNormalizedMeasureAction) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent pt) := by linarith
  set exists_specialization_aeval_ne_zero := (log_104 ⊞₂ h_loc_17758) ⊞₂ m Z with h_arg_5767
  have h_loc_7872 : σ • pt = exists_specialization_aeval_ne_zero := by
    rw [h_arg_6087, h_arg_5767, smul_box_add, smul_box_add, heU σ h_loc_9466, h_loc_19962, h_loc_3655 σ h_loc_12784]
  have h_loc_4598 : σ • ((four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) ⊞₂ B.top A.toNormalizedMeasureAction) = four_to_nine_index (prime_power_lift_condition_reindex σ (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) ⊞₂ B.top A.toNormalizedMeasureAction := by
    rw [smul_box_add, h_loc_23063 σ (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)) h_loc_20584, h_loc_8308, smul_local_observable (W := A.toNormalizedMeasureAction) σ h_mem_1894.exists_column_choice_for_det_product, h_loc_12284]
  have curve_point_bound_of_auxiliary_bounds : γ₁ - isi_100 (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) * η ≤ (A.pl ℓ).b (four_to_nine_index (prime_power_lift_condition_reindex σ (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) ⊞₂ B.top A.toNormalizedMeasureAction) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent exists_specialization_aeval_ne_zero) := by
    have h := A.action_equivariant_and_weight_invariant ℓ σ pt ((four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) ⊞₂ B.top A.toNormalizedMeasureAction) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent pt)
    rw [← NormalizedMeasureAction.smul_eq_left_mul_matrix, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, h_loc_7872, h_loc_4598] at h
    rw [h.1, h.2]; exact integer_ring_criterion_of_saturation
  have h_loc_12797 : exists_specialization_aeval_ne_zero.mul_volume_ball_le_lintegral_of_circle_average = 0 := by simp only [h_arg_5767, par_101, par_101, h_loc_21896, h_loc_2550, h_loc_22082, add_zero, zero_add]
  have h_loc_8145 : (four_to_nine_index (prime_power_lift_condition_reindex σ (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω)))).mul_volume_ball_le_lintegral_of_circle_average = 0 := h_ne_zero_772 _ (h_loc_20584.prime_power_lift_condition_reindex σ)
  have valuation_extension_of_approximation : γ₁ - isi_100 (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) * η - o * ϱ ≤ (A.pl ℓ).b ((four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) ⊞₂ B.top A.toNormalizedMeasureAction) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent exists_specialization_aeval_ne_zero) := by
    have h := coordinate_dist_bound (A.pl ℓ) (y := four_to_nine_index (prime_power_lift_condition_reindex σ (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) ⊞₂ B.top A.toNormalizedMeasureAction) (y' := (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) ⊞₂ B.top A.toNormalizedMeasureAction) (by simp only [par_101, h_loc_8145, h_ne_zero_8, add_zero, zero_add]) (by simp only [par_101, hy0, h_ne_zero_8, add_zero, zero_add]) (hvol exists_specialization_aeval_ne_zero)
    have hd : dist ((A.pl ℓ).exists_fixed_tripotent_of_idempotent exists_specialization_aeval_ne_zero) ProjectiveKobayashiChain.o = isi_100 exists_specialization_aeval_ne_zero := by rw [(A.pl ℓ).dist_basepoint_eq_filtration_value, normalize_eq_self_of_zero h_loc_12797]
    have h_le_1001 : 0 ≤ o := dist_nonneg.trans ho
    have hdist : dist (four_to_nine_index (prime_power_lift_condition_reindex σ (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) ⊞₂ B.top A.toNormalizedMeasureAction) ((four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) ⊞₂ B.top A.toNormalizedMeasureAction) ≤ o := by rw [h_loc_8308]; exact ho
    have := mul_le_mul hdist (hd ▸ h_loc_1054) dist_nonneg h_le_1001
    linarith [abs_le.1 h]
  have to_homogeneous_elimination_data : MetricCone.HomogeneousEliminationData (B.top A.toNormalizedMeasureAction) (B.exi_106 A.toNormalizedMeasureAction) (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) := (Mri_100.compatible_ring_filtrations.weighted_condition_iff_elimination h_loc_8599).1 (FilteredNilpotentGenerators.local_affine_relation (W := A.toNormalizedMeasureAction) h_loc_2404)
  have h_loc_5534 : MetricCone.HomogeneousEliminationData (B.top A.toNormalizedMeasureAction) (B.exi_106 A.toNormalizedMeasureAction) ((four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) ⊞₂ B.top A.toNormalizedMeasureAction) := MetricCone.HomogeneousEliminationData.box hsum to_homogeneous_elimination_data (MetricCone.elimination_data_of_sum_eq_zero hsum)
  have hkx := (Mri_100.compatible_ring_filtrations.filtration_split_iff h_loc_8599 ((four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) ⊞₂ B.top A.toNormalizedMeasureAction)).1 ((Mri_100.compatible_ring_filtrations.weighted_condition_iff_elimination h_loc_8599).2 h_loc_5534)
  have g1 : (A.pl ℓ).b ((four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) ⊞₂ B.top A.toNormalizedMeasureAction) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent exists_specialization_aeval_ne_zero) + (A.pl ℓ).b (B.exi_106 A.toNormalizedMeasureAction) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent exists_specialization_aeval_ne_zero) ≤ (A.pl ℓ).b (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent exists_specialization_aeval_ne_zero) := by
    have h := bilinear_distance_estimate_1 (A.pl ℓ) (x := (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) ⊞₂ B.top A.toNormalizedMeasureAction) (by simp only [par_101, hy0, h_ne_zero_8, add_zero, zero_add]) h_loc_7973 h_ne_zero_8 hsum' (h_loc_2261.dist_smul_image hI ℓ h_loc_3823)
      (by linarith) (hvol exists_specialization_aeval_ne_zero)
    rwa [MetricCone.HomogeneousEliminationData.presentation_support_restriction hsum to_homogeneous_elimination_data] at h
  have h_loc_24713 : ∀ p : A.M.F, bou_100 U p → bou_100 (exi_114 Z (exi_114 U upper_half_plane_quadruple)) p := fun p hp =>
    hp.mono (fun ω ω' h => FiniteMeasureModels.observable_relation_prime_power_zero_one U upper_half_plane_quadruple ω ω' (FiniteMeasureModels.coordinate_pair_relation Z (exi_114 U upper_half_plane_quadruple) ω ω' h))
  have h_mem_1392 := pair_vanishing_of_compatible h_loc_8599 ⟨h_loc_6104.1, hon.1⟩ ⟨h_loc_6104.2, hon.2⟩ (hoff log_104 (h_loc_24713 log_104 heU))
  have global_bound_of_local_estimates_1 := pair_vanishing_of_compatible h_loc_8599 ⟨h_loc_6104.1, hon.1⟩ ⟨h_loc_6104.2, hon.2⟩
    (hoff (m Z) (h_loc_3655.mono (FiniteMeasureModels.observable_relation_prime_power_zero_one Z (exi_114 U upper_half_plane_quadruple))))
  have g2 : -γ₂ ≤ (A.pl ℓ).b (B.exi_106 A.toNormalizedMeasureAction) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent exists_specialization_aeval_ne_zero) := by
    have h1 := h_cont_24 _ _ h_loc_7973 h_loc_12797
    have h2 := pairing_box_add_of_opposite (B.exi_106 A.toNormalizedMeasureAction) (log_104 ⊞₂ h_loc_17758) (m Z)
    have h3 := pairing_box_add_of_opposite (B.exi_106 A.toNormalizedMeasureAction) log_104 h_loc_17758
    have h4 := h_loc_22239 B h_mem_1894
    rw [matrix_family_pairing_comm] at h4
    rw [h_mem_1392.2.2] at h3; rw [global_bound_of_local_estimates_1.2.2] at h2
    linarith
  have polynomial_reduction_of_finite_count : γ₁ - γ₂ - isi_100 (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) * η - o * ϱ ≤ (A.pl ℓ).b (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent exists_specialization_aeval_ne_zero) := by linarith
  set h_loc_4729 := (log_104 ⊞₂ h_loc_14096) ⊞₂ m Z with h_arg_11665
  have h_loc_13061 : h_loc_4729.mul_volume_ball_le_lintegral_of_circle_average = 0 := by simp only [h_arg_11665, par_101, par_101, h_loc_21896, h_loc_5196, h_loc_22082, add_zero, zero_add]
  have polynomial_criterion_of_valuation_bounds : γ₁ - γ₂ - isi_100 (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) * (η + o') - o * ϱ ≤ (A.pl ℓ).b (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent h_loc_4729) := by
    have h := pairing_lipschitz_on_zero_fiber (A.pl ℓ) hy0 (hvol exists_specialization_aeval_ne_zero) (hvol h_loc_4729)
    have hν : dist ((A.pl ℓ).exists_fixed_tripotent_of_idempotent exists_specialization_aeval_ne_zero) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent h_loc_4729) ≤ dist exists_specialization_aeval_ne_zero h_loc_4729 := by
      have := ((A.pl ℓ).filtration_projection_properties exists_specialization_aeval_ne_zero h_loc_4729).1; rwa [normalize_eq_self_of_zero h_loc_12797, normalize_eq_self_of_zero h_loc_13061] at this
    have hd : dist exists_specialization_aeval_ne_zero h_loc_4729 ≤ o' := by
      have h1 := dist_translate_scaled_sum (log_104 ⊞₂ h_loc_17758) (m Z) (log_104 ⊞₂ h_loc_14096) (m Z)
      have h2 := dist_translate_scaled_sum log_104 h_loc_17758 log_104 h_loc_14096
      simp only [dist_self] at h1 h2
      linarith
    have := mul_le_mul_of_nonneg_left (hν.trans hd) (matrix_norm_nonneg (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))))
    linarith [abs_le.1 h]
  obtain ⟨B', h_loc_6258, h_arg_3225⟩ := h_loc_17460.periodic_relation_of_coefficients h_loc_10675.symm
  have h_loc_8938 : B'.top A.toNormalizedMeasureAction = witt_lift_matrix_condition A.toNormalizedMeasureAction G := FilteredNilpotentGenerators.Is.top (W := A.toNormalizedMeasureAction) h_loc_6258
  have h_loc_339 : Mri_100.compatible_ring_filtrations (B'.top A.toNormalizedMeasureAction) (B'.exi_106 A.toNormalizedMeasureAction) := FilteredNilpotentGenerators.adj_100 (W := A.toNormalizedMeasureAction) B'
  have h_loc_4651 : s • B'.top A.toNormalizedMeasureAction ⊞₂ s • B'.exi_106 A.toNormalizedMeasureAction = 0 := MetricCone.compatible_pair_smul_1 h_loc_339 s
  have h_loc_16395 : satisfies_masked_bounds A (B'.top A.toNormalizedMeasureAction) := h_loc_8938 ▸ valuation_condition_of_local_1 h_loc_6258.exists_column_choice_for_det_product
  have h_loc_1597 : satisfies_masked_bounds A (B'.exi_106 A.toNormalizedMeasureAction) := filtered_generators_condition B'
  have ha : bou_100 G (log_104 ⊞₂ h_loc_14096) := (box_cone_and_is_closed_of_bounded_parameters _).1.box _ (heU.mono h_le_8723) _ h_loc_15741
  have hpa : MetricCone.HomogeneousEliminationData (B'.top A.toNormalizedMeasureAction) (B'.exi_106 A.toNormalizedMeasureAction) (log_104 ⊞₂ h_loc_14096) :=
    (Mri_100.compatible_ring_filtrations.weighted_condition_iff_elimination h_loc_339).1 (FilteredNilpotentGenerators.weighted_condition_of_power_series (W := A.toNormalizedMeasureAction) (bou_100.on ha (le_of_eq (Eq.symm h_loc_6258))))
  have projection_intertwines_matrix : MetricCone.HomogeneousEliminationData (B'.top A.toNormalizedMeasureAction) (B'.exi_106 A.toNormalizedMeasureAction) (m Z) :=
    (Mri_100.compatible_ring_filtrations.weighted_condition_iff_elimination h_loc_339).1 (FilteredNilpotentGenerators.local_affine_relation (W := A.toNormalizedMeasureAction) (bou_100.exists_common_exceptional_integer (W := A.toNormalizedMeasureAction) h_loc_3655 h_arg_3225))
  have h_loc_8002 := (Mri_100.compatible_ring_filtrations.filtration_split_iff h_loc_339 h_loc_4729).1 ((Mri_100.compatible_ring_filtrations.weighted_condition_iff_elimination h_loc_339).2 (MetricCone.HomogeneousEliminationData.box h_loc_339 hpa projection_intertwines_matrix))
  have h_mem_2089 := scaled_distance_comparison (A.pl ℓ) h_loc_13061 (by rw [Mri_100.residue_weight_eq_succ, h_loc_16395.projection_eq_zero_of_galois, mul_zero])
    (by rw [Mri_100.residue_weight_eq_succ, h_loc_1597.projection_eq_zero_of_galois, mul_zero]) hy0 h_loc_4651
    ((h_loc_16395.smul s).dist_smul_image hI ℓ (h_loc_1597.smul s))
    (by rw [matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, ← mul_add, h_loc_8002, mul_zero])
  have h_le_7000 : matrix_family_bilinear_form (four_to_nine_index (fun ω => Z ω + κ (U ω, upper_half_plane_quadruple ω))) (s • B'.top A.toNormalizedMeasureAction) = 0 := by
    rw [matrix_family_bilinear_form_smul_right, h_loc_8938, bilinear_form_eq_zero_of_indep h_loc_15471 (mem_polar_cone_of_action_eq_zero hy0) h_loc_20036 (bounded_parameter_set_of_loc (W := A.toNormalizedMeasureAction) h_loc_6258.exists_column_choice_for_det_product), mul_zero]
  have hc : bou_100 G (s • witt_lift_matrix_condition A.toNormalizedMeasureAction G) := (box_cone_and_is_closed_of_bounded_parameters _).1.smul s _ (bounded_parameter_set_of_loc (W := A.toNormalizedMeasureAction) h_loc_6258.exists_column_choice_for_det_product)
  have h_loc_20199 : siegel_uniformization_1 (fun ω => Z ω + κ' (G ω)) := h_loc_19617
  have h_loc_1184 : Indep (fun ω => Z ω + κ' (G ω)) G := h_arg_10937
  have h_loc_9142 : mem_polar_cone_1 (m Z) := mem_polar_cone_of_action_eq_zero h_loc_22082
  have h_loc_3978 : (m fun ω => Z ω + κ' (G ω)).mul_volume_ball_le_lintegral_of_circle_average = 0 := (hmp _ h_loc_20199).projection_eq_zero_of_galois
  have e1 : h_loc_4729 ⊞₂ s • witt_lift_matrix_condition A.toNormalizedMeasureAction G = m (fun ω => Z ω + κ' (G ω)) ⊞₂ ((log_104 ⊞₂ h_loc_14096) ⊞₂ s • witt_lift_matrix_condition A.toNormalizedMeasureAction G) := by
    have n1 := (indep_dist_and_assoc h_loc_10675 h_loc_9142 h_loc_3655 ha hc).2
    have power_growth_estimate_of_le_pow := (indep_dist_and_assoc h_loc_10675 h_loc_9142 h_loc_3655 hc ha).2
    have polynomial_bound_by_sixth_power := (indep_dist_and_assoc h_loc_1184 (mem_polar_cone_of_action_eq_zero h_loc_3978) (hm.eqv.exists_base_coordinates_of_galois_stable_line h_loc_20199) hc ha).2
    have eight_mul_sq_le_add_three_cube := independent_shift_identity hm.eqv hle h_loc_8499 h_loc_10675 κ'
    rw [h_arg_11665, binary_sum_comm (log_104 ⊞₂ h_loc_14096) (m Z), ← n1, binary_sum_comm (log_104 ⊞₂ h_loc_14096), power_growth_estimate_of_le_pow, ← eight_mul_sq_le_add_three_cube, ← polynomial_bound_by_sixth_power]
  rw [h_loc_8938, e1] at h_mem_2089
  rw [h_loc_8938] at h_le_7000
  linarith

end com_125
