module
public import P.ProfileTruncationLe_M07311
public import P.SiegelUniformizationUnitShear_M79920
public import P.BoundedMeasurableWeightEstimate_M29720
public import P.PrimePowerLiftConditionReindex_M10292
public import P.EventuallyAvoidSmallDivisors_M26039
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.ExistsRescaledParameterBounds_M77223
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.DistNormalizedEqAbsShift_M03228

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone

theorem prime_profile_bound_of_support (w : FlatUltrafilterModel) {P : Nat.Primes} {k : ℕ} (hk : 3 ≤ k) (ultrafilter_prime_weight : k ≤ (P : ℕ))
    {f : ℝ → ℝ≥0} (hfm : Measurable f) {l : ℝ} (hl : 1 ≤ l) (hfl : ∀ μ, (f μ : ℝ) ≤ l)
    (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) (h_loc_11775 : 2 * l < P)
    (h_loc_18716 : 4 * k * l * √(Real.log P) / P ≤ 1)
    {q₀ q' : ℕ} [NeZero q₀] [NeZero q'] {X : characteristic_locus → ZMod q₀} {Y : characteristic_locus → ZMod q'} (hX : Loc X) (hY : Loc Y)
    {τ f₀ : ℝ} (hf₀ : 0 ≤ f₀) {y : w.A.M.F}
    (hy : ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ 1), modular_event_bound τ E (exists_uniform_adjoint_residual_bound X) →
      dist (w.A.map_105 P y) (w.indicator_transform_at_six P (fun μ => f μ / l.toNNReal) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E)) ≤ f₀)
    {z : w.A.M.F} (hz : dist z (l.toNNReal • y) ≤ 2)
    (g : Fin k → residue_coordinate_space) (hg : ∀ v : Fin k, prime_power_lift_condition_reindex (g v) X = valuation_of_directional_difference X fun o => -((v : ℕ) : ℤ) * exists_uniform_adjoint_residual_bound Y o)
    (E : DenseRationalPlaceSystem.IntegralUnimodularTuple w.A k) (h_loc_2030 : ∀ v, E.z v = g v • z) (h_le_943 : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : ℤ); 0, 1])
    {R : ℕ} (h_loc_3017 : ∀ v, E.R v = R) {Q : ℕ} (hQ : 1 ≤ Q)
    (hlo_168 : ∀ E' : weighted_atlas_transform.Data_1 (w.A.res P).M k, E.IsValuationRingSpecialization P E' →
      dist (w.A.map_105 P ((E.h w.A.mass).exi_113 (eventually_bounded_family_relation_of_mem_adjoin ((Q : ℤ), 1))))
          ((E'.h (w.A.res P).mass).exi_113 (((Q : ℤ) : prime_field_alg_closure P), ((1 : ℤ) : prime_field_alg_closure P))) ≤ 1 ∧
      ∀ v : Fin k, dist (w.A.map_105 P ((E.h w.A.mass).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (-((v : ℕ) : ℤ), 1))))
          ((E'.h (w.A.res P).mass).exi_113 (((-((v : ℕ) : ℤ) : ℤ) : prime_field_alg_closure P), ((1 : ℤ) : prime_field_alg_closure P))) ≤ 1)
    {E₁ E₂ : characteristic_locus → ZMod ((P : ℕ) ^ 1)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (h_loc_11213 : ∀ v : ℕ, v < k → modular_event_bound τ (fun o => E₁ o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o)
      (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun o => -(v : ℤ) * exists_uniform_adjoint_residual_bound Y o))) :
    dist (w.A.map_105 P ((((k : ℝ≥0) * l.toNNReal)⁻¹ • E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin ((Q : ℤ), 1))).exists_maximal_ideal_of_valuation))
        (w.indicator_transform_at_six P (fun μ => error_bound_transform k f μ / l.toNNReal) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E₁) ⊞₂
          w.indicator_transform_at_six P (fun μ => (f μ - error_bound_transform k f μ) / l.toNNReal) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E₂)) ≤ f₀ + 4 / l ∧
      ∑ v, matrix_family_bilinear_form (E.z v) (E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (-((v : ℕ) : ℤ), 1))) - isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin ((Q : ℤ), 1))) ^ 2 ≤
        k * (2 * (∫ μ, (error_bound_transform k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
          20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by
  classical
  set c := w.core P
  set D := w.digits P
  set F : ℝ → ℝ≥0 := mat_100 P f with h_loc_13165
  have h_loc_18809 : Ari_102.Pri_101.ima_100 (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.exists_int_of_linear_tests.1 P
  have hlo_200 : (0 : ℝ) < l := by linarith
  have h_loc_18026 : ((l.toNNReal : ℝ≥0) : ℝ) = l := Real.coe_toNNReal _ hlo_200.le
  have h_le_3971 : ∀ μ, F μ ≤ f μ := fun μ => Set.indicator_le_self _ _ μ
  have h_monic_9 : Measurable F := measurable_local_mean_transform h_loc_18809 hfm
  have h_finite_128 : ∀ μ, (F μ : ℝ) ≤ l := fun μ => le_trans (by exact_mod_cast h_le_3971 μ) (hfl μ)
  have h_le_4351 : ∀ μ, 0 ≤ μ → (F μ : ℝ) ≤ μ := fun μ h => le_trans (by exact_mod_cast h_le_3971 μ) (hfμ μ h)
  have hFs : ∀ μ, F μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ h =>
    hsupp μ fun h0 => h (le_antisymm (h0 ▸ h_le_3971 μ) bot_le)
  have h_ne_zero_193 : ∀ μ, F μ ≤ l.toNNReal := fun μ => by
    rw [← NNReal.coe_le_coe, h_loc_18026]; exact h_finite_128 μ
  have h_loc_4848 : measurable_bounded_on_fundamental_interval (P : ℕ) F := measurable_bounded_of_le h_monic_9 h_ne_zero_193
  have h_mem_2474 : measurable_bounded_on_fundamental_interval (P : ℕ) (error_bound_transform k F) :=
    measurable_bounded_of_le (measurable_indexed_transform k h_monic_9) fun μ => le_trans (profile_truncation_le k F μ) (h_ne_zero_193 μ)
  have h_loc_13194 : measurable_bounded_on_fundamental_interval (P : ℕ) (F - error_bound_transform k F) :=
    measurable_bounded_of_le (h_monic_9.sub (measurable_indexed_transform k h_monic_9)) fun μ => le_trans tsub_le_self (h_ne_zero_193 μ)
  set e₁ : characteristic_locus → ZMod (P : ℕ) := fun ω => admissible_ray_of_local_bounds (P : ℕ) 0 (E₁ ω) - (Q : ZMod (P : ℕ)) * admissible_ray_of_local_bounds (P : ℕ) 0 (E₂ ω)
  set e₂ : characteristic_locus → ZMod (P : ℕ) := admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E₂
  have hd : siegel_uniformization_1 (exi_114 (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E₁) e₂) := uniformization_digit hE
  have he : siegel_uniformization_1 (exi_114 e₁ e₂) := siegel_uniformization_unit_shear hd _
  have hint' : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (w.A.map_105 P (E.z v)) R := fun v => DenseRationalPlaceSystem.bounded_filtration_map_residue P (h_loc_3017 v ▸ E.int v)
  set E' : weighted_atlas_transform.Data_1 (w.A.res P).M k :=
    polynomial_point_condition.tra_117 (polynomial_point_condition.fin_three_cast_injective_1 (prime_field_alg_closure P) (P : ℕ) ultrafilter_prime_weight) (fun v => w.A.map_105 P (E.z v)) R hint'
  have h_loc_10644 : E.IsValuationRingSpecialization P E' := ⟨fun v => by simp [E', polynomial_point_condition.tra_117, h_le_943 v], fun v => rfl,
    funext fun v => (h_loc_3017 v).symm⟩
  have h_loc_14611 : ∀ v, E'.g v = cast_int_matrix _ !![1, ((v : ℕ) : ℤ); 0, 1] := fun v => rfl
  obtain ⟨h_loc_7537, h_loc_6259⟩ := hlo_168 E' h_loc_10644
  have hloc : ∀ v : ℕ, Loc (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun o => -(v : ℤ) * exists_uniform_adjoint_residual_bound Y o)) := fun v =>
    (hX.exi_114 hY).comp (fun x : ZMod q₀ × ZMod q' => ((x.1 + ((-(v : ℤ) * ((x.2.val : ℕ) : ℤ) : ℤ) : ZMod q₀)).val : ℤ))
  have bounded_specialize_integer_variables : ∀ v : Fin k, dist (E'.z v) (c.exi_102 (D.indicator_transform_at_six F fun ω => e₁ ω - ((v : ℕ) : ZMod (P : ℕ)) * e₂ ω)) ≤
      l * f₀ + 2 := by
    intro v
    set invariant_form_coordinates : characteristic_locus → ZMod ((P : ℕ) ^ 1) := fun o => E₁ o - ((Q + (v : ℕ) : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o
    have h_loc_22190 := h_loc_11213 v v.2
    have h_loc_11296 : (fun ω => e₁ ω - ((v : ℕ) : ZMod (P : ℕ)) * e₂ ω) = admissible_ray_of_local_bounds (P : ℕ) 0 ∘ invariant_form_coordinates := by
      funext ω
      simp only [e₁, e₂, invariant_form_coordinates, Function.comp, local_ray_sub_mul]
      push_cast
      ring
    have h_subset_144 : siegel_uniformization_1 (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ invariant_form_coordinates) := uniformization_reduce h_loc_22190.1
    have h_loc_19999 : modular_event_bound τ (prime_power_lift_condition_reindex (g v)⁻¹ invariant_form_coordinates) (exists_uniform_adjoint_residual_bound X) := by
      have h1 := h_loc_22190.prime_power_lift_condition_reindex (hloc v) (g v)⁻¹
      have h2 : prime_power_lift_condition_reindex (g v)⁻¹ (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun o => -((v : ℕ) : ℤ) * exists_uniform_adjoint_residual_bound Y o)) = exists_uniform_adjoint_residual_bound X := by
        rw [← hg v]
        funext ω
        simp only [prime_power_lift_condition_reindex, exists_uniform_adjoint_residual_bound, Function.comp_apply, InvMemClass.coe_inv, Equiv.Perm.inv_def, Equiv.symm_symm,
          Equiv.symm_apply_apply]
      rwa [h2] at h1
    have h_loc_19966 : w.indicator_transform_at_six P f (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ prime_power_lift_condition_reindex (g v)⁻¹ invariant_form_coordinates) =
        l.toNNReal • w.indicator_transform_at_six P (fun μ => f μ / l.toNNReal) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ prime_power_lift_condition_reindex (g v)⁻¹ invariant_form_coordinates) := by
      have hU : siegel_uniformization_1 (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ prime_power_lift_condition_reindex (g v)⁻¹ invariant_form_coordinates) := uniformization_reduce h_loc_19999.1
      unfold FlatUltrafilterModel.indicator_transform_at_six
      rw [mean_square_div_const, D.smul h_loc_4848 hU, c.map_nnreal_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [h_loc_11296]
    show dist (w.A.map_105 P (E.z v)) (w.indicator_transform_at_six P f (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ invariant_form_coordinates)) ≤ l * f₀ + 2
    rw [h_loc_2030 v]
    rw [w.residue_smul_dist_eq P (g v) z h_loc_4848 h_subset_144]
    change dist (w.A.map_105 P z) (w.indicator_transform_at_six P f (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ prime_power_lift_condition_reindex (g v)⁻¹ invariant_form_coordinates)) ≤ l * f₀ + 2
    calc dist (w.A.map_105 P z) (w.indicator_transform_at_six P f (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ prime_power_lift_condition_reindex (g v)⁻¹ invariant_form_coordinates))
        ≤ dist (w.A.map_105 P z) (w.A.map_105 P (l.toNNReal • y)) +
            dist (w.A.map_105 P (l.toNNReal • y)) (w.indicator_transform_at_six P f (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ prime_power_lift_condition_reindex (g v)⁻¹ invariant_form_coordinates)) :=
          dist_triangle _ _ _
      _ ≤ 2 + l * f₀ := by
          gcongr
          · exact le_trans (Ari_102.PrimeLocalAnalysis.dist_map_to_residue_field_le P z _) hz
          · rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, h_loc_19966, MetricCone.dist_smul_smul, h_loc_18026]
            exact mul_le_mul_of_nonneg_left (hy _ h_loc_19999) hlo_200.le
      _ = l * f₀ + 2 := by ring
  have hδ : 0 ≤ l * f₀ + 2 := by positivity
  have hf2 := integral_bound_of_le_identity h_loc_18809 hfm hl hfl hfμ hsupp
  set h : ℤ → (w.A.res P).M.F := fun s => w.A.map_105 P ((E.h w.A.mass).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (s, 1))) with h_arg_10915
  have hQ' : dist (h Q) ((E'.h (w.A.res P).mass).exi_113 (((Q : ℤ) : prime_field_alg_closure P), 1)) ≤ 1 := by
    simpa [h] using h_loc_7537
  have hv' : ∀ v : Fin k, dist (h (-((v : ℕ) : ℤ)))
      ((E'.h (w.A.res P).mass).exi_113 (((-((v : ℕ) : ℤ) : ℤ) : prime_field_alg_closure P), 1)) ≤ 1 := fun v => by
    simpa [h] using h_loc_6259 v
  obtain ⟨hA, hB⟩ := bounded_measurable_weight_estimate c D hk ultrafilter_prime_weight h_loc_4848 hl hδ h_finite_128 h_le_4351 hFs hf2 h_loc_18716 he (fun v => E'.z v) E' rfl
    h_loc_14611 bounded_specialize_integer_variables (Q : ℤ) h hQ' hv'
  have hoff := polynomial_point_condition.uniform_criterion_of_avoiding_integers E h_le_943 hQ
  have h_loc_3068 : w.A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin ((Q : ℤ), 1))) = h Q := by
    simp only [h]
    rw [show (E.h w.A.mass) = E.exi_107 from rfl, weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ hoff]
  have dedekind_valuation : siegel_uniformization_1 E₁ := siegel_uniformization_fst_of_prod_1 hE
  have double_le_scaled_pow : siegel_uniformization_1 E₂ := uniformization_right hE
  refine ⟨?_, ?_⟩
  · have h_loc_25165 : (Q : ℤ) ∈ insert (Q : ℤ) ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)) :=
      Finset.mem_insert_self _ _
    have hA1 := hA (Q : ℤ) h_loc_25165
    have h_loc_10909 : (fun ω => e₁ ω + (((Q : ℤ) : ℤ) : ZMod (P : ℕ)) * e₂ ω) = admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E₁ := by
      funext ω
      simp only [e₁, e₂, Function.comp, Int.cast_natCast]
      ring
    rw [h_loc_10909] at hA1
    set T' := c.exi_102 (D.indicator_transform_at_six (error_bound_transform k F) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E₁) ⊞₂ D.indicator_transform_at_six (F - error_bound_transform k F) e₂) with h_arg_6400
    have hc1 : mat_100 (P : ℕ) (error_bound_transform k f) = error_bound_transform k F := by
      simp only [F, mat_100, error_bound_transform_indicator]
    have nor_101 : mat_100 (P : ℕ) (fun μ => f μ - error_bound_transform k f μ) = F - error_bound_transform k F := by
      funext μ
      simp only [F, mat_100, error_bound_transform_indicator, Pi.sub_apply]
      by_cases hμ : μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ)
      · simp [Set.indicator_of_mem hμ]
      · simp [Set.indicator_of_notMem hμ]
    have hT : w.indicator_transform_at_six P (fun μ => error_bound_transform k f μ / l.toNNReal) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E₁) ⊞₂
        w.indicator_transform_at_six P (fun μ => (f μ - error_bound_transform k f μ) / l.toNNReal) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E₂) = l.toNNReal⁻¹ • T' := by
      unfold FlatUltrafilterModel.indicator_transform_at_six
      rw [mean_square_div_const, mean_square_div_const, hc1, nor_101, D.smul h_mem_2474 (uniformization_reduce dedekind_valuation), D.smul h_loc_13194 (uniformization_reduce double_le_scaled_pow), c.map_nnreal_smul,
        c.map_nnreal_smul, h_arg_6400, c.map_pair_add, MetricCone.smul_metric_cone_box]
    have : (w.core P).W'.IsDense := (w.core P).dense
    have h_loc_21451 : T'.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
      rw [h_arg_6400, (c.transfer_preserves_invariants _).2]
      exact mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average (Ari_102.Pri_101.PrimeWeights.sum_mem_polar_cone_1 (D.equivariant_filtration_assignment_of_approx h_mem_2474) (D.equivariant_filtration_assignment_of_approx h_loc_13194) hd)
    have h_loc_24836 : (l.toNNReal⁻¹ • T').mul_volume_ball_le_lintegral_of_circle_average = 0 := by
      rw [Mri_100.residue_weight_eq_succ, h_loc_21451, mul_zero]
    have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal ((w.A.res P).M.Sub Unit) = 1 := by
      rw [Fin_101.weight_integral_eq_double_sum]
      exact (w.A.res P).mass
    rw [hT, Lift.map_residue_centered, DenseRationalPlaceSystem.map_to_residue_field_smul_2, h_loc_3068]
    have matrix_comparison_of_local_data : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have h_le_8110 : l.toNNReal ≠ 0 := by simp; linarith
    have eval2_smul_of_is_homogeneous : l.toNNReal⁻¹ • T' = ((k : ℝ≥0) * l.toNNReal)⁻¹ • ((k : ℝ≥0) • T') := by
      rw [smul_smul]
      congr 1
      field_simp
    calc dist ((((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q).exists_maximal_ideal_of_valuation) (l.toNNReal⁻¹ • T')
        ≤ dist (((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q) (l.toNNReal⁻¹ • T') := (dist_normalize_le_of_zero h_loc_18941 _ h_loc_24836).1
      _ = ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * dist (h Q) ((k : ℝ≥0) • T') := by
          rw [eval2_smul_of_is_homogeneous, MetricCone.dist_smul_smul]
      _ ≤ ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * (k * (l * f₀ + 2) + 2) := by gcongr
      _ ≤ f₀ + 4 / l := by
          have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
          rw [NNReal.coe_inv, NNReal.coe_mul, h_loc_18026, NNReal.coe_natCast]
          rw [inv_mul_le_iff₀ (by positivity)]
          have : k * l * (f₀ + 4 / l) = k * l * f₀ + 4 * k := by field_simp
          rw [this]
          nlinarith
  · have hint := integral_eq_of_support_inside_prime_interval h_loc_18809 k hfm hfl hsupp h_loc_11775
    have hB' := hB
    rw [hint] at hB'
    have hsum : ∑ v, matrix_family_bilinear_form (E.z v) (E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (-((v : ℕ) : ℤ), 1))) ≤
        ∑ v : Fin k, matrix_family_bilinear_form (E'.z v) (h (-((v : ℕ) : ℤ))) :=
      Finset.sum_le_sum fun v _ => DenseRationalPlaceSystem.pairing_le_residue_pairing P _ _
    have h_loc_6445 : isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin ((Q : ℤ), 1))) = isi_100 (h Q) := by
      rw [← h_loc_3068, DenseRationalPlaceSystem.integrality_test_map_residue]
    have h_loc_16034 : 20 * (k : ℝ) ^ 2 * (l * f₀ + 2 + 2) * (l + (l * f₀ + 2) + 2) =
        20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by ring
    rw [h_loc_6445]
    linarith

end com_125
