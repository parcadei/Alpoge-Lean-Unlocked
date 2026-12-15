module
public import P.ProfileTruncationLe_M07311
public import P.SiegelUniformizationUnitShear_M79920
public import P.BoundedMeasurableWeightEstimate_M29720
public import P.PrimePowerLiftConditionReindex_M90443
public import P.ResidueMapPreservesInvariants_M93060
public import P.MapToResidueFieldSmul_M56492
public import P.BoundedFiltrationResidue_M22073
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
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem map_unipotent_int_matrix {K : Type} [CommRing K] (ι : 𝓞 L →+* K) (v : ℕ) :
    cast_int_matrix K !![1, ((v : ℕ) : ℤ); 0, 1] = (!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map ι := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cast_int_matrix]

private theorem unipotent_matrix_to_field (v : ℕ) :
    toF (𝔽 := L) (!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) =
      cast_int_matrix L !![1, ((v : ℕ) : ℤ); 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cast_int_matrix, toF]

theorem prime_profile_bound_of_support (w : FlatUltrafilterModel L) {β : L ≃ₐ[ℚ] L} {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) {k : ℕ} (hk : 3 ≤ k)
    (ultrafilter_prime_weight : k ≤ (P : ℕ))
    {f : ℝ → ℝ≥0} (hfm : Measurable f) {l : ℝ} (hl : 1 ≤ l) (hfl : ∀ μ, (f μ : ℝ) ≤ l)
    (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) (h_loc_11775 : 2 * l < P)
    (h_loc_18716 : 4 * k * l * √(Real.log P) / P ≤ 1)
    {q₀ q' : ℕ} [NeZero q₀] [NeZero q'] {X : characteristic_locus → mem_of_coordinate_extension w.D q₀} {Y : characteristic_locus → mem_of_coordinate_extension w.D q'} (hX : Loc X) (hY : Loc Y)
    {τ f₀ : ℝ} (hf₀ : 0 ≤ f₀) {y : w.W.M.F}
    (hy : ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ 1), w.prime_power_lift_condition_1 P 1 τ E (w.conjugate_integer_family β X) →
      dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P (fun μ => f μ / l.toNNReal) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E)) ≤ f₀)
    {z : w.W.M.F} (hz : dist z (l.toNNReal • y) ≤ 2)
    (g : Fin k → residue_coordinate_space) (hg : ∀ v : Fin k, prime_power_lift_condition_reindex (g v) X = w.galois_translate β X fun o => -((v : ℕ) : 𝓞 L) * w.conjugate_integer_family β Y o)
    (E : w.IntegralUnimodularLifts k) (h_loc_2030 : ∀ v, E.z v = g v • z) (h_le_943 : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {R : ℕ} (h_loc_3017 : ∀ v, E.R v = R) {Q : ℕ} (hQ : 1 ≤ Q)
    (hlo_168 : ∀ E' : weighted_atlas_transform.Data_1 (w.A.res P).M k, E.IsValuationRingSpecialization (w.pair_of_node_eq_some P hP) E' →
      dist (w.dist_le_of_rare_residue_error P ((E.h w.W.mass).exi_113 (((Q : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).exi_113 (((Q : ℤ) : prime_field_alg_closure P), ((1 : ℤ) : prime_field_alg_closure P))) ≤ 1 ∧
      ∀ v : Fin k, dist (w.dist_le_of_rare_residue_error P ((E.h w.W.mass).exi_113 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).exi_113 (((-((v : ℕ) : ℤ) : ℤ) : prime_field_alg_closure P), ((1 : ℤ) : prime_field_alg_closure P))) ≤ 1)
    {E₁ E₂ : characteristic_locus → ZMod ((P : ℕ) ^ 1)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (h_loc_11213 : ∀ v : ℕ, v < k → w.prime_power_lift_condition_1 P 1 τ (fun o => E₁ o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o)
      (w.conjugate_integer_family β (w.galois_translate β X fun o => -(v : 𝓞 L) * w.conjugate_integer_family β Y o))) :
    dist (w.dist_le_of_rare_residue_error P ((((k : ℝ≥0) * l.toNNReal)⁻¹ • E.exi_113 (((Q : ℤ) : L), ((1 : ℤ) : L))).exists_maximal_ideal_of_valuation))
        (w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P (fun μ => error_bound_transform k f μ / l.toNNReal) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E₁) ⊞₂
          w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P (fun μ => (f μ - error_bound_transform k f μ) / l.toNNReal) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E₂)) ≤ f₀ + 4 / l ∧
      ∑ v, matrix_family_bilinear_form (E.z v) (E.exi_107.exi_113 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))) -
          isi_100 (E.exi_113 (((Q : ℤ) : L), ((1 : ℤ) : L))) ^ 2 ≤
        k * (2 * (∫ μ, (error_bound_transform k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
          20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by
  classical
  have h_loc_19314 : ∀ x : w.W.M.F, w.dist_le_of_rare_residue_error P x = (w.res (w.pair_of_node_eq_some P hP)).map_105 x := fun x => by
    simp only [FlatUltrafilterModel.dist_le_of_rare_residue_error, dif_pos hP]; rfl

  have h_loc_8122 : ∀ (t : ℝ≥0) (x : w.W.M.F), w.dist_le_of_rare_residue_error P (t • x) = t • w.dist_le_of_rare_residue_error P x := fun t x => by
    rw [h_loc_19314, h_loc_19314]; exact (w.res (w.pair_of_node_eq_some P hP)).map_to_residue_field_smul_2 t x
  have h_loc_4309 : ∀ x : w.W.M.F, w.dist_le_of_rare_residue_error P x.exists_maximal_ideal_of_valuation = (w.dist_le_of_rare_residue_error P x).exists_maximal_ideal_of_valuation := fun x => by
    rw [h_loc_19314, h_loc_19314]; exact (w.res (w.pair_of_node_eq_some P hP)).map_residue_centered x
  have h_loc_15591 : ∀ x x' : w.W.M.F, dist (w.dist_le_of_rare_residue_error P x) (w.dist_le_of_rare_residue_error P x') ≤ dist x x' := fun x x' => by
    rw [h_loc_19314, h_loc_19314]; exact (w.res (w.pair_of_node_eq_some P hP)).dist_residue_map_le_1 x x'
  have h_loc_11231 : ∀ x x' : w.W.M.F, matrix_family_bilinear_form x x' ≤ matrix_family_bilinear_form (w.dist_le_of_rare_residue_error P x) (w.dist_le_of_rare_residue_error P x') := fun x x' => by
    rw [h_loc_19314, h_loc_19314]; exact (w.res (w.pair_of_node_eq_some P hP)).pairing_le_residue_pairing x x'
  have h_loc_14787 : ∀ x : w.W.M.F, isi_100 (w.dist_le_of_rare_residue_error P x) = isi_100 x := fun x => by
    rw [h_loc_19314]; exact ((w.res (w.pair_of_node_eq_some P hP)).residue_map_preserves_invariants x).2
  set c := w.exists_derivation_over_algebraic_extension.core P
  set D := w.exists_derivation_over_algebraic_extension.digits P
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
  have hint' : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (w.dist_le_of_rare_residue_error P (E.z v)) R := fun v => by
    rw [h_loc_19314]; exact (w.res (w.pair_of_node_eq_some P hP)).bounded_filtration_residue (h_loc_3017 v ▸ E.int v)
  set E' : weighted_atlas_transform.Data_1 (w.A.res P).M k :=
    polynomial_point_condition.tra_117 (polynomial_point_condition.fin_three_cast_injective_1 (prime_field_alg_closure P) (P : ℕ) ultrafilter_prime_weight) (fun v => w.dist_le_of_rare_residue_error P (E.z v)) R hint'
  have h_loc_10644 : E.IsValuationRingSpecialization (w.pair_of_node_eq_some P hP) E' := by
    refine ⟨fun v => ?_, fun v => h_loc_19314 _, funext fun v => (h_loc_3017 v).symm⟩
    show cast_int_matrix (prime_field_alg_closure P) !![1, ((v : ℕ) : ℤ); 0, 1] = (E.exists_factorial_unit_threshold_of_std v).map (w.pair_of_node_eq_some P hP).1.ι
    rw [h_le_943 v]
    exact map_unipotent_int_matrix _ v
  have h_loc_14611 : ∀ v, E'.g v = cast_int_matrix _ !![1, ((v : ℕ) : ℤ); 0, 1] := fun v => rfl
  obtain ⟨h_loc_7537, h_loc_6259⟩ := hlo_168 E' h_loc_10644
  have hloc : ∀ v : ℕ, Loc (w.conjugate_integer_family β (w.galois_translate β X fun o => -(v : 𝓞 L) * w.conjugate_integer_family β Y o)) := fun v =>
    (hX.exi_114 hY).comp (fun x : mem_of_coordinate_extension w.D q₀ × mem_of_coordinate_extension w.D q' =>
      exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (translate_coordinates (w.is_transcendence_basis_sum_elim β) x.1 (-(v : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) x.2)))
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
    have h_loc_19999 : w.prime_power_lift_condition_1 P 1 τ (prime_power_lift_condition_reindex (g v)⁻¹ invariant_form_coordinates) (w.conjugate_integer_family β X) := by
      have h1 := h_loc_22190.prime_power_lift_condition_reindex (hloc v) (g v)⁻¹
      have h2 : prime_power_lift_condition_reindex (g v)⁻¹ (w.conjugate_integer_family β (w.galois_translate β X fun o => -((v : ℕ) : 𝓞 L) * w.conjugate_integer_family β Y o)) = w.conjugate_integer_family β X := by
        rw [← hg v]
        funext ω
        simp only [prime_power_lift_condition_reindex, FlatUltrafilterModel.conjugate_integer_family, Function.comp_apply, InvMemClass.coe_inv, Equiv.Perm.inv_def,
          Equiv.symm_symm, Equiv.symm_apply_apply]
      rwa [h2] at h1
    have h_loc_19966 : w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P f (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ prime_power_lift_condition_reindex (g v)⁻¹ invariant_form_coordinates) =
        l.toNNReal • w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P (fun μ => f μ / l.toNNReal) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ prime_power_lift_condition_reindex (g v)⁻¹ invariant_form_coordinates) := by
      have hU : siegel_uniformization_1 (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ prime_power_lift_condition_reindex (g v)⁻¹ invariant_form_coordinates) := uniformization_reduce h_loc_19999.1
      unfold com_125.FlatUltrafilterModel.indicator_transform_at_six
      rw [mean_square_div_const, D.smul h_loc_4848 hU, c.map_nnreal_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [h_loc_11296]
    show dist (w.dist_le_of_rare_residue_error P (E.z v)) (w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P f (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ invariant_form_coordinates)) ≤ l * f₀ + 2
    rw [h_loc_2030 v]
    rw [w.residue_smul_dist_eq P hP (g v) z h_loc_4848 h_subset_144]
    calc dist (w.dist_le_of_rare_residue_error P z) (w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P f (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ prime_power_lift_condition_reindex (g v)⁻¹ invariant_form_coordinates))
        ≤ dist (w.dist_le_of_rare_residue_error P z) (w.dist_le_of_rare_residue_error P (l.toNNReal • y)) +
            dist (w.dist_le_of_rare_residue_error P (l.toNNReal • y)) (w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P f (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ prime_power_lift_condition_reindex (g v)⁻¹ invariant_form_coordinates)) :=
          dist_triangle _ _ _
      _ ≤ 2 + l * f₀ := by
          gcongr
          · exact le_trans (h_loc_15591 z _) hz
          · rw [h_loc_8122, h_loc_19966]
            refine (le_of_eq (MetricCone.dist_smul_smul ..)).trans ?_
            rw [h_loc_18026]
            exact mul_le_mul_of_nonneg_left (hy _ h_loc_19999) hlo_200.le
      _ = l * f₀ + 2 := by ring
  have hδ : 0 ≤ l * f₀ + 2 := by positivity
  have hf2 := integral_bound_of_le_identity h_loc_18809 hfm hl hfl hfμ hsupp
  set h : ℤ → (w.A.res P).M.F := fun s => w.dist_le_of_rare_residue_error P ((E.h w.W.mass).exi_113 (((s : ℤ) : L), ((1 : ℤ) : L)))
    with h_arg_10915
  have hQ' : dist (h Q) ((E'.h (w.A.res P).mass).exi_113 (((Q : ℤ) : prime_field_alg_closure P), 1)) ≤ 1 := by
    simpa [h] using h_loc_7537
  have hv' : ∀ v : Fin k, dist (h (-((v : ℕ) : ℤ)))
      ((E'.h (w.A.res P).mass).exi_113 (((-((v : ℕ) : ℤ) : ℤ) : prime_field_alg_closure P), 1)) ≤ 1 := fun v => by
    simpa [h] using h_loc_6259 v
  obtain ⟨hA, hB⟩ := bounded_measurable_weight_estimate c D hk ultrafilter_prime_weight h_loc_4848 hl hδ h_finite_128 h_le_4351 hFs hf2 h_loc_18716 he (fun v => E'.z v) E' rfl
    h_loc_14611 bounded_specialize_integer_variables (Q : ℤ) h hQ' hv'
  have hoff : E.uniform_polynomial_criterion (((Q : ℤ) : L), ((1 : ℤ) : L)) := by
    refine polynomial_point_condition.uniform_criterion_of_nonvanishing E.toData_1 (fun v => ?_) (Q := (Q : ℤ)) (fun v => ?_)
    · rw [E.cast v, h_le_943 v]
      exact unipotent_matrix_to_field v
    · have : (0 : ℤ) < (Q : ℤ) + ((v : ℕ) : ℤ) := by omega
      exact_mod_cast this.ne'
  have h_loc_3068 : w.dist_le_of_rare_residue_error P (E.exi_113 (((Q : ℤ) : L), ((1 : ℤ) : L))) = h Q := by
    simp only [h]
    rw [show (E.h w.W.mass) = E.exi_107 from rfl, weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ hoff]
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
    have hT : w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P (fun μ => error_bound_transform k f μ / l.toNNReal) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E₁) ⊞₂
        w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P (fun μ => (f μ - error_bound_transform k f μ) / l.toNNReal) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E₂) = l.toNNReal⁻¹ • T' := by
      unfold com_125.FlatUltrafilterModel.indicator_transform_at_six
      rw [mean_square_div_const, mean_square_div_const, hc1, nor_101, D.smul h_mem_2474 (uniformization_reduce dedekind_valuation), D.smul h_loc_13194 (uniformization_reduce double_le_scaled_pow), c.map_nnreal_smul,
        c.map_nnreal_smul, h_arg_6400, c.map_pair_add, MetricCone.smul_metric_cone_box]
    have : c.W'.IsDense := c.dense
    have h_loc_21451 : T'.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
      rw [h_arg_6400, (c.transfer_preserves_invariants _).2]
      exact mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average (Ari_102.Pri_101.PrimeWeights.sum_mem_polar_cone_1 (D.equivariant_filtration_assignment_of_approx h_mem_2474) (D.equivariant_filtration_assignment_of_approx h_loc_13194) hd)
    have h_loc_24836 : (l.toNNReal⁻¹ • T').mul_volume_ball_le_lintegral_of_circle_average = 0 := by
      rw [Mri_100.residue_weight_eq_succ, h_loc_21451, mul_zero]
    have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal ((w.A.res P).M.Sub Unit) = 1 := by
      rw [Fin_101.weight_integral_eq_double_sum]
      exact (w.A.res P).mass
    erw [hT]
    rw [h_loc_4309, h_loc_8122, h_loc_3068]
    have matrix_comparison_of_local_data : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have h_le_8110 : l.toNNReal ≠ 0 := by simp; linarith
    have eval2_smul_of_is_homogeneous : l.toNNReal⁻¹ • T' = ((k : ℝ≥0) * l.toNNReal)⁻¹ • ((k : ℝ≥0) • T') := by
      rw [smul_smul]
      congr 1
      field_simp
    calc dist ((((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q).exists_maximal_ideal_of_valuation) (l.toNNReal⁻¹ • T')
        ≤ dist (((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q) (l.toNNReal⁻¹ • T') := (dist_normalize_le_of_zero h_loc_18941 _ h_loc_24836).1
      _ = ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * dist (h Q) ((k : ℝ≥0) • T') := by
          rw [eval2_smul_of_is_homogeneous]; erw [MetricCone.dist_smul_smul]
      _ ≤ ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * (k * (l * f₀ + 2) + 2) := by
          gcongr
          exact hA1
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
    have hsum : ∑ v, matrix_family_bilinear_form (E.z v) (E.exi_107.exi_113 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))) ≤
        ∑ v : Fin k, matrix_family_bilinear_form (E'.z v) (h (-((v : ℕ) : ℤ))) :=
      Finset.sum_le_sum fun v _ => by
        show _ ≤ matrix_family_bilinear_form (w.dist_le_of_rare_residue_error P (E.z v)) (w.dist_le_of_rare_residue_error P ((E.h w.W.mass).exi_113 _))
        exact h_loc_11231 _ _
    have h_loc_6445 : isi_100 (E.exi_113 (((Q : ℤ) : L), ((1 : ℤ) : L))) = isi_100 (h Q) := by
      rw [← h_loc_3068, h_loc_14787]
    have h_loc_16034 : 20 * (k : ℝ) ^ 2 * (l * f₀ + 2 + 2) * (l + (l * f₀ + 2) + 2) =
        20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by ring
    have submodule_independence : ∑ v : Fin k, matrix_family_bilinear_form (E'.z v) (h (-((v : ℕ) : ℤ))) - isi_100 (h Q) ^ 2 ≤
        k * (2 * (∫ μ, (error_bound_transform k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
          20 * (k : ℝ) ^ 2 * (l * f₀ + 2 + 2) * (l + (l * f₀ + 2) + 2) := hB'
    rw [h_loc_6445]
    linarith

end com_125.Field.Quantitative_1
