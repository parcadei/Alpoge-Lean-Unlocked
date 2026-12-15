module
public import P.UniformCriterionOfNonvanishing_M94539

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition
namespace PrimeMatrixWeight
variable {R : UltrafilterScale} {S : ResidueDerivationData R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → prime_residue_family} {z : σ → ℕ → ℝ} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {P : ℕ → ℕ}

def BoundedSpecialization (R : UltrafilterScale) (w w' : ℕ → ℝ) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)

theorem BoundedSpecialization.log_terms_le_fractional_powers {w w' : ℕ → ℝ} (h : BoundedSpecialization R w w') {u : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), u i ≤ 2 * R.P₀ i) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  filter_upwards [h, hu, (R.blo_104.mono_left R.hU).eventually_ge_atTop 1] with i hi hui blo_104
  have e := Real.exp_pos (w' i)
  have p : (0 : ℝ) ≤ R.P₀ i := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hui (by linarith : (0 : ℝ) ≤ R.J i), mul_nonneg (mul_nonneg p e.le)
    (by nlinarith : (0 : ℝ) ≤ R.J i * (R.J i - 1))]

theorem BoundedSpecialization.eventually_add_log_le {w w' : ℕ → ℝ} (h : BoundedSpecialization R w w') :
    ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (R.J i) ≤ w i := by
  filter_upwards [h, (R.blo_104.mono_left R.hU).eventually_ge_atTop 1] with i hi blo_104
  have p : (1 : ℝ) ≤ R.P₀ i := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have e := Real.exp_pos (w' i)
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : R.J i ≤ 2 * R.J i ^ 2 * R.P₀ i) e.le]

omit [DecidableEq σ] in
theorem BoundedSpecialization.specialization_add_smul (h : BoundedSpecialization R (z α) (z γ)) (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ)
    (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) : R.locus_weight_bound (Z α + algebraic_relation_of_cofinite_specializations P • Z γ) (z α) := by
  refine int_109.eventual_exp_weight_bound eva_108 ((h.log_terms_le_fractional_powers (u := fun i => (P i : ℝ)) (hP.mono fun i hi => ?_)).mono fun i hi => by simpa)
  simp only [UltrafilterScale.exists_group_factorization, Finset.mem_filter, Finset.mem_Icc] at hi
  have : P i ≤ 2 * R.P₀ i := hi.1.2.trans (Nat.floor_le_of_le (by
    push_cast [UltrafilterScale.P₀]; linarith [Nat.le_ceil (R.J i ^ 10)]))
  exact_mod_cast this

def neg_mul_error_bound (S : ResidueDerivationData R) (z₀ : S.X) (m : ℝ) (k : ℕ) (a : ℝ≥0) : ℝ := dist z₀ (S.prime_weight_bound_of_uniform_estimate a z₀) + √(2 * m / k)

theorem tendsto_model_error_zero (z₀ : S.X) (m : ℝ) : Tendsto (fun j : ℕ => neg_mul_error_bound S z₀ m (j + 2) j) atTop (𝓝 0) := by
  have clip := tendsto_iff_dist_tendsto_zero.1 ((S.tendsto_approx_self z₀).comp tendsto_natCast_atTop_atTop)
  have root := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds (x := 2 * m).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  simpa [neg_mul_error_bound, dist_comm z₀, Function.comp_def] using clip.add root

theorem differential_coordinate_square_bound (hn : 0 < R.n) (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ) (field_tower_derivation_property_of_uniformity : BoundedSpecialization R (z α) (z γ))
    (hw : weight_vector_condition (fun j => w (α, j)) fun j => w (γ, j)) {k : ℕ} (hk : 2 ≤ k) (a : ℝ≥0) : R.DifferentialCoordinateSystem fun P =>
    isi_100 (S.K Z w) ^ 2 - 6 * neg_mul_error_bound S (S.K Z w) (paired_integrals_eq_diagonal R.n S.κ (fun j => w (α, j)) - paired_integrals_eq_diagonal R.n S.κ fun j => w (γ, j)) k a *
      isi_100 (S.K Z w) ≤
    S.valuation_estimate_of_local_coordinates.modular_matrix_entry (.fin P) (S.K (Function.update Z α (Z α + algebraic_relation_of_cofinite_specializations P • Z γ)) w) (S.valuation_estimate_of_local_coordinates.ν (.fin P) (S.K Z w)) := by
  have hN : Function.Injective fun v : Fin k => -((v : ℕ) + 1 : ℤ) := fun v v' e => Fin.ext (by simpa using e)
  have neg : ∀ v : Fin k, -((v : ℕ) + 1 : ℤ) < 0 := fun v => by omega
  obtain ⟨F⟩ := S.nonempty_prime_residue_witness int_109 eva_108 field_tower_derivation_property_of_uniformity.eventually_add_log_le w hN a
  have adjoint_remainder_mem : R.finite_family_count_condition 1 := ⟨0, .of_forall fun i => by simp⟩
  have pro_100 := EquivariantCone.Inv_100.invariant_siegel_family_of_specialization int_109
  have e0 : (1 : prime_measure_index_1) • Z α + (0 : prime_measure_index_1) • Z γ = Z α := by rw [one_smul, zero_smul, add_zero]
  obtain ⟨x₀, y₀, left_representation, h_arg_2400, -, h_arg_3957, uniformized_family_estimate⟩ := S.prime_family_count_comparison hn F int_109 eva_108 (by omega) hN hw 0 1
    ⟨0, .of_forall fun i => by simp⟩ adjoint_remainder_mem
    (.of_forall fun i => ⟨by simp, isCoprime_one_right, fun v => by simpa using (neg v).ne'⟩)
    (by rw [e0]; exact ⟨_, int_109.specialization_add_smul α⟩)
  rw [e0, Function.update_eq_self] at uniformized_family_estimate
  have con := differential_coordinate_point_condition F hk neg left_representation (h_arg_2400.mono fun i hi => hi.1)
  refine ((con.eve_100 UltrafilterScale.eventual_factorization_system).eve_100 UltrafilterScale.exists_local_affine_relation_system).mono fun P ⟨⟨hc, h_mem_156⟩, h_loc_2816⟩ => ?_
  have component_mul_projection_apply : (1 : prime_measure_index_1) • Z α + algebraic_relation_of_cofinite_specializations P • Z γ = Z α + algebraic_relation_of_cofinite_specializations P • Z γ := by rw [one_smul]
  obtain ⟨x, y, rep, fib, -, -, mab_100⟩ := S.prime_family_count_comparison hn F int_109 eva_108 (by omega) hN hw (algebraic_relation_of_cofinite_specializations P) 1 h_loc_2816.2.1 adjoint_remainder_mem
    (.of_forall fun i => ⟨by simp, isCoprime_one_right, fun v => by have := neg v; simp only [Pi.one_apply, mul_one, algebraic_relation_of_cofinite_specializations]; omega⟩)
    (by rw [component_mul_projection_apply]; exact ⟨_, field_tower_derivation_property_of_uniformity.specialization_add_smul int_109 eva_108 h_mem_156⟩)
  rw [component_mul_projection_apply] at mab_100
  have hx : isi_100 ((k : ℝ≥0)⁻¹ • x₀) ≤ isi_100 (S.K Z w) := by
    rw [MetricConeWithPairing.gauss_valuation_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by positivity)]
    exact h_arg_3957
  refine S.valuation_estimate_of_local_coordinates.uniform_valuation_estimate h_loc_2816 (S.valuation_estimate_of_local_coordinates.local_integral_value_eq pro_100 (pro_100.invariant_family_update_add_smul eva_108 ⟨_, field_tower_derivation_property_of_uniformity.specialization_add_smul int_109 eva_108 h_mem_156⟩) w) hx uniformized_family_estimate
    mab_100 (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (S.weight_transform_le a _) ?_
  have h := mul_le_mul_of_nonneg_left (hc x y rep (fib.mono fun i hi => hi.1)) (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) k))
  rw [S.valuation_estimate_of_local_coordinates.bound_smul _ _ _ _ h_loc_2816, MetricConeWithPairing.gauss_valuation_smul, NNReal.coe_inv, NNReal.coe_natCast]
  refine le_of_eq_of_le ?_ h
  ring

theorem finite_place_measure_property (hn : 0 < R.n) (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ) (field_tower_derivation_property_of_uniformity : BoundedSpecialization R (z α) (z γ)) :
    R.DifferentialCoordinateSystem fun P => S.valuation_estimate_of_local_coordinates.prime_residue_relation_2 (.fin P) (algebraic_relation_of_cofinite_specializations P) Z α γ := by
  obtain ⟨T, hTs, hme_102, h_mem_910⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    {a : σ × Fin R.n → ℝ≥0 | weight_vector_condition (fun j => a (α, j)) fun j => a (γ, j)}).exists_countable_dense_subset
  have theta_addition_condition_of_plane_curve := UltrafilterScale.DifferentialCoordinateSystem.exists_ball_differentiable_scaled_chart hme_102 fun a ha => UltrafilterScale.DifferentialCoordinateSystem.all fun j : ℕ =>
    differential_coordinate_square_bound (S := S) (w := a) hn int_109 eva_108 field_tower_derivation_property_of_uniformity (hTs ha) (k := j + 2) (by omega) j
  refine ((theta_addition_condition_of_plane_curve.eve_100 UltrafilterScale.eventual_factorization_system).eve_100 UltrafilterScale.exists_local_affine_relation_system).mono fun P ⟨⟨hb, h_mem_156⟩, h_loc_2816⟩ => ?_
  have pro_100 := EquivariantCone.Inv_100.invariant_siegel_family_of_specialization int_109
  have hs : ∃ y, R.locus_weight_bound (Z α + algebraic_relation_of_cofinite_specializations P • Z γ) y := ⟨_, field_tower_derivation_property_of_uniformity.specialization_add_smul int_109 eva_108 h_mem_156⟩
  refine S.valuation_estimate_of_local_coordinates.closure_matrix_condition h_loc_2816 pro_100 eva_108 hs h_mem_910 fun a ha => ?_
  have lim := tendsto_const_nhds (x := isi_100 (S.K Z a) ^ 2).sub
    (((tendsto_model_error_zero (S := S) (S.K Z a)
      (paired_integrals_eq_diagonal R.n S.κ (fun j => a (α, j)) - paired_integrals_eq_diagonal R.n S.κ fun j => a (γ, j))).const_mul 6).mul_const (isi_100 (S.K Z a)))
  rw [mul_zero, zero_mul, sub_zero] at lim
  have le := le_of_tendsto' lim fun j => hb a ha j
  have d := S.valuation_estimate_of_local_coordinates.dist_sq_le (.fin P) (S.K (Function.update Z α (Z α + algebraic_relation_of_cofinite_specializations P • Z γ)) a) (S.valuation_estimate_of_local_coordinates.ν (.fin P) (S.K Z a)) h_loc_2816
  rw [S.valuation_estimate_of_local_coordinates.dist_origin _ _ h_loc_2816, S.valuation_estimate_of_local_coordinates.local_integral_value_eq pro_100 (pro_100.invariant_family_update_add_smul eva_108 hs) a] at d
  exact (dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

end PrimeMatrixWeight
end Ari_102.number_field_zeta_condition
