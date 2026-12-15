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
  filter_upwards [h, hu, UltrafilterScale.index_tendsto_at_top.eventually_ge_atTop 1] with i hi hu blo_104
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi
  calc R.J i * u i ≤ R.J i * (2 * R.P₀ i) := by gcongr
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by gcongr; exact le_self_pow₀ blo_104 two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring

theorem BoundedSpecialization.eventually_add_log_le {w w' : ℕ → ℝ} (h : BoundedSpecialization R w w') :
    ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (R.J i) ≤ w i := by
  have blo_104 := UltrafilterScale.index_tendsto_at_top (R := R).eventually_ge_atTop 1
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ 2 * R.P₀ i := blo_104.mono fun i hi => by
    have ceil : R.J i ^ 10 ≤ R.P₀ i := Nat.le_ceil _
    linarith [one_le_pow₀ (n := 10) hi]
  filter_upwards [h.log_terms_le_fractional_powers one, blo_104] with i hi blo_104
  rwa [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by linarith), mul_comm, ← mul_one (R.J i)]

omit [DecidableEq σ] in
theorem BoundedSpecialization.specialization_add_smul (h : BoundedSpecialization R (z α) (z γ)) (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ)
    (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) : R.locus_weight_bound (Z α + algebraic_relation_of_cofinite_specializations P • Z γ) (z α) := by
  refine int_109.eventual_exp_weight_bound eva_108 (h.log_terms_le_fractional_powers ?_)
  filter_upwards [hP, UltrafilterScale.index_tendsto_at_top.eventually_ge_atTop 1] with i hi blo_104
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (R.mem_exp_cover_of_bounds hi blo_104).2.2.2

def neg_mul_error_bound (S : ResidueDerivationData R) (z₀ : S.X) (m : ℝ) (k : ℕ) (a : ℝ≥0) : ℝ := dist z₀ (S.prime_weight_bound_of_uniform_estimate a z₀) + √(2 * m / k)

theorem tendsto_model_error_zero (z₀ : S.X) (m : ℝ) : Tendsto (fun j : ℕ => neg_mul_error_bound S z₀ m (j + 2) j) atTop (𝓝 0) := by
  have tail := (tendsto_const_nhds (x := z₀)).dist ((S.tendsto_approx_self z₀).comp tendsto_natCast_atTop_atTop)
  have root := (tendsto_const_nhds (x := 2 * m).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).sqrt
  simpa only [neg_mul_error_bound, Function.comp, dist_self, Real.sqrt_zero, add_zero] using tail.add root

theorem differential_coordinate_square_bound (hn : 0 < R.n) (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ) (field_tower_derivation_property_of_uniformity : BoundedSpecialization R (z α) (z γ))
    (hw : weight_vector_condition (fun j => w (α, j)) fun j => w (γ, j)) {k : ℕ} (hk : 2 ≤ k) (a : ℝ≥0) : R.DifferentialCoordinateSystem fun P =>
    isi_100 (S.K Z w) ^ 2 - 6 * neg_mul_error_bound S (S.K Z w) (paired_integrals_eq_diagonal R.n S.κ (fun j => w (α, j)) - paired_integrals_eq_diagonal R.n S.κ fun j => w (γ, j)) k a *
      isi_100 (S.K Z w) ≤
    S.valuation_estimate_of_local_coordinates.modular_matrix_entry (.fin P) (S.K (Function.update Z α (Z α + algebraic_relation_of_cofinite_specializations P • Z γ)) w) (S.valuation_estimate_of_local_coordinates.ν (.fin P) (S.K Z w)) := by
  let N : Fin k → ℤ := fun v => -((v : ℕ) + 1)
  have neg : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have inj : Function.Injective N := fun v v' e => Fin.ext (by simp only [N] at e; omega)
  have pos : 0 < k := by omega
  obtain ⟨F⟩ := S.nonempty_prime_residue_witness int_109 eva_108 field_tower_derivation_property_of_uniformity.eventually_add_log_le w inj a
  obtain ⟨x₀, y₀, hy₀, e₀, -, upper, uniformized_family_estimate⟩ := S.prime_family_count_comparison hn F int_109 eva_108 pos inj hw 0 1 (UltrafilterScale.finite_family_count_const 0)
    (UltrafilterScale.finite_family_count_const 1) (.of_forall fun _ => ⟨one_ne_zero, isCoprime_one_right, fun v => by simpa using (neg v).ne'⟩)
    ⟨_, by simpa using int_109.specialization_add_smul α⟩
  rw [one_smul, zero_smul, add_zero, Function.update_eq_self] at uniformized_family_estimate
  refine ((differential_coordinate_point_condition F hk neg hy₀ (e₀.mono fun _ => And.left)).eve_100 UltrafilterScale.eventual_factorization_system).mono
    fun P ⟨submodule_le_of_prime_scale, exists_group_factorization⟩ => ?_
  have hP := UltrafilterScale.affine_relations_of_eventual_factorization exists_group_factorization
  have size := field_tower_derivation_property_of_uniformity.specialization_add_smul int_109 eva_108 exists_group_factorization
  obtain ⟨x, y, hy, e, -, -, mab_100⟩ := S.prime_family_count_comparison hn F int_109 eva_108 pos inj hw (algebraic_relation_of_cofinite_specializations P) 1 hP.2.1 (UltrafilterScale.finite_family_count_const 1)
    (.of_forall fun i => ⟨one_ne_zero, isCoprime_one_right, fun v =>
      ((mul_one (N v)).trans_lt ((neg v).trans_le (Int.natCast_nonneg (P i)))).ne'⟩) ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at mab_100
  have pro_100 := EquivariantCone.Inv_100.invariant_siegel_family_of_specialization int_109
  have hk' : (0 : ℝ) < k := by exact_mod_cast pos
  refine S.valuation_estimate_of_local_coordinates.uniform_valuation_estimate hP (S.valuation_estimate_of_local_coordinates.local_integral_value_eq pro_100 (pro_100.invariant_family_update_add_smul eva_108 ⟨_, size⟩) w) ?_ uniformized_family_estimate mab_100
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (S.weight_transform_le a _) ?_
  · rw [MetricConeWithPairing.gauss_valuation_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk']
    exact upper
  · rw [S.valuation_estimate_of_local_coordinates.bound_smul _ _ _ _ hP, MetricConeWithPairing.gauss_valuation_smul, NNReal.coe_inv, NNReal.coe_natCast]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (submodule_le_of_prime_scale x y hy (e.mono fun _ => And.left)) (inv_pos.2 hk').le)
    ring

theorem finite_place_measure_property (hn : 0 < R.n) (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ) (field_tower_derivation_property_of_uniformity : BoundedSpecialization R (z α) (z γ)) :
    R.DifferentialCoordinateSystem fun P => S.valuation_estimate_of_local_coordinates.prime_residue_relation_2 (.fin P) (algebraic_relation_of_cofinite_specializations P) Z α γ := by
  obtain ⟨T, count, sub, dense⟩ := TopologicalSpace.exists_countable_dense_subset
    {w : σ × Fin R.n → ℝ≥0 | weight_vector_condition (fun j => w (α, j)) fun j => w (γ, j)}
  have encode_role_coordinates := UltrafilterScale.DifferentialCoordinateSystem.exists_ball_differentiable_scaled_chart count fun w hw => UltrafilterScale.DifferentialCoordinateSystem.all fun j : ℕ =>
    differential_coordinate_square_bound (S := S) hn int_109 eva_108 field_tower_derivation_property_of_uniformity (sub hw) (Nat.le_add_left 2 j) j
  refine (encode_role_coordinates.eve_100 UltrafilterScale.eventual_factorization_system).mono fun P ⟨h, exists_group_factorization⟩ => ?_
  have hP := UltrafilterScale.affine_relations_of_eventual_factorization exists_group_factorization
  have size := field_tower_derivation_property_of_uniformity.specialization_add_smul int_109 eva_108 exists_group_factorization
  have pro_100 := EquivariantCone.Inv_100.invariant_siegel_family_of_specialization int_109
  refine S.valuation_estimate_of_local_coordinates.closure_matrix_condition hP pro_100 eva_108 ⟨_, size⟩ dense fun w hw => ?_
  refine S.valuation_estimate_of_local_coordinates.valuation_eq_of_entry_bound hP (S.valuation_estimate_of_local_coordinates.local_integral_value_eq pro_100 (pro_100.invariant_family_update_add_smul eva_108 ⟨_, size⟩) w)
    (le_of_tendsto' (x := atTop) ?_ (h w hw))
  simpa using (((tendsto_model_error_zero (S.K Z w) _).const_mul 6).mul_const (isi_100 (S.K Z w))).const_sub (isi_100 (S.K Z w) ^ 2)

end PrimeMatrixWeight
end Ari_102.number_field_zeta_condition
