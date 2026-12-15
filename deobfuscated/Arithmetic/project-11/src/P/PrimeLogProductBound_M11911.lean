import P.ResidueDegreeBound_M86149
import P.ResidueFinsetOfBaseCondition_M51449

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

private theorem residual_integrality_of_local_tests (A : DenseRationalPlaceSystem) (q : Nat.Primes) (T : A.M.Sub Unit) :
    isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation ≤ 1 := by
  have hm := (A.pl q).pairing_singleton_eq_integral
  refine (Mri_100.size_le_of_bounded_filtration hm (Mri_100.algebraic_independent_of_adjoin_eq_top T)).trans ((sq_le_one_iff₀ (matrix_norm_nonneg _)).1 ?_)
  exact (Mri_100.sq_eq_val T).trans_le ((Mri_100.val_le_total T).trans_eq hm)

private theorem lattice_height_distance_estimate {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {q : Nat.Primes} {p : A.X q}
    (hp : (A.pl q).compact_chart_density_gluing p = 0) {T T' : A.M.Sub Unit} (exists_weighted_homogeneous_monic_relation : d.deg T' = d.deg T) :
    PrimeCounting_1.masked_submodule_weight d q p T - Real.log (q : ℕ) * (√(Con_101.is_term_conditional_prod T T') * dist p ProjectiveKobayashiChain.o) ≤
        PrimeCounting_1.masked_submodule_weight d q p T' := by
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 ((PrimeCounting_1.prime_lipschitz_criteria.lipschitz A d q p p hp
      hp).2.2.1 T T')).2
    (Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le))
  rw [mul_sub] at hb
  simp only [PrimeCounting_1.masked_submodule_weight, exists_weighted_homogeneous_monic_relation]
  linarith

private theorem prime_log_product_bound {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {K : LevelParameters d n}
    (h : K.LargeParameterBounds) {q : Nat.Primes} {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.prime_sum_constant * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.number_field_rank_parameter 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rwa [div_pow, one_pow, ← pow_mul]
  have exh_100 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hQ := (h.q_pow_pos 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.prime_sum_constant * K.J) :=
        mul_le_mul hs hr (mul_nonneg exh_100 hr0) (by positivity)
    _ = K.number_field_rank_parameter 7 * K.J := by
        rw [K.log_bound_eq_prime_sum_div_pow, show (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q :     ℝ) ^ 7 by ring]
        field_simp

private theorem bounded_depth_lattice_estimate {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι] {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    {a : PrimeTestData K dep τ} (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) {T T' : A.M.Sub Unit}
    {U : place_family A n (NormalizedWeightCoordinates dep)} (hT : a.period_derivation_condition T U (1 / (K.Q : ℝ) ^ 32) 3)
    (hT' : a.period_derivation_condition T' U (1 / (K.Q : ℝ) ^ 32) 3) : Con_101.is_term_conditional_prod T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := h.hundred_mul_pow_le_pow_1 (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have h_le_2297 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (h.q_pow_pos 32) (h.scale_pow_mono (by norm_num))
  have h_le_6153 := h.geometric_scale_separation zero_le_one (i := 30) (j := 32) (by norm_num)
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := by positivity
  linarith [hT.controlled_product_of_add_le h hs hT' hc]

namespace PrimeTestData.WeightedLevelRepresentation
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : PrimeTestData K dep τ}
  (V : a.WeightedLevelRepresentation)

theorem masked_weight_eval_le (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) (z : ι → ℤ)
    (x : BoundedLatticePairs (G.WeightedResidueData dep (ι → ℤ))) (hz : a.BoundedAdjointLattice z) (hx : x.box_parametrization_principle a.weighted_residue_condition)
    (hw : matrix_list_prod_bound x ≤ K.Q) : a.masked_submodule_weight z (x.eval V.weighted_residue_subobject) ≤ K.number_field_rank_parameter 2 * K.J := by
  obtain ⟨h_loc_15247, exists_weighted_homogeneous_monic_relation, h_loc_7696⟩ := V.residue_degree_bound h hs x hx hw
  set T := x.eval V.weighted_residue_subobject
  set g := a.move z
  set y : A.M.F := ((1 : ℕ) : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T
  have hy : K.complex_differential_polynomial_condition y := (LevelParameters.residual_independence_and_differential_condition h 1 h_loc_15247 exists_weighted_homogeneous_monic_relation h.one_le_power_representation
    ((LevelParameters.zero_satisfies_parameter_bounds h).mono h zero_le_one)).1
  have h_loc_20222 : PrimeConfigurations.algebraic_coordinate_polynomial_condition K.level a.frame (g⁻¹ • y) (1 / (K.Q : ℝ) ^ 15) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    refine local_residue_offset_estimate K.level a.finite_index_condition_3.1 (a.unimodular_lift_house_bound z hz) ?_
    refine PrimeConfigurations.finite_type_of_prime_residue residue_bound_1 K.level a.frame y _ _ _ _ _ _ (h_loc_7696 1)
      (by norm_num) (by linarith [h.analytic_component_size.1]) ?_
    exact mul_le_mul_of_nonneg_right (h.scale_pow_mono (by norm_num)) h.first_scale_nonneg
  have htop := a.top _ _ (hy.smul h g⁻¹) (by positivity) h_loc_20222
  have hΛ : (A.pl a.q).compact_chart_density_gluing (g • a.Λ) = 0 := (A.density_smul a.q g a.Λ).1.trans a.compact_chart_density_gluing
  have h_loc_16134 := (PrimeCounting_1.prime_lipschitz_criteria.intermediate_field_valuation_spec A d a.q g a.Λ).2.2.1 _ (hy.smul h g⁻¹).1
  rw [show A.toNormalizedMeasureAction.aeval_preserves_congruence g (g⁻¹ • y) = y from smul_inv_smul g y,
    (PrimeCounting_1.prime_lipschitz_criteria.large_parameter_bound_add A d a.q _ hΛ).1] at h_loc_16134
  have hn : isi_100 (g⁻¹ • y).exists_maximal_ideal_of_valuation ≤ 1 := by
    rw [LevelParameters.integral_local_test_projection g⁻¹ hy.1, Mri_100.filtration_value_smul, gauss_valuation_smul]
    simpa using residual_integrality_of_local_tests A a.q T
  have blo_104 := h.scale_j_pos
  have e₁ : K.number_field_rank_parameter 10 * K.J * isi_100 (g⁻¹ • y).exists_maximal_ideal_of_valuation ≤ K.number_field_rank_parameter 10 * K.J :=
    mul_le_of_le_one_right (mul_pos (h.log_scale_pos 10) blo_104).le hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.prime_sum_constant * K.J * (1 / (K.Q : ℝ) ^ 15) = K.number_field_rank_parameter 4 * K.J := by
    have := (h.q_pow_pos 4).ne'
    rw [K.log_bound_eq_prime_sum_div_pow, show (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 11 * (K.Q : ℝ) ^ 4 by ring]
    field_simp
  have e₃ : K.number_field_rank_parameter 10 + K.number_field_rank_parameter 4 + K.number_field_rank_parameter 40 ≤ K.number_field_rank_parameter 2 := by
    linarith [h.log_scale_antitone (i := 4) (j := 10) (by norm_num),
      h.log_scale_antitone (i := 4) (j := 40) (by norm_num),
      h.hundred_mul_scale_le (i := 2) (j := 4) (by norm_num), h.log_scale_pos 4]
  have e₄ := mul_le_mul_of_nonneg_right e₃ blo_104.le
  simp only [Nat.cast_one, NNReal.coe_one, one_mul] at h_loc_16134
  change PrimeCounting_1.masked_submodule_weight d a.q (g • a.Λ) T ≤ _
  linarith

theorem masked_weight_lower_bound (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ)
    (z : ι → ℤ) (x : G.WeightedResidueData dep (ι → ℤ)) (hz : a.BoundedAdjointLattice z) (hx : a.weighted_residue_condition x)
    (h_mem_2233 : x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ integer_vector_condition K a.q a.exponents_1 x.y)) :
    -(K.number_field_rank_parameter 2 * K.J) ≤ a.masked_submodule_weight z (V.weighted_residue_subobject x) := by
  obtain ⟨hxa, hW⟩ := hx
  set T₀ := (V.rep x.s x.t).step (V.level x.s x.t x.β)
  have h_le_8740 : -(K.number_field_rank_parameter 4 * K.J) ≤ PrimeCounting_1.masked_submodule_weight d a.q a.Λ T₀ := V.step_lower_bound _ _ _
      hW.1
  have h_loc_20785 : a.BoundedAdjointLattice 0 := fun l => by
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have bounded_field_representation_one : ∀ T, PrimeCounting_1.permute_subspace A (a.move 0) T = T := fun T => by
    rw [a.move_base_configuration]
    exact A.act.one Unit T
  have trace_bound_of_entry_bounds := V.period_derivation_of_frame h hs
  have adj_101 := trace_bound_of_entry_bounds (a.move 0) 0 x.s x.t (V.level x.s x.t x.β) hW (a.unimodular_lift_house_bound 0 h_loc_20785)
  simp only [bounded_field_representation_one] at adj_101
  have hinv : ∀ g : configuration_permutation_subgroup, PrimeCounting_1.masked_submodule_weight d a.q (g • a.Λ) (PrimeCounting_1.permute_subspace A g T₀) =
      PrimeCounting_1.masked_submodule_weight d a.q a.Λ T₀ :=
    fun g => (PrimeCounting_1.prime_lipschitz_criteria.intermediate_field_valuation_spec A d a.q g a.Λ).2.1 T₀ adj_101.1.1
  have exists_weighted_homogeneous_monic_relation : ∀ g : configuration_permutation_subgroup, d.deg (PrimeCounting_1.permute_subspace A g T₀) = d.deg T₀ :=
      fun g => d.act g T₀ adj_101.1.1
  have blo_104 := h.scale_j_pos
  have hsum : K.number_field_rank_parameter 4 + K.number_field_rank_parameter 7 + K.number_field_rank_parameter 10 ≤ K.number_field_rank_parameter 2 := by
    linarith [h.log_scale_antitone (i := 4) (j := 7) (by norm_num),
      h.log_scale_antitone (i := 4) (j := 10) (by norm_num),
      h.hundred_mul_scale_le (i := 2) (j := 4) (by norm_num), h.log_scale_pos 4]
  have h_loc_18229 := mul_le_mul_of_nonneg_right hsum blo_104.le
  have h7 := mul_pos (h.log_scale_pos 7) blo_104
  have hlo_156 := mul_pos (h.log_scale_pos 10) blo_104
  change -(K.number_field_rank_parameter 2 * K.J) ≤ PrimeCounting_1.masked_submodule_weight d a.q (a.move z • a.Λ)
      (PrimeCounting_1.permute_subspace A (a.move x.y) T₀)
  rcases h_mem_2233 with hy | ⟨hy, hst⟩ | ⟨h_loc_8439, eval2_smul_of_is_homogeneous⟩
  · rw [hy, hinv]
    linarith
  · rw [hy, bounded_field_representation_one]
    have hd := bounded_depth_lattice_estimate h hs ((trace_bound_of_entry_bounds (a.move z) z x.s x.t (V.level x.s x.t x.β) hW
      (a.unimodular_lift_house_bound z hz)).2 hst) (adj_101.2 hst)
    have hc := lattice_height_distance_estimate d ((A.density_smul a.q (a.move z) a.Λ).1.trans a.compact_chart_density_gluing)
      (exists_weighted_homogeneous_monic_relation (a.move z)).symm
    rw [hinv] at hc
    have hdist : dist (a.move z • a.Λ) ProjectiveKobayashiChain.o = dist a.Λ ProjectiveKobayashiChain.o := by
      calc dist (a.move z • a.Λ) ProjectiveKobayashiChain.o
          = dist (a.move z • a.Λ) (a.move z • (ProjectiveKobayashiChain.o : A.X a.q)) := by
            rw [(A.density_smul a.q (a.move z) ProjectiveKobayashiChain.o).2]
        _ = dist a.Λ ProjectiveKobayashiChain.o := dist_smul _ _ _
    have hm := prime_log_product_bound h hd (r := dist (a.move z • a.Λ) ProjectiveKobayashiChain.o) dist_nonneg
      (by rw [hdist]; exact a.exists_eval_growth_lipschitz)
    linarith
  · rw [h_loc_8439, a.move_base_configuration, one_smul]
    obtain ⟨g, h_arg_8531, hoff⟩ := a.small x.y eval2_smul_of_is_homogeneous
    have hd := bounded_depth_lattice_estimate h hs (trace_bound_of_entry_bounds g x.y x.s x.t (V.level x.s x.t x.β) hW hoff).1
      (trace_bound_of_entry_bounds (a.move x.y) x.y x.s x.t (V.level x.s x.t x.β) hW (a.unimodular_lift_house_bound x.y hxa)).1
    have hc := lattice_height_distance_estimate d a.compact_chart_density_gluing ((exists_weighted_homogeneous_monic_relation (a.move x.y)).trans (exists_weighted_homogeneous_monic_relation g).symm)
    have hm := prime_log_product_bound h hd (r := dist a.Λ ProjectiveKobayashiChain.o) dist_nonneg a.exists_eval_growth_lipschitz
    have homogeneous_component_mem_move := (abs_le.1 ((PrimeCounting_1.prime_lipschitz_criteria.lipschitz A d a.q a.Λ (g • a.Λ) a.compact_chart_density_gluing
      ((A.density_smul a.q g a.Λ).1.trans a.compact_chart_density_gluing)).1 (PrimeCounting_1.permute_subspace A g T₀))).1
    rw [hinv, dist_comm] at homogeneous_component_mem_move
    linarith

end PrimeTestData.WeightedLevelRepresentation

end ExplicitBounds_1.RationalUltrascale
