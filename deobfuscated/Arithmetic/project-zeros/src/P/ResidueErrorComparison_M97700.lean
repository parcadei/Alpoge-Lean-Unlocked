module

public import P.ConfigurationMapNormalization_M98452
public import P.DiagonalLeMatrixBilinearForm_M12545
public import P.AdmissibleScaleOfLe_M09968

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.AdelicIntegration_5.ArithmeticPrimeCones
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ}
  (R : EquivariantArithmeticFamily w sc c B)

theorem weight_support_between_one_prime {m : ℕ} {a : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S) : ∀ τ k μ, a τ k μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := by
  obtain ⟨-, -, g, ⟨⟨-, ⟨-, hK, h_loc_22088, hlo, -, hfl, h_loc_22099, -⟩⟩, -⟩, -, h_mem_1067⟩ := ha
  have hT := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_mem_2083 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_lt_244 : sc.lo < ((P : ℕ) : ℝ) := by
    have h := (h_loc_22099 P hP).1
    rw [hfl]
    exact_mod_cast h
  have hlt : g.β * sc.T < ((P : ℕ) : ℝ) :=
    lt_of_le_of_lt ((le_self_pow₀ h_mem_2083 (by omega)).trans hlo) h_lt_244
  exact fun τ => com_125.LogarithmicSums_1.support_inside_scale_interval (h_mem_1067 τ).2.1 h_le_1699 hK hlt

theorem residue_error_comparison {m q : ℕ} [NeZero q] {a : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a)
    (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) (matrix_reindex_condition : FilteredNilpotentGenerators) :
    sc.ω.hol_101 (1 / 10) fun P => dist (w.dist_le_of_rare_residue_error P (R.pow_100 a q X)) (w.dist_le_of_rare_residue_error P (matrix_reindex_condition.exi_106 w.W)) ≤
      sc.e + √((isi_100 (R.pow_100 a q X) + sc.e) ^ 2 + isi_100 (matrix_reindex_condition.exi_106 w.W) ^ 2 + 2 * galois_weight_bound_2 m a) := by
  classical
  obtain ⟨-, hIn, hn⟩ := ArithmeticVolume_6.configuration_map_normalization ha
  have hst : ∀ τ, nonnegative_function_family_bound m (a τ) := fun τ => by
    obtain ⟨-, -, g, -, -, h_mem_1067⟩ := ha
    exact (h_mem_1067 τ).1
  obtain ⟨-, -, hM⟩ := ArithmeticVolume_6.depth_approximation_condition R ha hq hX
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω hM le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hSp : P ∈ w.GermExpressionBound := hIn hP
  have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
  have commuting_matrix_polynomial_relation := weight_support_between_one_prime hc ha hP
  have h_loc_1940 := ArithmeticVolume_6.residue_value_ne_base hc ha hq hX P hP
  rw [← hn] at h_loc_1940
  obtain ⟨E, number_field_polynomial_4, double_block_equiv_1⟩ := h_loc_1940
  set x := R.pow_100 a q X with hx
  obtain ⟨c0, hc0⟩ : ∃ c0 : (w.A.res P).M.F,
      c0 = prime_power_fiber_scaling_finset_sum Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P (RationalUltrascale.depth sc m).n (a i.2) (E i) :=
    ⟨_, rfl⟩
  have h1 : dist (w.dist_le_of_rare_residue_error P x) c0 ≤ sc.e := by
    subst hc0
    exact hQ E ⟨number_field_polynomial_4, fun α τ' => (double_block_equiv_1 α τ').trans (by linarith [sc.tau_pos] : sc.τ / 4 ≤ sc.τ)⟩
  have h_loc_10644 : w.dist_le_of_rare_residue_error P (matrix_reindex_condition.exi_106 w.W) = matrix_reindex_condition.exi_106 (w.A.res P) := by
    unfold FilteredNilpotentGenerators.exi_106
    rw [w.residue_projection_smul_1 hSp, w.finite_coordinate_element_residue hSp]
  have hnB : isi_100 (matrix_reindex_condition.exi_106 (w.A.res P)) = isi_100 (matrix_reindex_condition.exi_106 w.W) := by
    rw [← h_loc_10644]; exact (w.projection_preserves_coordinate_and_size hSp _).2
  rw [h_loc_10644]
  have h_loc_22855 : ∀ i, siegel_uniformization_1 (E i) := fun i => ((joint_iff_marginals_and_independence (E := fun i o => E i o)).1 (by convert number_field_polynomial_4)).1 i
  have h_loc_5629 : ∀ i : Unit × (L ≃ₐ[ℚ] L),
      -weight_family_integral m (a i.2) ≤ matrix_family_bilinear_form (matrix_reindex_condition.exi_106 (w.A.res P)) (w.exists_derivation_over_algebraic_extension.con_100 P (RationalUltrascale.depth sc m).n (a i.2) (E i)) := by
    intro i
    have h_loc_23118 : nonnegative_function_family_bound (RationalUltrascale.depth sc m).n (a i.2) := by rw [hn]; exact hst i.2
    have h := w.exists_derivation_over_algebraic_extension.diagonal_le_matrix_bilinear_form P h7 h_loc_23118 (h_loc_22855 i) matrix_reindex_condition
    have h_loc_18941 : com_125.Cone.paired_integrals_eq_diagonal P (RationalUltrascale.depth sc m).n (a i.2) = weight_family_integral m (a i.2) :=
      (com_125.paired_integral_eq_weight_integral w.exists_int_of_linear_tests P h_loc_23118.1 (commuting_matrix_polynomial_relation i.2) le_rfl).trans (by rw [hn])
    rw [h_loc_18941] at h
    exact h.trans_eq (matrix_family_pairing_comm _ _)
  have hpos : -galois_weight_bound_2 m a ≤ matrix_family_bilinear_form c0 (matrix_reindex_condition.exi_106 (w.A.res P)) := by
    have hsum : ∑ i : Unit × (L ≃ₐ[ℚ] L), -weight_family_integral m (a i.2) = -galois_weight_bound_2 m a := by
      rw [Finset.sum_neg_distrib, Fintype.sum_prod_type]
      simp [galois_weight_bound_2]
    rw [← hsum]
    subst hc0
    exact ((Finset.sum_le_sum fun i _ => h_loc_5629 i).trans (sum_bilinear_form_le _ Finset.univ _)).trans_eq (matrix_family_pairing_comm _ _)
  have hnc : isi_100 c0 ≤ isi_100 x + sc.e := by
    have h_loc_16003 := dist_triangle c0 (w.dist_le_of_rare_residue_error P x) 0
    have h_loc_21736 : dist c0 (w.dist_le_of_rare_residue_error P x) ≤ sc.e := (dist_comm _ _).trans_le h1
    have h_le_5496 : isi_100 c0 = dist c0 0 := rfl
    have hr0 : isi_100 (w.dist_le_of_rare_residue_error P x) = dist (w.dist_le_of_rare_residue_error P x) 0 := rfl
    have hr : isi_100 (w.dist_le_of_rare_residue_error P x) = isi_100 x := (w.projection_preserves_coordinate_and_size hSp _).2
    linarith
  have hdc : dist c0 (matrix_reindex_condition.exi_106 (w.A.res P)) ≤
      √((isi_100 x + sc.e) ^ 2 + isi_100 (matrix_reindex_condition.exi_106 w.W) ^ 2 + 2 * galois_weight_bound_2 m a) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_eq_symm_integral, hnB]
    have h0 := matrix_norm_nonneg c0
    nlinarith
  calc dist (w.dist_le_of_rare_residue_error P x) (matrix_reindex_condition.exi_106 (w.A.res P))
      ≤ dist (w.dist_le_of_rare_residue_error P x) c0 + dist c0 (matrix_reindex_condition.exi_106 (w.A.res P)) := dist_triangle _ _ _
    _ ≤ sc.e + √((isi_100 x + sc.e) ^ 2 + isi_100 (matrix_reindex_condition.exi_106 w.W) ^ 2 + 2 * galois_weight_bound_2 m a) := add_le_add h1 hdc

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.AdelicIntegration_5.ArithmeticPrimeCones
