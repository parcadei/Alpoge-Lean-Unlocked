import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.E (uniform_polynomial_criterion permute_configuration)

namespace finite_prime_condition_11

theorem mul_log_le_quadratic {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have exh_100 : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left exh_100 hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

end finite_prime_condition_11

theorem core_existence_holds_1 : disjoint_blocks_core_existence := by
  intro lattice base_condition_of_polynomial_relation A n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, -⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.exi_101 q).compact_chart_density_gluing (R.field_range_le_of_ratios_generate q m) = 0 := ((A.exi_101 q).filtration_projection_properties _ 0).2.1
  have exists_ring_maps_with_nilpotent_images := K.S.exists_bihomogeneous_coordinates.twist
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := exists_ring_maps_with_nilpotent_images.box q (R.field_range_le_of_ratios_generate q m) y z K.S.ThetaAdditionLaw hvol K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := finite_prime_condition_11.mul_log_le_quadratic K.S.exists_bihomogeneous_coordinates.nonneg K.S.one_le
    have exists_homogeneous_specialization := hK.scaled_observable_preserves_invariant_tensors
    simp only [SubobjectIntervalQuotient.scaled_observable_preserves_invariant_tensors] at exists_homogeneous_specialization
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, h_loc_25116⟩ := hg
    have int_109 : permute_configuration g (R.Z ∘ Prod.map Sum.inl id) = R.Z ∘ Prod.map Sum.inl id :=
      funext fun x => PrimeLocalAnalysis.Renaming.reindex_eq_self_of_depends_on h_loc_25116 hdisj.symm (R.left_depends_on_primes x.1 x.2)
    have h_le_267 : uniform_polynomial_criterion (permute_configuration g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π := by
      rw [int_109]
      have h0 : uniform_polynomial_criterion (R.Z ∘ Prod.map Sum.inl id) (R.Z ∘ Prod.map Sum.inl id) 0 := by
        simp [uniform_polynomial_criterion, PrimeLocalAnalysis.thi_100]
      exact h0.trans hK.analytic_component_size.1.le
    have hd := hfix g h_le_267
    have e1 := (exists_ring_maps_with_nilpotent_images.inv q g (g⁻¹ • R.field_range_le_of_ratios_generate q m)).2 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (exists_ring_maps_with_nilpotent_images.exists_eval_growth_lipschitz q (g⁻¹ • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) ((A.density_smul q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) = dist (g • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have h_loc_3603 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ isi_100 y.exists_maximal_ideal_of_valuation := dist_nonneg
    have torsion_points_modular_matrix_property : 0 ≤ K.eval_append_rename_right 60 := (hK.scale_function_pos 60).le
    have thr_100 : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
        simpa using hK.mul_pow_le_of_mul_le (i := 0) (j := 13) (by norm_num)
      have hL := hK.pow_mul_length_eq_scale
      have hLp := hK.length_pos_1
      have h_le_3397 : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.bounded_complexity_polynomial_locus.1]
    have exists_square_parameter_configuration : Real.log ((q : ℕ) : ℝ) * (isi_100 y.exists_maximal_ideal_of_valuation * dist (g⁻¹ • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m)) ≤
        K.eval_append_rename_right 60 * K.J * isi_100 y.exists_maximal_ideal_of_valuation := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (isi_100 y.exists_maximal_ideal_of_valuation * dist (g • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (isi_100 y.exists_maximal_ideal_of_valuation * (m * (3 * K.eval_append_rename_right 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) h_loc_3603
        _ = K.eval_append_rename_right 60 * isi_100 y.exists_maximal_ideal_of_valuation * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.eval_append_rename_right 60 * isi_100 y.exists_maximal_ideal_of_valuation * K.J := mul_le_mul_of_nonneg_left thr_100 (mul_nonneg torsion_points_modular_matrix_property hn)
        _ = K.eval_append_rename_right 60 * K.J * isi_100 y.exists_maximal_ideal_of_valuation := by ring
    rw [e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y ε hy hε hh
    have hb := base_condition_of_polynomial_relation K dep τ hK hS R q m hG y ε hε fun l hl => hh ⟨l, hl⟩
    have hD := A.degree_nonneg_of_rank_zero hy.1
    simp only [MaskedCoefficientBounds.prime_local_weight_1]
    linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
