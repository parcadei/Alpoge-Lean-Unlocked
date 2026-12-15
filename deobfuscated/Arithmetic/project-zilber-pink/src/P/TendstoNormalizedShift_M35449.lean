module

public import P.SumLogBlockBoundsLe_M10802
import P.InvariantFamilyOfCoefficientBounds_M46329
import P.ExistsFixedTripotentOfIdempotent_M43079
import P.EventuallyOneLeScale_M11041
import P.NormKroneckerEqMul_M07387

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.Place_1
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏)

theorem group_factorization_step_bound {y y' : Mri_100 𝔏} (hy : (Set.range y.step).Finite)
    (hy' : (Set.range y'.step).Finite)
    {q : ℝ≥0} (hq : q ≠ 0) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    (v.T.rel (v.disjoint_average_norm_dist_bounds (y.step a)) (v.T.exists_group_factorization (g * q) (v.disjoint_average_norm_dist_bounds (y'.step (a - g))))).toReal ≤
      dist (v.filtration_point (q • y)) (v.filtration_point (q • y')) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have key := ExtendedNonnegativeReals.group_factorization_step_bound v (Mri_100.finite_range_step_smul hy q) (Mri_100.finite_range_step_smul hy' q)
    (q * a) (φ := g * q) (mul_nonneg hg q.2)
  rwa [Mri_100.smul_step_bounds hq, Mri_100.smul_step_bounds hq, mul_div_cancel_left₀ _ hq',
    show (q : ℝ) * a - g * q = q * (a - g) by ring, mul_div_cancel_left₀ _ hq'] at key

end Ari_102.Place_1

namespace Ari_102.number_field_zeta_condition
open MetricCone Con_101

namespace ResidueDerivationData
variable {R : UltrafilterScale} {S : ResidueDerivationData R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.IteratedIdealBounds}

private theorem log_weighted_cauchy_schwarz {m : ℕ} (hm : 2 ≤ m) (d : Nat.Primes → ℝ) :
    ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ * d ℓ ≤
    Real.log m * √((∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) / Real.log m) := by
  have hL : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have wed_100 : ∀ ℓ ∈ ultrametric_theta_torsion_criterion m, (0 : ℝ) < m.factorization ℓ := fun ℓ h => PrimeMetricCones.valuation_coe_pos_of_ne_zero ⟨ℓ, h⟩
  have hl : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ => Real.log_natCast_nonneg _
  have hsum : ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ * m.factorization ℓ = Real.log m := by
    have h1 := PrimeMetricCones.sum_prime_weights_mul_multiplicity hm
    rw [Finset.sum_coe_sort (ultrametric_theta_torsion_criterion m) (fun ℓ => PrimeMetricCones.exists_integral_eigenvalue_bound m ℓ * m.factorization ℓ)] at h1
    simp only [PrimeMetricCones.exists_integral_eigenvalue_bound, div_mul_eq_mul_div, ← Finset.sum_div] at h1
    exact (div_eq_one_iff_eq hL.ne').1 h1
  calc ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ * d ℓ
      = ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, √(Real.log ℓ * m.factorization ℓ) *
          (√(Real.log ℓ / m.factorization ℓ) * d ℓ) := by
        refine Finset.sum_congr rfl fun ℓ h => ?_
        have e : Real.log ℓ * m.factorization ℓ * (Real.log ℓ / m.factorization ℓ) =
            Real.log ℓ * Real.log ℓ := by field_simp [(wed_100 ℓ h).ne']
        rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg (hl ℓ) (wed_100 ℓ h).le), e,
          Real.sqrt_mul_self (hl ℓ)]
    _ ≤ √(∑ ℓ ∈ ultrametric_theta_torsion_criterion m, √(Real.log ℓ * m.factorization ℓ) ^ 2) *
          √(∑ ℓ ∈ ultrametric_theta_torsion_criterion m, (√(Real.log ℓ / m.factorization ℓ) * d ℓ) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √(Real.log m) * √(∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) := by
        rw [← hsum]
        congr 2 <;> refine Finset.sum_congr rfl fun ℓ h => ?_
        · exact Real.sq_sqrt (mul_nonneg (hl ℓ) (wed_100 ℓ h).le)
        · rw [mul_pow, Real.sq_sqrt (div_nonneg (hl ℓ) (wed_100 ℓ h).le)]
    _ = _ := by
        rw [Real.sqrt_div' _ hL.le, mul_div_assoc', eq_div_iff (Real.sqrt_pos.2 hL).ne',
          mul_right_comm, Real.mul_self_sqrt hL.le]

private theorem log_prime_distance_bound (m : ℕ) {w w' : S.A.M.F} (hw : (Set.range w.step).Finite)
    (hw' : (Set.range w'.step).Finite) (a : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    S.subobject_comparison_value m φ (w.exists_maximal_ideal_of_valuation.step a) (w'.exists_maximal_ideal_of_valuation.step (a - φ)) ≤ ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ *
      dist ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent ((m.factorization ℓ : ℝ≥0) • w))
        ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent ((m.factorization ℓ : ℝ≥0) • w')) := by
  refine Finset.sum_le_sum fun ℓ h => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  have wed_100 : (m.factorization ℓ : ℝ≥0) ≠ 0 := by
    exact_mod_cast (PrimeMetricCones.valuation_coe_pos_of_ne_zero ⟨ℓ, h⟩).ne'
  have hc : (Set.range w.exists_maximal_ideal_of_valuation.step).Finite := Mri_100.finite_range_scaled_steps hw _
  have hc' : (Set.range w'.exists_maximal_ideal_of_valuation.step).Finite := Mri_100.finite_range_scaled_steps hw' _
  have key := (S.A.pl ℓ).group_factorization_step_bound hc hc' wed_100 a hφ
  rw [S.A.pointwise_eq, S.A.pointwise_eq, Place_1.exists_fixed_tripotent_of_idempotent, Place_1.exists_fixed_tripotent_of_idempotent, Mri_100.filtration_value_smul, Mri_100.filtration_value_smul]
  simpa only [NNReal.coe_natCast] using key

private theorem SubmoduleLimitModel.sum_abs_coeff_step_bound {u : ℕ → ℕ} (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) {g : ℝ} (hg : 0 ≤ g)
    (e : S.valuation_estimate_of_local_coordinates.ν (.fin u) x = S.valuation_estimate_of_local_coordinates.ν (.fin u) x') (h : S.SubmoduleLimitModel y x.1) (h' : S.SubmoduleLimitModel y' x'.1)
    (b : ℝ) : S.sum_nat_abs_coeff_le u g (fun i => (y i).exists_maximal_ideal_of_valuation.step (b * S.lam i))
      (fun i => (y' i).exists_maximal_ideal_of_valuation.step (b * S.lam i - g * S.lam i)) ≤ 0 := by
  have fl := S.filter_of_affine_relations hu
  obtain ⟨hb, hx⟩ := fl.submodule_limit_compatibility x y h
  obtain ⟨hb', hx'⟩ := fl.submodule_limit_compatibility x' y' h'
  have hw := fl.dist_eq_sqrt_sum_sq _ _ hb hb'
  rw [← hx, ← hx', show (S.exists_alg_closed_valuation_extension (.fin u)).ν x = (S.exists_alg_closed_valuation_extension (.fin u)).ν x' from e, dist_self,
    zero_pow two_ne_zero] at hw
  set W := S.torus_coordinate_gap u (fun j ℓ => (S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (((u j).factorization ℓ : ℝ≥0) • y j))
    (fun j ℓ => (S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (((u j).factorization ℓ : ℝ≥0) • y' j)) with hW
  obtain ⟨C, hC⟩ := hu.2.1
  have hlim := hw.sqrt.const_mul (max C 0)
  rw [Real.sqrt_zero, mul_zero] at hlim
  refine le_of_tendsto_of_tendsto (S.tendsto_normalized_coefficient_sum hu hg _ _) hlim ?_
  filter_upwards [hu.1, hC, RealScaleEstimates.eventually_one_le_scale R, RealScaleEstimates.eventually_one_le_scale_1 S]
    with i h2 h_loc_17455 blo_104 hl
  have h2 : 2 ≤ u i := h2
  have hL : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have homogeneous_pred : (0 : ℝ) < S.lam i := by linarith
  have h_loc_6968 : Real.log (u i) ≤ max C 0 * R.J i := by
    have h_loc_5603 : (u i : ℝ) ≤ Real.exp (C * R.J i) := by simpa [PadicComplexValuation.u, algebraic_relation_of_cofinite_specializations] using h_loc_17455
    refine ((Real.log_le_iff_le_exp (by positivity)).2 h_loc_5603).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  set d : Nat.Primes → ℝ := fun ℓ => dist ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (((u i).factorization ℓ : ℝ≥0) • y i))
    ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (((u i).factorization ℓ : ℝ≥0) • y' i))
  have key := (log_prime_distance_bound (u i) (h.1.fin i).1 (h'.1.fin i).1 (b * S.lam i)
    (φ := g * S.lam i)
    (mul_nonneg hg (Nat.cast_nonneg _))).trans (log_weighted_cauchy_schwarz h2 d)
  have hX : √((∑ ℓ ∈ ultrametric_theta_torsion_criterion (u i), Real.log ℓ / (u i).factorization ℓ * d ℓ ^ 2) / Real.log (u i)) =
      S.lam i * √(W i) := by
    have e2 : (∑ ℓ ∈ ultrametric_theta_torsion_criterion (u i), Real.log ℓ / (u i).factorization ℓ * d ℓ ^ 2) / Real.log (u i) =
        (S.lam i : ℝ) ^ 2 * W i := by
      rw [hW, ResidueDerivationData.torus_coordinate_gap]
      field_simp
      rfl
    rw [e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq homogeneous_pred.le]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ Real.log (u i) * (S.lam i * √(W i)) := hX ▸ key
    _ ≤ max C 0 * R.J i * (S.lam i * √(W i)) := by gcongr
    _ = _ := by ring

private theorem SubmoduleLimitModel.tendsto_normalized_shift (h : S.SubmoduleLimitModel y x.1) (b : ℝ) :
    Tendsto (fun i => (b * S.lam i - -(y i).mul_volume_ball_le_lintegral_of_circle_average) / S.lam i) (R.U : Filter ℕ) (𝓝 b) := by
  have hlim := tendsto_const_nhds (x := b) |>.add h.1.mean.tendsto_div_nhds_zero
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [RealScaleEstimates.eventually_one_le_scale_1 S] with i hl
  have : (S.lam i : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem valuation_step_comparison {u : ℕ → ℕ} (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) {g β : ℝ} (hg : 0 ≤ g)
    (e : S.valuation_estimate_of_local_coordinates.ν (.fin u) x = S.valuation_estimate_of_local_coordinates.ν (.fin u) x') (h : S.exists_multiple_of_eigenvalue_mem T ≤ (S.exists_map_of_aeval_eq_zero_iff x).step β)
    (h' : (S.exists_map_of_aeval_eq_zero_iff x').step (β - g) ≤ S.exists_multiple_of_eigenvalue_mem T') : S.sum_nat_abs_coeff_le u g T T' ≤ 0 := by
  have hR := S.rep_limit_model x
  have hR' := S.rep_limit_model x'
  have mem_span_bounded_kernel_vectors : ∀ {V V' : S.IteratedIdealBounds}, S.exists_multiple_of_eigenvalue_mem V ≤ S.exists_multiple_of_eigenvalue_mem V' → S.sum_nat_abs_coeff_le u g V V' ≤ 0 := fun hV =>
    (exponential_scale_bound hu hg _ _).trans (by rw [ree_100 hV, mul_zero])
  have key : ∀ b < β, S.sum_nat_abs_coeff_le u g T T' ≤
      (PadicComplexValuation.fin u).depth R * g * (val ((S.exists_map_of_aeval_eq_zero_iff x').step (b - g)) - val ((S.exists_map_of_aeval_eq_zero_iff x').step (β - g))) := by
    intro b hb
    have eY' : (fun i => (S.rep x' i).exists_maximal_ideal_of_valuation.step (b * S.lam i - g * S.lam i)) =
        fun i => (S.rep x' i).step ((b - g) * S.lam i - -(S.rep x' i).mul_volume_ball_le_lintegral_of_circle_average) := by
      funext i; simp [Mri_100.exists_maximal_ideal_of_valuation, sub_mul]
    have hY : S.exists_multiple_of_eigenvalue_mem T ≤ S.exists_multiple_of_eigenvalue_mem fun i => (S.rep x i).exists_maximal_ideal_of_valuation.step (b * S.lam i) := by
      exact h.trans (hR.filtration_step_le_component_sum (hR.tendsto_normalized_shift b) hb)
    have hY' : S.exists_multiple_of_eigenvalue_mem (fun i => (S.rep x' i).exists_maximal_ideal_of_valuation.step (b * S.lam i - g * S.lam i)) ≤
        S.exists_multiple_of_eigenvalue_mem (S.differential_elimination_bound ((S.exists_map_of_aeval_eq_zero_iff x').step (b - g))) := by
      rw [eY', eigenvalue_multiple_right_inverse]; exact hR'.step_le_initial_term (hR'.tendsto_normalized_shift (b - g)) le_rfl
    have hE : (S.exists_map_of_aeval_eq_zero_iff x').step (β - g) ≤ (S.exists_map_of_aeval_eq_zero_iff x').step (b - g) := (S.exists_map_of_aeval_eq_zero_iff x').anti (by linarith)
    have h12 : S.sum_nat_abs_coeff_le u g (S.differential_elimination_bound ((S.exists_map_of_aeval_eq_zero_iff x').step (b - g))) (S.differential_elimination_bound ((S.exists_map_of_aeval_eq_zero_iff x').step (β - g))) ≤
        (PadicComplexValuation.fin u).depth R * g *
          (val ((S.exists_map_of_aeval_eq_zero_iff x').step (b - g)) - val ((S.exists_map_of_aeval_eq_zero_iff x').step (β - g))) := by
      refine (exponential_scale_bound hu hg _ _).trans_eq ?_
      rw [eigenvalue_multiple_right_inverse, eigenvalue_multiple_right_inverse, rel, inf_eq_right.2 hE]
    have h_loc_20011 : S.sum_nat_abs_coeff_le u g (S.differential_elimination_bound ((S.exists_map_of_aeval_eq_zero_iff x').step (β - g))) T' ≤ 0 := mem_span_bounded_kernel_vectors (by rwa [eigenvalue_multiple_right_inverse])
    linarith [coefficient_bound_triangle hu hg T (fun i => (S.rep x i).exists_maximal_ideal_of_valuation.step (b * S.lam i)) T', mem_span_bounded_kernel_vectors hY,
      coefficient_bound_triangle hu hg (fun i => (S.rep x i).exists_maximal_ideal_of_valuation.step (b * S.lam i))
        (fun i => (S.rep x' i).exists_maximal_ideal_of_valuation.step (b * S.lam i - g * S.lam i)) T',
      SubmoduleLimitModel.sum_abs_coeff_step_bound hu hg e hR hR' b, mem_span_bounded_kernel_vectors hY',
      coefficient_bound_triangle hu hg (fun i => (S.rep x' i).exists_maximal_ideal_of_valuation.step (b * S.lam i - g * S.lam i))
        (S.differential_elimination_bound ((S.exists_map_of_aeval_eq_zero_iff x').step (b - g))) T',
      coefficient_bound_triangle hu hg (S.differential_elimination_bound ((S.exists_map_of_aeval_eq_zero_iff x').step (b - g))) (S.differential_elimination_bound ((S.exists_map_of_aeval_eq_zero_iff x').step (β - g))) T']
  have hsub : Tendsto (fun b => b - g) (𝓝[<] β) (𝓝[<] (β - g)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_sub_right g).tendsto β).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun b hb => sub_lt_sub_right hb g)
  have ht := (((Mri_100.tendsto_step_val_left (S.exists_map_of_aeval_eq_zero_iff x') (β - g)).comp hsub).sub_const
    (val ((S.exists_map_of_aeval_eq_zero_iff x').step (β - g)))).const_mul ((PadicComplexValuation.fin u).depth R * g)
  rw [sub_self, mul_zero] at ht
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall key)

end ResidueDerivationData
end Ari_102.number_field_zeta_condition
