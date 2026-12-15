import P.ExistsRingModelOfGaloisRatFunc_M98147
import P.PrimeFactorsAtChart_M95991

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 800000
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.SeparatingPolynomialData
open finite_scale_index finite_scale_index.L finite_scale_index.N.monodromy_comparison_condition Matrix K Complex Filter Topology
open SiegelGeometry (real_matrix_of_int)
variable {D : IsHypersurfacePresentation} {R m : ℕ} {y : complex_coordinate_condition D.n ℝ} {G : Fin m → transform_compatible D.n ℤ}
variable (s : HeightGrowthBounds D R)
include s
theorem equivariant_addition_criterion {r : ℕ} (l : r ≤ R) (h : ZeroFreePolydisc D r (R, y)) : ∃ a : D.CompactDomainData, BoundedProjectionData (A 60 R) a ∧ y ∈ a.set := by
  obtain ⟨m, G, ⟨-, w, sum_vanishes_iff_on_uniqueness_sets, ⟨G₀, symmetric_shear_conjugation⟩, g⟩, x, σ, t, a, b, c, d⟩ := h
  obtain ⟨π, p1, p2, projection_eq_of_bracket_eq_zero⟩ := prime_factors_at_chart s sum_vanishes_iff_on_uniqueness_sets ⟨fun i j => (symmetric_shear_conjugation.1 i j).trans (Nat.cast_le.2 l), symmetric_shear_conjugation.2⟩
  obtain ⟨x₀, m0, -, E, T⟩ := sum_vanishes_iff_on_uniqueness_sets
  have local_pair_relation : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) s.1)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = R * (D.n + 1) := ⟨_, rfl⟩
  have entry_condition : 0 < Q := hQ ▸ by positivity
  choose p γ bracket_quadratic_form_le definable_formula_exists_arrays using fun j => eq_zero_of_grid_vanishing (Q • σ j)
  obtain ⟨N, hN⟩ : ∃ N : Fin m × Fin D.n × Bool → complex_coordinate_condition D.n ℤ, N = fun k => G k.1 *ᵥ p k.1 k.2 := ⟨_, rfl⟩
  have n1 : ∀ k, cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N k)) = real_matrix_of_int (G k.1) *ᵥ fun i => (p k.1 k.2 i : ℝ) := fun k => funext fun i => by
    simp [hN, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, real_matrix_of_int, mulVec, dotProduct]
  have power_growth_estimate_of_le_pow : ∀ k, cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N k)) ∈ finite_scale_index.N.A.ev w 2 := fun k => let ⟨_, u, v⟩ := g k.1; u ((v.2 _).2 ⟨_, (n1 k).symm⟩)
  obtain ⟨m', e, t', li, t0, z⟩ := exists_independent_nonnegative_support (fun k => cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N k))) _ (⇑(Fintype.equivFin _).symm)
    ((fun k => t k.1 * Q⁻¹ * γ k.1 k.2) ∘ (Fintype.equivFin _).symm) fun j => mul_nonneg (mul_nonneg (b _).1 (inv_pos.2 entry_condition).le) (bracket_quadratic_form_le _ _).1
  have g_of_lefschetz_and_symmetric_operators : ∀ u : Fin m' → ℝ, (∀ j, 0 ≤ u j) → PairedRepresentationBounds D R (∑ j, u j • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N (e j)))) := fun u u0 => by
    classical
    refine (congrArg (PairedRepresentationBounds D R) ?_).mp (d (fun k => (∑ j, if e j = k then u j else 0) * Q) (fun k => Q⁻¹ • fun i => (p k.1 k.2 i : ℝ)) fun k =>
      ⟨mul_nonneg (Finset.sum_nonneg fun j _ => ite_nonneg (u0 j) le_rfl) entry_condition.le, fun i => ?_⟩)
    · simp only [mulVec_smul, n1, smul_smul, mul_inv_cancel_right₀ entry_condition.ne', Finset.sum_smul]
      rw [Finset.sum_comm]
      simp
    · show |(R : ℝ) * (Q⁻¹ * p k.1 k.2 i - σ k.1 i)| ≤ 1
      rw [show (R : ℝ) * (Q⁻¹ * p k.1 k.2 i - σ k.1 i) = (p k.1 k.2 i - Q * σ k.1 i) / (D.n + 1) by rw [hQ]; field_simp, abs_div,
        abs_of_pos (a := (D.n + 1 : ℝ)) (by positivity)]
      exact div_le_one_of_le₀ ((bracket_quadratic_form_le k.1 k.2).2 i) (by positivity)
  have cp : IsCompact (polar_bilinear_form D R) ∧ polar_bilinear_form D R ⊆ D.X := ⟨(isCompact_closedBall (0 : complex_coordinate_condition D.n ℝ) R).of_isClosed_subset
    ((map_mem_valuation_subring_iff D.mem).2.inter (isClosed_le continuous_norm continuous_const)) fun _ k => mem_closedBall_zero_iff.2 k.2, fun _ => And.left⟩
  have polynomial_bound_by_sixth_power := fun j => power_growth_estimate_of_le_pow (e j)
  refine ⟨⟨m', fun j => N (e j), _, cp, Fintype.linearIndependent_iff.2 fun u k j => Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 li
    (fun j => u j) (funext fun i => by simpa [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero] using congrArg (Int.cast : ℤ → ℝ) (congrFun k i)) j), ad_pair_and_triple_eq_zero auxiliary_minor_bound m0 T polynomial_bound_by_sixth_power,
    pos' auxiliary_minor_bound m0 T polynomial_bound_by_sixth_power g_of_lefschetz_and_symmetric_operators finite_scale_index.N.ContinuousMatrix.exp_ad_mul_vec, exists_uniform_period_bound_1 auxiliary_minor_bound m0 T polynomial_bound_by_sixth_power g_of_lefschetz_and_symmetric_operators zilber_pink_height_bound_holds_2 finite_scale_index.N.ContinuousMatrix.exists_exponential_summability cp⟩, ⟨fun j i => ?_, ⟨R, NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl, rfl⟩,
      π, p1, fun j => p2 _ (polynomial_bound_by_sixth_power j), projection_eq_of_bracket_eq_zero⟩, t', t0, x, a, ?_⟩
  · have : DomainScaleBound (coordinate_row_pairing s.1) D 0 := ⟨s⟩
    have k : ∀ j i, |p (e j).1 (e j).2 i| ≤ ((R * (D.n + 1) * R + (D.n + 1) : ℕ) : ℤ) := fun j i => Int.cast_le (R := ℝ).1 (by
      have := (abs_sub_abs_le_abs_sub _ _).trans ((bracket_quadratic_form_le (e j).1 (e j).2).2 i)
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos entry_condition] at this
      push_cast
      rw [← hQ]
      linarith [mul_le_mul_of_nonneg_left (show _ ≤ (R : ℝ) from (b (e j).1).2 i) entry_condition.le])
    refine le_trans ?_ (Nat.cast_le.2 (o097893 (coordinate_row_pairing s.1) (D.n * (R * (R * (D.n + 1) * R + (D.n + 1)))) 60))
    obtain ⟨_, -, v, -⟩ := g (e j).1
    show |N (e j) i| ≤ _
    rw [hN]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun u _ => (abs_mul _ _).trans_le
      (mul_le_mul ((v i u).trans (Nat.cast_le.2 l)) (k j u) (abs_nonneg _) (Nat.cast_nonneg _))).trans_eq (by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_mul]))
  · show D.PeriodUniformization (∑ j, (I * t' j) • fun i => (N (e j) i : ℂ)) x y
    rw [sum_imaginary_smul_eq fun j => N (e j)]
    refine (congrArg (fun Y => D.PeriodUniformization (I • block_mem_lie_algebra_iff Y) x y) (z.symm.trans ((Equiv.sum_comp (Fintype.equivFin _).symm
      fun k : Fin m × Fin D.n × Bool => (t k.1 * Q⁻¹ * γ k.1 k.2) • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N k))).trans ?_))).mpr c
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← inv_smul_smul₀ entry_condition.ne' (σ j), definable_formula_exists_arrays j]
    simp only [n1, mulVec_smul, mulVec_sum, Finset.smul_sum, mul_smul]
omit s
theorem analytic_of_bounded_iteration {F : ℕ → ℕ} (g : GradedFractionGenerators F) : analytic_section_derivation_principle (mem_succ_of_bounded_iteration F) := fun D R b s l y ⟨P, p, r⟩ => by
  have := box_parametrization_principle.local_height_condition_holds_3.coordinate_row_pairing s.1
  have : DomainScaleBound (coordinate_row_pairing s.1) D 0 := ⟨s⟩
  have : ∀ i j, ScaleDominates (coordinate_row_pairing s.1) (P.1 i j).natAbs 0 := fun i j => .valuation_lifting_of_independent_triple (p i j).1
  have : ScaleDominates (coordinate_row_pairing s.1) (A 120 (A 47 R)) 167 := ⟨NumberFieldPolynomials_5.iterate_bound_add.le⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing s.1) (pointed_algebra_of_polydisc (height_growth_bounds_mono_1 s (NumberFieldPolynomials_5.polynomial_sum_range_bound (j := 47) le_rfl)))).comp
  have c0 : (0 : ℝ) < 1 / R := one_div_pos.2 (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) s.1))
  have hc : K.BoundedProjectionData ℝ (coordinate_row_pairing s.1) (1 / R : ℝ) 9 := ⟨K.exists_uniform_bound_of_small_sq_integral (coordinate_row_pairing s.1) 9⟩
  generalize (1 / R : ℝ) = c at r c0 hc
  have d : PointedDifferentialAlgebra (A 170 R) fun ρ : ℝ => ∀ y, D.CompatibleValuationFamily P c y → ZeroFreePolydisc D (A 47 R) (ρ, y) := by
    unfold IsHypersurfacePresentation.CompatibleValuationFamily SiegelGeometry.DifferentialHeightData Matrix.IsSymm
    exact quotient_mem_of_not_exceptional (coordinate_row_pairing s.1) 170
  exact (equivariant_addition_criterion (height_growth_bounds_mono_1 s (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)) (NumberFieldPolynomials_5.level_bound_mono (by decide)) (prime_of_automorphism_compatibility (NumberFieldPolynomials_5.exi_138 s.1) d (exists_ring_model_of_galois_rat_func s p c0) (b := A 171 R) NumberFieldPolynomials_5.iterate_bound_add.le le_rfl y r)).imp
    fun a k => ⟨bounded_projection_data_mono k.1 (NumberFieldPolynomials_5.iterate_bound_add.le.trans ((iterate_mono_3 g R (i := 0) (k := 26)).trans (iterate_le_of_le_ninety_nine g l))), k.2⟩

end PolynomialMethods.multivariate_polynomial_condition_29.SeparatingPolynomialData
