module

public import P.MatrixActionMemOfMapsLe_M07785
import P.NormKroneckerEqMul_M07387

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace PrimeMatrixConstructions
open DenseRationalPlaceSystem weighted_atlas_transform int_102.Sub Closed_1
variable {A : DenseRationalPlaceSystem} (ℓ : Nat.Primes)

theorem scaled_filtration_point_bound {z : A.M.F} (hz : A.type_a_weight_parity_condition z) (q : ℕ) (R j : ℝ) :
    (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (j * q) (A.disjoint_average_norm_dist_bounds ℓ (z.step (R - j))) ≤
      (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (R * q) ((A.pl ℓ).filtration_point ((q : ℝ≥0) • z)).pt.1 := by
  have step : z.step (R - j) ≤ ((q : ℝ≥0) • z).step ((R - j) * q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [Mri_100.zero_step]
    · rw [Mri_100.smul_step_bounds (Nat.cast_ne_zero.2 hq), NNReal.coe_natCast, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem : ∀ S : A.M.Sub Unit, A.disjoint_average_norm_dist_bounds ℓ S ∈ (A.pl ℓ).T.C Unit := fun S => (A.prime_congruence_1 ℓ S).1.1
  have lub := ((A.pl ℓ).finite_range_condition _ (hz.smul q).1).1 ⟨(R - j) * q, rfl⟩
  rw [show j * q = R * q + -((R - j) * q) by ring, matrix_pow_prod_add_single _ _ (mem _),
    transform_le_transform_iff _ ((A.pl ℓ).T.iterate_mem_ratio_closure _ _ (mem _)) ((A.pl ℓ).T.matrix_card_le _ ((A.pl ℓ).filtration_point _).pt.2)]
  refine le_trans ((transform_le_transform_iff _ (mem _) (mem _)).2 ((A.disjoint_average_norm_dist_bounds ℓ).mono step)) ?_
  rwa [A.pointwise_eq]

theorem padic_filtration_point_bound {z : A.M.F} (hz : A.type_a_weight_parity_condition z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.disjoint_average_norm_dist_bounds ℓ (deriv_eq_sum_of_weighted_sum fun j : Fin e => z.step (R - j))).map (binary_monomial_row (u, u') e) ≤
      (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (R * padicValInt ℓ u) ((A.pl ℓ).filtration_point ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine matrix_action_mem_of_maps_le (i := ()) fun j => mul_smul_mem_of_smul_mem (a := u ^ (j : ℕ)) (scaled_filtration_point_bound ℓ hz _ R j ?_) _
  rw [projection_matrix_bound] at hx
  have coord : (fun _ : Unit => x j) ∈ (A.disjoint_average_norm_dist_bounds ℓ (z.step (R - j))).1 :=
    mem_reindex_comap_iff.1 (mem_finset_inf_iff.1 hx j (Finset.mem_univ j))
  have val : ((j : ℕ) : ℝ) * padicValInt ℓ u = padicValInt ℓ (u ^ (j : ℕ)) := by
    rw [padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]
  rw [val, ← A.exists_monic_annihilator_of_commute ℓ _ (A.prime_congruence_1 ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact smul_mem_map_scalar coord _

variable {k : ℕ} (E : IntegralUnimodularTuple A k) {p : ℤ × ℤ}

theorem prime_filtration_comparison (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) (v : Fin k) (e : ℕ) :
    (A.disjoint_average_norm_dist_bounds ℓ (E.map_111 e)).map (binary_monomial_row p e) ≤ (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (E.R v * padicValInt ℓ (E.u v p))
      ((A.pl ℓ).filtration_point ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)).pt.1 := by
  have le : E.map_111 e ≤ prime_degree_bounds_map_cast_int_matrix (symmetric_power_matrix (E.exists_factorial_unit_threshold_of_std v) e) (deriv_eq_sum_of_weighted_sum fun j : Fin e => (E.z v).step (E.R v - j)) := by
    rw [prime_degree_bounds_map_cast_int_matrix, cast_symmetric_power_matrix, ← E.cast]
    exact iInf_le _ v
  refine (map_monomial_1 _ ((A.disjoint_average_norm_dist_bounds ℓ).mono le)).trans ?_
  rw [map_split_matrix_image ℓ (symmetric_power_adjugate_mul (E.one v) e), ring_map_comp_compatible, binary_monomial_row_mul_symmetric_power]
  exact padic_filtration_point_bound ℓ (E.fin v) (coordinate_ne_zero_of_polynomial_criterion E hp v) _ _ e

theorem generated_lattice_auxiliary_space (d : SubspaceDegree A) {ι : Type} [Fintype ι] {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.GeneratedSublattice S)
    {n : A.X ℓ} {ϑ : ℝ} (h : (A.disjoint_average_norm_dist_bounds ℓ S).map t ≤ (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic ϑ n.pt.1) :
    ϑ * Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S) - A.local_subspace_mass ℓ (prime_degree_bounds_map_cast_int_matrix t S) n ≤ A.prime_subspace_weight ℓ t S := by
  obtain ⟨pure, rk⟩ := A.prime_congruence_1 ℓ (prime_degree_bounds_map_cast_int_matrix t S)
  have low := relative_index_le_subobject_weight (φ := 0) pure (transform_mem_of_mem ϑ n.pt.2) (h.trans_eq (int_102.Sub.pow_unit_1 _).symm)
    (by rw [neg_zero, zero_stage_eq_self pure.1]; exact A.local_subspace_map ℓ t S) (prime_bound_sum_ne_top ℓ (d.summable t S hS))
  have shift := relative_weight_shift pure n.pt.2 (-ϑ)
  rw [neg_neg, rk] at shift
  rw [shift, exists_common_coordinate_indexing, (A.pl ℓ).T.ree_100 (A.local_subspace_map ℓ t S), ENNReal.toReal_zero] at low
  rw [local_subspace_mass, prime_subspace_weight]
  linarith

theorem binary_monomial_subspace_mass_bound (d : SubspaceDegree A) (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) (v : Fin k) (e : ℕ) :
    (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * padicValInt ℓ (E.u v p) * Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (binary_monomial_row p e) (E.map_111 e)) -
      A.local_subspace_mass ℓ (prime_degree_bounds_map_cast_int_matrix (binary_monomial_row p e) (E.map_111 e)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
    A.prime_subspace_weight ℓ (binary_monomial_row p e) (E.map_111 e) := by
  refine generated_lattice_auxiliary_space ℓ d (generated_sublattice_of_weight_parity _ E.fin e) ((prime_filtration_comparison ℓ E hp v e).trans_eq ?_)
  rw [Place_1.filtration_point_bound, ← matrix_pow_prod_add_single _ _ ((A.pl ℓ).T.matrix_card_le _ ((A.pl ℓ).filtration_point _).pt.2), Mri_100.residue_weight_eq_succ, NNReal.coe_natCast]
  congr 1
  ring

theorem abs_prime_shift_pairing_le (u : ℤ) (y z : A.M.F) :
    |A.prime_shift_pairing ℓ u y z| ≤ padicValInt ℓ u * Real.log ℓ * (isi_100 z.exists_maximal_ideal_of_valuation * isi_100 y.exists_maximal_ideal_of_valuation) := by
  have h := (A.pl ℓ).abs_coordinate_le_mul_dist y ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ u : ℝ≥0) • z))
  rw [Place_1.dist_basepoint_eq_filtration_value, Mri_100.filtration_value_smul, gauss_valuation_smul, NNReal.coe_natCast] at h
  rw [prime_shift_pairing, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left h (Real.log_natCast_nonneg _)).trans_eq (by ring)

end PrimeMatrixConstructions
end Ari_102
