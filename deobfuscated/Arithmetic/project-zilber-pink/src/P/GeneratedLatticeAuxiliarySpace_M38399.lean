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
  set P := A.pl ℓ
  set y : A.M.F := (q : ℝ≥0) • z
  rw [A.pointwise_eq]
  have hC : ∀ S, P.disjoint_average_norm_dist_bounds S ∈ P.T.C Unit := fun S => (P.pure S).1
  obtain ⟨hle, hfin⟩ : z.step (R - j) ≤ y.step ((R - j) * q) ∧ (Set.range y.step).Finite := by
    rcases eq_or_ne q 0 with rfl | hq
    · refine ⟨by simp [y, Mri_100.zero_step], ((Set.finite_singleton ⊥).insert ⊤).subset ?_⟩
      rintro _ ⟨a, rfl⟩
      simp only [y, Nat.cast_zero, MetricCone.nnreal_zero_smul, Mri_100.zero_step]
      split_ifs <;> simp
    · have hs := Mri_100.smul_step_bounds (t := (q : ℝ≥0)) (by exact_mod_cast hq) z
      exact ⟨by rw [hs]; simp [hq], hz.1.subset fun _ ⟨a, h⟩ => ⟨a / q, (hs a).symm.trans h⟩⟩
  have h2 := (transform_le_transform_iff (R * q) (P.T.iterate_mem_ratio_closure _ _ (hC _)) (P.T.matrix_card_le Unit (P.filtration_point y).pt.2)).2
    (((transform_le_transform_iff _ (hC _) (hC _)).2 (P.disjoint_average_norm_dist_bounds.monotone hle)).trans ((P.finite_range_condition y hfin).1 ⟨_, rfl⟩))
  rw [← matrix_pow_prod_add_single _ _ (hC _)] at h2
  convert h2 using 2
  ring

theorem padic_filtration_point_bound {z : A.M.F} (hz : A.type_a_weight_parity_condition z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.disjoint_average_norm_dist_bounds ℓ (deriv_eq_sum_of_weighted_sum fun j : Fin e => z.step (R - j))).map (binary_monomial_row (u, u') e) ≤
      (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (R * padicValInt ℓ u) ((A.pl ℓ).filtration_point ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have ten_101 : ∀ n : ℕ, padicValInt ℓ (u ^ n) = n * padicValInt ℓ u := fun n => by
    have := Fact.mk ℓ.2
    simp [padicValInt, Int.natAbs_pow, padicValNat.pow]
  rw [DenseRationalPlaceSystem.projection_matrix_bound]
  rintro _ ⟨x, hx, rfl⟩
  refine PrimeMatrixConstructions.matrix_action_mem_of_maps_le (i := ()) fun j => PrimeMatrixConstructions.mul_smul_mem_of_smul_mem (a := u ^ (j : ℕ)) ?_ _
  have hm := PrimeMatrixConstructions.smul_mem_map_scalar (N := A.disjoint_average_norm_dist_bounds ℓ (z.step (R - j))) (x := fun _ => x j) (by
    simpa [arithmeticAction_1, ite_smul, (A.pl ℓ).T.mod.one_smul, (A.pl ℓ).T.mod.zero_smul] using
      mem_matrix_preimage_iff.1 (mem_finset_inf_iff.1 hx j (Finset.mem_univ _))) (u ^ (j : ℕ))
  rw [A.exists_monic_annihilator_of_commute ℓ _ (A.prime_congruence_1 ℓ _).1.1 _ (pow_ne_zero _ hu), ten_101] at hm
  push_cast at hm
  exact Subtype.coe_le_coe.mpr (scaled_filtration_point_bound ℓ hz (padicValInt ℓ u) R j) hm

variable {k : ℕ} (E : IntegralUnimodularTuple A k) {p : ℤ × ℤ}

theorem prime_filtration_comparison (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) (v : Fin k) (e : ℕ) :
    (A.disjoint_average_norm_dist_bounds ℓ (E.map_111 e)).map (binary_monomial_row p e) ≤ (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (E.R v * padicValInt ℓ (E.u v p))
      ((A.pl ℓ).filtration_point ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)).pt.1 := by
  have hG : E.map_111 e ≤
      prime_degree_bounds_map_cast_int_matrix (symmetric_power_matrix (E.exists_factorial_unit_threshold_of_std v) e) (deriv_eq_sum_of_weighted_sum fun j : Fin e => (E.z v).step (E.R v - j)) := by
    rw [prime_degree_bounds_map_cast_int_matrix, PrimeMatrixConstructions.cast_symmetric_power_matrix, ← E.cast v]
    exact iInf_le _ v
  refine le_trans (map_monomial_1 _ ((A.disjoint_average_norm_dist_bounds ℓ).monotone hG)) ?_
  rw [DenseRationalPlaceSystem.map_split_matrix_image ℓ (PrimeMatrixConstructions.symmetric_power_adjugate_mul (E.one v) e), ring_map_comp_compatible, binary_monomial_row_mul_symmetric_power]
  exact padic_filtration_point_bound ℓ (E.fin v) (PrimeMatrixConstructions.coordinate_ne_zero_of_polynomial_criterion E hp v) _ _ e

theorem generated_lattice_auxiliary_space (d : SubspaceDegree A) {ι : Type} [Fintype ι] {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.GeneratedSublattice S)
    {n : A.X ℓ} {ϑ : ℝ} (h : (A.disjoint_average_norm_dist_bounds ℓ S).map t ≤ (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic ϑ n.pt.1) :
    ϑ * Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S) - A.local_subspace_mass ℓ (prime_degree_bounds_map_cast_int_matrix t S) n ≤ A.prime_subspace_weight ℓ t S := by
  have hP := (A.prime_congruence_1 ℓ (prime_degree_bounds_map_cast_int_matrix t S)).1
  have hX := A.local_subspace_map ℓ t S
  have hn := transform_mem_of_mem ϑ n.pt.2
  have key := relative_index_le_subobject_weight hP hn (φ := 0) (by rwa [Closed_1.pow_unit_1])
    (by rwa [neg_zero, zero_stage_eq_self hP.1]) (DenseRationalPlaceSystem.prime_bound_sum_ne_top ℓ (d.summable t S hS))
  rw [Closed_1.exists_common_coordinate_indexing, (A.pl ℓ).T.ree_100 hX, ENNReal.toReal_zero, zero_sub,
    show ϑ = -(-ϑ) by ring, relative_weight_shift hP n.pt.2, (A.prime_congruence_1 ℓ _).2] at key
  delta DenseRationalPlaceSystem.local_subspace_mass; rw [DenseRationalPlaceSystem.prime_subspace_weight]; linarith

theorem binary_monomial_subspace_mass_bound (d : SubspaceDegree A) (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) (v : Fin k) (e : ℕ) :
    (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * padicValInt ℓ (E.u v p) * Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (binary_monomial_row p e) (E.map_111 e)) -
      A.local_subspace_mass ℓ (prime_degree_bounds_map_cast_int_matrix (binary_monomial_row p e) (E.map_111 e)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
    A.prime_subspace_weight ℓ (binary_monomial_row p e) (E.map_111 e) := by
  refine generated_lattice_auxiliary_space ℓ d (DenseRationalPlaceSystem.generated_sublattice_of_weight_parity E.toData_1 E.fin e) ?_
  rw [(A.pl ℓ).filtration_point_bound, ← matrix_pow_prod_add_single _ _ ((A.pl ℓ).T.matrix_card_le Unit ((A.pl ℓ).filtration_point _).pt.2), Mri_100.residue_weight_eq_succ]
  convert prime_filtration_comparison ℓ E hp v e using 2
  push_cast
  ring

theorem abs_prime_shift_pairing_le (u : ℤ) (y z : A.M.F) :
    |A.prime_shift_pairing ℓ u y z| ≤ padicValInt ℓ u * Real.log ℓ * (isi_100 z.exists_maximal_ideal_of_valuation * isi_100 y.exists_maximal_ideal_of_valuation) := by
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h1 := (A.pl ℓ).abs_coordinate_le_mul_dist y ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ u : ℝ≥0) • z))
  rw [(A.pl ℓ).dist_basepoint_eq_filtration_value, Mri_100.filtration_value_smul, gauss_valuation_smul] at h1
  rw [DenseRationalPlaceSystem.prime_shift_pairing, abs_mul, abs_of_nonneg hl]
  refine (mul_le_mul_of_nonneg_left h1 hl).trans_eq ?_
  push_cast
  ring

end PrimeMatrixConstructions
end Ari_102
