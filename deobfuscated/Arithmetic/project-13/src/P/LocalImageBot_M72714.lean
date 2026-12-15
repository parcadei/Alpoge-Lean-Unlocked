import P.HilbertGrowthAndCardBound_M63122
import P.LocalSubspaceMap_M08332
import P.MatrixActionMemOfMapsLe_M07785

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace padic_weighted_pairing_bound
open int_102 int_102.Sub Closed_1 weighted_atlas_transform Ari_102.PrimeMatrixConstructions

variable (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem local_image_bot : A.B.disjoint_average_norm_dist_bounds ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (polynomial_matrix_compatibility.principal_basis_unique polynomial_matrix_compatibility.bot_basis_and_rank (A.B.prime_congruence_1 ℓ ⊥).1 bot_le
    (by rw [(A.B.prime_congruence_1 ℓ ⊥).2, polynomial_matrix_compatibility.minor_rank_bot, Fin_101.bottom_weight_eq_zero])).symm

theorem local_bounds_map [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1)
    (S : A.M.Sub ι) : A.B.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix A.F t)) = (A.B.disjoint_average_norm_dist_bounds ℓ S).map t := by
  refine le_antisymm ?_ (number_field_prime_splitting_condition.local_subspace_map A ℓ t S)
  have mul : ∀ {μ ν ρ : Type} [Fintype ν] (a : Matrix μ ν ℤ) (b : Matrix ν ρ ℤ),
      cast_int_matrix A.F (a * b) = cast_int_matrix A.F a * cast_int_matrix A.F b :=
          fun _ _ => Matrix.map_mul (f := Int.castRingHom A.F)
  have h' : cast_int_matrix A.F s * cast_int_matrix A.F t = 1 := by
    rw [← mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - cast_int_matrix A.F t * cast_int_matrix A.F s = cast_int_matrix A.F (1 - t * s) := by
    rw [← mul,
      ← show cast_int_matrix A.F (1 : Matrix κ κ ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [matrix_kernel_intersection_formula h', matrix_kernel_intersection_formula h, A.B.local_lattice_map_eq_inf, e, ← top_inf_eq (int_102.Sub.exi_108 _ ⊥), A.B.local_lattice_map_eq_inf,
      local_image_bot]
  exact inf_le_inf_right _ inf_le_right

theorem scaled_filtration_point_bound {z : A.M.F} (hz : A.type_a_weight_parity_condition z) (q : ℕ) (R j : ℝ) :
    (A.exi_101 ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (j * q) (A.B.disjoint_average_norm_dist_bounds ℓ (z.step (R - j))) ≤
      (A.exi_101 ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (R * q) ((A.exi_101 ℓ).filtration_point ((q : ℝ≥0) • z)).pt.1 := by
  have step : z.step (R - j) ≤ ((q : ℝ≥0) • z).step ((R - j) * q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [Mri_100.zero_step]
    · rw [Mri_100.smul_step_bounds (Nat.cast_ne_zero.2 hq), NNReal.coe_natCast,
          mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem : ∀ S : A.M.Sub Unit, A.B.disjoint_average_norm_dist_bounds ℓ S ∈ (A.exi_101 ℓ).T.C Unit := fun S => (A.B.prime_congruence_1 ℓ S).1.1
  have lub := ((A.exi_101 ℓ).finite_range_condition _ (hz.smul q).1).1 ⟨(R - j) * q, rfl⟩
  rw [show j * q = R * q + -((R - j) * q) by ring, matrix_pow_prod_add_single _ _ (mem _),
    transform_le_transform_iff _ ((A.exi_101 ℓ).T.iterate_mem_ratio_closure _ _ (mem _)) ((A.exi_101 ℓ).T.matrix_card_le _ ((A.exi_101 ℓ).filtration_point _).pt.2)]
  refine le_trans ((transform_le_transform_iff _ (mem _) (mem _)).2 ((A.B.disjoint_average_norm_dist_bounds ℓ).mono step)) ?_
  rwa [A.B.pointwise_eq]

theorem padic_filtration_point_bound {z : A.M.F} (hz : A.type_a_weight_parity_condition z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.B.disjoint_average_norm_dist_bounds ℓ (deriv_eq_sum_of_weighted_sum fun j : Fin e => z.step (R - j))).map (binary_monomial_row (u, u') e) ≤
      (A.exi_101 ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (R * padicValInt ℓ u) ((A.exi_101 ℓ).filtration_point ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine matrix_action_mem_of_maps_le (i := ()) fun j => mul_smul_mem_of_smul_mem (a := u ^ (j : ℕ)) (scaled_filtration_point_bound A ℓ hz _ R j ?_) _
  rw [number_field_prime_splitting_condition.projection_matrix_bound] at hx
  have coord : (fun _ : Unit => x j) ∈ (A.B.disjoint_average_norm_dist_bounds ℓ (z.step (R - j))).1 :=
    mem_reindex_comap_iff.1 (mem_finset_inf_iff.1 hx j (Finset.mem_univ j))
  have val : ((j : ℕ) : ℝ) * padicValInt ℓ u = padicValInt ℓ (u ^ (j : ℕ)) := by
    rw [padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]
  rw [val, ← A.B.exists_monic_annihilator_of_commute ℓ _ (A.B.prime_congruence_1 ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact smul_mem_map_scalar coord _

variable {A} {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {p : ℤ × ℤ}

theorem affine_function_ratio_ne_zero (hp : E.uniform_polynomial_criterion ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) :
    affine_function_ratio E v p ≠ 0 := fun h =>
  hp.2 v (by
    have cast : ((affine_function_ratio E v p : ℤ) : A.F) = E.polynomial_expression_bound_map_of_monomials v ((p.1 : A.F), (p.2 : A.F)) := by
      simp [affine_function_ratio, weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, E.cast, cast_int_matrix]
    rw [← cast, h, Int.cast_zero])

theorem prime_filtration_comparison (hp : E.uniform_polynomial_criterion ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) (e : ℕ) :
    (A.B.disjoint_average_norm_dist_bounds ℓ (E.map_111 e)).map (binary_monomial_row p e) ≤ (A.exi_101 ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (E.R v * padicValInt ℓ (affine_function_ratio E v p))
      ((A.exi_101 ℓ).filtration_point ((padicValInt ℓ (affine_function_ratio E v p) : ℝ≥0) • E.z v)).pt.1 := by
  classical
  have le : E.map_111 e ≤
      (deriv_eq_sum_of_weighted_sum fun j : Fin e => (E.z v).step (E.R v - j)).map (cast_int_matrix A.F (symmetric_power_matrix (E.exists_factorial_unit_threshold_of_std v) e)) := by
    rw [show cast_int_matrix A.F (symmetric_power_matrix (E.exists_factorial_unit_threshold_of_std v) e) = symmetric_power_matrix (cast_int_matrix A.F (E.exists_factorial_unit_threshold_of_std v)) e from
      map_symmetric_power_matrix (Int.castRingHom A.F) _ e, ← E.cast]
    exact iInf_le _ v
  refine (map_monomial_1 _ ((A.B.disjoint_average_norm_dist_bounds ℓ).mono le)).trans ?_
  rw [local_bounds_map A ℓ (symmetric_power_adjugate_mul (E.one v) e), ring_map_comp_compatible, binary_monomial_row_mul_symmetric_power]
  exact padic_filtration_point_bound A ℓ (E.fin v) (affine_function_ratio_ne_zero E hp v) _ _ e

variable (A)

theorem generated_lattice_auxiliary_space {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.B.toNormalizedMeasureAction.GeneratedSublattice S)
    {n : A.X ℓ} {ϑ : ℝ}
    (h : (A.B.disjoint_average_norm_dist_bounds ℓ S).map t ≤ (A.exi_101 ℓ).T.exists_uniform_valuation_bound_of_is_algebraic ϑ n.pt.1) :
    ϑ * Fin_101.eta_100 (S.map (cast_int_matrix A.F t)) - A.B.local_subspace_mass ℓ (S.map (cast_int_matrix A.F t)) n ≤
        (A.B.local_matrix_error ℓ t S).toReal := by
  obtain ⟨pure, rk⟩ := A.B.prime_congruence_1 ℓ (S.map (cast_int_matrix A.F t))
  have low := relative_index_le_subobject_weight (φ := 0) pure (transform_mem_of_mem ϑ n.pt.2) (h.trans_eq (int_102.Sub.pow_unit_1 _).symm)
    (by rw [neg_zero, zero_stage_eq_self pure.1]; exact number_field_prime_splitting_condition.local_subspace_map A ℓ t S)
    (number_field_prime_splitting_condition.prime_bound_sum_ne_top A ℓ (A.dg.summable t S hS))
  have shift := relative_weight_shift pure n.pt.2 (-ϑ)
  rw [neg_neg, rk] at shift
  rw [shift, exists_common_coordinate_indexing, (A.exi_101 ℓ).T.ree_100 (number_field_prime_splitting_condition.local_subspace_map A ℓ t S), ENNReal.toReal_zero] at low
  rw [PrimeLocalModels.local_subspace_mass, PrimeLocalModels.local_matrix_error]
  linarith

end padic_weighted_pairing_bound

open int_102 int_102.Sub Closed_1 padic_weighted_pairing_bound in
theorem padic_weighted_pairing_bound_holds : padic_weighted_pairing_bound := by
  intro A k E ℓ p v e hp
  refine generated_lattice_auxiliary_space A ℓ (number_field_prime_splitting_condition.generated_sublattice_of_weight_parity E e) ((prime_filtration_comparison ℓ E hp v e).trans_eq ?_)
  rw [Place_1.filtration_point_bound, ← matrix_pow_prod_add_single _ _ ((A.exi_101 ℓ).T.matrix_card_le _ ((A.exi_101 ℓ).filtration_point _).pt.2), Mri_100.residue_weight_eq_succ,
      NNReal.coe_natCast]
  congr 1
  ring

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
