import P.HasBoundedResidueWeight_M97865
import P.PrimeCongruence_M98300

open scoped NNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace has_bounded_residue_weight
open PrimeLocalAnalysis

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {U : Set ℝ}
  {lam : ℝ≥0}

omit [NeZero p] in
theorem linearized_chart_weight_bound (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) :
    mem_polar_cone_1 (S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))) ∧
      supported_on_variables {signed_matrix_term p m ι l} (S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))) := by
  have e : map_aeval_eq_zero_of_ker_le (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m) = Pri_101.homogeneous_gluing_base_change (lie_preservation_equations l) (m + 1) := by simp [map_aeval_eq_zero_of_ker_le, Pri_101.homogeneous_gluing_base_change]
  have equivariant_filtration_assignment_of_approx := S.equivariant_filtration_of_le ok.pf (le_refl (m + 1))
  rw [e, S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg _ _), S.gluing_component_eq_comparison ok.pf weighted_integer_admissible le_rfl]
  exact ⟨equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ lie_equations_uniformization,
    (equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line (lie_equations_uniformization (ι := ι) (l := l))).supported_on_of_depends_on (depends_on_of_index_mem (Finset.mem_singleton_self _))⟩

theorem signed_term_mem_block_witt_lift (hU : IsOpen U) (hI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (m : ℕ) (ι : ℕ ↪ ℕ)
    (l : ℕ) : mem_polar_cone_1 (S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p m) l)) ∧
      supported_on_variables {signed_matrix_term p m ι l} (S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p m) l)) :=
  ⟨(S.witt_lift_supported_on_prime_indices ok (.inr (hyp_satisfies_condition 1 l))).1, (prime_congruence p W D S U lam m ι l hU hI ok).2⟩

omit [NeZero p] in
theorem weighted_matrix_condition_of_descent {I I' : Finset prime_measure_index} (hd : Disjoint I I') (N : Sig_100 W.M) (hu : supported_on_variables I N.up)
    (hd' : supported_on_variables I N.exi_145) {z : W.M.F} (hz : mem_polar_cone_1 z) (on : supported_on_variables I' z) : Mri_100.weighted_witt_matrix_condition N.up N.exi_145 z := by
  rw [N.adj_100.filtration_split_iff, bilinear_eq_zero_of_disjoint_support hd.symm hz on hu, bilinear_eq_zero_of_disjoint_support hd.symm hz on hd', add_zero]

end has_bounded_residue_weight

open PrimeLocalAnalysis has_bounded_residue_weight in
theorem bounded_residue_weight : has_bounded_residue_weight := by
  intro p _ _ W _ D S U lam m hU hI ok o _ ι N N' hu hd hu' hd'
  have ne : Disjoint ({signed_matrix_term p m ι 1} : Finset prime_measure_index) {signed_matrix_term p o ι 0} := by
    refine Finset.disjoint_singleton.2 fun e => ?_
    have := ι.injective (congrArg Prod.snd e)
    exact one_ne_zero this
  have bu := linearized_chart_weight_bound S ok m ι 1
  have norm_sq_mul_pow_le_sum_of_squares := signed_term_mem_block_witt_lift S hU hI ok m ι 1
  have h_loc_6137 := linearized_chart_weight_bound S ok o ι 0
  have exists_uniform_period_bound_1 := signed_term_mem_block_witt_lift S hU hI ok o ι 0
  rw [← hu, ← hd] at *
  rw [← hu', ← hd'] at *
  refine ⟨fun b => ?_, fun i j => ?_⟩
  · cases b
    exacts [N'.adj_100, N.adj_100]
  · cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨N'.adj_100.weighted_matrix_condition_self, N'.adj_100.weighted_matrix_self⟩
    · exact ⟨weighted_matrix_condition_of_descent ne.symm N' h_loc_6137.2 exists_uniform_period_bound_1.2 bu.1 bu.2, weighted_matrix_condition_of_descent ne.symm N' h_loc_6137.2 exists_uniform_period_bound_1.2 norm_sq_mul_pow_le_sum_of_squares.1 norm_sq_mul_pow_le_sum_of_squares.2⟩
    · exact ⟨weighted_matrix_condition_of_descent ne N bu.2 norm_sq_mul_pow_le_sum_of_squares.2 h_loc_6137.1 h_loc_6137.2, weighted_matrix_condition_of_descent ne N bu.2 norm_sq_mul_pow_le_sum_of_squares.2 exists_uniform_period_bound_1.1 exists_uniform_period_bound_1.2⟩
    · exact ⟨N.adj_100.weighted_matrix_condition_self, N.adj_100.weighted_matrix_self⟩

end w_arith.AllDegreesForm_1.ExactFibreBounds
