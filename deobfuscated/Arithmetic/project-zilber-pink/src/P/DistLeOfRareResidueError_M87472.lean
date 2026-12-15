import P.ExistsPositiveTraceRatio_M89270
import P.TrdegOfIndependentCoordinatePolynomial_M34713
import P.RelationWitnessCompatible_M79764

set_option autoImplicit false
set_option synthInstance.maxSize 99999
set_option synthInstance.maxHeartbeats 200000
set_option pp.maxSteps 200
noncomputable section
namespace PolynomialMethods.FiniteVariableFamily.characters_agree_on_domain
open SiegelGeometry.N
variable [Sc]
theorem trace_projective_scaling_mul (g : ℕ) : EtaleSolution (WeightedIrreducibilityBounds g) (WeightedIrreducibilityBounds (dist_le_of_rare_residue_error g)) 9999 := by unfold dist_le_of_rare_residue_error; infer_instance
theorem analytic_estimate_of_homogeneous_cone (g : ℕ) : EtaleSolution (WeightedIrreducibilityBounds g) (WeightedIrreducibilityBounds (PolynomialMatrix_4.norm_kronecker_eq_mul g)) (arithmetic_function_family_of_intertwining 1) := by
  have b : EtaleSolution (WeightedIrreducibilityBounds g) (WeightedIrreducibilityBounds (g + 99)) 99 := inferInstance
  have : EtaleSolution (WeightedIrreducibilityBounds g) (WeightedIrreducibilityBounds (ack 5 (g + 99))) 100 := ⟨fun R s => (ack_le_ack (by omega) (b.le R s)).trans ((Sc.le _).trans_eq (iterate_add_2 1 99 R).symm)⟩
  unfold PolynomialMatrix_4.norm_kronecker_eq_mul
  generalize ack 5 (g + 99) = x at this
  infer_instance
theorem transport_at_identity (g n : ℕ) : EtaleSolution ((WeightedIrreducibilityBounds g).eve_100 (WeightedIrreducibilityBounds n)) (WeightedIrreducibilityBounds (degree_chain_index_product g n)) (arithmetic_function_family_of_intertwining 1) := by
  have r := trace_projective_scaling_mul g
  unfold degree_chain_index_product residue_error_degree_bound le_chain_index orbit_pair_weight bound_in_genus projective_index_bound finite_index_bound_1
  generalize dist_le_of_rare_residue_error g = x at r
  infer_instance
theorem dist_le_of_rare_residue_error (h : reduced_period_matrix_criterion) : valuation_reduction_principle := fun g => .up (.intro (1 / SiegelGeometry.N.dist_le_of_rare_residue_error g : ℝ) (b := ⟨fun R s => show |(1 / (SiegelGeometry.N.dist_le_of_rare_residue_error g : ℝ))⁻¹| ≤ _ by
  rw [one_div, inv_inv, Nat.abs_cast]; exact Nat.cast_le.2 ((trace_projective_scaling_mul g).le R s)⟩)
    ⟨one_div_pos.2 (Nat.cast_pos.2 (residue_error_bound_pos g)), fun τ m => ((h g).1 τ m).imp fun _ => (h g).2 _⟩)
theorem exists_valuation_adapted_coordinates (h : arithmetic_polynomial_condition_12) : absolute_value_hypothesis := fun g c c0 => by
  have n0 : 0 < ⌈c⁻¹⌉₊ := Nat.ceil_pos.2 (inv_pos.2 c0)
  have l : (1 : ℝ) / ⌈c⁻¹⌉₊ ≤ c := (one_div _).trans_le (inv_le_of_inv_le₀ c0 (Nat.le_ceil _))
  refine .intro (degree_chain_index_product g ⌈c⁻¹⌉₊) (b := ⟨fun R s => (transport_at_identity g _).le R ⟨s.1, Nat.ceil_le.2 ((le_abs_self _).trans s.2)⟩⟩) ⟨polynomial_degree_constant_pos _ _, fun M m d => ?_⟩
  obtain ⟨a, b, -⟩ := h g _ M n0 m d
  exact ⟨a, _, { b with decay := b.decay.imp fun _ => .imp fun _ => .imp_right fun k τ r => k τ ⟨r.1, fun i => l.trans (r.2.1 i),
    fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (r.2.2.1 i j), fun v => (mul_le_mul_of_nonneg_right l
      (Finset.sum_nonneg fun i _ => mul_nonneg (c0.le.trans (r.2.1 i)) (sq_nonneg _))).trans (r.2.2.2.1 v), r.2.2.2.2⟩ }⟩
variable (h : PolynomialGrowth.intermediate_matrix_condition)
include h
theorem geometric_reduction_of_algebraic_tower : unlikely_intersection_height_bound_2 := fun g => .intro _ (b := analytic_estimate_of_homogeneous_cone g) ⟨Nat.factorial_pos _, fun M m d => (h g M m d).1.exists_independent_descent⟩
theorem field_tower_polynomial_criterion : smoothness_condition := fun g => .intro _ (b := analytic_estimate_of_homogeneous_cone g) ⟨Nat.factorial_pos _, fun M m d => ⟨_, (h g M m d).1.field_tower_polynomial_criterion⟩⟩
theorem ht : weighted_degree_sequence_condition := fun g => .intro _ (b := analytic_estimate_of_homogeneous_cone g) ⟨Nat.factorial_pos _, fun M m d => .up (j := 90) (.intro (PolynomialMatrix_4.E 90 M)
  (b := ⟨fun _ s => (PolynomialMethods.H.special_linear_degree_bound 90 M).trans ((generated_subring_le 90 M).trans (valuation_bound_mono_3 le_rfl s.2))⟩) (h g M m d).2)⟩
end PolynomialMethods.FiniteVariableFamily.characters_agree_on_domain
