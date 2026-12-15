import P.DotProductSingletonWords_M27608
import P.ExistsAnalyticInverseAdd_M75429

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.C.analytic_derivative_condition_17
open SiegelGeometry Matrix Complex PolynomialMatrix_4 PolynomialMatrix_4.P
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym weight_submonoid)
variable {g M : ℕ}

def Q (c : FiniteRelationWitnesses g M) (b : ℕ) (F : invariant_forms_submodule g → ConjugatePeriodLattice g → ℂ) : Prop :=
  (∀ v ∈ ReductionCompatible g, bounded_correction_condition (F v)) ∧ PadicComplexValuation (invariant_form_functional M) b fun v => relation_witness_compatible M c (F v) v / adjoint_relation_of_local_coordinates M v
def subobject_of_weighted_submodule (M : ℕ) (v : invariant_forms_submodule g) (i : Option (Fin g)) (u : ConjugatePeriodLattice g) : ℂ := i.elim 1 fun i => invariant_form_period M v i u
variable {c : FiniteRelationWitnesses g M} {b b' : ℕ} {F F' : invariant_forms_submodule g → ConjugatePeriodLattice g → ℂ}
theorem Q.mono (h : Q c b F) (hb : b ≤ b' := by norm_num) : Q c b' F := ⟨h.1, h.2.mono hb⟩
theorem Q.congr (h : Q c b F) (e : ∀ v ∈ ReductionCompatible g, ∀ u, F' v u = F v u) : Q c b F' :=
  ⟨fun v wed_100 => by rw [funext (e v wed_100)]; exact h.1 v wed_100, h.2.congr fun v wed_100 => by rw [funext (e v wed_100)]⟩
variable (exists_eq_of_mixed_moments : analytic_polynomial_data_condition)
include exists_eq_of_mixed_moments
theorem Q.add (h : Q c b F) (h' : Q c b F') : Q c b fun v u => F v u + F' v u :=
  ⟨fun v wed_100 => period_condition_add exists_eq_of_mixed_moments (h.1 v wed_100) (h'.1 v wed_100), (h.2.add h'.2).congr fun v wed_100 => by
    rw [(analytic_relation_transform exists_eq_of_mixed_moments M c).add' (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100) (h.1 v wed_100) (h'.1 v wed_100), add_div]⟩
theorem Q.mul (h : Q c b F) (a : is_compatible_lie_extension g M ⊕ (Fin g × Fin g) ⊕ Fin g × Fin g) : Q c (b + 1) fun v u => invariant_form_functional M a v * F v u :=
  ⟨fun v wed_100 => hasse_deriv_mul exists_eq_of_mixed_moments (exp_condition_const exists_eq_of_mixed_moments _) (h.1 v wed_100), (h.2.mul (PadicComplexValuation.exists_complex_lattice_realization a)).congr fun v wed_100 => by
    rw [(analytic_relation_transform exists_eq_of_mixed_moments M c).coeff_mul_sub_extremes_mem]; ring⟩
theorem Q.h (h : Q c b F) (i j : Fin g) : Q c (b + 1) fun v u => transfer_derivation_bounds M v i j * F v u := h.mul exists_eq_of_mixed_moments (.inr (.inr (i, j)))
theorem rep (eval_sum_smul_basis : ratio_multiplier_analytic_polynomial_condition) (hM : RationalMatrixFamilyBounds g M) (h : ∀ a, Q c b fun v u => subobject_of_weighted_submodule M v a u * F v u) (i : Option (Fin g)) :
    Q c (b + 1) fun v u => exi_136 i u * F v u := by
  rcases i with _ | i
  · exact (h none).mono b.le_succ
  have e : ∀ v ∈ ReductionCompatible g, (fun u => exi_136 (some i) u * F v u) = fun u => ∑ a, transpose_pair_matrix_mul_self M v a i * (subobject_of_weighted_submodule M v (some a) u * F v u) :=
    fun v wed_100 => funext fun u => by
      have : u ᵥ* (transpose_pair_matrix_mul_self M v)⁻¹ ᵥ* transpose_pair_matrix_mul_self M v = u := by
        rw [vecMul_vecMul, nonsing_inv_mul _ ((eval_sum_smul_basis g M hM).2.2 v wed_100).2.1.isUnit, vecMul_one]
      simp only [← mul_assoc, ← Finset.sum_mul]
      have k : u i = ∑ a, invariant_form_period M v a u * transpose_pair_matrix_mul_self M v a i := (congrFun this i).symm
      have k' : u i = ∑ a, transpose_pair_matrix_mul_self M v a i * invariant_form_period M v a u := k.trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
      exact congrArg (· * F v u) k'
  refine ⟨fun v wed_100 => ?_, (PadicComplexValuation.pol_100 Finset.univ fun a => (h (some a)).2.mul (PadicComplexValuation.exists_complex_lattice_realization (.inr (.inl (a, i))))).congr fun v wed_100 => ?_⟩
  · beta_reduce
    rw [e v wed_100]
    exact bounded_correction_sum exists_eq_of_mixed_moments _ fun a => hasse_deriv_mul exists_eq_of_mixed_moments (exp_condition_const exists_eq_of_mixed_moments _) ((h _).1 v wed_100)
  · beta_reduce
    rw [e v wed_100, (analytic_relation_transform exists_eq_of_mixed_moments M c).pol_100 exists_eq_of_mixed_moments (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100) _ _ fun a => (h (some a)).1 v wed_100, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by simp only [invariant_form_functional, Sum.elim_inr, Sum.elim_inl]; ring

theorem exists_admissible_scale_index (tendsto_diagonal_of_uniform : normalized_witness_ratio_conditions) (hM : RationalMatrixFamilyBounds g M) (i j k l : Option (Fin g)) :
    Q c 91 fun v u => subobject_of_weighted_submodule M v i u * subobject_of_weighted_submodule M v j u * subobject_of_weighted_submodule M v k u * subobject_of_weighted_submodule M v l u := by
  have r : ∀ {f : invariant_forms_submodule g → ℂ}, PadicComplexValuation (normalized_coordinate_ratio M) 90 f → PadicComplexValuation (invariant_form_functional M) 90 f := PadicComplexValuation.rename .inl fun _ => rfl
  have q0 : Q c 1 fun _ _ => 1 := ⟨fun _ _ => one_satisfies_period_condition exists_eq_of_mixed_moments, PadicComplexValuation.exists_complex_lattice_realization (φ := invariant_form_functional M) (.inl (.inl c))⟩
  have bracket_quadratic_form_le : ∀ i, Q c 1 fun v u => invariant_form_period M v i u := fun i =>
    ⟨fun v _ => period_bounded_correction exists_eq_of_mixed_moments M v i, PadicComplexValuation.exists_complex_lattice_realization (φ := invariant_form_functional M) (.inl (.inr (.inl (c, i))))⟩
  have p2 : ∀ i j, Q c 90 fun v u => twm_100 M v i j u := fun i j =>
    ⟨fun v _ => coordinate_correction_bounded exists_eq_of_mixed_moments v i j, r (tendsto_diagonal_of_uniform g M hM c i j i i).1⟩
  have projection_eq_of_bracket_eq_zero : ∀ i j k, Q c 90 fun v u => analytic_tensor_entry M v i j k u := fun i j k =>
    ⟨fun v _ => bounded_analytic_tensor_entry exists_eq_of_mixed_moments v i j k, r (tendsto_diagonal_of_uniform g M hM c i j k i).2.1⟩
  have transpose_mul_form_eq_form_mul : ∀ i j k l, Q c 90 fun v u => invariant_period_coefficient M v i j k l u := fun i j k l =>
    ⟨fun v _ => bounded_invariant_period_coefficient exists_eq_of_mixed_moments v i j k l, r (tendsto_diagonal_of_uniform g M hM c i j k l).2.2⟩
  have definable_formula_exists_arrays : ∀ i j, Q c 90 fun v u => invariant_form_period M v i u * invariant_form_period M v j u := fun i j =>
    ((p2 i j).add exists_eq_of_mixed_moments (q0.h exists_eq_of_mixed_moments i j).mono).congr fun v _ u => by simp only [twm_100]; ring
  have eva_104 : ∀ i j k, Q c 90 fun v u => invariant_form_period M v i u * invariant_form_period M v j u * invariant_form_period M v k u := fun i j k =>
    ((projection_eq_of_bracket_eq_zero i j k).add exists_eq_of_mixed_moments ((((bracket_quadratic_form_le k).h exists_eq_of_mixed_moments i j).add exists_eq_of_mixed_moments ((bracket_quadratic_form_le j).h exists_eq_of_mixed_moments i k)).add exists_eq_of_mixed_moments ((bracket_quadratic_form_le i).h exists_eq_of_mixed_moments j k)).mono).congr
      fun v _ u => by simp only [analytic_tensor_entry]; ring
  have s : ∀ i j k l, Q c 91 fun v u => transfer_derivation_bounds M v i j * twm_100 M v k l u + transfer_derivation_bounds M v k l * twm_100 M v i j u +
      transfer_derivation_bounds M v i j * (transfer_derivation_bounds M v k l * 1) := fun i j k l =>
    (((p2 k l).h exists_eq_of_mixed_moments i j).add exists_eq_of_mixed_moments ((p2 i j).h exists_eq_of_mixed_moments k l)).add exists_eq_of_mixed_moments ((q0.h exists_eq_of_mixed_moments k l).h exists_eq_of_mixed_moments i j).mono
  have definable_exists_finite_coefficient_data : ∀ i j k l, Q c 91 fun v u => invariant_form_period M v i u * invariant_form_period M v j u * invariant_form_period M v k u * invariant_form_period M v l u := fun i j k l =>
    (((((transpose_mul_form_eq_form_mul i j k l).mono (by norm_num)).add exists_eq_of_mixed_moments (s i j k l)).add exists_eq_of_mixed_moments (s i k j l)).add exists_eq_of_mixed_moments (s i l j k)).congr
      fun v _ u => by simp only [invariant_period_coefficient, twm_100]; ring
  rcases i with _ | i <;> rcases j with _ | j <;> rcases k with _ | k <;> rcases l with _ | l <;>
    simp only [subobject_of_weighted_submodule, Option.elim, mul_one, one_mul]
  exacts [q0.mono, (bracket_quadratic_form_le _).mono, (bracket_quadratic_form_le _).mono, (definable_formula_exists_arrays _ _).mono, (bracket_quadratic_form_le _).mono, (definable_formula_exists_arrays _ _).mono, (definable_formula_exists_arrays _ _).mono, (eva_104 _ _ _).mono,
    (bracket_quadratic_form_le _).mono, (definable_formula_exists_arrays _ _).mono, (definable_formula_exists_arrays _ _).mono, (eva_104 _ _ _).mono, (definable_formula_exists_arrays _ _).mono, (eva_104 _ _ _).mono, (eva_104 _ _ _).mono, definable_exists_finite_coefficient_data _ _ _ _]

theorem derivative_condition_of_polynomial_bounds (eval_sum_smul_basis : ratio_multiplier_analytic_polynomial_condition) (tendsto_diagonal_of_uniform : normalized_witness_ratio_conditions) : analytic_derivative_condition_17 := by
  intro g M hM c i j k l
  have a1 : ∀ j k l, Q c 92 fun v u => exi_136 i u * (subobject_of_weighted_submodule M v j u * subobject_of_weighted_submodule M v k u * subobject_of_weighted_submodule M v l u) := fun j k l =>
    rep exists_eq_of_mixed_moments eval_sum_smul_basis hM (fun a => (exists_admissible_scale_index exists_eq_of_mixed_moments tendsto_diagonal_of_uniform hM a j k l).congr fun _ _ _ => by ring) i
  have a2 : ∀ k l, Q c 93 fun v u => exi_136 j u * (exi_136 i u * subobject_of_weighted_submodule M v k u * subobject_of_weighted_submodule M v l u) := fun k l =>
    rep exists_eq_of_mixed_moments eval_sum_smul_basis hM (fun a => (a1 a k l).congr fun _ _ _ => by ring) j
  have a3 : ∀ l, Q c 94 fun v u => exi_136 k u * (exi_136 i u * exi_136 j u * subobject_of_weighted_submodule M v l u) := fun l =>
    rep exists_eq_of_mixed_moments eval_sum_smul_basis hM (fun a => (a2 a l).congr fun _ _ _ => by ring) k
  have le_one_sub_inv_mul : Q c 95 fun _ u => exi_136 l u * (exi_136 i u * exi_136 j u * exi_136 k u) :=
    rep exists_eq_of_mixed_moments eval_sum_smul_basis hM (fun a => (a3 a).congr fun _ _ _ => by ring) l
  have iterate_two_pow_le_ack : Q c 95 fun _ u => exi_136 i u * exi_136 j u * exi_136 k u * exi_136 l u := le_one_sub_inv_mul.congr fun _ _ _ => by ring
  exact iterate_two_pow_le_ack.2.mono

end differentiable_function_integral_estimate.C.analytic_derivative_condition_17
