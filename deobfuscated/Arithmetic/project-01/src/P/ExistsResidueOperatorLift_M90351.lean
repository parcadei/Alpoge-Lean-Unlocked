module

public import P.ExistsBoundedCounterexampleCondition_M62968
public import P.LieWeightConditionOfIntegralEigenvalue_M71116

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) {ι : Type}

private theorem exists_residue_operator_lift (hp : p ≠ 2) (n : ℕ) : ∃ h : ℤ, 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n] := by
  obtain ⟨k, hk⟩ : Odd ((p : ℤ) ^ n) := ((Fact.out : p.Prime).odd_of_ne_two hp).natCast.pow
  refine ⟨k + 1, (Int.modEq_iff_dvd.2 ⟨-1, ?_⟩)⟩
  rw [hk]; ring

omit [Fact p.Prime] in
private theorem inv_two_eq_cast_of_congruent {n : ℕ} {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n]) :
    (2⁻¹ : ZMod (p ^ n)) = (h : ZMod (p ^ n)) := by
  have e : ((2 * h : ℤ) : ZMod (p ^ n)) = ((1 : ℤ) : ZMod (p ^ n)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (by exact_mod_cast hh)
  exact ZMod.inv_eq_of_mul_eq_one _ _ _ (by exact_mod_cast e)

private theorem perfect_ring_pi (ι : Type) : PerfectRing (ι → padic_matrix_set_transform p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := padic_matrix_set_transform p) (p := p)).comp_left⟩

private theorem witt_coeff_eq_of_congruent {n : ℕ} {z r : ℤ} (h : (z : ZMod (p ^ n)) = (r : ZMod (p ^ n))) :
    ∀ j < n, (z : WittVector p (padic_matrix_set_transform p)).coeff j = (r : WittVector p (padic_matrix_set_transform p)).coeff j := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
  have e : (z : WittVector p (padic_matrix_set_transform p)) - r = (k : WittVector p (padic_matrix_set_transform p)) * (p : WittVector p (padic_matrix_set_transform p)) ^ n := by
    rw [← Int.cast_sub, hk]; push_cast; ring
  rw [WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero, e]
  exact fun j hj => WittVector.mul_pow_charP_coeff_zero _ hj

omit [Fact p.Prime] in
private theorem update_fixes_hyperplane (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) : aeval_preserves_congruence (update_index_pair a u) (hyp 1 a) = hyp 1 a := by
  have fix : ∀ v ∈ hyp (1 : fib_100 p m) a, (update_index_pair a u).1 v = v := fun v wed_100 => by
    rw [transvection_apply_1, mem_hyp_one_iff_1.1 wed_100, zero_smul, add_zero]
  refine le_antisymm ?_ fun v wed_100 => ⟨v, wed_100, fix v wed_100⟩
  rintro _ ⟨v, wed_100, rfl⟩
  exact (fix v wed_100).symm ▸ wed_100

private abbrev witt_polynomial_eval (ξ : WittVector p (ι → padic_matrix_set_transform p)) (i : ι) : WittVector p (padic_matrix_set_transform p) :=
  WittVector.map (Pi.evalRingHom (fun _ => padic_matrix_set_transform p) i) ξ

private def scalar_coordinate_family (p m : ℕ) [Fact p.Prime] (c : ℤ) (τ : ι → padic_matrix_set_transform p) : prime_power_coordinate_family p m ι := [(c • lie_preservation_equations 1, τ), (-(c • lie_preservation_equations 1), -τ)]

private def witt_coordinate_family_1 (m : ℕ) (h : ℤ) (ξ : WittVector p (ι → padic_matrix_set_transform p)) : prime_power_coordinate_family p m ι :=
  (List.ofFn fun j : Fin (m + 1) => scalar_coordinate_family p m ((p : ℤ) ^ (j : ℕ) * h) (ξ.coeff j ^ p ^ (m + 1 - 1 - j))).flatten

private theorem commutator_difference_jacobian (c : ℤ) (τ : ι → padic_matrix_set_transform p) : exists_local_analytic_test (scalar_coordinate_family p m c τ) = cont_diff_at_smul_fderiv_apply (c • (exists_integral_commutator_expansion τ - exists_integral_commutator_expansion (-τ))) (lie_preservation_equations 1) := by
  rw [smul_sub, sub_eq_add_neg, ← neg_smul, jacobian_criterion_add, commutator_expansion_zsmul, commutator_expansion_zsmul, neg_smul]
  simp [exists_local_analytic_test, scalar_coordinate_family]

private theorem analytic_test_flatten_eq_sum (l : List (prime_power_coordinate_family p m ι)) : exists_local_analytic_test l.flatten = (l.map exists_local_analytic_test).sum := by
  induction l with
  | nil => simp [exists_local_analytic_test]
  | cons 𝔴 l ih => rw [List.flatten_cons, analytic_test_append, ih, List.map_cons, List.sum_cons]

private theorem cont_diff_at_sum_smul {J : Type} (s : Finset J) (χ : J → ideal_measure_space (ι → padic_matrix_set_transform p)) (w : weighted_polynomial_submodule_of_lattice_pairs p m) :
    cont_diff_at_smul_fderiv_apply (∑ j ∈ s, χ j) w = ∑ j ∈ s, cont_diff_at_smul_fderiv_apply (χ j) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using jacobian_criterion_of_coordinate_powers_zero_left w
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, jacobian_criterion_add, ih]

private theorem level_test_eq_witt_jacobian [CharP (ι → padic_matrix_set_transform p) p] [PerfectRing (ι → padic_matrix_set_transform p) p] (h : ℤ) (ξ : WittVector p (ι → padic_matrix_set_transform p)) :
    exists_local_analytic_test (witt_coordinate_family_1 m h ξ) = cont_diff_at_smul_fderiv_apply (witt_level_element (m + 1) h ξ) (lie_preservation_equations 1) := by
  rw [witt_coordinate_family_1, analytic_test_flatten_eq_sum, List.map_ofFn, List.sum_ofFn, witt_level_element, cont_diff_at_sum_smul]
  exact Finset.sum_congr rfl fun j _ => commutator_difference_jacobian _ _

namespace EquivariantPrimeFamily
private theorem energy_gap_zero_1 : X.energy_gap_le_perturbed_norm_sq 0 = X.padic_value_prime_zpow 0 := by rw [energy_gap_le_perturbed_norm_sq, zero_smul, transport_zero]

private theorem unit_action_transport (u : weighted_polynomial_submodule_of_lattice_pairs p m) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) :
    X.a (update_index_pair 0 u) * unit_action_hom ((X.padic_value_prime_zpow 0).tor p D t) * X.a (update_index_pair 0 (-u)) = unit_action_hom ((X.arithmetic_function_family_of_intertwining u).tor p D t) := by
  have lv : X.translate_level_set (update_index_pair 0 u) (X.arithmetic_function_family_of_intertwining 0) = X.arithmetic_function_family_of_intertwining u := by
    rw [X.translate_transport_eq (update_fixes_hyperplane 0 u) (u := u) (by rw [transvection_apply_1]; simp)]
    simp
  rw [torsion_action_translate, ← transport_zero, lv, mul_assoc, ← map_mul, ← update_index_pair_add, add_neg_cancel, update_index_pair_identity, map_one, mul_one]

theorem unit_action_inverse_product (D : ℕ) (w : ZMod (p ^ (m + 1))) (τ : padic_matrix_set_transform p) : unit_action_hom (residue_unit X.energy_gap_le_perturbed_norm_sq D w τ) =
    X.recursive_weight_bound 0 ((w * 2⁻¹) • lie_preservation_equations 1) D τ * X.recursive_weight_bound 0 (-((w * 2⁻¹) • lie_preservation_equations 1)) D (-τ) := by
  by_cases h : τ = 0
  · simp [residue_unit, h, recursive_weight_bound_zero]
  have h' : -τ ≠ 0 := neg_ne_zero.2 h
  have neg : Units.mk0 (-τ) h' = -1 * Units.mk0 τ h := by ext; simp
  have quot : unit_action_hom ((X.padic_value_prime_zpow 0).tor p D (Units.mk0 τ h)) * unit_action_hom ((X.padic_value_prime_zpow 0).tor p D (Units.mk0 (-τ) h'))⁻¹ =
      unit_action_hom ((X.padic_value_prime_zpow 0).tor p D (-1)) := by
    rw [← map_mul, ← map_inv, ← map_mul]
    congr 2
    ext; simp [h]
  have prod : unit_action_hom ((X.padic_value_prime_zpow 0).tor p D (Units.mk0 (-τ) h')) =
      unit_action_hom ((X.padic_value_prime_zpow 0).tor p D (-1)) * unit_action_hom ((X.padic_value_prime_zpow 0).tor p D (Units.mk0 τ h)) := by
    rw [neg, map_mul, map_mul]
  rw [residue_unit, dite_eq_right h, distinguished_exponent_value, energy_gap_zero_1, energy_gap_le_perturbed_norm_sq, recursive_weight_bound, recursive_weight_bound, dite_eq_right h, dite_eq_right h', prod, map_mul,
    map_mul, map_mul, ← unit_action_transport]
  simp only [mul_assoc]
  rw [← mul_assoc (unit_action_hom ((X.padic_value_prime_zpow 0).tor p D (Units.mk0 τ h))), quot]

private theorem invariant_eq_residue_unit_action {c : ℤ} {w : ZMod (p ^ (m + 1))} (hc : w * 2⁻¹ = c) (τ : ι → padic_matrix_set_transform p) (D : ℕ) (i : ι) :
    X.invariant_eq_prod_one_sub_sq (scalar_coordinate_family p m c τ) D i = unit_action_hom (residue_unit X.energy_gap_le_perturbed_norm_sq D w (τ i)) := by
  rw [unit_action_inverse_product, hc, Int.cast_smul_eq_zsmul]
  simp [invariant_eq_prod_one_sub_sq, exists_simultaneous_valuation_decomposition, prime_power_coordinate_family.at, scalar_coordinate_family]

private theorem invariant_flatten_eq_prod (l : List (prime_power_coordinate_family p m ι)) (D : ℕ) (i : ι) :
    X.invariant_eq_prod_one_sub_sq l.flatten D i = (l.map fun 𝔴 => X.invariant_eq_prod_one_sub_sq 𝔴 D i).prod := by
  induction l with
  | nil => simp [invariant_eq_prod_one_sub_sq, exists_simultaneous_valuation_decomposition, prime_power_coordinate_family.at]
  | cons 𝔴 l ih => rw [List.flatten_cons, invariant_mul, ih, List.map_cons, List.prod_cons]

variable {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ (m + 1)])

include hh in
private theorem invariant_eq_witt_unit_action (ξ : WittVector p (ι → padic_matrix_set_transform p)) (D : ℕ) (i : ι) :
    X.invariant_eq_prod_one_sub_sq (witt_coordinate_family_1 m h ξ) D i = unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D (witt_polynomial_eval ξ i)) := by
  rw [witt_coordinate_family_1, invariant_flatten_eq_prod, lie_weight_condition_of_integral_eigenvalues, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
  exact X.invariant_eq_residue_unit_action (w := (p : ZMod (p ^ (m + 1))) ^ (j : ℕ)) (by rw [inv_two_eq_cast_of_congruent hh]; push_cast; rfl) _ D i

section local_section_analytic_derivative_condition
variable [CharP (ι → padic_matrix_set_transform p) p] [PerfectRing (ι → padic_matrix_set_transform p) p]
include hh

private theorem unit_action_congruent (ξ : WittVector p (ι → padic_matrix_set_transform p)) (χ : ideal_measure_space (ι → padic_matrix_set_transform p)) :
    con_103 p (fun D i => unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D (witt_polynomial_eval ξ i)) • X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations 1)) D i)
      (X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply (witt_level_element (m + 1) h ξ + χ) (lie_preservation_equations 1))) := by
  simpa only [X.invariant_eq_witt_unit_action hh, level_test_eq_witt_jacobian, jacobian_criterion_add] using X.weighted_translation_comparison (witt_coordinate_family_1 m h ξ) (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations 1))

private theorem witt_level_jacobian_condition (ξ : WittVector p (ι → padic_matrix_set_transform p)) :
    con_103 p (fun D i => unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D (witt_polynomial_eval ξ i)) • (X.energy_gap_le_perturbed_norm_sq 0).up) (X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply (witt_level_element (m + 1) h ξ) (lie_preservation_equations 1))) := by
  simpa only [jacobian_criterion_of_coordinate_powers_zero_left, base_bound_zero, add_zero, energy_gap_zero_1, padic_value_prime_zpow_up] using X.unit_action_congruent hh ξ 0

private theorem witt_unit_action_smul (hp : p ≠ 2) (ξ ε : WittVector p (ι → padic_matrix_set_transform p)) :
    con_103 p (fun D i => unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D (witt_polynomial_eval (ξ + ε) i)) • (X.energy_gap_le_perturbed_norm_sq 0).up)
      fun D i => unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D (witt_polynomial_eval ξ i)) • unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D (witt_polynomial_eval ε i)) • (X.energy_gap_le_perturbed_norm_sq 0).up :=
  ((X.witt_level_jacobian_condition hh (ξ + ε)).trans (X.base_bound_eq_of_annihilator (witt_level_add_mod_pow hp hh ξ ε))).trans
    ((((X.witt_level_jacobian_condition hh ε).smul _).trans (X.unit_action_congruent hh ξ _)).symm)
end local_section_analytic_derivative_condition

variable (hp : p ≠ 2)
include hp
theorem unit_congruence_left : con_103 p (ι := WittVector p (padic_matrix_set_transform p) × WittVector p (padic_matrix_set_transform p))
    (fun D q => unit_action_hom ((lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D q.2)⁻¹ * (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D q.1)⁻¹ * lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D (q.1 + q.2)) • (X.energy_gap_le_perturbed_norm_sq 0).up)
    fun _ _ => (X.energy_gap_le_perturbed_norm_sq 0).up := by
  obtain ⟨h, hh⟩ := exists_residue_operator_lift hp (m + 1)
  have := perfect_ring_pi (p := p) (WittVector p (padic_matrix_set_transform p) × WittVector p (padic_matrix_set_transform p))
  let ξ : WittVector p (WittVector p (padic_matrix_set_transform p) × WittVector p (padic_matrix_set_transform p) → padic_matrix_set_transform p) := WittVector.mk p fun j q => q.1.coeff j
  let ε : WittVector p (WittVector p (padic_matrix_set_transform p) × WittVector p (padic_matrix_set_transform p) → padic_matrix_set_transform p) := WittVector.mk p fun j q => q.2.coeff j
  have hξ : ∀ q, witt_polynomial_eval ξ q = q.1 := fun q => WittVector.ext fun _ => rfl
  have hε : ∀ q, witt_polynomial_eval ε q = q.2 := fun q => WittVector.ext fun _ => rfl
  have log_height_add_le_of_finrank_le : ∀ q, witt_polynomial_eval (ξ + ε) q = q.1 + q.2 := fun q => by rw [← hξ, ← hε]; exact map_add _ _ _
  have key := (X.witt_unit_action_smul hh hp ξ ε).smul fun D q => unit_action_hom ((lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D q.2)⁻¹ * (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D q.1)⁻¹)
  simp only [hξ, hε, log_height_add_le_of_finrank_le, ← mul_smul, ← map_mul] at key
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, map_one, one_smul] using key

private theorem exists_normalized_scalar (r : ℤ) :
    con_103 p (ι := Unit) (fun D _ => unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D r) • (X.energy_gap_le_perturbed_norm_sq 0).up) fun _ _ => (X.energy_gap_le_perturbed_norm_sq r).up := by
  obtain ⟨h, hh⟩ := exists_residue_operator_lift hp (m + 1)
  have := perfect_ring_pi (p := p) Unit
  have key := (X.witt_level_jacobian_condition hh (r : WittVector p (Unit → padic_matrix_set_transform p))).trans (X.base_bound_eq_of_annihilator (witt_level_int_mod_pow hp hh r))
  rw [commutator_expansion_zsmul] at key
  simpa only [map_intCast, energy_gap_le_perturbed_norm_sq, Int.cast_smul_eq_zsmul] using key.trans (X.single_witness_congruent_up_to_unit _)

theorem unit_congruence_right : con_103 p (ι := ℤ) (fun D z => unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D z) • (X.energy_gap_le_perturbed_norm_sq 0).up) fun _ z => (X.energy_gap_le_perturbed_norm_sq z).up := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine con_103.comparison_of_reindex_on_support (fun z : ℤ => (z : ZMod (p ^ (m + 1)))) fun j => ?_
  have res : ∀ z : {z : ℤ // (z : ZMod (p ^ (m + 1))) = j},
      ((z : ℤ) : ZMod (p ^ (m + 1))) = ((j.val : ℤ) : ZMod (p ^ (m + 1))) := fun z => by simp [z.2]
  refine (con_103.ideal_morphism_transport fun D z => ?_).trans (((X.exists_normalized_scalar hp j.val).comp fun _ _ => ()).trans (con_103.ideal_morphism_transport fun D z => ?_))
  · rw [lie_weight_condition_eq_coordinates X.energy_gap_le_perturbed_norm_sq D (witt_coeff_eq_of_congruent (res z))]
  · rw [res z]
end EquivariantPrimeFamily

end Ari_102.Pri_101
