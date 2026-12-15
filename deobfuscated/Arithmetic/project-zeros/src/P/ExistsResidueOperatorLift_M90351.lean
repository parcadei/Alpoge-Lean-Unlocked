module

public import P.ExistsBoundedCounterexampleCondition_M62968
public import P.LieWeightConditionOfIntegralEigenvalue_M71116
import P.TendstoOfFlatValuationTransfer_M22993

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) {ι : Type}

private theorem exists_residue_operator_lift (hp : p ≠ 2) (n : ℕ) : ∃ h : ℤ, 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n] := by
  obtain ⟨k, hk⟩ := ((Fact.out : p.Prime).odd_of_ne_two hp).pow (n := n)
  refine ⟨k + 1, Int.modEq_iff_dvd.2 ⟨-1, ?_⟩⟩
  have e := congrArg (Nat.cast : ℕ → ℤ) hk
  push_cast at e
  rw [e]
  ring

omit [Fact p.Prime] in
private theorem inv_two_eq_cast_of_congruent {n : ℕ} {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n]) :
    (2⁻¹ : ZMod (p ^ n)) = (h : ZMod (p ^ n)) := by
  have e := (ZMod.intCast_eq_intCast_iff _ _ (p ^ n)).2 (by simpa using hh)
  push_cast at e
  exact ZMod.inv_eq_of_mul_eq_one _ _ _ e

private theorem perfect_ring_pi (ι : Type) : PerfectRing (ι → padic_matrix_set_transform p) p := by
  first | infer_instance | exact ⟨(PerfectRing.bijective_frobenius (R := padic_matrix_set_transform p) (p := p)).comp_left⟩

private theorem witt_coeff_eq_of_congruent {n : ℕ} {z r : ℤ} 
    (h : (z : ZMod (p ^ n)) = (r : ZMod (p ^ n))) :
    ∀ j < n, (z : WittVector p (padic_matrix_set_transform p)).coeff j = (r : WittVector p (padic_matrix_set_transform p)).coeff j := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
  refine WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero.2 fun j hj => ?_
  rw [← Int.cast_sub, hk, Int.cast_mul, mul_comm, Int.cast_natCast, Nat.cast_pow]
  exact WittVector.mul_pow_charP_coeff_zero _ hj

private abbrev witt_polynomial_eval (ξ : WittVector p (ι → padic_matrix_set_transform p)) (i : ι) : WittVector p (padic_matrix_set_transform p) :=
  WittVector.map (Pi.evalRingHom (fun _ => padic_matrix_set_transform p) i) ξ

private def scalar_coordinate_family (p m : ℕ) [Fact p.Prime] (c : ℤ) (τ : ι → padic_matrix_set_transform p)  : prime_power_coordinate_family p m ι :=
  [(c • lie_preservation_equations 1, τ), (-(c • lie_preservation_equations 1), -τ)]

private def witt_coordinate_family_1 (m : ℕ) (h : ℤ) (ξ : WittVector p (ι → padic_matrix_set_transform p)) : prime_power_coordinate_family p m ι :=
  (List.ofFn fun j : Fin (m + 1) =>
    scalar_coordinate_family p m ((p : ℤ) ^ (j : ℕ) * h) (ξ.coeff j ^ p ^ (m + 1 - 1 - j))).flatten

private theorem commutator_difference_jacobian (c : ℤ) (τ : ι → padic_matrix_set_transform p) :
    exists_local_analytic_test (scalar_coordinate_family p m c τ) = cont_diff_at_smul_fderiv_apply (c • (exists_integral_commutator_expansion τ - exists_integral_commutator_expansion (-τ))) (lie_preservation_equations 1) := by
  rw [smul_sub, sub_eq_add_neg, jacobian_criterion_add, coordinate_jacobian_neg, commutator_expansion_zsmul, commutator_expansion_zsmul]
  simp [exists_local_analytic_test, scalar_coordinate_family]

private theorem analytic_test_flatten_eq_sum (l : List (prime_power_coordinate_family p m ι)) : exists_local_analytic_test l.flatten = (l.map exists_local_analytic_test).sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [analytic_test_append, ih]

private theorem level_test_eq_witt_jacobian [CharP (ι → padic_matrix_set_transform p) p] [PerfectRing (ι → padic_matrix_set_transform p) p] (h : ℤ)
    (ξ : WittVector p (ι → padic_matrix_set_transform p)) :
    exists_local_analytic_test (witt_coordinate_family_1 m h ξ) = cont_diff_at_smul_fderiv_apply (witt_level_element (m + 1) h ξ) (lie_preservation_equations 1) := by
  rw [witt_coordinate_family_1, analytic_test_flatten_eq_sum, List.map_ofFn, List.sum_ofFn, witt_level_element]
  refine (Finset.sum_congr rfl fun j _ => commutator_difference_jacobian _ _).trans ?_
  exact (map_sum (AddMonoidHom.mk' (cont_diff_at_smul_fderiv_apply · (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) (jacobian_criterion_add · · _)) (fun j : Fin (m + 1) =>
    ((p : ℤ) ^ (j : ℕ) * h) •
      (exists_integral_commutator_expansion (ξ.coeff j ^ p ^ (m + 1 - 1 - j)) - exists_integral_commutator_expansion (-ξ.coeff j ^ p ^ (m + 1 - 1 - j))))
    _).symm

namespace EquivariantPrimeFamily
private theorem energy_gap_zero_1 : X.energy_gap_le_perturbed_norm_sq 0 = X.padic_value_prime_zpow 0 := by
  rw [EquivariantPrimeFamily.energy_gap_le_perturbed_norm_sq, zero_smul, X.transport_zero]

private theorem unit_action_transport (u : weighted_polynomial_submodule_of_lattice_pairs p m) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) :
    X.a (update_index_pair 0 u) * unit_action_hom ((X.padic_value_prime_zpow 0).tor p D t) * X.a (update_index_pair 0 (-u)) =
      unit_action_hom ((X.arithmetic_function_family_of_intertwining u).tor p D t) := by
  rw [X.torsion_action_translate, X.level_set_update_zero, mul_assoc, ← map_mul, ← update_index_pair_add, add_neg_cancel, update_index_pair_identity, map_one,
    mul_one]

theorem unit_action_inverse_product (D : ℕ) (w : ZMod (p ^ (m + 1))) (τ : padic_matrix_set_transform p) : unit_action_hom (residue_unit X.energy_gap_le_perturbed_norm_sq D w τ) =
    X.recursive_weight_bound 0 ((w * 2⁻¹) • lie_preservation_equations 1) D τ * X.recursive_weight_bound 0 (-((w * 2⁻¹) • lie_preservation_equations 1)) D (-τ) := by
  rcases GroupWithZero.eq_zero_or_unit τ with rfl | ⟨t, rfl⟩
  · simp [residue_unit_zero, recursive_weight_bound_zero]
  have hn : -(t : padic_matrix_set_transform p) = ((-1 * t : (padic_matrix_set_transform p)ˣ) : padic_matrix_set_transform p) := by simp
  have key : X.a (update_index_pair 0 ((w * 2⁻¹) • lie_preservation_equations 1)) * (unit_action_hom ((X.padic_value_prime_zpow 0).tor p D (-1)))⁻¹ *
      X.a (update_index_pair 0 (-((w * 2⁻¹) • lie_preservation_equations 1))) = unit_action_hom ((X.energy_gap_le_perturbed_norm_sq (w * 2⁻¹)).tor p D (-1)) := by
    rw [← map_inv, ← map_inv, inv_neg_one]
    exact X.unit_action_transport _ D (-1)
  rw [hn, recursive_weight_bound, recursive_weight_bound, dite_eq_right t.ne_zero, dite_eq_right (Units.ne_zero _),
    Units.mk0_val, Units.mk0_val,
    residue_unit, dite_eq_right t.ne_zero, Units.mk0_val, distinguished_exponent_value, X.energy_gap_zero_1]
  simp only [map_mul, map_inv, ← key]
  group

private theorem invariant_eq_residue_unit_action {c : ℤ} {w : ZMod (p ^ (m + 1))} (hc : w * 2⁻¹ = c)
    (τ : ι → padic_matrix_set_transform p) (D : ℕ) (i : ι) :
    X.invariant_eq_prod_one_sub_sq (scalar_coordinate_family p m c τ) D i = unit_action_hom (residue_unit X.energy_gap_le_perturbed_norm_sq D w (τ i)) := by
  rw [unit_action_inverse_product, hc, Int.cast_smul_eq_zsmul]
  simp [invariant_eq_prod_one_sub_sq, exists_simultaneous_valuation_decomposition, prime_power_coordinate_family.at, scalar_coordinate_family]

private theorem invariant_flatten_eq_prod (l : List (prime_power_coordinate_family p m ι)) (D : ℕ) (i : ι) :
    X.invariant_eq_prod_one_sub_sq l.flatten D i = (l.map fun 𝔴 => X.invariant_eq_prod_one_sub_sq 𝔴 D i).prod := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [invariant_mul, ih]

variable {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ (m + 1)])

include hh in
private theorem invariant_eq_witt_unit_action (ξ : WittVector p (ι → padic_matrix_set_transform p)) (D : ℕ) (i : ι) :
    X.invariant_eq_prod_one_sub_sq (witt_coordinate_family_1 m h ξ) D i = unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D (witt_polynomial_eval ξ i)) := by
  rw [witt_coordinate_family_1, invariant_flatten_eq_prod, lie_weight_condition_of_integral_eigenvalues, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
  simp only [Function.comp_apply]
  rw [X.invariant_eq_residue_unit_action (w := (p : ZMod (p ^ (m + 1))) ^ (j : ℕ)) (by rw [inv_two_eq_cast_of_congruent hh]; push_cast; rfl)]
  simp [witt_polynomial_eval]

section local_section_analytic_derivative_condition
variable [CharP (ι → padic_matrix_set_transform p) p] [PerfectRing (ι → padic_matrix_set_transform p) p]
include hh

private theorem unit_action_congruent (ξ : WittVector p (ι → padic_matrix_set_transform p)) (χ : ideal_measure_space (ι → padic_matrix_set_transform p)) :
    con_103 p (fun D i => unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D (witt_polynomial_eval ξ i)) • X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations 1)) D i)
      (X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply (witt_level_element (m + 1) h ξ + χ) (lie_preservation_equations 1))) := by
  simpa only [X.invariant_eq_witt_unit_action hh, level_test_eq_witt_jacobian, jacobian_criterion_add] using X.weighted_translation_comparison (witt_coordinate_family_1 m h ξ) (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations 1))

private theorem witt_level_jacobian_condition (ξ : WittVector p (ι → padic_matrix_set_transform p)) :
    con_103 p (fun D i => unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D (witt_polynomial_eval ξ i)) • (X.energy_gap_le_perturbed_norm_sq 0).up)
      (X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply (witt_level_element (m + 1) h ξ) (lie_preservation_equations 1))) := by
  simpa [jacobian_criterion_of_coordinate_powers_zero_left, base_bound_zero, X.energy_gap_zero_1, padic_value_prime_zpow_up] using X.unit_action_congruent hh ξ 0

private theorem witt_unit_action_smul (hp : p ≠ 2) (ξ ε : WittVector p (ι → padic_matrix_set_transform p)) :
    con_103 p (fun D i => unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D (witt_polynomial_eval (ξ + ε) i)) • (X.energy_gap_le_perturbed_norm_sq 0).up)
      fun D i => unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D (witt_polynomial_eval ξ i)) • unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D (witt_polynomial_eval ε i)) •
        (X.energy_gap_le_perturbed_norm_sq 0).up := by
  exact (X.witt_level_jacobian_condition hh (ξ + ε)).trans <| (X.base_bound_eq_of_annihilator (witt_level_add_mod_pow hp hh ξ ε)).trans <|
    (X.unit_action_congruent hh ξ _).symm.trans
      ((X.witt_level_jacobian_condition hh ε).smul fun D i => unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D (witt_polynomial_eval ξ i))).symm
end local_section_analytic_derivative_condition

variable (hp : p ≠ 2)
include hp
theorem unit_congruence_left : con_103 p (ι := WittVector p (padic_matrix_set_transform p) × WittVector p (padic_matrix_set_transform p))
    (fun D q => unit_action_hom ((lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D q.2)⁻¹ * (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D q.1)⁻¹ * lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D (q.1 + q.2)) •
      (X.energy_gap_le_perturbed_norm_sq 0).up)
    fun _ _ => (X.energy_gap_le_perturbed_norm_sq 0).up := by
  obtain ⟨h, hh⟩ := exists_residue_operator_lift hp (m + 1)
  haveI := perfect_ring_pi (p := p) (WittVector p (padic_matrix_set_transform p) × WittVector p (padic_matrix_set_transform p))
  let ξ : WittVector p (WittVector p (padic_matrix_set_transform p) × WittVector p (padic_matrix_set_transform p) → padic_matrix_set_transform p) :=
    WittVector.mk p fun n q => q.1.coeff n
  let ε : WittVector p (WittVector p (padic_matrix_set_transform p) × WittVector p (padic_matrix_set_transform p) → padic_matrix_set_transform p) :=
    WittVector.mk p fun n q => q.2.coeff n
  have e1 : ∀ q, witt_polynomial_eval ξ q = q.1 := fun q => WittVector.ext fun n => rfl
  have e2 : ∀ q, witt_polynomial_eval ε q = q.2 := fun q => WittVector.ext fun n => rfl
  have spe_100 : ∀ q, witt_polynomial_eval (ξ + ε) q = q.1 + q.2 := fun q =>
    (map_add (WittVector.map _) ξ ε).trans (by rw [← witt_polynomial_eval, ← witt_polynomial_eval, e1, e2])
  refine (con_103.ideal_morphism_transport fun D q => ?_).trans ((((X.witt_unit_action_smul hh hp ξ ε).smul fun D q =>
    unit_action_hom ((lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D q.2)⁻¹ * (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D q.1)⁻¹))).trans (con_103.ideal_morphism_transport fun D q => ?_))
  · simp only [spe_100, map_mul, mul_smul]
  · simp only [e1, e2, map_mul, map_inv, mul_smul, inv_smul_smul]

private theorem exists_normalized_scalar (r : ℤ) :
    con_103 p (ι := Unit) (fun D _ => unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D r) • (X.energy_gap_le_perturbed_norm_sq 0).up)
      fun _ _ => (X.energy_gap_le_perturbed_norm_sq r).up := by
  obtain ⟨h, hh⟩ := exists_residue_operator_lift hp (m + 1)
  haveI := perfect_ring_pi (p := p) Unit
  have e : ∀ i : Unit, witt_polynomial_eval (r : WittVector p (Unit → padic_matrix_set_transform p)) i = r := fun _ => map_intCast _ _
  have spe_100 : con_103 p (X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply (r • exists_integral_commutator_expansion 1) (lie_preservation_equations 1))) fun _ (_ : Unit) => (X.energy_gap_le_perturbed_norm_sq r).up := by
    rw [commutator_expansion_zsmul]
    exact (X.single_witness_congruent_up_to_unit _).trans (con_103.ideal_morphism_transport fun _ _ => by rw [EquivariantPrimeFamily.energy_gap_le_perturbed_norm_sq, Int.cast_smul_eq_zsmul])
  simpa only [e] using (X.witt_level_jacobian_condition hh _).trans ((X.base_bound_eq_of_annihilator (witt_level_int_mod_pow hp hh r)).trans spe_100)

theorem unit_congruence_right : con_103 p (ι := ℤ) (fun D z => unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D z) • (X.energy_gap_le_perturbed_norm_sq 0).up)
    fun _ z => (X.energy_gap_le_perturbed_norm_sq z).up := by
  haveI : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine con_103.comparison_of_reindex_on_support (fun z : ℤ => (z : ZMod (p ^ (m + 1)))) fun j => ?_
  have hj : ((j.val : ℤ) : ZMod (p ^ (m + 1))) = j := by simp
  refine (con_103.ideal_morphism_transport fun D z => ?_).trans (((X.exists_normalized_scalar hp j.val).comp fun _ _ => ()).trans
    (con_103.ideal_morphism_transport fun D z => ?_)) <;> have hz : ((z : ℤ) : ZMod (p ^ (m + 1))) = j := z.2
  · rw [lie_weight_condition_eq_coordinates _ _ (witt_coeff_eq_of_congruent (hz.trans hj.symm))]
  · exact congrArg (fun w => (X.energy_gap_le_perturbed_norm_sq w).up) (hj.trans hz.symm)
end EquivariantPrimeFamily

end Ari_102.Pri_101
