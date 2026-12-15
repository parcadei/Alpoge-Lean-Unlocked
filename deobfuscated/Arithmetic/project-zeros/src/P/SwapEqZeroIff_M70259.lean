module

public import P.AuxiliaryHypothesis_M27540
public import P.ExistsBoundedReductionOfLocalBounds_M68072
public import P.TendstoOfFlatValuationTransfer_M80329
public import P.IsAlgebraicOfPolynomialRelation_M18057
public import P.ExistsRootReflectionMatrix_M22305
public import P.ExistsIntegralCommutatorExpansion_M72738
public import P.PolynomialExpressionBoundMapOfMonomial_M92575
public import P.RecursiveWeightBoundZero_M39982
public import P.ExistsUniformValuationBoundOfIsAlgebra_M30984
public import P.ContDiffAtSmulFderivApply_M61821
public import P.SquareCornerBounds_M94311
public import P.SpecializationCoeffZero_M01664

@[expose] public section

open Filter
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open Ari_102 Ari_102.Pri_101 Ari_102.PrimeLocalAnalysis ExtendedRiemannHypothesis_1.PrimeReduction_3

namespace auxiliary_hypothesis


section Swap
variable {p m : ℕ}

def swap_fin_sum (a b : ℕ) : fib_100 p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun l hl => by
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]⟩

theorem swap_indices_apply (a b : ℕ) (v : weighted_polynomial_submodule_of_lattice_pairs p m) (l : ℕ) : (swap_fin_sum a b : fib_100 p m).1 v l = v (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ v l = _
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_swap]

theorem swap_apply_basis (a b l : ℕ) : (swap_fin_sum a b : fib_100 p m).1 (lie_preservation_equations l) = lie_preservation_equations (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ _ = _
  rw [Finsupp.equivMapDomain_single]

variable {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem swap_eq_zero_iff (l : ℕ) : Equiv.swap a b l = 0 ↔ l = 0 := by
  constructor
  · intro h
    by_contra hl
    rcases eq_or_ne l a with rfl | h₁
    · rw [Equiv.swap_apply_left] at h; exact hb h
    rcases eq_or_ne l b with rfl | h₂
    · rw [Equiv.swap_apply_right] at h; exact ha h
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at h; exact hl h
  · rintro rfl
    exact Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm

theorem swap_blocks_apply_zero (v : weighted_polynomial_submodule_of_lattice_pairs p m) : (swap_fin_sum a b : fib_100 p m).1 v 0 = v 0 := by
  rw [swap_indices_apply, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem swap_blocks_basis_zero : (swap_fin_sum a b : fib_100 p m).1 (lie_preservation_equations 0) = lie_preservation_equations 0 := by
  rw [swap_apply_basis, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem swap_blocks_update_commute (u : weighted_polynomial_submodule_of_lattice_pairs p m) :
    swap_fin_sum a b * update_index_pair 0 u = update_index_pair 0 ((swap_fin_sum a b : fib_100 p m).1 u) * swap_fin_sum a b := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
  have e : (swap_fin_sum a b : fib_100 p m).1 (u.erase 0) = ((swap_fin_sum a b : fib_100 p m).1 u).erase 0 := by
    ext l
    rw [swap_indices_apply, Finsupp.erase_apply, Finsupp.erase_apply, swap_indices_apply]
    by_cases hl : l = 0
    · rw [ite_eq_left hl, ite_eq_left ((swap_eq_zero_iff ha hb l).2 hl)]
    · rw [ite_eq_right hl, ite_eq_right (mt (swap_eq_zero_iff ha hb l).1 hl)]
  rw [transvection_apply_1, transvection_apply_1, map_add, map_smul, e, swap_blocks_apply_zero ha hb]

theorem swap_blocks_single_exponent : fiber_exponent_relation (swap_fin_sum a b : fib_100 p m) (Finsupp.single 0 1) (Finsupp.single 0 1) := fun c => by
  have e : (swap_fin_sum a b : fib_100 p m).1.toLinearMap =
      Finsupp.lmapDomain (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) (Equiv.swap a b) := by
    refine Finsupp.lhom_ext fun l r => ?_
    change Finsupp.equivMapDomain _ _ = _
    rw [Finsupp.equivMapDomain_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [aeval_preserves_congruence, weighted_bounds_of_coefficients, e, Finsupp.lmapDomain_supported]
  congr 1
  ext l
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [← hk]
    by_cases h : k = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (mt (swap_eq_zero_iff ha hb k).1 h)]
  · intro hl
    refine ⟨Equiv.swap a b l, ?_, Equiv.swap_apply_self _ _ _⟩
    rw [← hl]
    by_cases h : l = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne (mt (swap_eq_zero_iff ha hb l).1 h), Finsupp.single_eq_of_ne h]
end Swap

section PhasedCongruenceEquiv
variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) {ι : Type} {a b : ℕ}
  (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem swap_blocks_action_update (u : weighted_polynomial_submodule_of_lattice_pairs p m) (D : ℕ) (t : padic_matrix_set_transform p) :
    X.a (swap_fin_sum a b) * X.recursive_weight_bound 0 u D t = X.recursive_weight_bound 0 ((swap_fin_sum a b : fib_100 p m).1 u) D t * X.a (swap_fin_sum a b) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [EquivariantPrimeFamily.recursive_weight_bound_zero, EquivariantPrimeFamily.recursive_weight_bound_zero, mul_one, one_mul]
  · have c := PrimeSubmodule.commute_torus_of_fixed_exponent X (swap_blocks_single_exponent (p := p) (m := m) ha hb) D t
    have hS : X.a (swap_fin_sum a b) * X.a (update_index_pair 0 u) = X.a (update_index_pair 0 ((swap_fin_sum a b : fib_100 p m).1 u)) * X.a (swap_fin_sum a b) := by
      rw [← map_mul, ← map_mul, swap_blocks_update_commute ha hb]
    rw [EquivariantPrimeFamily.recursive_weight_bound, EquivariantPrimeFamily.recursive_weight_bound, dite_eq_right t.ne_zero, dite_eq_right t.ne_zero, Units.mk0_val, map_inv]
    set A := X.a (swap_fin_sum a b)
    set T := unit_action_hom ((X.padic_value_prime_zpow 0).tor p D t)
    have eq_zero_of_forall_lie_eq_zero : A * T = T * A := c.eq
    have h_loc_9522 : A * T⁻¹ = T⁻¹ * A := c.inv_right.eq
    calc A * (T⁻¹ * X.a (update_index_pair 0 u) * T) = (A * T⁻¹) * X.a (update_index_pair 0 u) * T := by simp only [mul_assoc]
      _ = T⁻¹ * (A * X.a (update_index_pair 0 u)) * T := by rw [h_loc_9522]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (update_index_pair 0 ((swap_fin_sum a b : fib_100 p m).1 u)) * (A * T) := by rw  [hS]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (update_index_pair 0 ((swap_fin_sum a b : fib_100 p m).1 u)) * T * A := by rw [eq_zero_of_forall_lie_eq_zero]; simp only [mul_assoc]

theorem swap_blocks_action_list (D : ℕ) (w : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    X.a (swap_fin_sum a b) * X.exists_simultaneous_valuation_decomposition D w =
      X.exists_simultaneous_valuation_decomposition D (w.map fun l => ((swap_fin_sum a b : fib_100 p m).1 l.1, l.2)) * X.a (swap_fin_sum a b) := by
  induction w with
  | nil => simp [EquivariantPrimeFamily.exists_simultaneous_valuation_decomposition]
  | cons l w ih =>
    simp only [EquivariantPrimeFamily.exists_simultaneous_valuation_decomposition, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, swap_blocks_action_update X ha hb, mul_assoc, ih, mul_assoc]

theorem swap_smul_chart_origin : X.a (swap_fin_sum a b) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) = X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) := by
  rw [X.smul_zeta_eq _ (linearized_chart_bound_1 _), linearized_chart_equivariant, swap_blocks_basis_zero ha hb]

theorem degree_map_swap_blocks (w : prime_power_coordinate_family p m ι) (D : ℕ) (i : ι) :
    X.a (swap_fin_sum a b) • X.bounded_comparison_of_total_degree w D i = X.bounded_comparison_of_total_degree (w.map fun l => ((swap_fin_sum a b : fib_100 p m).1 l.1, l.2)) D i := by
  rw [EquivariantPrimeFamily.bounded_comparison_of_total_degree, EquivariantPrimeFamily.bounded_comparison_of_total_degree, EquivariantPrimeFamily.exists_uniform_valuation_bound_of_is_algebraic, EquivariantPrimeFamily.exists_uniform_valuation_bound_of_is_algebraic, ← mul_smul, swap_blocks_action_list X ha hb, mul_smul, swap_smul_chart_origin X ha hb]
  simp [prime_power_coordinate_family.at, List.map_map, Function.comp_def]

omit ha hb in
theorem test_map_swap_blocks (w : prime_power_coordinate_family p m ι) :
    exists_local_analytic_test (w.map fun l => ((swap_fin_sum a b : fib_100 p m).1 l.1, l.2)) =
      Finsupp.mapRange.addMonoidHom (swap_fin_sum a b : fib_100 p m).1.toLinearMap.toAddMonoidHom (exists_local_analytic_test w) := by
  induction w with
  | nil => simp [exists_local_analytic_test]
  | cons l w ih =>
    rw [List.map_cons, finsupp_of_cons, finsupp_of_cons, ih, map_add, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    rfl

theorem automorphic_map_swap_blocks (x : automorphic_subspace p m ι) :
    con_103 p (fun D i => X.a (swap_fin_sum a b) • X.base_bound_of_witness x D i)
      (X.base_bound_of_witness (Finsupp.mapRange.addMonoidHom (swap_fin_sum a b : fib_100 p m).1.toLinearMap.toAddMonoidHom x)) :=
  (con_103.ideal_morphism_transport fun D i => by rw [EquivariantPrimeFamily.base_bound_of_witness, degree_map_swap_blocks X ha hb]).trans
    ((X.degree_bound_congruent_up_to_unit _).trans (con_103.ideal_morphism_transport fun D i => by rw [test_map_swap_blocks, local_test_linear_coeff_vector]))
end PhasedCongruenceEquiv

theorem witness_congruent_up_to_unit {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) {ι : Type} {a : ℕ}
    (ha : a ≠ 0) {δ : ideal_measure_space (ι → padic_matrix_set_transform p)} (hδ : δ ∈ eval_eq_zero_of_mapped_theta_vanishing (ι → padic_matrix_set_transform p) ^ (m + 1)) :
    con_103 p (X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply δ (lie_preservation_equations a))) (X.base_bound_of_witness (0 : automorphic_subspace p m ι)) := by
  have hm : Finsupp.mapRange.addMonoidHom (swap_fin_sum 1 a : fib_100 p m).1.toLinearMap.toAddMonoidHom (cont_diff_at_smul_fderiv_apply δ (lie_preservation_equations 1)) =
      cont_diff_at_smul_fderiv_apply δ (lie_preservation_equations a) := by
    ext1 t
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, jacobian_coordinate_eq_coeff_smul, jacobian_coordinate_eq_coeff_smul]
    change (swap_fin_sum 1 a : fib_100 p m).1 (δ.coeff t • lie_preservation_equations 1) = _
    rw [map_zsmul, swap_apply_basis, Equiv.swap_apply_left]
  have h₁ := (X.base_bound_eq_of_annihilator (χ := δ) (χ' := 0) (by rwa [sub_zero])).smul fun _ _ => X.a (swap_fin_sum 1 a)
  rw [jacobian_criterion_of_coordinate_powers_zero_left] at h₁
  have h₂ := automorphic_map_swap_blocks X one_ne_zero ha (cont_diff_at_smul_fderiv_apply δ (lie_preservation_equations 1))
  rw [hm] at h₂
  refine h₂.symm.trans (h₁.trans (con_103.ideal_morphism_transport fun D i => ?_))
  rw [EquivariantPrimeFamily.base_bound_zero, swap_smul_chart_origin X one_ne_zero ha]

section CMFieldProperties_1
variable {p m : ℕ} [Fact p.Prime]

def padic_sequence_hom (p : ℕ) [Fact p.Prime] : padic_matrix_set_transform p →+* (ℕ → padic_matrix_set_transform p) :=
  RingHom.pi fun i => ((iterateFrobeniusEquiv (padic_matrix_set_transform p) p i).symm : padic_matrix_set_transform p ≃+* padic_matrix_set_transform p).toRingHom

def weighted_pair_indices (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : prime_power_coordinate_family p m ℕ := u.map fun l => (l.1, padic_sequence_hom p l.2)

theorem comparison_transform_weighted_pairs {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) (D : ℕ) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D u) = X.bounded_comparison_of_total_degree (weighted_pair_indices u) D D := by
  simp only [EquivariantPrimeFamily.bounded_comparison_of_total_degree, prime_power_coordinate_family.at, weighted_pair_indices, transform_weighted_pairs, List.map_map, Function.comp_def]
  rfl

def weighted_padic_sequence (a : ℕ) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : ideal_measure_space (ℕ → padic_matrix_set_transform p) :=
  (u.map fun l => (((l.1 a).val : ℕ) : ℤ) • exists_integral_commutator_expansion (padic_sequence_hom p l.2)).sum

theorem sum_basis_eq_of_support (S : Finset ℕ) (w : weighted_polynomial_submodule_of_lattice_pairs p m) (hS : ∀ a, w a ≠ 0 → a ∈ S) :
    ∑ a ∈ S, (((w a).val : ℕ) : ℤ) • (lie_preservation_equations a : weighted_polynomial_submodule_of_lattice_pairs p m) = w := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single k (fun a _ hak => by rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hak),
      smul_zero]) (fun h => absurd hk h), Finsupp.smul_apply, Finsupp.single_eq_same]
    simp
  · rw [Finset.sum_eq_zero fun a ha => by
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun e => hk (by rw [e]; exact ha)), smul_zero]]
    by_contra h
    exact hk (hS k (Ne.symm h))

theorem weighted_sequence_coordinate_outside_support (S : Finset ℕ) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) (hS : ∀ l ∈ u, ∀ a, l.1 a ≠ 0 → a ∈ S) :
    exists_local_analytic_test (weighted_pair_indices u) = ∑ a ∈ S, cont_diff_at_smul_fderiv_apply (weighted_padic_sequence a u) (lie_preservation_equations a) := by
  induction u with
  | nil => simp [weighted_pair_indices, exists_local_analytic_test, weighted_padic_sequence, jacobian_criterion_of_coordinate_powers_zero_left]
  | cons l u ih =>
    have e : weighted_pair_indices (l :: u) = (l.1, padic_sequence_hom p l.2) :: weighted_pair_indices u := rfl
    rw [e, finsupp_of_cons, ih fun l' hl' => hS l' (List.mem_cons_of_mem _ hl')]
    simp only [weighted_padic_sequence, List.map_cons, List.sum_cons, jacobian_criterion_add, Finset.sum_add_distrib, commutator_expansion_zsmul]
    rw [← Finsupp.single_finsetSum, sum_basis_eq_of_support S l.1 (hS l List.mem_cons_self)]

theorem weighted_sequence_eq_witt_map (a : ℕ) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    exists_aeval_compatible_specialization p (ℕ → padic_matrix_set_transform p) (weighted_padic_sequence a u) = WittVector.map (padic_sequence_hom p) (assemble_padic_terms u a) := by
  induction u with
  | nil => simp [weighted_padic_sequence, assemble_padic_terms]
  | cons l u ih =>
    have e : assemble_padic_terms (l :: u) = WittVector.teichmuller p l.2 • assemble_polynomial_family l.1 + assemble_padic_terms u := by
      simp [assemble_padic_terms]
    simp only [weighted_padic_sequence, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih, e, Finsupp.add_apply, map_add, map_zsmul, commutator_expansion_eq_teichmuller, Finsupp.smul_apply, assemble_polynomial_family, Finsupp.mapRange_apply,
      smul_eq_mul, map_mul, WittVector.map_teichmuller, map_natCast, zsmul_eq_mul, Int.cast_natCast, mul_comm]
end CMFieldProperties_1

private theorem perfect_ring_nat_functions (p : ℕ) [Fact p.Prime] : PerfectRing (ℕ → padic_matrix_set_transform p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := padic_matrix_set_transform p) (p := p)).comp_left⟩

theorem difference_mem_ideal_pow {p m : ℕ} [Fact p.Prime] {u u' : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)}
    (h : (assemble_padic_terms u).SubmodulePreorder (m + 1) (assemble_padic_terms u')) (a : ℕ) :
    weighted_padic_sequence a u - weighted_padic_sequence a u' ∈ eval_eq_zero_of_mapped_theta_vanishing (ℕ → padic_matrix_set_transform p) ^ (m + 1) := by
  have := perfect_ring_nat_functions p
  refine mem_ideal_pow_of_dvd p ?_
  obtain ⟨c, hc⟩ := h a
  refine ⟨WittVector.map (padic_sequence_hom p) c, ?_⟩
  rw [map_sub, weighted_sequence_eq_witt_map, weighted_sequence_eq_witt_map, ← map_sub, hc, map_mul, map_pow, map_natCast]

section uniform_dimension_bound_under_perturbation
variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) {ι : Type}

theorem witness_coordinate_power (z : automorphic_subspace p m ι) {a : ℕ} (ha : a ≠ 0) {δ : ideal_measure_space (ι → padic_matrix_set_transform p)}
    (hδ : δ ∈ eval_eq_zero_of_mapped_theta_vanishing (ι → padic_matrix_set_transform p) ^ (m + 1)) : con_103 p (X.base_bound_of_witness (z + cont_diff_at_smul_fderiv_apply δ (lie_preservation_equations a))) (X.base_bound_of_witness z) :=
  (X.witness_congruent_of_add z _).symm.trans (((witness_congruent_up_to_unit X ha hδ).smul fun D i => X.exists_uniform_factorial_threshold z D i).trans
    ((X.witness_congruent_of_add z 0).trans (con_103.ideal_morphism_transport fun D i => by rw [add_zero])))

theorem witness_coordinate_powers (z : automorphic_subspace p m ι) (S : Finset ℕ) (δ : ℕ → ideal_measure_space (ι → padic_matrix_set_transform p))
    (h : ∀ a ∈ S, a ≠ 0 ∧ δ a ∈ eval_eq_zero_of_mapped_theta_vanishing (ι → padic_matrix_set_transform p) ^ (m + 1)) :
    con_103 p (X.base_bound_of_witness (z + ∑ a ∈ S, cont_diff_at_smul_fderiv_apply (δ a) (lie_preservation_equations a))) (X.base_bound_of_witness z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using con_103.exists_root_reflection_matrix _
  | insert b S hb ih =>
    rw [Finset.sum_insert hb, add_comm (cont_diff_at_smul_fderiv_apply _ _), ← add_assoc]
    obtain ⟨h₀, h₁⟩ := h b (Finset.mem_insert_self _ _)
    exact (witness_coordinate_power X _ h₀ h₁).trans (ih fun a ha => h a (Finset.mem_insert_of_mem ha))
end uniform_dimension_bound_under_perturbation

end auxiliary_hypothesis

open auxiliary_hypothesis in
theorem auxiliary_ideal_hypothesis_holds : auxiliary_hypothesis := by
  classical
  intro p _ m Ω κ X _ u u' hu hu' hc
  set S := ((u ++ u').toFinset.biUnion fun l => l.1.support).erase 0
  have hS : ∀ v : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p), (∀ l ∈ v, l.1 0 = 0) → (∀ l ∈ v, l ∈ u ++ u') →
      ∀ l ∈ v, ∀ a, l.1 a ≠ 0 → a ∈ S := fun v h0 wed_100 l hl a ha =>
    Finset.mem_erase.2 ⟨fun e => ha (e ▸ h0 l hl),
      Finset.mem_biUnion.2 ⟨l, List.mem_toFinset.2 (wed_100 l hl), Finsupp.mem_support_iff.2 ha⟩⟩
  have e : exists_local_analytic_test (weighted_pair_indices u) = exists_local_analytic_test (weighted_pair_indices u') + ∑ a ∈ S, cont_diff_at_smul_fderiv_apply (weighted_padic_sequence a u - weighted_padic_sequence a u') (lie_preservation_equations a) := by
    rw [weighted_sequence_coordinate_outside_support S u (hS u hu fun l hl => List.mem_append_left _ hl),
      weighted_sequence_coordinate_outside_support S u' (hS u' hu' fun l hl => List.mem_append_right _ hl), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sub_eq_add_neg, jacobian_criterion_add, coordinate_jacobian_neg]
    abel
  have mab_100 := witness_coordinate_powers X (exists_local_analytic_test (weighted_pair_indices u')) S _ fun a ha =>
    ⟨Finset.ne_of_mem_erase ha, difference_mem_ideal_pow hc a⟩
  rw [← e] at mab_100
  obtain ⟨c, hc⟩ := ((X.degree_bound_congruent_up_to_unit _).trans mab_100).trans (X.degree_bound_congruent_up_to_unit _).symm
  exact ⟨c, hc.mono fun D hD => by rw [comparison_transform_weighted_pairs, comparison_transform_weighted_pairs]; exact hD D⟩

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
