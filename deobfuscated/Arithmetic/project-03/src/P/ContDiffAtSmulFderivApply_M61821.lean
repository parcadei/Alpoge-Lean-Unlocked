module

public import P.ExistsBoundedDegreeMap_M99968
public import P.ExistsIntegralCommutatorExpansion_M72738
import P.TendstoOfFlatValuationTransfer_M80329

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) {ι : Type}

abbrev automorphic_subspace (p m : ℕ) [Fact p.Prime] (ι : Type) := (ι → padic_matrix_set_transform p) →₀ weighted_polynomial_submodule_of_lattice_pairs p m
def exists_local_analytic_test (𝔴 : prime_power_coordinate_family p m ι) : automorphic_subspace p m ι := (𝔴.map fun l => Finsupp.single l.2 l.1).sum
def det_scaled_evaluations_eq_smul (x : automorphic_subspace p m ι) : prime_power_coordinate_family p m ι := x.support.toList.map fun t => (x t, t)
def cont_diff_at_smul_fderiv_apply (χ : ideal_measure_space (ι → padic_matrix_set_transform p)) (w : weighted_polynomial_submodule_of_lattice_pairs p m) : automorphic_subspace p m ι := χ.coeff.mapRange (· • w) (zero_smul _ _)
theorem local_test_linear_coeff_vector (x : automorphic_subspace p m ι) : exists_local_analytic_test (det_scaled_evaluations_eq_smul x) = x := by
  rw [exists_local_analytic_test, det_scaled_evaluations_eq_smul, List.map_map]
  exact (Finset.sum_map_toList _ _).trans (Finsupp.sum_single x)
theorem analytic_test_append (𝔴 h_arg_14494 : prime_power_coordinate_family p m ι) : exists_local_analytic_test (𝔴 ++ h_arg_14494) = exists_local_analytic_test 𝔴 + exists_local_analytic_test h_arg_14494 := by simp [exists_local_analytic_test]
theorem jacobian_criterion_add (χ χ' : ideal_measure_space (ι → padic_matrix_set_transform p)) (w : weighted_polynomial_submodule_of_lattice_pairs p m) : cont_diff_at_smul_fderiv_apply (χ + χ') w = cont_diff_at_smul_fderiv_apply χ w + cont_diff_at_smul_fderiv_apply χ' w := by
  ext1 t
  simp [cont_diff_at_smul_fderiv_apply, add_smul]
theorem coordinate_jacobian_neg (χ : ideal_measure_space (ι → padic_matrix_set_transform p)) (w : weighted_polynomial_submodule_of_lattice_pairs p m) : cont_diff_at_smul_fderiv_apply (-χ) w = -cont_diff_at_smul_fderiv_apply χ w := by
  ext1 t
  simp [cont_diff_at_smul_fderiv_apply]
theorem jacobian_criterion_of_coordinate_powers_zero_left (w : weighted_polynomial_submodule_of_lattice_pairs p m) : cont_diff_at_smul_fderiv_apply (0 : ideal_measure_space (ι → padic_matrix_set_transform p)) w = 0 := by simp [cont_diff_at_smul_fderiv_apply]
theorem commutator_expansion_zsmul (z : ℤ) (t : ι → padic_matrix_set_transform p) (w : weighted_polynomial_submodule_of_lattice_pairs p m) : cont_diff_at_smul_fderiv_apply (z • exists_integral_commutator_expansion t) w = Finsupp.single t (z • w) := by
  simp [cont_diff_at_smul_fderiv_apply, exists_integral_commutator_expansion]
theorem finsupp_of_cons (l : weighted_polynomial_submodule_of_lattice_pairs p m × (ι → padic_matrix_set_transform p)) (𝔴 : prime_power_coordinate_family p m ι) : exists_local_analytic_test (l :: 𝔴) = Finsupp.single l.2 l.1 + exists_local_analytic_test 𝔴 := by
  simp [exists_local_analytic_test]
theorem jacobian_coordinate_eq_coeff_smul (χ : ideal_measure_space (ι → padic_matrix_set_transform p)) (w : weighted_polynomial_submodule_of_lattice_pairs p m) (t : ι → padic_matrix_set_transform p) : cont_diff_at_smul_fderiv_apply χ w t = χ.coeff t • w := rfl
theorem jacobian_expansion_eq_map_domain (s : ι → padic_matrix_set_transform p) (χ : ideal_measure_space (ι → padic_matrix_set_transform p)) (w : weighted_polynomial_submodule_of_lattice_pairs p m) :
    cont_diff_at_smul_fderiv_apply (exists_integral_commutator_expansion s * χ) w = (cont_diff_at_smul_fderiv_apply χ w).mapDomain (s * ·) := by
  induction χ using MonoidAlgebra.induction_linear with
  | zero => simp [jacobian_criterion_of_coordinate_powers_zero_left]
  | add χ χ' h h' => rw [mul_add, jacobian_criterion_add, jacobian_criterion_add, Finsupp.mapDomain_add, h, h']
  | single t z => simp [cont_diff_at_smul_fderiv_apply, exists_integral_commutator_expansion, MonoidAlgebra.single_mul_single]
theorem fst_eq_eval_of_mem_graph {x : automorphic_subspace p m ι} {l : weighted_polynomial_submodule_of_lattice_pairs p m × (ι → padic_matrix_set_transform p)} (h : l ∈ det_scaled_evaluations_eq_smul x) : l.1 = x l.2 := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 h
  rfl
theorem translated_automorphic_evaluation_zero {a b : ℕ} (hab : a ≠ b) (χ : ideal_measure_space (ι → padic_matrix_set_transform p)) {y : automorphic_subspace p m ι} (hy : ∀ t, y t a = 0)
    (t : ι → padic_matrix_set_transform p) : (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations b) + y : automorphic_subspace p m ι) t a = 0 := by
  rw [Finsupp.add_apply, Finsupp.add_apply, hy, jacobian_coordinate_eq_coeff_smul, Finsupp.smul_apply, Finsupp.single_eq_of_ne hab,
    _root_.smul_zero, add_zero]
private theorem scaled_test_eq_map_domain (s : ι → padic_matrix_set_transform p) (𝔴 : prime_power_coordinate_family p m ι) :
    exists_local_analytic_test (𝔴.map fun l => (l.1, s * l.2)) = (exists_local_analytic_test 𝔴).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [exists_local_analytic_test]
  | cons l 𝔴 ih => rw [List.map_cons, finsupp_of_cons, finsupp_of_cons, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
private def operator_relations_of_anticommutation (a b : ℕ) : automorphic_subspace p m ι →+ automorphic_subspace p m ι :=
  Finsupp.mapRange.addMonoidHom
    ((Finsupp.lapply (R := ZMod (p ^ (m + 1))) a).smulRight (lie_preservation_equations b : weighted_polynomial_submodule_of_lattice_pairs p m)).toAddMonoidHom
private theorem lie_relation_eq_coordinate_smul (a b : ℕ) (x : automorphic_subspace p m ι) (t : ι → padic_matrix_set_transform p) : operator_relations_of_anticommutation a b x t = x t a • lie_preservation_equations b := rfl
private theorem scaled_lie_relation_eq_map_domain (a b : ℕ) (s : ι → padic_matrix_set_transform p) (𝔴 : prime_power_coordinate_family p m ι) :
    exists_local_analytic_test (𝔴.flatMap fun l => [l, (l.1 a • lie_preservation_equations b, s * l.2)]) = exists_local_analytic_test 𝔴 + (operator_relations_of_anticommutation a b (exists_local_analytic_test 𝔴)).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [exists_local_analytic_test]
  | cons l 𝔴 ih =>
    have h : operator_relations_of_anticommutation a b (Finsupp.single l.2 l.1 : automorphic_subspace p m ι) = Finsupp.single l.2 (l.1 a • lie_preservation_equations b) :=
      Finsupp.mapRange_single (hf := map_zero _)
    rw [List.flatMap_cons, analytic_test_append, ih, finsupp_of_cons, finsupp_of_cons, finsupp_of_cons, map_add, h, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, show exists_local_analytic_test ([] : prime_power_coordinate_family p m ι) = 0 from rfl]
    abel

namespace EquivariantPrimeFamily
private theorem degree_comparison_erase_cons (x : automorphic_subspace p m ι) (t : ι → padic_matrix_set_transform p) :
    con_103 p (X.bounded_comparison_of_total_degree (det_scaled_evaluations_eq_smul x)) (X.bounded_comparison_of_total_degree ((x t, t) :: det_scaled_evaluations_eq_smul (x.erase t))) := by
  classical
  by_cases ht : x t = 0
  · refine con_103.ideal_morphism_transport fun D i => ?_
    rw [degree_comparison_cons, ht, recursive_weight_zero, one_smul, Finsupp.erase_of_notMem_support (by simpa using ht)]
  · have h : det_scaled_evaluations_eq_smul (x.erase t) = (x.support.erase t).toList.map fun s => (x s, s) := by
      rw [det_scaled_evaluations_eq_smul, Finsupp.support_erase]
      refine List.map_congr_left fun s hs => ?_
      rw [Finsupp.erase_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hs))]
    rw [h, det_scaled_evaluations_eq_smul]
    refine X.total_degree_comparison_bound (List.Perm.map (fun s => (x s, s)) (l₂ := t :: (x.support.erase t).toList) ?_)
    have h' := Finset.toList_insert (Finset.notMem_erase t x.support)
    rwa [Finset.insert_erase (Finsupp.mem_support_iff.2 ht)] at h'
private theorem comparison_of_linear_coefficients (𝔴 : prime_power_coordinate_family p m ι) : con_103 p (X.bounded_comparison_of_total_degree 𝔴) (X.bounded_comparison_of_total_degree (det_scaled_evaluations_eq_smul (exists_local_analytic_test 𝔴))) := by
  induction 𝔴 with
  | nil => exact con_103.ideal_morphism_transport fun D i => by simp [exists_local_analytic_test, det_scaled_evaluations_eq_smul]
  | cons l 𝔴 ih =>
    have h := (ih.trans (X.degree_comparison_erase_cons (exists_local_analytic_test 𝔴) l.2)).smul fun D i => X.recursive_weight_bound 0 l.1 D (l.2 i)
    refine ((con_103.ideal_morphism_transport fun D i => X.degree_comparison_cons l 𝔴 D i).trans h).trans
      ((con_103.ideal_morphism_transport fun D i => ?_).trans (X.degree_comparison_erase_cons (exists_local_analytic_test (l :: 𝔴)) l.2).symm)
    rw [finsupp_of_cons, degree_comparison_cons, degree_comparison_cons, Finsupp.erase_add, Finsupp.erase_single, zero_add, Finsupp.add_apply,
      Finsupp.single_eq_same, recursive_weight_add, mul_smul]
theorem comparison_trans_1 {𝔴 h_arg_14494 : prime_power_coordinate_family p m ι} (h : exists_local_analytic_test 𝔴 = exists_local_analytic_test h_arg_14494) : con_103 p (X.bounded_comparison_of_total_degree 𝔴) (X.bounded_comparison_of_total_degree h_arg_14494) :=
  (X.comparison_of_linear_coefficients 𝔴).trans (h ▸ (X.comparison_of_linear_coefficients h_arg_14494).symm)
def exists_uniform_factorial_threshold (x : automorphic_subspace p m ι) : ℕ → ι → lattice_automorphism_subgroup (Ω.Sub Unit) := X.invariant_eq_prod_one_sub_sq (det_scaled_evaluations_eq_smul x)
def base_bound_of_witness (x : automorphic_subspace p m ι) : ℕ → ι → Ω.F := X.bounded_comparison_of_total_degree (det_scaled_evaluations_eq_smul x)
theorem degree_bound_congruent_up_to_unit (𝔴 : prime_power_coordinate_family p m ι) : con_103 p (X.bounded_comparison_of_total_degree 𝔴) (X.base_bound_of_witness (exists_local_analytic_test 𝔴)) := X.comparison_trans_1 (local_test_linear_coeff_vector _).symm
theorem base_bound_zero (D : ℕ) (i : ι) : X.base_bound_of_witness (0 : automorphic_subspace p m ι) D i = X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) := by
  simp [base_bound_of_witness, det_scaled_evaluations_eq_smul, coordinate_chart_zero]
theorem weighted_translation_comparison (𝔴 : prime_power_coordinate_family p m ι) (x : automorphic_subspace p m ι) : con_103 p (fun D i => X.invariant_eq_prod_one_sub_sq 𝔴 D i • X.base_bound_of_witness x D i) (X.base_bound_of_witness (exists_local_analytic_test 𝔴 + x)) :=
  (con_103.ideal_morphism_transport fun D i => (X.comparison_mul_eq_smul 𝔴 (det_scaled_evaluations_eq_smul x) D i).symm).trans (X.comparison_trans_1 (by rw [analytic_test_append, local_test_linear_coeff_vector, local_test_linear_coeff_vector]))
theorem witness_congruent_of_add (x y : automorphic_subspace p m ι) : con_103 p (fun D i => X.exists_uniform_factorial_threshold x D i • X.base_bound_of_witness y D i) (X.base_bound_of_witness (x + y)) := by
  simpa only [local_test_linear_coeff_vector, exists_uniform_factorial_threshold] using X.weighted_translation_comparison (det_scaled_evaluations_eq_smul x) y
theorem factorial_action_fixes_hyperplane_subspace (x : automorphic_subspace p m ι) (D : ℕ) (i : ι) {N : WeightedIrreducibilityBounds p m} (h : weighted_bound_condition N) (hN : N ≤ hyp 1 0) :
    X.exists_uniform_factorial_threshold x D i • X.ζ N = X.ζ N := by
  rw [exists_uniform_factorial_threshold]
  induction det_scaled_evaluations_eq_smul x with
  | nil => exact one_smul _ _
  | cons l 𝔴 ih => rw [invariant_product_cons, mul_smul, ih, X.weight_action_fixes_zeta 0 _ D _ h hN]
theorem single_witness_congruent_up_to_unit (w : weighted_polynomial_submodule_of_lattice_pairs p m) : con_103 p (X.base_bound_of_witness (Finsupp.single (1 : ι → padic_matrix_set_transform p) w)) fun _ _ => (X.arithmetic_function_family_of_intertwining w).up := by
  have h : exists_local_analytic_test [(w, (1 : ι → padic_matrix_set_transform p))] = Finsupp.single 1 w := by simp [exists_local_analytic_test]
  refine (h ▸ (X.degree_bound_congruent_up_to_unit [(w, 1)]).symm).trans (con_103.ideal_morphism_transport fun D i => ?_)
  have h1 : Units.mk0 (1 : padic_matrix_set_transform p) one_ne_zero = 1 := Units.ext rfl
  rw [degree_comparison_cons, coordinate_chart_zero]
  change X.recursive_weight_bound 0 w D 1 • _ = _
  rw [recursive_weight_bound, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.smul_zeta_eq _ (linearized_chart_bound_1 _), linearized_chart_equivariant, transvection_apply_1, Finsupp.single_eq_same, one_smul]
  rfl
theorem base_witness_defined_over {𝒩 : Set (WeightedIrreducibilityBounds p m)} {W : WeightedIrreducibilityBounds p m} (hW : ∀ u ∈ W, map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + u.erase 0) ∈ 𝒩) (hH : hyp 1 0 ∈ 𝒩)
    {x : automorphic_subspace p m ι} (h : ∀ t, x t ∈ W) (D : ℕ) (i : ι) : X.Over 𝒩 (X.base_bound_of_witness x D i) := by
  refine X.word_bound_defined_over hW hH D fun l hl => ?_
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  exact fst_eq_eval_of_mem_graph hl' ▸ h l'.2

variable {a b : ℕ} (ha : a ≠ 0) (χ : ideal_measure_space (ι → padic_matrix_set_transform p)) {y : automorphic_subspace p m ι} (hy : ∀ t, y t a = 0)
include ha hy
theorem commutator_translation_identity (r : ι → (padic_matrix_set_transform p)ˣ) : con_103 p (fun D i => unit_action_hom ((X.padic_value_prime_zpow a).tor p D (r i)) • X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a) + y) D i)
    (X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply (exists_integral_commutator_expansion (fun i => (r i : padic_matrix_set_transform p)) * χ) (lie_preservation_equations a) + y)) := by
  have c₁ : ∀ D i, realizes_level_measure (X.sq_box_card_le_pow (Finsupp.single 0 1 + Finsupp.single a 1)) (X.exists_uniform_factorial_threshold (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a)) D i) :=
    X.invariant_realizes_level_measure fun x hx l _ hl => by
      obtain rfl : l = a := by
        by_contra h
        exact hl (by rw [fst_eq_eval_of_mem_graph hx, jacobian_coordinate_eq_coeff_smul, Finsupp.smul_apply, Finsupp.single_eq_of_ne h, _root_.smul_zero])
      simp [ha, ha.symm]
  have c₂ : ∀ D i, realizes_level_measure (X.padic_value_prime_zpow a) (X.exists_uniform_factorial_threshold y D i) := X.invariant_realizes_level_measure fun x hx l _ hl => by
    have h : l ≠ a := fun h => hl (by rw [fst_eq_eval_of_mem_graph hx, h, hy])
    rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne ha.symm]
  have y₀ : signed_level_condition (X.padic_value_prime_zpow 0) p (X.base_bound_of_witness y) := X.padic_bounded_level _
  have h_loc_134 : signed_level_condition (X.padic_value_prime_zpow a) p (X.base_bound_of_witness y) :=
    (signed_level_condition.prime_condition_of_weighted_matrix fun _ _ => X.weighted_matrix_condition_of_integer_weight (linearized_chart_bound_1 (lie_preservation_equations 0)) (linearized_chart_lie_equations _ 0)).signed_level_condition_smul c₂
  have fix : ∀ D i, unit_action_hom ((X.padic_value_prime_zpow a).tor p D (r i)) • X.base_bound_of_witness y D i = X.base_bound_of_witness y D i := fun D i => by
    rw [base_bound_of_witness, eval_eq_sum_support_1, ← mul_smul, ← exists_uniform_factorial_threshold, ← (c₂ D i).unit_action_torus_commute, mul_smul, padic_value_prime_zpow, linearized_chart_action_eq]
  have q₀ := (X.padic_bounded_level (det_scaled_evaluations_eq_smul (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a) + y))).congruent_up_to_unit_transfer (X.witness_congruent_of_add _ y).symm
  have h_loc_7678 := signed_level_condition_add ((signed_level_condition_add y₀ h_loc_134).signed_level_condition_smul c₁) (signed_level_condition_neg_index q₀)
  rw [add_neg_cancel_comm] at h_loc_7678
  have s₁ := ((torsion_unit_action_mul q₀ h_loc_7678 r).smul fun D i => unit_action_hom ((X.padic_value_prime_zpow 0).tor p D (r i))⁻¹).symm
  have s₂ := (torsion_unit_action_mul y₀ h_loc_134 r).smul fun D i => unit_action_hom ((X.padic_value_prime_zpow 0).tor p D (r i))⁻¹ * X.exists_uniform_factorial_threshold (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a)) D i
  have s₃ := X.weighted_translation_comparison ((det_scaled_evaluations_eq_smul (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a))).map fun x => (x.1, (fun i => (r i : padic_matrix_set_transform p)) * x.2)) y
  rw [scaled_test_eq_map_domain, local_test_linear_coeff_vector, ← jacobian_expansion_eq_map_domain] at s₃
  refine ((X.witness_congruent_of_add _ y).symm.smul _).trans (((con_103.ideal_morphism_transport fun D i => ?_).trans s₁).trans
    (((con_103.ideal_morphism_transport fun D i => ?_).trans s₂).trans ((con_103.ideal_morphism_transport fun D i => ?_).trans s₃)))
  · rw [map_mul, mul_smul, map_inv]
    exact (inv_smul_smul _ _).symm
  · rw [mul_smul, ← mul_smul _ (X.exists_uniform_factorial_threshold _ D i), ← (c₁ D i).unit_action_torus_commute, mul_smul]
  · rw [map_mul, mul_smul (unit_action_hom _) (unit_action_hom _), ← X.word_scalar_transform, mul_smul _ (unit_action_hom _)]
    exact congrArg _ (congrArg _ (fix D i))
theorem recursive_weight_congruence (hb : b ≠ 0) (hab : a ≠ b) (s : ι → padic_matrix_set_transform p) :
    con_103 p (fun D i => X.recursive_weight_bound a (lie_preservation_equations b) D (s i) • X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a) + y) D i)
      (X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a) + (cont_diff_at_smul_fderiv_apply (exists_integral_commutator_expansion s * χ) (lie_preservation_equations b) + y))) := by
  classical
  let r : ι → (padic_matrix_set_transform p)ˣ := fun i => if h : s i = 0 then 1 else Units.mk0 _ h
  let ε : ι → padic_matrix_set_transform p := fun i => if s i = 0 then 0 else 1
  let g : ι → lattice_automorphism_subgroup (Ω.Sub Unit) := fun i => if s i = 0 then 1 else X.a (update_index_pair a (lie_preservation_equations b))
  have hs : exists_integral_commutator_expansion ε * exists_integral_commutator_expansion (fun i => (r i : padic_matrix_set_transform p)) = exists_integral_commutator_expansion s := by
    rw [exists_integral_commutator_expansion, exists_integral_commutator_expansion, MonoidAlgebra.single_mul_single, one_mul, exists_integral_commutator_expansion]
    congr 1
    funext i
    by_cases h : s i = 0 <;> simp [ε, r, h]
  have hγ : ∀ D i, X.recursive_weight_bound a (lie_preservation_equations b) D (s i) =
      (unit_action_hom ((X.padic_value_prime_zpow a).tor p D (r i)))⁻¹ * g i * unit_action_hom ((X.padic_value_prime_zpow a).tor p D (r i)) := fun D i => by
    by_cases h : s i = 0 <;> simp [recursive_weight_bound, r, g, h]
  have hy' := translated_automorphic_evaluation_zero hab (exists_integral_commutator_expansion s * χ) hy
  set χ' := exists_integral_commutator_expansion (fun i => (r i : padic_matrix_set_transform p)) * χ with hχ'
  have hc : operator_relations_of_anticommutation a b (cont_diff_at_smul_fderiv_apply χ' (lie_preservation_equations a) + y) = cont_diff_at_smul_fderiv_apply χ' (lie_preservation_equations b) := by
    ext1 t
    rw [lie_relation_eq_coordinate_smul, Finsupp.add_apply, Finsupp.add_apply, hy, add_zero, jacobian_coordinate_eq_coeff_smul, jacobian_coordinate_eq_coeff_smul, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_assoc, one_smul]
  have s₁ := (X.commutator_translation_identity ha χ hy r).smul fun _ i => g i
  have s₂ := X.degree_bound_congruent_up_to_unit ((det_scaled_evaluations_eq_smul (cont_diff_at_smul_fderiv_apply χ' (lie_preservation_equations a) + y)).flatMap fun l => [l, (l.1 a • lie_preservation_equations b, ε * l.2)])
  rw [scaled_lie_relation_eq_map_domain, local_test_linear_coeff_vector, hc, ← jacobian_expansion_eq_map_domain, hχ', ← mul_assoc, hs, add_assoc, add_comm y] at s₂
  have s₃ := (s₁.trans ((con_103.ideal_morphism_transport fun D i => X.word_expansion_eq_flat_map ha hb hab s _ D i).trans s₂)).trans (X.commutator_translation_identity ha χ hy' r).symm
  refine (con_103.ideal_morphism_transport fun D i => ?_).trans ((s₃.smul fun D i => (unit_action_hom ((X.padic_value_prime_zpow a).tor p D (r i)))⁻¹).trans
    (con_103.ideal_morphism_transport fun D i => inv_smul_smul _ _))
  rw [hγ, mul_smul, mul_smul]
theorem neg_recursive_weight_congruence (hb : b ≠ 0) (hab : a ≠ b) (s : ι → padic_matrix_set_transform p) :
    con_103 p (fun D i => (X.recursive_weight_bound a (lie_preservation_equations b) D (s i))⁻¹ • X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a) + y) D i)
      (X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a) + (cont_diff_at_smul_fderiv_apply (-(exists_integral_commutator_expansion s * χ)) (lie_preservation_equations b) + y))) := by
  have hy' := translated_automorphic_evaluation_zero hab (-(exists_integral_commutator_expansion s * χ)) hy
  have h := X.recursive_weight_congruence ha χ hy' hb hab s
  rw [coordinate_jacobian_neg, add_neg_cancel_left, ← coordinate_jacobian_neg] at h
  exact (h.smul fun D i => (X.recursive_weight_bound a (lie_preservation_equations b) D (s i))⁻¹).symm.trans (con_103.ideal_morphism_transport fun D i => inv_smul_smul _ _)
end EquivariantPrimeFamily

end Ari_102.Pri_101
