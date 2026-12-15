module

public import P.ExistsBoundedDegreeMap_M99968
public import P.ExistsIntegralCommutatorExpansion_M72738
import P.TendstoOfFlatValuationTransfer_M80329
import P.TendstoOfFlatValuationTransfer_M22993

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
  simp only [exists_local_analytic_test, det_scaled_evaluations_eq_smul, List.map_map, Function.comp_def, Finset.sum_map_toList]
  exact Finsupp.sum_single x
theorem analytic_test_append (𝔴 h_arg_14494 : prime_power_coordinate_family p m ι) : exists_local_analytic_test (𝔴 ++ h_arg_14494) = exists_local_analytic_test 𝔴 + exists_local_analytic_test h_arg_14494 := by simp [exists_local_analytic_test]
theorem jacobian_criterion_add (χ χ' : ideal_measure_space (ι → padic_matrix_set_transform p)) (w : weighted_polynomial_submodule_of_lattice_pairs p m) : cont_diff_at_smul_fderiv_apply (χ + χ') w = cont_diff_at_smul_fderiv_apply χ w + cont_diff_at_smul_fderiv_apply χ' w := by
  ext; simp [cont_diff_at_smul_fderiv_apply, add_smul]
theorem coordinate_jacobian_neg (χ : ideal_measure_space (ι → padic_matrix_set_transform p)) (w : weighted_polynomial_submodule_of_lattice_pairs p m) : cont_diff_at_smul_fderiv_apply (-χ) w = -cont_diff_at_smul_fderiv_apply χ w := by
  ext; simp [cont_diff_at_smul_fderiv_apply, neg_smul]
theorem jacobian_criterion_of_coordinate_powers_zero_left (w : weighted_polynomial_submodule_of_lattice_pairs p m) : cont_diff_at_smul_fderiv_apply (0 : ideal_measure_space (ι → padic_matrix_set_transform p)) w = 0 := by simp [cont_diff_at_smul_fderiv_apply]
theorem commutator_expansion_zsmul (z : ℤ) (t : ι → padic_matrix_set_transform p) (w : weighted_polynomial_submodule_of_lattice_pairs p m) :
    cont_diff_at_smul_fderiv_apply (z • exists_integral_commutator_expansion t) w = Finsupp.single t (z • w) := by
  ext u; by_cases h : t = u <;> simp [cont_diff_at_smul_fderiv_apply, exists_integral_commutator_expansion, Finsupp.single_apply, h]
theorem finsupp_of_cons (l : weighted_polynomial_submodule_of_lattice_pairs p m × (ι → padic_matrix_set_transform p)) (𝔴 : prime_power_coordinate_family p m ι) :
    exists_local_analytic_test (l :: 𝔴) = Finsupp.single l.2 l.1 + exists_local_analytic_test 𝔴 := by simp [exists_local_analytic_test]
theorem jacobian_coordinate_eq_coeff_smul (χ : ideal_measure_space (ι → padic_matrix_set_transform p)) (w : weighted_polynomial_submodule_of_lattice_pairs p m) (t : ι → padic_matrix_set_transform p) :
    cont_diff_at_smul_fderiv_apply χ w t = χ.coeff t • w := rfl
theorem jacobian_expansion_eq_map_domain (s : ι → padic_matrix_set_transform p) (χ : ideal_measure_space (ι → padic_matrix_set_transform p)) (w : weighted_polynomial_submodule_of_lattice_pairs p m) :
    cont_diff_at_smul_fderiv_apply (exists_integral_commutator_expansion s * χ) w = (cont_diff_at_smul_fderiv_apply χ w).mapDomain (s * ·) := by
  induction χ using MonoidAlgebra.induction_linear with
  | zero => simp [cont_diff_at_smul_fderiv_apply]
  | add f g hf hg => rw [mul_add, jacobian_criterion_add, jacobian_criterion_add, hf, hg, Finsupp.mapDomain_add]
  | single c z => simp [cont_diff_at_smul_fderiv_apply, exists_integral_commutator_expansion, MonoidAlgebra.single_mul_single, Finsupp.mapDomain_single]
theorem fst_eq_eval_of_mem_graph {x : automorphic_subspace p m ι} {l : weighted_polynomial_submodule_of_lattice_pairs p m × (ι → padic_matrix_set_transform p)} (h : l ∈ det_scaled_evaluations_eq_smul x) : l.1 = x l.2 := by
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 h
  rfl
theorem translated_automorphic_evaluation_zero {a b : ℕ} (hab : a ≠ b) (χ : ideal_measure_space (ι → padic_matrix_set_transform p)) {y : automorphic_subspace p m ι}
    (hy : ∀ t, y t a = 0)
        (t : ι → padic_matrix_set_transform p) : (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations b) + y : automorphic_subspace p m ι) t a = 0 := by
  simp [jacobian_coordinate_eq_coeff_smul, hy, Finsupp.single_eq_of_ne hab]
private theorem scaled_test_eq_map_domain (s : ι → padic_matrix_set_transform p) (𝔴 : prime_power_coordinate_family p m ι) :
    exists_local_analytic_test (𝔴.map fun l => (l.1, s * l.2)) = (exists_local_analytic_test 𝔴).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [exists_local_analytic_test]
  | cons l 𝔴 ih =>
    rw [List.map_cons, finsupp_of_cons, finsupp_of_cons, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
private def operator_relations_of_anticommutation (a b : ℕ) : automorphic_subspace p m ι →+ automorphic_subspace p m ι :=
  Finsupp.mapRange.addMonoidHom
    ((Finsupp.lapply (R := ZMod (p ^ (m + 1))) a).smulRight (lie_preservation_equations b : weighted_polynomial_submodule_of_lattice_pairs p m)).toAddMonoidHom
private theorem lie_relation_eq_coordinate_smul (a b : ℕ) (x : automorphic_subspace p m ι) (t : ι → padic_matrix_set_transform p) :
    operator_relations_of_anticommutation a b x t = x t a • lie_preservation_equations b := rfl
private theorem scaled_lie_relation_eq_map_domain (a b : ℕ) (s : ι → padic_matrix_set_transform p) (𝔴 : prime_power_coordinate_family p m ι) :
    exists_local_analytic_test (𝔴.flatMap fun l => [l, (l.1 a • lie_preservation_equations b, s * l.2)]) =
      exists_local_analytic_test 𝔴 + (operator_relations_of_anticommutation a b (exists_local_analytic_test 𝔴)).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [exists_local_analytic_test]
  | cons l 𝔴 ih =>
    rw [List.flatMap_cons, analytic_test_append, ih, finsupp_of_cons, finsupp_of_cons, finsupp_of_cons, map_add, Finsupp.mapDomain_add]
    simp [exists_local_analytic_test, operator_relations_of_anticommutation, Finsupp.mapDomain_single]
    abel

namespace EquivariantPrimeFamily
private theorem degree_comparison_erase_cons (x : automorphic_subspace p m ι) (t : ι → padic_matrix_set_transform p) :
    con_103 p (X.bounded_comparison_of_total_degree (det_scaled_evaluations_eq_smul x)) (X.bounded_comparison_of_total_degree ((x t, t) :: det_scaled_evaluations_eq_smul (x.erase t))) := by
  classical
  by_cases ht : x t = 0
  · exact con_103.ideal_morphism_transport fun D i => by
      rw [degree_comparison_cons, ht, recursive_weight_zero, one_smul, Finsupp.erase_of_notMem_support (by simp [ht])]
  have e : det_scaled_evaluations_eq_smul (x.erase t) = (x.support.erase t).toList.map fun u => (x u, u) := by
    rw [det_scaled_evaluations_eq_smul, Finsupp.support_erase]
    exact List.map_congr_left fun u hu =>
      by rw [Finsupp.erase_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hu))]
  refine X.total_degree_comparison_bound ?_
  rw [e, det_scaled_evaluations_eq_smul]
  conv_lhs => rw [← Finset.insert_erase (Finsupp.mem_support_iff.2 ht)]
  exact (Finset.toList_insert (Finset.notMem_erase t _)).map _
def exists_uniform_factorial_threshold (x : automorphic_subspace p m ι) : ℕ → ι → lattice_automorphism_subgroup (Ω.Sub Unit) := X.invariant_eq_prod_one_sub_sq (det_scaled_evaluations_eq_smul x)
def base_bound_of_witness (x : automorphic_subspace p m ι) : ℕ → ι → Ω.F := X.bounded_comparison_of_total_degree (det_scaled_evaluations_eq_smul x)
theorem degree_bound_congruent_up_to_unit (𝔴 : prime_power_coordinate_family p m ι) : con_103 p (X.bounded_comparison_of_total_degree 𝔴) (X.base_bound_of_witness (exists_local_analytic_test 𝔴)) := by
  induction 𝔴 with
  | nil => exact con_103.ideal_morphism_transport fun D i => by simp [base_bound_of_witness, exists_local_analytic_test, det_scaled_evaluations_eq_smul]
  | cons l 𝔴 ih =>
    obtain ⟨w, t⟩ := l
    simp only [finsupp_of_cons]
    refine (con_103.ideal_morphism_transport fun D i => X.degree_comparison_cons _ _ D i).trans <|
      (ih.smul fun D i => X.recursive_weight_bound 0 w D (t i)).trans <|
      ((X.degree_comparison_erase_cons _ t).smul fun D i => X.recursive_weight_bound 0 w D (t i)).trans <|
      (con_103.ideal_morphism_transport fun D i => ?_).trans (X.degree_comparison_erase_cons _ t).symm
    simp [degree_comparison_cons, ← mul_smul, ← recursive_weight_add, Finsupp.erase_add]
theorem base_bound_zero (D : ℕ) (i : ι) : X.base_bound_of_witness (0 : automorphic_subspace p m ι) D i = X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) := by
  simp [base_bound_of_witness, det_scaled_evaluations_eq_smul, coordinate_chart_zero]
theorem weighted_translation_comparison (𝔴 : prime_power_coordinate_family p m ι) (x : automorphic_subspace p m ι) :
    con_103 p (fun D i => X.invariant_eq_prod_one_sub_sq 𝔴 D i • X.base_bound_of_witness x D i) (X.base_bound_of_witness (exists_local_analytic_test 𝔴 + x)) := by
  have h := X.degree_bound_congruent_up_to_unit (𝔴 ++ det_scaled_evaluations_eq_smul x)
  rw [analytic_test_append, local_test_linear_coeff_vector] at h
  exact (con_103.ideal_morphism_transport fun D i => (X.comparison_mul_eq_smul 𝔴 (det_scaled_evaluations_eq_smul x) D i).symm).trans h
theorem witness_congruent_of_add (x y : automorphic_subspace p m ι) : con_103 p (fun D i => X.exists_uniform_factorial_threshold x D i • X.base_bound_of_witness y D i) (X.base_bound_of_witness (x + y)) := by
  have h := X.weighted_translation_comparison (det_scaled_evaluations_eq_smul x) y
  rw [local_test_linear_coeff_vector] at h
  exact h
theorem factorial_action_fixes_hyperplane_subspace (x : automorphic_subspace p m ι) (D : ℕ) (i : ι) {N : WeightedIrreducibilityBounds p m} (h : weighted_bound_condition N) (hN : N ≤ hyp 1 0) :
    X.exists_uniform_factorial_threshold x D i • X.ζ N = X.ζ N := by
  simp only [exists_uniform_factorial_threshold, invariant_eq_prod_one_sub_sq, exists_simultaneous_valuation_decomposition]
  generalize (det_scaled_evaluations_eq_smul x).at i = w
  induction w with
  | nil => exact one_smul _ _
  | cons l w ih => rw [List.map_cons, List.prod_cons, mul_smul, ih, X.weight_action_fixes_zeta 0 _ D _ h hN]
theorem single_witness_congruent_up_to_unit (w : weighted_polynomial_submodule_of_lattice_pairs p m) :
    con_103 p (X.base_bound_of_witness (Finsupp.single (1 : ι → padic_matrix_set_transform p) w)) fun _ _ => (X.arithmetic_function_family_of_intertwining w).up := by
  have h := (X.degree_bound_congruent_up_to_unit [(w, (1 : ι → padic_matrix_set_transform p))]).symm
  rw [show exists_local_analytic_test [(w, (1 : ι → padic_matrix_set_transform p))] = Finsupp.single 1 w by simp [exists_local_analytic_test]] at h
  refine h.trans (con_103.ideal_morphism_transport fun D i => ?_)
  simp [degree_comparison_cons, coordinate_chart_zero, recursive_weight_bound, transport_chart_eq]
theorem base_witness_defined_over {𝒩 : Set (WeightedIrreducibilityBounds p m)} {W : WeightedIrreducibilityBounds p m} (hW : ∀ u ∈ W, map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩)
       {x : automorphic_subspace p m ι} (h : ∀ t, x t ∈ W) (D : ℕ) (i : ι) : X.Over 𝒩 (X.base_bound_of_witness x D i) := by
  show X.Over 𝒩 (X.exists_uniform_valuation_bound_of_is_algebraic D ((det_scaled_evaluations_eq_smul x).at i))
  refine X.word_bound_defined_over hW hH D fun l hl => ?_
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  rw [fst_eq_eval_of_mem_graph hl']
  exact h _

variable {a b : ℕ} (ha : a ≠ 0) (χ : ideal_measure_space (ι → padic_matrix_set_transform p)) {y : automorphic_subspace p m ι} (hy : ∀ t, y t a = 0)
include ha hy
theorem commutator_translation_identity (r : ι → (padic_matrix_set_transform p)ˣ) :
    con_103 p (fun D i => unit_action_hom ((X.padic_value_prime_zpow a).tor p D (r i)) • X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a) + y) D i)
    (X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply (exists_integral_commutator_expansion (fun i => (r i : padic_matrix_set_transform p)) * χ) (lie_preservation_equations a) + y)) := by
  have c₁ : ∀ D i, realizes_level_measure (X.sq_box_card_le_pow (Finsupp.single 0 1 + Finsupp.single a 1)) (X.exists_uniform_factorial_threshold (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a)) D i) :=
    X.invariant_realizes_level_measure fun z hz l hl h => by
      rw [fst_eq_eval_of_mem_graph hz, jacobian_coordinate_eq_coeff_smul] at h
      obtain rfl : l = a := by
        by_contra e
        exact h (by simp [Finsupp.single_eq_of_ne e])
      simp [Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne ha.symm]
  have c₂ : ∀ D i, realizes_level_measure (X.sq_box_card_le_pow (Finsupp.single a 1)) (X.exists_uniform_factorial_threshold y D i) :=
    X.invariant_realizes_level_measure fun z hz l hl h => by
      rw [fst_eq_eval_of_mem_graph hz] at h
      rw [Finsupp.single_eq_of_ne fun (e : l = a) => h (e ▸ hy _), Finsupp.single_eq_of_ne ha.symm]
  have h_ne_zero_346 : signed_level_condition (X.padic_value_prime_zpow 0) p (X.base_bound_of_witness y) := X.padic_bounded_level _
  have hay : signed_level_condition (X.sq_box_card_le_pow (Finsupp.single a 1)) p (X.base_bound_of_witness y) :=
    (signed_level_condition.prime_condition_of_weighted_matrix (y := fun _ _ => X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))) fun _ _ =>
      X.weighted_matrix_condition_of_integer_weight (linearized_chart_bound_1 _) (linearized_chart_lie_equations _ 0)).signed_level_condition_smul c₂
  have h0q : signed_level_condition (X.padic_value_prime_zpow 0) p fun D i => X.exists_uniform_factorial_threshold (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a)) D i • X.base_bound_of_witness y D i :=
    funext₂ (X.comparison_mul_eq_smul (det_scaled_evaluations_eq_smul (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a))) (det_scaled_evaluations_eq_smul y)) ▸ X.padic_bounded_level _
  have haq : signed_level_condition (X.sq_box_card_le_pow (Finsupp.single a 1)) p fun D i => X.exists_uniform_factorial_threshold (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a)) D i • X.base_bound_of_witness y D i := by
    have := X.signed_level_condition_add ((X.signed_level_condition_add h_ne_zero_346 hay).signed_level_condition_smul c₁) (X.signed_level_condition_neg_index h0q)
    rwa [add_neg_cancel_comm] at this
  have hfix : ∀ D i, unit_action_hom ((X.sq_box_card_le_pow (Finsupp.single a 1)).tor p D (r i)) • X.base_bound_of_witness y D i = X.base_bound_of_witness y D i :=
    fun D i => by
      show _ • (X.exists_uniform_factorial_threshold y D i • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))) = X.exists_uniform_factorial_threshold y D i • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))
      rw [← mul_smul, ← (c₂ D i).unit_action_torus_commute, mul_smul]
      exact congrArg (X.exists_uniform_factorial_threshold y D i • ·) (X.linearized_chart_action_eq _ 0 D _)
  refine ((X.witness_congruent_of_add _ y).symm.smul fun D i => unit_action_hom ((X.padic_value_prime_zpow a).tor p D (r i))).trans ?_
  refine (con_103.ideal_morphism_transport fun D i => ?_).trans
    (((X.torsion_unit_action_mul h0q haq r).smul fun D i =>
      (unit_action_hom ((X.sq_box_card_le_pow (Finsupp.single 0 1)).tor p D (r i)))⁻¹).symm.trans ?_)
  · simp [mul_smul, padic_value_prime_zpow]
  refine (con_103.ideal_morphism_transport fun D i => ?_).trans
    (((X.torsion_unit_action_mul h_ne_zero_346 hay r).smul fun D i =>
      (unit_action_hom ((X.sq_box_card_le_pow (Finsupp.single 0 1)).tor p D (r i)))⁻¹ * X.exists_uniform_factorial_threshold (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a)) D i).trans ?_)
  · rw [← mul_smul (unit_action_hom _) (X.exists_uniform_factorial_threshold _ D i), ← (c₁ D i).unit_action_torus_commute]
    simp only [mul_smul]
  refine (con_103.ideal_morphism_transport fun D i => ?_).trans ((X.weighted_translation_comparison ((det_scaled_evaluations_eq_smul (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a))).map fun l =>
    (l.1, (fun i => (r i : padic_matrix_set_transform p)) * l.2)) y).trans (con_103.ideal_morphism_transport fun D i => ?_))
  · simp only [map_mul, mul_smul, hfix]
    rw [← X.word_scalar_transform, map_inv, mul_smul, mul_smul]
    rfl
  · rw [scaled_test_eq_map_domain, local_test_linear_coeff_vector, jacobian_expansion_eq_map_domain]
theorem recursive_weight_congruence (hb : b ≠ 0) (hab : a ≠ b) (s : ι → padic_matrix_set_transform p) :
    con_103 p (fun D i => X.recursive_weight_bound a (lie_preservation_equations b) D (s i) • X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a) + y) D i)
      (X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a) + (cont_diff_at_smul_fderiv_apply (exists_integral_commutator_expansion s * χ) (lie_preservation_equations b) + y))) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ι → (padic_matrix_set_transform p)ˣ, ∀ i, s i ≠ 0 → (r i : padic_matrix_set_transform p) = s i :=
    ⟨fun i => if h : s i = 0 then 1 else Units.mk0 (s i) h, fun i h => by simp [h]⟩
  have hs : (fun i => if s i = 0 then (0 : padic_matrix_set_transform p) else 1) * (fun i => (r i : padic_matrix_set_transform p)) = s :=
    funext fun i => by by_cases h : s i = 0 <;> simp [h, hr]
  have h_loc_3012 : operator_relations_of_anticommutation a b (cont_diff_at_smul_fderiv_apply (exists_integral_commutator_expansion (fun i => (r i : padic_matrix_set_transform p)) * χ) (lie_preservation_equations a) + y) =
      cont_diff_at_smul_fderiv_apply (exists_integral_commutator_expansion (fun i => (r i : padic_matrix_set_transform p)) * χ) (lie_preservation_equations b) := by
    ext t : 1
    simp [lie_relation_eq_coordinate_smul, jacobian_coordinate_eq_coeff_smul, hy]
  let S := fun D i => unit_action_hom ((X.padic_value_prime_zpow a).tor p D (r i))
  refine (con_103.ideal_morphism_transport fun D i => ?_).trans <|
    ((X.commutator_translation_identity ha χ hy r).smul fun D i =>
      (S D i)⁻¹ * if s i = 0 then 1 else X.a (update_index_pair a (lie_preservation_equations b))).trans <|
    (con_103.ideal_morphism_transport fun D i => (mul_smul _ _ _).trans
      (congrArg ((S D i)⁻¹ • ·) (X.word_expansion_eq_flat_map ha hb hab s _ D i))).trans <|
    ((X.degree_bound_congruent_up_to_unit _).smul fun D i => (S D i)⁻¹).trans <|
    (con_103.ideal_morphism_transport fun D i => ?_).trans <|
    ((X.commutator_translation_identity ha χ (translated_automorphic_evaluation_zero hab (exists_integral_commutator_expansion s * χ) hy) r).symm.smul fun D i => (S D i)⁻¹).trans <|
    con_103.ideal_morphism_transport fun D i => inv_smul_smul _ _
  · unfold recursive_weight_bound
    split_ifs with h
    · simp [S]
    · simp [S, mul_smul, show Units.mk0 (s i) h = r i from Units.ext (hr i h).symm]
  · rw [scaled_lie_relation_eq_map_domain, local_test_linear_coeff_vector, h_loc_3012, ← jacobian_expansion_eq_map_domain, ← mul_assoc, ← action_mul_apply_of_mem_weight_submonoid, hs, add_comm (cont_diff_at_smul_fderiv_apply _ (lie_preservation_equations b)),
      add_assoc]
theorem neg_recursive_weight_congruence (hb : b ≠ 0) (hab : a ≠ b) (s : ι → padic_matrix_set_transform p) :
    con_103 p (fun D i => (X.recursive_weight_bound a (lie_preservation_equations b) D (s i))⁻¹ • X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a) + y) D i)
      (X.base_bound_of_witness (cont_diff_at_smul_fderiv_apply χ (lie_preservation_equations a) + (cont_diff_at_smul_fderiv_apply (-(exists_integral_commutator_expansion s * χ)) (lie_preservation_equations b) + y))) := by
  have h := X.recursive_weight_congruence ha χ (translated_automorphic_evaluation_zero hab (-(exists_integral_commutator_expansion s * χ)) hy) hb hab s
  refine ((h.trans (con_103.ideal_morphism_transport fun D i => by rw [coordinate_jacobian_neg, add_neg_cancel_left])).smul fun D i =>
    (X.recursive_weight_bound a (lie_preservation_equations b) D (s i))⁻¹).symm.trans (con_103.ideal_morphism_transport fun D i => inv_smul_smul _ _)
end EquivariantPrimeFamily

end Ari_102.Pri_101
