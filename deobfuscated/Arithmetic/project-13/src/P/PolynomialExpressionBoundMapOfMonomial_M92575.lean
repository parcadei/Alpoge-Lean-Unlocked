module

public import P.ArithmeticFunctionFamilyOfIntertwining_M61352
public import P.MatrixBoundsOfEntrywiseApprox_M44548
import P.AdjointRelationOfTraceSqEq_M12741
import P.AlgebraicIndependentOfAdjoinEqTop_M28404
import P.SquareIntegrableOfLevelCells_M64333

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis

section Modules
variable {p m : ℕ}
abbrev map_aeval_eq_zero_of_ker_le (v : weighted_polynomial_submodule_of_lattice_pairs p m) : WeightedIrreducibilityBounds p m := Submodule.span _ {v}
def weighted_bounds_of_coefficients (p m : ℕ) (k : ℕ →₀ ℤ) (c : ℤ) : WeightedIrreducibilityBounds p m := Finsupp.supported _ _ {l | k l = c}
def fiber_exponent_relation (g : fib_100 p m) (k k' : ℕ →₀ ℤ) : Prop := ∀ c, aeval_preserves_congruence g (weighted_bounds_of_coefficients p m k c) = weighted_bounds_of_coefficients p m k' c
def finsupp_integer_weight_compatibility (k : ℕ →₀ ℤ) (N : WeightedIrreducibilityBounds p m) : Prop := N = ⨆ c, N ⊓ weighted_bounds_of_coefficients p m k c
def galois_translate (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m :=
  LinearMap.id + (Finsupp.lapply a).smulRight (u.erase a)
theorem galois_translate_eq_add (a : ℕ) (u v : weighted_polynomial_submodule_of_lattice_pairs p m) : galois_translate a u v = v + v a • u.erase a := rfl
theorem galois_translate_neg_cancel (a : ℕ) (u v : weighted_polynomial_submodule_of_lattice_pairs p m) : galois_translate a (-u) (galois_translate a u v) = v := by simp [galois_translate_eq_add]
def update_index_pair (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) : fib_100 p m :=
  ⟨{ galois_translate a u with
      invFun := galois_translate a (-u), left_inv := galois_translate_neg_cancel a u, right_inv := fun v => by simpa using galois_translate_neg_cancel a (-u) v },
    (eventually_gt_atTop a).mono fun l hl => by
      change galois_translate a u _ = _
      simp [galois_translate_eq_add, Finsupp.single_eq_of_ne hl.ne]⟩
theorem transvection_apply_1 (a : ℕ) (u v : weighted_polynomial_submodule_of_lattice_pairs p m) : (update_index_pair a u).1 v = v + v a • u.erase a := rfl
theorem update_index_pair_add (a : ℕ) (u u' : weighted_polynomial_submodule_of_lattice_pairs p m) : update_index_pair a (u + u') = update_index_pair a u * update_index_pair a u' := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change _ = (update_index_pair a u).1 ((update_index_pair a u').1 v)
  simp only [transvection_apply_1, Finsupp.erase_add, smul_add, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_same,
    _root_.smul_zero, add_zero]
  abel
theorem update_index_pair_identity (a : ℕ) : update_index_pair a (0 : weighted_polynomial_submodule_of_lattice_pairs p m) = 1 := Subtype.ext (LinearEquiv.ext fun v => by simp [transvection_apply_1])
theorem mem_hyp_one_iff_1 {a : ℕ} {v : weighted_polynomial_submodule_of_lattice_pairs p m} : v ∈ hyp (1 : fib_100 p m) a ↔ v a = 0 := FinitelySupportedSubmodules.mem_hyp_one_iff
def proj_comp_smul_add (a : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m := LinearMap.id - (Finsupp.lsingle a).comp (Finsupp.lapply a)
def normalized_coordinate_ratio (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : WeightedIrreducibilityBounds p m := map_aeval_eq_zero_of_ker_le (p ^ i • (lie_preservation_equations a + s • lie_preservation_equations b)) ⊔ map_aeval_eq_zero_of_ker_le (p ^ (i + 1) • lie_preservation_equations b)
end Modules

variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) {ι : Type}

namespace EquivariantPrimeFamily
def a : fib_100 p m →* lattice_automorphism_subgroup (Ω.Sub Unit) := lattice_action_hom X.act
theorem smul_zeta_eq (g : fib_100 p m) {N : WeightedIrreducibilityBounds p m} (h : weighted_bound_condition N) : X.a g • X.ζ N = X.ζ (aeval_preserves_congruence g N) := X.modular_action_equivariance g N h
def translate_level_set (g : fib_100 p m) (N : Sig_100 Ω) : Sig_100 Ω := N.map (X.act.action_measure_preserving g)
theorem torsion_action_translate (g : fib_100 p m) (N : Sig_100 Ω) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) :
    X.a g * unit_action_hom (N.tor p D t) = unit_action_hom ((X.translate_level_set g N).tor p D t) * X.a g := by
  rw [a, transport_mul_unit_action, N.map_104 (X.act.action_measure_preserving g)]; rfl
theorem signed_level_translate {g : fib_100 p m} {N : Sig_100 Ω} {y : ℕ → ι → Ω.F} (h : signed_level_condition N p y) :
    signed_level_condition (X.translate_level_set g N) p fun D i => X.a g • y D i :=
  h.imp fun _ hc => hc.mono fun _ hD i => (Sig_100.local_approximation_bound.local_approximation_map_iff (X.act.action_measure_preserving g)).2 (hD i)

theorem compatible_of_is_compl {A A' : WeightedIrreducibilityBounds p m} (hA : A.FG) (hA' : FiniteIndexStabilizerSubgroup A') (h : IsCompl A A') : Mri_100.compatible_ring_filtrations (X.ζ A) (X.ζ A') :=
  X.exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses.adj_100 (.inl hA) (.inr hA') h
def weighted_monomial_mem {A A' : WeightedIrreducibilityBounds p m} (hA : A.FG) (hA' : FiniteIndexStabilizerSubgroup A') (h : IsCompl A A') : Sig_100 Ω := ⟨_, _, X.compatible_of_is_compl hA hA' h⟩
theorem weighted_matrix_condition_of_sup_decomposition {A A' N : WeightedIrreducibilityBounds p m} (hA : A.FG) (hA' : FiniteIndexStabilizerSubgroup A') (h : IsCompl A A') (hN : weighted_bound_condition N)
    (e : N = N ⊓ A ⊔ N ⊓ A') : (X.weighted_monomial_mem hA hA' h).weighted_witt_matrix_condition (X.ζ N) := X.exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses.the_104 hA hA' h hN e
theorem chart_map_add {N N' : WeightedIrreducibilityBounds p m} (h : weighted_bound_condition N) (h' : weighted_bound_condition N') (d : Disjoint N N') :
    X.ζ (N ⊔ N') = X.ζ N ⊞₂ X.ζ N' := (X.exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses.zeta_join_of_disjoint h h' d).symm
private theorem chart_measure_eq {a : ℕ} {v w : weighted_polynomial_submodule_of_lattice_pairs p m} (wed_100 : v a = 1) (hw : w a = 1) :
    (X.ζ (map_aeval_eq_zero_of_ker_le v)).exists_computable_theta_level = (X.ζ (map_aeval_eq_zero_of_ker_le w)).exists_computable_theta_level := by
  have adj_100 := fun {v : weighted_polynomial_submodule_of_lattice_pairs p m} (h : v a = 1) =>
    X.compatible_of_is_compl (Submodule.fg_span_singleton v) (FinitelySupportedSubmodules.hyp_stabilizer_finite_index a) (FinitelySupportedSubmodules.prime_local_span_condition h)
  rw [(adj_100 wed_100).symm.exists_computable_theta_level, (adj_100 hw).symm.exists_computable_theta_level]
theorem chart_theta_level_eq {a : ℕ} {v : weighted_polynomial_submodule_of_lattice_pairs p m} (h : v a = 1) : (X.ζ (map_aeval_eq_zero_of_ker_le v)).exists_computable_theta_level = (X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))).exists_computable_theta_level := by
  rcases eq_or_ne a 0 with rfl | ne
  · exact X.chart_measure_eq h (by simp)
  · exact (X.chart_measure_eq (w := lie_preservation_equations 0 + lie_preservation_equations a) h (by simp [ne])).trans (X.chart_measure_eq (a := 0) (by simp [ne]) (by simp))
theorem measure_singleton_zero (c : ℝ) : (X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))).exists_computable_theta_level {c} = 0 := by
  have fg : (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m)).FG := Submodule.fg_span_singleton _
  refine X.exists_bihomogeneous_coordinates.measure_singleton_eq_zero (.inl fg) (fun h0 => ?_) c
  have len : weighted_pair_bound (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m)) ⊥ = (m + 1 : ℕ) := by
    rw [map_aeval_eq_zero_of_ker_le, ← gluing_at_succ]
    exact weighted_pair_bound_eq_level (local_fraction_spec 1 0) le_rfl
  have sq := X.exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses.integral_test_sq_eq_mul fg
  rw [h0, len, prime_local_map_zero, zero_pow two_ne_zero] at sq
  exact (mul_pos X.exists_bihomogeneous_coordinates.pos (by positivity)).ne sq

theorem exists_cell_measure_of_steps : ∃ C : Fin_102 (ℕ → ℝ) (Ω.Sub Unit), ∀ l c,
    C.cell {x | c ≤ x l} = (X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations l))).step c ∧ C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses.zeta_hyperplane_family 1).exists_cell_measure_of_steps.imp fun _ h => h.1
def C : Fin_102 (ℕ → ℝ) (Ω.Sub Unit) := X.exists_cell_measure_of_steps.choose
def _root_.Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials (k : ℕ →₀ ℤ) (x : ℕ → ℝ) : ℝ := k.sum fun l c => c * x l
private theorem cell_upper_eq_step (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ x l} = (X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations l))).step c :=
  (X.exists_cell_measure_of_steps.choose_spec l c).1
private theorem negative_coordinate_cell_eq_step (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.exists_cell_measure_of_steps.choose_spec l c).2
private theorem linear_map_of_spanning_kernel : polynomial_expression_bound_map_of_monomials 0 = 0 := funext fun _ => Finsupp.sum_zero_index
private theorem linear_map_matrix_eq_basis_sum (a : ℕ) : polynomial_expression_bound_map_of_monomials (Finsupp.single a 1) = fun x => x a := by
  funext x
  simp [polynomial_expression_bound_map_of_monomials]
private theorem generators_add_eq_box (k k' : ℕ →₀ ℤ) : polynomial_expression_bound_map_of_monomials (k + k') = polynomial_expression_bound_map_of_monomials k + polynomial_expression_bound_map_of_monomials k' :=
  funext fun _ => Finsupp.sum_add_index' (by simp) (by simp [add_mul])
private theorem linear_fraction_generators_smul (c : ℤ) (k : ℕ →₀ ℤ) : polynomial_expression_bound_map_of_monomials (c • k) = fun x => c * polynomial_expression_bound_map_of_monomials k x := by
  funext x
  rw [polynomial_expression_bound_map_of_monomials, Finsupp.sum_smul_index' (by simp), polynomial_expression_bound_map_of_monomials, Finsupp.mul_sum]
  simp [mul_assoc]
private theorem linear_form_neg (k : ℕ →₀ ℤ) : polynomial_expression_bound_map_of_monomials (-k) = -polynomial_expression_bound_map_of_monomials k := by
  funext x
  simpa using congrFun (linear_fraction_generators_smul (-1) k) x
theorem linear_fraction_generators_structure (k : ℕ →₀ ℤ) : SquareIntegrableCellFunction X.C (polynomial_expression_bound_map_of_monomials k) :=
  ⟨Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).const_mul _, memLp_finsetSum _ fun l _ =>
    (ExtendedMeasureBounds.square_integrable_of_level_cells X.C (measurable_pi_apply l) (X.cell_upper_eq_step l)).const_mul _⟩
def sq_box_card_le_pow (k : ℕ →₀ ℤ) : Sig_100 Ω := sig_101 (X.linear_fraction_generators_structure k)
def padic_value_prime_zpow (a : ℕ) : Sig_100 Ω := X.sq_box_card_le_pow (Finsupp.single a 1)
private theorem box_value_eq_signed_realization {k : ℕ →₀ ℤ} {f : (ℕ → ℝ) → ℝ} (e : polynomial_expression_bound_map_of_monomials k = f) (hf : SquareIntegrableCellFunction X.C f) : X.sq_box_card_le_pow k = sig_101 hf := by
  subst e
  rfl
private theorem padic_value_eq_weighted_monomial (a : ℕ) :
    X.padic_value_prime_zpow a = X.weighted_monomial_mem (Submodule.fg_span_singleton (lie_preservation_equations a)) (FinitelySupportedSubmodules.hyp_stabilizer_finite_index a) (FinitelySupportedSubmodules.prime_local_span_condition (by simp)) :=
  (X.box_value_eq_signed_realization (linear_map_matrix_eq_basis_sum a) (linear_map_matrix_eq_basis_sum a ▸ X.linear_fraction_generators_structure _)).trans (sig_105 _ (X.cell_upper_eq_step a) (X.negative_coordinate_cell_eq_step a))
private theorem descent_add_1 (k k' : ℕ →₀ ℤ) :
    (X.sq_box_card_le_pow (k + k')).up = (X.sq_box_card_le_pow k).up ⊞₂ (X.sq_box_card_le_pow k').up ∧ (X.sq_box_card_le_pow (k + k')).exi_145 = (X.sq_box_card_le_pow k).exi_145 ⊞₂ (X.sq_box_card_le_pow k').exi_145 := by
  rw [X.box_value_eq_signed_realization (generators_add_eq_box k k') ((X.linear_fraction_generators_structure k).add (X.linear_fraction_generators_structure k'))]
  have e := (X.linear_fraction_generators_structure k).mem.toLp_add (X.linear_fraction_generators_structure k').mem
  exact ⟨(congrArg X.C.norm_kronecker_eq_mul e).trans (X.C.second_derivative_add _ _),
    (congrArg (fun f => X.C.norm_kronecker_eq_mul (-f)) e).trans ((congrArg X.C.norm_kronecker_eq_mul (neg_add _ _)).trans (X.C.second_derivative_add _ _))⟩
private theorem square_box_zero : (X.sq_box_card_le_pow 0).up = 0 ∧ (X.sq_box_card_le_pow 0).exi_145 = 0 := by
  rw [X.box_value_eq_signed_realization linear_map_of_spanning_kernel ⟨measurable_zero, .zero⟩]
  exact ⟨X.C.zero_backward_orbit, (congrArg X.C.norm_kronecker_eq_mul neg_zero).trans X.C.zero_backward_orbit⟩
theorem padic_value_prime_zpow_up (a : ℕ) : (X.padic_value_prime_zpow a).up = X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations a)) := congrArg Sig_100.up (X.padic_value_eq_weighted_monomial a)
theorem prime_power_component_eq_zeta (a : ℕ) : (X.padic_value_prime_zpow a).exi_145 = X.ζ (hyp 1 a) := congrArg Sig_100.exi_145 (X.padic_value_eq_weighted_monomial a)
private theorem indicator_box_components (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.sq_box_card_le_pow k).up = X.ζ (FinitelySupportedSubmodules.co p m s) ∧ (X.sq_box_card_le_pow k).exi_145 = X.ζ (FinitelySupportedSubmodules.co p m (s : Set ℕ)ᶜ) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    obtain rfl : k = 0 := Finsupp.ext (by simpa using hk)
    simpa [FinitelySupportedSubmodules.co, X.exists_bihomogeneous_coordinates.bot, X.exists_bihomogeneous_coordinates.top] using X.square_box_zero
  | insert a s ha ih =>
    have split : k = Finsupp.single a 1 + k.erase a := by
      rw [← show k a = 1 by simp [hk], Finsupp.single_add_erase]
    obtain ⟨up, exi_145⟩ := ih (k := k.erase a) fun l => by
      rcases eq_or_ne l a with rfl | ne
      · simp [ha]
      · simp [hk, ne]
    have sub : ({a} : Set ℕ) ⊆ (s : Set ℕ)ᶜ := by simpa using ha
    rw [split, (X.descent_add_1 _ _).1, (X.descent_add_1 _ _).2, up, exi_145, ← padic_value_prime_zpow, padic_value_prime_zpow_up, prime_power_component_eq_zeta, map_aeval_eq_zero_of_ker_le, FinitelySupportedSubmodules.span_equation_eq_singleton_space, FinitelySupportedSubmodules.unit_hyperplane_support,
      Finset.coe_insert, Set.insert_eq, Set.compl_union]
    constructor
    · rw [FinitelySupportedSubmodules.co, FinitelySupportedSubmodules.co, FinitelySupportedSubmodules.co, Finsupp.supported_union]
      exact X.exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses.zeta_join_of_disjoint (.inl (by simpa using FinitelySupportedSubmodules.co_submodule_fg {a})) (.inl (FinitelySupportedSubmodules.co_submodule_fg s))
        (Finsupp.disjoint_supported_supported (Set.subset_compl_iff_disjoint_right.1 sub))
    · rw [FinitelySupportedSubmodules.co, FinitelySupportedSubmodules.co, FinitelySupportedSubmodules.co, Finsupp.supported_inter]
      exact X.exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses.zeta_add_of_codisjoint (.inr (FinitelySupportedSubmodules.finite_index_stabilizer_of_cofinite (by simp))) (.inr (FinitelySupportedSubmodules.finite_index_stabilizer_of_cofinite (by simp)))
        ((FinitelySupportedSubmodules.is_compl_co {a}).symm.codisjoint.mono_right (Finsupp.supported_mono sub))
theorem box_endpoints_eq (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.sq_box_card_le_pow k).up = X.ζ (weighted_bounds_of_coefficients p m k 1) ∧ (X.sq_box_card_le_pow k).exi_145 = X.ζ (weighted_bounds_of_coefficients p m k 0) := by
  have one : {l | k l = 1} = (s : Set ℕ) := by
    ext l
    simp [hk]
  have zero : {l | k l = 0} = (s : Set ℕ)ᶜ := by
    ext l
    simp [hk]
  rw [weighted_bounds_of_coefficients, weighted_bounds_of_coefficients, one, zero]
  exact X.indicator_box_components s hk
theorem transport_zero : X.arithmetic_function_family_of_intertwining 0 = X.padic_value_prime_zpow 0 := Sig_100.ext (by simp [padic_value_prime_zpow_up, arithmetic_function_family_of_intertwining]) (X.prime_power_component_eq_zeta 0).symm
theorem character_neg (k : ℕ →₀ ℤ) : X.sq_box_card_le_pow (-k) = (X.sq_box_card_le_pow k).exi_106 := by
  rw [X.box_value_eq_signed_realization (linear_form_neg k) ⟨(X.linear_fraction_generators_structure k).mea_102.neg, (X.linear_fraction_generators_structure k).mem.neg⟩]
  have e := (X.linear_fraction_generators_structure k).mem.toLp_neg
  exact Sig_100.ext (congrArg X.C.norm_kronecker_eq_mul e) ((congrArg (fun f => X.C.norm_kronecker_eq_mul (-f)) e).trans (congrArg X.C.norm_kronecker_eq_mul (neg_neg _)))
theorem weighted_matrix_conditions (k k' : ℕ →₀ ℤ) : (X.sq_box_card_le_pow k).weighted_witt_matrix_condition (X.sq_box_card_le_pow k').up ∧ (X.sq_box_card_le_pow k).weighted_witt_matrix_condition (X.sq_box_card_le_pow k').exi_145 :=
  ⟨X.C.weighted_condition_neg_pair _ _, X.C.weighted_condition_neg_pair _ _⟩
private theorem fibre_box_card_bound (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) :
    ((FinitelySupportedSubmodules.co p m {l | k l = c}).FG ∧ FiniteIndexStabilizerSubgroup (FinitelySupportedSubmodules.co p m {l | k l = c}ᶜ)) ∧
    (X.sq_box_card_le_pow (FinitelySupportedSubmodules.algebraic_independent_of_adjoin_eq_top k c)).up = X.ζ (FinitelySupportedSubmodules.co p m {l | k l = c}) ∧
      (X.sq_box_card_le_pow (FinitelySupportedSubmodules.algebraic_independent_of_adjoin_eq_top k c)).exi_145 = X.ζ (FinitelySupportedSubmodules.co p m {l | k l = c}ᶜ) := by
  have e : {l | k l = c} = (k.support.filter (k · = c) : Set ℕ) := by
    ext l
    simpa using fun h => h ▸ hc
  have mem : ∀ l, l ∈ k.support.filter (k · = c) ↔ k l = c := fun l => (Set.ext_iff.1 e l).symm
  rw [e]
  exact ⟨⟨FinitelySupportedSubmodules.co_submodule_fg _, FinitelySupportedSubmodules.finite_index_stabilizer_of_cofinite (by rw [compl_compl]; exact Finset.finite_toSet _)⟩,
    X.indicator_box_components _ fun l => by simp only [FinitelySupportedSubmodules.level_indicator_apply k hc, mem]⟩
private def integer_relation_subgroup_1 (z : Ω.F) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | (X.sq_box_card_le_pow k).weighted_witt_matrix_condition z}
  zero_mem' := by
    change Mri_100.weighted_witt_matrix_condition _ _ z
    rw [X.square_box_zero.1, X.square_box_zero.2]
    exact fun a => by simp [Mri_100.filtration_pair_compatible_1]
  add_mem' {k k'} h h' := by
    change Mri_100.weighted_witt_matrix_condition _ _ z
    rw [(X.descent_add_1 k k').1, (X.descent_add_1 k k').2]
    exact (X.sq_box_card_le_pow k').adj_100.weighted_matrix_condition_add (X.sq_box_card_le_pow k).adj_100 (X.weighted_matrix_conditions k' k).1 (X.weighted_matrix_conditions k' k).2 h' h
  neg_mem' {k} h := by
    change (X.sq_box_card_le_pow (-k)).weighted_witt_matrix_condition z
    rw [character_neg]
    exact Mri_100.weighted_witt_matrix_condition.symm h
theorem weighted_matrix_condition_of_integer_weight {k : ℕ →₀ ℤ} {N : WeightedIrreducibilityBounds p m} (h : weighted_bound_condition N) (e : finsupp_integer_weight_compatibility k N) : (X.sq_box_card_le_pow k).weighted_witt_matrix_condition (X.ζ N) := by
  have mem : ∑ c ∈ k.frange, c • FinitelySupportedSubmodules.algebraic_independent_of_adjoin_eq_top k c ∈ X.integer_relation_subgroup_1 (X.ζ N) := sum_mem fun c hc => zsmul_mem (by
    obtain ⟨⟨fg, cof⟩, up, exi_145⟩ := X.fibre_box_card_bound k (Finsupp.mem_frange.1 hc).1
    change Mri_100.weighted_witt_matrix_condition _ _ _
    rw [up, exi_145]
    exact X.weighted_matrix_condition_of_sup_decomposition fg cof (FinitelySupportedSubmodules.is_compl_co _) h (FinitelySupportedSubmodules.submodule_split_level_compl e c)) c
  rwa [FinitelySupportedSubmodules.sum_indicator_unique k subset_rfl] at mem
theorem finite_family_matrix_compatible (k k' : ℕ →₀ ℤ) (f : ℝ → padic_matrix_set_transform p) : (X.sq_box_card_le_pow k).com_120 ((X.sq_box_card_le_pow k').fif_100 f) :=
  Sig_100.compatible_weighted_locus (X.weighted_matrix_conditions k k').1 (X.weighted_matrix_conditions k k').2 f
private def fiber_relation_subgroup (g : fib_100 p m) : AddSubgroup ((ℕ →₀ ℤ) × (ℕ →₀ ℤ)) where
  carrier := {q | X.translate_level_set g (X.sq_box_card_le_pow q.1) = X.sq_box_card_le_pow q.2}
  zero_mem' := Sig_100.ext ((congrArg (X.act.adjoint_sub_eq_smul_imaginary_unit g) X.square_box_zero.1).trans ((X.act.adjoint_difference_zero g).trans X.square_box_zero.1.symm))
    ((congrArg (X.act.adjoint_sub_eq_smul_imaginary_unit g) X.square_box_zero.2).trans ((X.act.adjoint_difference_zero g).trans X.square_box_zero.2.symm))
  add_mem' {q q'} h h' := by
    have up : ∀ {N N'}, X.translate_level_set g N = N' → X.act.adjoint_sub_eq_smul_imaginary_unit g N.up = N'.up := congrArg Sig_100.up
    have exi_145 : ∀ {N N'}, X.translate_level_set g N = N' → X.act.adjoint_sub_eq_smul_imaginary_unit g N.exi_145 = N'.exi_145 := congrArg Sig_100.exi_145
    refine Sig_100.ext ?_ ?_
    · change X.act.adjoint_sub_eq_smul_imaginary_unit g (X.sq_box_card_le_pow (q.1 + q'.1)).up = (X.sq_box_card_le_pow (q.2 + q'.2)).up
      rw [(X.descent_add_1 _ _).1, (X.descent_add_1 _ _).1, X.act.shadow_map_add_pair, up h, up h']
    · change X.act.adjoint_sub_eq_smul_imaginary_unit g (X.sq_box_card_le_pow (q.1 + q'.1)).exi_145 = (X.sq_box_card_le_pow (q.2 + q'.2)).exi_145
      rw [(X.descent_add_1 _ _).2, (X.descent_add_1 _ _).2, X.act.shadow_map_add_pair, exi_145 h, exi_145 h']
  neg_mem' {q} h := by
    change X.translate_level_set g (X.sq_box_card_le_pow (-q.1)) = X.sq_box_card_le_pow (-q.2)
    rw [character_neg, character_neg]
    exact congrArg Sig_100.exi_106 h
private theorem residual_pair_mem_relation {g : fib_100 p m} {k k' : ℕ →₀ ℤ} (h : fiber_exponent_relation g k k') (c : ℤ) :
    (FinitelySupportedSubmodules.algebraic_independent_of_adjoin_eq_top k c, FinitelySupportedSubmodules.algebraic_independent_of_adjoin_eq_top k' c) ∈ X.fiber_relation_subgroup g := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [FinitelySupportedSubmodules.eq_zero_of_independent_aeval, FinitelySupportedSubmodules.eq_zero_of_independent_aeval]
    exact zero_mem _
  obtain ⟨⟨fg, cof⟩, up, exi_145⟩ := X.fibre_box_card_bound k hc
  obtain ⟨-, up', h_loc_14549⟩ := X.fibre_box_card_bound k' hc
  have off : aeval_preserves_congruence g (FinitelySupportedSubmodules.co p m {l | k l = c}ᶜ) = FinitelySupportedSubmodules.co p m {l | k' l = c}ᶜ := by
    rw [FinitelySupportedSubmodules.coeff_ne_zero_of_det_transform, FinitelySupportedSubmodules.coeff_ne_zero_of_det_transform, aeval_preserves_congruence, Submodule.map_iSup]
    exact iSup_congr fun c' => h c'
  refine Sig_100.ext ?_ ?_
  · change X.act.adjoint_sub_eq_smul_imaginary_unit g (X.sq_box_card_le_pow (FinitelySupportedSubmodules.algebraic_independent_of_adjoin_eq_top k c)).up = (X.sq_box_card_le_pow (FinitelySupportedSubmodules.algebraic_independent_of_adjoin_eq_top k' c)).up
    rw [up, up', X.modular_action_equivariance g _ (.inl fg)]
    exact congrArg X.ζ (h c)
  · change X.act.adjoint_sub_eq_smul_imaginary_unit g (X.sq_box_card_le_pow (FinitelySupportedSubmodules.algebraic_independent_of_adjoin_eq_top k c)).exi_145 = (X.sq_box_card_le_pow (FinitelySupportedSubmodules.algebraic_independent_of_adjoin_eq_top k' c)).exi_145
    rw [exi_145, h_loc_14549, X.modular_action_equivariance g _ (.inr cof), off]
theorem translate_level_set_eq {g : fib_100 p m} {k k' : ℕ →₀ ℤ} (h : fiber_exponent_relation g k k') : X.translate_level_set g (X.sq_box_card_le_pow k) = X.sq_box_card_le_pow k' := by
  have mem : ∑ c ∈ k.frange ∪ k'.frange, c • (FinitelySupportedSubmodules.algebraic_independent_of_adjoin_eq_top k c, FinitelySupportedSubmodules.algebraic_independent_of_adjoin_eq_top k' c) ∈ X.fiber_relation_subgroup g :=
    sum_mem fun c _ => zsmul_mem (X.residual_pair_mem_relation h c) c
  have e : ∑ c ∈ k.frange ∪ k'.frange, c • (FinitelySupportedSubmodules.algebraic_independent_of_adjoin_eq_top k c, FinitelySupportedSubmodules.algebraic_independent_of_adjoin_eq_top k' c) = (k, k') :=
    Prod.ext (Prod.fst_sum.trans (FinitelySupportedSubmodules.sum_indicator_unique k Finset.subset_union_left))
      (Prod.snd_sum.trans (FinitelySupportedSubmodules.sum_indicator_unique k' Finset.subset_union_right))
  rwa [e] at mem
theorem translate_transport_eq {g : fib_100 p m} (h : aeval_preserves_congruence g (hyp 1 0) = hyp 1 0) {u : weighted_polynomial_submodule_of_lattice_pairs p m} (hu : g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 + u.erase 0)
    (v : weighted_polynomial_submodule_of_lattice_pairs p m) : X.translate_level_set g (X.arithmetic_function_family_of_intertwining v) = X.arithmetic_function_family_of_intertwining (u + g.1 (v.erase 0)) := by
  have off : g.1 (v.erase 0) 0 = 0 :=
    mem_hyp_one_iff_1.1 (h.le (Submodule.mem_map_of_mem (mem_hyp_one_iff_1.2 Finsupp.erase_same)))
  have e : g.1 (lie_preservation_equations 0 + v.erase 0) = lie_preservation_equations 0 + (u + g.1 (v.erase 0)).erase 0 := by
    rw [map_add, hu, Finsupp.erase_add, Finsupp.erase_of_notMem_support (f := g.1 _) (by simpa using off), add_assoc]
  refine Sig_100.ext ?_ ?_
  · refine (X.modular_action_equivariance g _ (.inl (Submodule.fg_span_singleton _))).trans (congrArg X.ζ ?_)
    rw [aeval_preserves_congruence, Submodule.map_span, Set.image_singleton]
    exact congrArg map_aeval_eq_zero_of_ker_le e
  · exact (X.modular_action_equivariance g _ (.inr (FinitelySupportedSubmodules.hyp_stabilizer_finite_index 0))).trans (congrArg X.ζ h)
theorem weighted_matrix_condition_of_transport (v : weighted_polynomial_submodule_of_lattice_pairs p m) {N : WeightedIrreducibilityBounds p m} (h : weighted_bound_condition N) (hN : N ≤ hyp 1 0) : (X.arithmetic_function_family_of_intertwining v).weighted_witt_matrix_condition (X.ζ N) :=
  X.exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses.weighted_condition_of_is_compl (Submodule.fg_span_singleton _) (FinitelySupportedSubmodules.hyp_stabilizer_finite_index 0) (FinitelySupportedSubmodules.prime_local_span_condition (by simp)) h (.inr hN)

variable {X} {k k' : ℕ →₀ ℤ} {y : ℕ → ι → Ω.F}
theorem signed_level_condition_add (h : signed_level_condition (X.sq_box_card_le_pow k) p y) (h' : signed_level_condition (X.sq_box_card_le_pow k') p y) : signed_level_condition (X.sq_box_card_le_pow (k + k')) p y := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  rw [X.box_value_eq_signed_realization (generators_add_eq_box k k') ((X.linear_fraction_generators_structure k).add (X.linear_fraction_generators_structure k'))]
  exact ⟨c + c', (h.and h').mono fun D hD i => local_approximation_add _ _ (hD.1 i) (hD.2 i)⟩
theorem signed_level_condition_neg_index (h : signed_level_condition (X.sq_box_card_le_pow k) p y) : signed_level_condition (X.sq_box_card_le_pow (-k)) p y := X.character_neg k ▸ h.exi_106
theorem torsion_unit_action_mul (h : signed_level_condition (X.sq_box_card_le_pow k) p y) (h' : signed_level_condition (X.sq_box_card_le_pow k') p y) (t : ι → (padic_matrix_set_transform p)ˣ) :
    con_103 p (fun D i => unit_action_hom ((X.sq_box_card_le_pow (k + k')).tor p D (t i)) • y D i)
      fun D i => unit_action_hom ((X.sq_box_card_le_pow k).tor p D (t i) * (X.sq_box_card_le_pow k').tor p D (t i)) • y D i := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  rw [X.box_value_eq_signed_realization (generators_add_eq_box k k') ((X.linear_fraction_generators_structure k).add (X.linear_fraction_generators_structure k'))]
  exact ⟨c + c', (h.and h').mono fun D hD i =>
    torus_product_dist_bound _ _ (Fact.out : p.Prime).ne_zero (hD.1 i) (hD.2 i) (t i)⟩
theorem signed_level_box {y : Ω.F} (e : ℕ) (h : signed_level_condition (X.sq_box_card_le_pow ((p ^ e : ℤ) • k)) p fun _ (_ : Unit) => y) :
    signed_level_condition (X.sq_box_card_le_pow k) p fun _ (_ : Unit) => y := by
  have expand_linear_polynomial_difference : polynomial_expression_bound_map_of_monomials ((p ^ e : ℤ) • k) = fun x => (p : ℝ) ^ e * polynomial_expression_bound_map_of_monomials k x := by
    rw [linear_fraction_generators_smul]
    norm_cast
  rw [X.box_value_eq_signed_realization expand_linear_polynomial_difference ((X.linear_fraction_generators_structure k).mul _)] at h
  obtain ⟨c, h⟩ := h
  obtain ⟨D₀, h⟩ := eventually_atTop.1 h
  refine ⟨c * (p : ℝ) ^ e, (eventually_ge_atTop (D₀ + e)).mono fun D hD i => ?_⟩
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hD)
  exact local_approximation_raise_level _ (Fact.out : p.Prime).ne_zero e (h D (le_of_add_le_add_right hD) i)
end EquivariantPrimeFamily

end Ari_102.Pri_101
