module
public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.PolynomialExpressionBoundMapOfMonomial_M92575
public import P.IsAlgebraicOfPolynomialRelation_M18057
public import P.GeneratorsAddEqBox_M12198
public import P.AevalPreservesCongruence_M00706
public import P.ExistsReindexDisjointDependencies_M76533

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.LocalMeasureContinuity

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ)

theorem gluing_at_succ (v : weighted_polynomial_submodule_of_lattice_pairs p m) : homogeneous_gluing_base_change v (m + 1) = map_aeval_eq_zero_of_ker_le v := by
  unfold homogeneous_gluing_base_change
  simp

theorem gluing_base_change_zero (v : weighted_polynomial_submodule_of_lattice_pairs p m) : homogeneous_gluing_base_change v 0 = ⊥ := by
  unfold homogeneous_gluing_base_change
  have h : ((p : ZMod (p ^ (m + 1)))) ^ (m + 1) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  simp [h]

theorem lie_equations_mem_linearized_chart (l : ℕ) : MatrixSplittingConditions (1 : fib_100 p m) (map_aeval_eq_zero_of_ker_le (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
  refine ⟨l + 1, fun i => if (i : ℕ) = l then m + 1 else 0, fun i => by dsimp only; split_ifs <;> omega, Or.inl ?_⟩
  unfold exists_rational_shift_diagonal
  apply le_antisymm
  · refine le_iSup_of_le ⟨l, by omega⟩ ?_
    simp [is_algebraic_of_polynomial_relation, gluing_at_succ]
  · refine iSup_le fun i => ?_
    by_cases h : (i : ℕ) = l
    · simp [h, is_algebraic_of_polynomial_relation, gluing_at_succ]
    · simp [h, gluing_base_change_zero]

theorem hyp_adjoint_spectral (l : ℕ) : MatrixSplittingConditions (1 : fib_100 p m) (hyp 1 l) := by
  refine ⟨l + 1, fun i => if (i : ℕ) = l then 0 else m + 1, fun i => by dsimp only; split_ifs <;> omega,
    Or.inr ?_⟩
  unfold exists_rational_shift_diagonal nonproportional_of_distinct_unit_residues hyp
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    have intermediate_valuation_condition_holds_2 : i ≠ l := hi
    rcases lt_or_gt_of_ne intermediate_valuation_condition_holds_2 with h | h
    · refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨i, by omega⟩ ?_)
      simp [intermediate_valuation_condition_holds_2, is_algebraic_of_polynomial_relation, gluing_at_succ, Submodule.mem_span_singleton_self]
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, Set.mem_Ici.2 h, rfl⟩)
  · refine sup_le (iSup_le fun i => ?_) (Submodule.span_mono (Set.image_mono fun i hi => ?_))
    · by_cases h : (i : ℕ) = l
      · simp [h, gluing_base_change_zero]
      · simp only [h, if_false, is_algebraic_of_polynomial_relation, gluing_at_succ]
        exact (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span ⟨i, h, is_algebraic_of_polynomial_relation i⟩)
    · simp only [Set.mem_Ici] at hi
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      omega

theorem prime_power_generator_estimate (k : ℕ →₀ ℤ) : (X.sq_box_card_le_pow k).exi_145 = X.C.norm_kronecker_eq_mul (-((X.linear_fraction_generators_structure k).mem.toLp (Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials k))) := rfl

theorem single_descent_eq_smul (l n : ℕ) :
    (X.sq_box_card_le_pow (Finsupp.single l (n : ℤ))).exi_145 = (n : ℝ≥0) • X.ζ (hyp 1 l) := by
  have coefficient_linear_map_3 : Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials (Finsupp.single l (n : ℤ)) =
      ((n : ℝ≥0) : ℝ) • Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials (Finsupp.single l 1) := by
    funext x
    unfold Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials
    simp [Finsupp.sum_single_index]
  rw [prime_power_generator_estimate, MemLp.toLp_congr _ ((X.linear_fraction_generators_structure (Finsupp.single l 1)).mem.const_smul ((n : ℝ≥0) : ℝ))
    (Filter.Eventually.of_forall fun x => congrFun coefficient_linear_map_3 x),
    MemLp.toLp_const_smul _ (X.linear_fraction_generators_structure (Finsupp.single l 1)).mem, ← smul_neg, X.C.kronecker_norm_nonneg_smul, ← prime_power_generator_estimate,
    show X.sq_box_card_le_pow (Finsupp.single l 1) = X.padic_value_prime_zpow l from rfl, X.prime_power_component_eq_zeta]

theorem weighted_character_sum_bound (s : Finset ℕ) (c : ℕ → ℝ≥0) (N : ℕ → WeightedIrreducibilityBounds p m) (hN : ∀ l, MatrixSplittingConditions (1 : fib_100 p m) (N l)) :
    Cone (X.ζ '' {N | MatrixSplittingConditions (1 : fib_100 p m) N}) (prime_power_fiber_scaling_finset_sum s fun l => c l • X.ζ (N l)) := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => exact Cone.zero
  | cons l L ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact Cone.box (Cone.smul _ (Cone.gen ⟨N l, hN l, rfl⟩)) ih

theorem box_mem_spectral_cone (k : ℕ →₀ ℤ) : Cone (X.ζ '' {N | MatrixSplittingConditions (1 : fib_100 p m) N}) (X.sq_box_card_le_pow k).up := by
  induction k using Finsupp.induction with
  | zero =>
    rw [PrimeDensity_4.lie_equations_linearized_chart X (k := 0) (fun l => le_refl _)]
    exact weighted_character_sum_bound X _ _ _ fun l => lie_equations_mem_linearized_chart l
  | single_add a b f _ _ ih =>
    rw [PrimeDensity_4.box_lift_add]
    refine Cone.box ?_ ih
    rcases le_or_gt 0 b with hb | hb
    · rw [PrimeDensity_4.lie_equations_linearized_chart X (k := Finsupp.single a b) fun l => by
        by_cases h : a = l <;> simp [Finsupp.single_apply, h, hb]]
      exact weighted_character_sum_bound X _ _ _ fun l => lie_equations_mem_linearized_chart l
    · have hs : Finsupp.single a b = -Finsupp.single a (((-b).toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (by omega), Finsupp.single_neg, neg_neg]
      rw [hs, X.character_neg]
      show Cone _ (X.sq_box_card_le_pow (Finsupp.single a (((-b).toNat : ℕ) : ℤ))).exi_145
      rw [single_descent_eq_smul]
      exact Cone.smul _ (Cone.gen ⟨hyp 1 a, hyp_adjoint_spectral a, rfl⟩)

def lattice_lp_function (k : ℕ →₀ ℤ) : Lp ℝ 2 X.C.ν := (X.linear_fraction_generators_structure k).mem.toLp (Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials k)

theorem generators_add_eq_box (k k' : ℕ →₀ ℤ) : Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials (k + k') = Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials k + Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials k' := by
  funext x
  unfold Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ c₁ c₂ => by push_cast; ring)]
  rfl

theorem measure_index_add (k k' : ℕ →₀ ℤ) : lattice_lp_function X (k + k') = lattice_lp_function X k + lattice_lp_function X k' := by
  unfold lattice_lp_function
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => congrFun (generators_add_eq_box k k') x)

theorem single_eq_real_smul (a : ℕ) (b : ℤ) : lattice_lp_function X (Finsupp.single a b) = (b : ℝ) • lattice_lp_function X (Finsupp.single a 1) := by
  have coefficient_linear_map_3 : Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials (Finsupp.single a b) = (b : ℝ) • Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials (Finsupp.single a 1) := by
    funext x
    unfold Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials
    simp [Finsupp.sum_single_index]
  unfold lattice_lp_function
  rw [MemLp.toLp_congr _ ((X.linear_fraction_generators_structure (Finsupp.single a 1)).mem.const_smul (b : ℝ))
    (Filter.Eventually.of_forall fun x => congrFun coefficient_linear_map_3 x), MemLp.toLp_const_smul]

theorem chart_inf_eq_bot_of_separating_coordinate {a l : ℕ} (dependent_of_height_axioms : a ≠ l) : map_aeval_eq_zero_of_ker_le (lie_preservation_equations a : weighted_polynomial_submodule_of_lattice_pairs p m) ⊓ map_aeval_eq_zero_of_ker_le (lie_preservation_equations l) = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨h1, h2⟩
  rw [Submodule.mem_bot]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 h2
  have h := congrArg (fun v : weighted_polynomial_submodule_of_lattice_pairs p m => v a) hd
  simp [Finsupp.single_apply, Ne.symm dependent_of_height_axioms] at h
  simp [← h]

theorem lie_chart_pair_bound (l : ℕ) : 0 < weighted_pair_bound (map_aeval_eq_zero_of_ker_le (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) ⊥ := by
  rw [← gluing_at_succ, weighted_pair_bound_eq_level (primitive_of_coordinate_one (l := l) (by simp)) le_rfl]
  positivity

theorem inf_lie_chart_pair_bound (a l : ℕ) :
    inner ℝ (lattice_lp_function X (Finsupp.single a 1)) (lattice_lp_function X (Finsupp.single l 1)) =
      κ * weighted_pair_bound (map_aeval_eq_zero_of_ker_le (lie_preservation_equations a : weighted_polynomial_submodule_of_lattice_pairs p m) ⊓ map_aeval_eq_zero_of_ker_le (lie_preservation_equations l)) ⊥ := by
  rw [← X.C.bilinear_form_eq_inner]
  show matrix_family_bilinear_form (X.padic_value_prime_zpow a).up (X.padic_value_prime_zpow l).up = _
  rw [X.padic_value_prime_zpow_up, X.padic_value_prime_zpow_up]
  exact X.exists_bihomogeneous_coordinates.pairing_eq_scaled_inf _ _ (Submodule.fg_span_singleton _) (Submodule.fg_span_singleton _)

theorem lie_chart_pair_bound_aux (k : ℕ →₀ ℤ) (l : ℕ) :
    inner ℝ (lattice_lp_function X k) (lattice_lp_function X (Finsupp.single l 1)) = (k l : ℝ) * (κ * weighted_pair_bound (map_aeval_eq_zero_of_ker_le (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) ⊥) := by
  induction k using Finsupp.induction with
  | zero =>
    have h0 : lattice_lp_function X 0 = 0 := by
      have h := measure_index_add X 0 0
      rw [add_zero] at h
      exact left_eq_add.1 h
    simp [h0]
  | single_add a b f _ _ ih =>
    rw [measure_index_add, inner_add_left, single_eq_real_smul, real_inner_smul_left, inf_lie_chart_pair_bound, ih]
    by_cases dependent_of_height_axioms : a = l
    · subst dependent_of_height_axioms
      simp only [inf_idem, Finsupp.add_apply, Finsupp.single_eq_same]
      push_cast
      ring
    · rw [chart_inf_eq_bot_of_separating_coordinate dependent_of_height_axioms, Finsupp.add_apply, Finsupp.single_apply, if_neg dependent_of_height_axioms]
      have hr : weighted_pair_bound (⊥ : WeightedIrreducibilityBounds p m) ⊥ = 0 := by
        unfold weighted_pair_bound
        simp
      rw [hr]
      push_cast
      ring

theorem slice_measure_singleton_zero (hκ : 0 < κ) {k : ℕ →₀ ℤ} (hk : k ≠ 0) (a : ℝ) : (X.sq_box_card_le_pow k).up.exists_computable_theta_level {a} = 0 := by
  have hN : RelatedMatrixImages (X.sq_box_card_le_pow k).up := X.exists_bihomogeneous_coordinates.normal 1 _ (box_mem_spectral_cone X k)
  have eva_108 : (isi_100 (X.sq_box_card_le_pow k).up ^ 2).toNNReal ≠ 0 := by
    intro h0
    obtain ⟨l, hl⟩ : ∃ l, k l ≠ 0 := by
      by_contra szp_100
      push_neg at szp_100
      exact hk (Finsupp.ext szp_100)
    have h1 : isi_100 (X.sq_box_card_le_pow k).up ^ 2 = 0 := le_antisymm (Real.toNNReal_eq_zero.1 h0) (sq_nonneg _)
    have hF : lattice_lp_function X k = 0 := by
      have h2 : inner ℝ (lattice_lp_function X k) (lattice_lp_function X k) = 0 := by
        rw [← X.C.bilinear_form_eq_inner]
        show matrix_family_bilinear_form (X.sq_box_card_le_pow k).up (X.sq_box_card_le_pow k).up = 0
        rw [pairing_self_eq_norm_sq, h1]
      exact inner_self_eq_zero.1 h2
    have h3 := lie_chart_pair_bound_aux X k l
    rw [hF, inner_zero_left] at h3
    have hr := lie_chart_pair_bound (p := p) (m := m) l
    have exists_compatible_local_transform : (k l : ℝ) ≠ 0 := by exact_mod_cast hl
    exact mul_ne_zero exists_compatible_local_transform (by positivity) h3.symm
  rw [show (X.sq_box_card_le_pow k).up.exists_computable_theta_level = _ from hN]
  exact ProbabilityTheory.gaussianReal_absolutelyContinuous 0 eva_108 Real.volume_singleton

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.LocalMeasureContinuity
