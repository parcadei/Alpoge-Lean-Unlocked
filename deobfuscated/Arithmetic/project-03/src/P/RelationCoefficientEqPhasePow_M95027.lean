import P.PermutedCoordinateMatrix_M68816
import P.SumOverDeterminantFiber_M70795
import P.ThetaValueFactorization_M02744

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1 Module

variable {g M : ℕ}

open Submodule in
private theorem finite_adjoin_rank_bound {K ι : Type} [Field K] [Algebra K ℂ] [Fintype ι] {y : ι → ℂ} {n : ι → ℕ}
    (hn : ∀ i, 2 ≤ n i) (h : ∀ i, y i ^ n i ∈ span K (insert 1 (Set.range y))) :
    FiniteDimensional K (IntermediateField.adjoin K (Set.range y)) ∧
      finrank K (IntermediateField.adjoin K (Set.range y)) ≤ ∏ i, n i := by
  classical
  let W := span K (Set.range fun e : ∀ i, Fin (n i) => ∏ i, y i ^ (e i : ℕ))
  have mono : ∀ d (e : ι → ℕ), ∑ i, e i < d → ∏ i, y i ^ e i ∈ W := fun d => by
    induction d with
    | zero => simp
    | succ d ih =>
      intro e he
      by_cases! k : ∀ i, e i < n i
      · exact subset_span ⟨fun i => ⟨e i, k i⟩, rfl⟩
      obtain ⟨i, hi⟩ := k
      obtain ⟨e, rfl⟩ := exists_add_of_le (show Pi.single i (n i) ≤ e from fun j => by
        by_cases c : j = i <;> simp [c, hi])
      have single : ∀ j m, ∏ l, y l ^ (Pi.single j m + e : ι → ℕ) l = y j ^ m * ∏ l, y l ^ e l := fun j m => by
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
        simp [Pi.single_apply]
      have := hn i
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true] at he
      rw [single]
      refine (span_le (p := W.comap (LinearMap.mulRight K _))).2 ?_ (h i)
      rintro _ (rfl | ⟨j, rfl⟩)
      · simpa using ih e (by omega)
      · have := ih (Pi.single j 1 + e) (by simp [Finset.sum_add_distrib]; omega)
        rwa [single, pow_one] at this
  have le : (Algebra.adjoin K (Set.range y)).toSubmodule ≤ W := by
    rw [Algebra.adjoin_eq_span, span_le]
    intro x hx
    obtain ⟨e, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 hx
    exact mono _ e (Nat.lt_succ_self _)
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range _)
  have fin := Submodule.finiteDimensional_of_le le
  rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x hx => (IsIntegral.of_mem_of_fg _
    (Module.Finite.iff_fg.1 fin) x (Algebra.subset_adjoin hx)).isAlgebraic] at le fin
  exact ⟨fin, (finrank_mono le).trans ((finrank_range_le_card _).trans (by simp))⟩

private theorem theta_coefficient_phase {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) (M₀ : M ≠ 0)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (n : ℤ) (r : FiniteRelationWitnesses (Fin g) M), EvenAutomorphicFunctionConditions Ω (torsion_card_le_degree_pow M l) = ex (1 / M ^ 2) ^ n * theta_coefficient M Ω r := by
  have e : field_range_le_of_ratios_generate (0 : FiniteRelationWitnesses (Fin g) 1) = 0 := by ext <;> simp [field_range_le_of_ratios_generate]
  simpa [generic_point_eq_orbit_eval h, trdeg_of_independent_coordinate_polynomials, e, sym, AdjointGeneratingTriple.ex_zero_2] using normalized_generic_point_eq_exp h M₀ (one_dvd M) l 0

private theorem level_phase_refinement {k : ℕ} (N₀ : M * k ≠ 0) :
    ex (1 / M ^ 2) = ex (1 / (M * k : ℕ) ^ 2) ^ ((k : ℤ) ^ 2) := by
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul N₀)
  have : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul N₀)
  rw [← ex_int_mul]
  congr 1
  push_cast
  field_simp

private theorem relation_coefficient_eq_phase_pow (b : FiniteRelationWitnesses (Fin g) M) :
    complex_relation_coefficient b = ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) := by
  rw [← zpow_natCast, ← ex_int_mul, complex_relation_coefficient]
  congr 1
  simp only [complex_of_rooted_direction_system, field_range_le_of_ratios_generate, dotProduct]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

open AdjointGeneratingTriple in
private theorem exists_theta_fourth_power_expansion {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) : ∃ c : FiniteRelationWitnesses (Fin g) 2 → ℂ,
    (∀ x, Fintype.card (FiniteRelationWitnesses (Fin g) 2) * EvenAutomorphicFunctionConditions Ω ((1 / 2 : ℝ) • x) ^ 4 = ∑ b, c b * exi_109 2 Ω x b) ∧
      ∀ b x, c b * exi_109 2 Ω x b = ∑ d : FiniteRelationWitnesses (Fin g) 2, ex (-2 * sym (field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier (up d))) *
        (ex ((up d).1 ⬝ᵥ (up d).2 : ℤ) * (ex (sym (exists_kernel_vector_or_bounded_multiplier (up d)) x) * EvenAutomorphicFunctionConditions Ω ((1 / 2 : ℝ) • (x + exists_kernel_vector_or_bounded_multiplier (up d))) ^ 4)) := by
  have integral_of_derivation_valuation_bounds : DifferentiablePointGerm Ω 1 fun x => EvenAutomorphicFunctionConditions Ω ((1 / 2 : ℝ) • x) ^ 4 := by
    simpa only [add_zero, pow_succ, pow_zero, one_mul] using automorphic_product_half h (a := 0) (b := 0) (c := 0) (d := 0) (by simp)
  choose c hc using exists_smul_translate_of_periodic (m := 2) h even_two integral_of_derivation_valuation_bounds fun l => funext fun x => by
    rw [trdeg_of_independent_coordinate_polynomials, smul_add, smul_smul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, one_smul, automorphic_norm_formula h, ← quadratic_exp_invariant_int_shift,
      ← determinant_product_equations_add, mul_pow, ← mul_assoc, ← zpow_natCast (ex _), ← ex_int_mul, ← determinant_product_equations_add,
      ex_eq_of_sub_even (t := 0) (2 * (l.1 ⬝ᵥ l.2)), ex_zero_2, one_mul]
    rw [sym_smul_left, sym_smul_right_2]
    push_cast
    ring
  refine ⟨c, fun x => ?_, fun b x => ?_⟩
  · exact (congrFun (sum_relation_operators (m := 2) (F := fun x => EvenAutomorphicFunctionConditions Ω ((1 / 2 : ℝ) • x) ^ 4)) x).symm.trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ => generic_point_eq_orbit_eval h x b ▸ congrFun (hc b) x))
  · rw [generic_point_eq_orbit_eval h]
    refine (congrFun (hc b) x).symm.trans ?_
    simp only [P, S, trdeg_of_independent_coordinate_polynomials, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul]

theorem theta_ratio_mem_subfield {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) {κ : ℂ} (infinite_place_bounds_1 : κ ≠ 0) {K : Subfield ℂ}
    (four : ∀ d : FiniteRelationWitnesses (Fin g) 4, EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate d) / κ ∈ K) (M₀ : M ≠ 0) (hM : 4 ∣ M) (root : ex (1 / M ^ 2) ∈ K)
    (r : FiniteRelationWitnesses (Fin g) M) : (theta_coefficient M Ω r / κ) ^ 4 ∈ Submodule.span K (Set.range fun r => theta_coefficient M Ω r / κ) := by
  obtain ⟨c, hc, hc'⟩ := exists_theta_fourth_power_expansion h
  have card : (Fintype.card (FiniteRelationWitnesses (Fin g) 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have small : ex (1 / (4 : ℕ) ^ 2) ∈ K := by
    obtain ⟨j, rfl⟩ := hM
    exact level_phase_refinement M₀ ▸ zpow_mem root _
  have phase : ∀ (n : ℤ) l l', ex (n * sym (torsion_card_le_degree_pow 4 l) (torsion_card_le_degree_pow (ν := Fin g) 4 l')) ∈ K := fun n l l' => by
    convert zpow_mem small (n * (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1)) using 1
    rw [← ex_int_mul, torsion_card_le_degree_pow, torsion_card_le_degree_pow, AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_smul_right_2, AdjointGeneratingTriple.sym_lattice_embedding]
    congr 1
    push_cast
    ring
  have linear_height_estimate : ∀ l, exists_kernel_vector_or_bounded_multiplier l = torsion_card_le_degree_pow (ν := Fin g) 4 ((4 : ℤ) • l) := fun l => by
    rw [torsion_card_le_degree_pow, AdjointGeneratingTriple.period_pair_smul_1, smul_smul]
    norm_num
  have mat_110 : ∀ l, torsion_card_le_degree_pow 2 l = torsion_card_le_degree_pow (ν := Fin g) 4 ((2 : ℤ) • l) := fun l => by
    rw [torsion_card_le_degree_pow, torsion_card_le_degree_pow, AdjointGeneratingTriple.period_pair_smul_1, smul_smul]
    norm_num
  have coeff : ∀ b, c b / κ ^ 3 ∈ K := fun b => by
    obtain ⟨b', hb⟩ := Function.ne_iff.1 (normalized_point_ne_zero h even_two two_ne_zero 0)
    rw [generic_point_eq_orbit_eval h, trdeg_of_independent_coordinate_polynomials, zero_add] at hb
    have ne : exi_109 2 Ω (torsion_card_le_degree_pow 2 (AdjointGeneratingTriple.up b' - AdjointGeneratingTriple.up b)) b ≠ 0 := by
      have e : torsion_card_le_degree_pow 2 (AdjointGeneratingTriple.up b' - AdjointGeneratingTriple.up b) + field_range_le_of_ratios_generate b = field_range_le_of_ratios_generate b' := by
        rw [AdjointGeneratingTriple.integral_generator_mod_prime, AdjointGeneratingTriple.integral_generator_mod_prime, torsion_card_le_degree_pow, ← smul_add, ← AdjointGeneratingTriple.weierstrass_p_add, sub_add_cancel]
      rw [generic_point_eq_orbit_eval h, trdeg_of_independent_coordinate_polynomials, e]
      exact mul_ne_zero (AdjointGeneratingTriple.ex_pow_succ_ne_zero _) (right_ne_zero_of_mul hb)
    have e := hc' b (torsion_card_le_degree_pow 2 (AdjointGeneratingTriple.up b' - AdjointGeneratingTriple.up b))
    generalize AdjointGeneratingTriple.up b' - AdjointGeneratingTriple.up b = l at ne e
    have value : exi_109 2 Ω (torsion_card_le_degree_pow 2 l) b / κ ∈ K := by
      obtain ⟨n, r, e⟩ := normalized_generic_point_eq_exp h four_ne_zero (by norm_num : 2 ∣ 4) ((2 : ℤ) • l) b
      rw [mat_110, e, mul_div_assoc]
      exact mul_mem (zpow_mem small n) (four r)
    have sum : c b * exi_109 2 Ω (torsion_card_le_degree_pow 2 l) b / κ ^ 4 ∈ K := by
      rw [e, Finset.sum_div]
      refine sum_mem fun d _ => ?_
      have e' : (1 / 2 : ℝ) • (torsion_card_le_degree_pow 2 l + exists_kernel_vector_or_bounded_multiplier (AdjointGeneratingTriple.up d)) = torsion_card_le_degree_pow 4 (l + (2 : ℤ) • AdjointGeneratingTriple.up d) := by
        rw [torsion_card_le_degree_pow, torsion_card_le_degree_pow, AdjointGeneratingTriple.weierstrass_p_add, AdjointGeneratingTriple.period_pair_smul_1]
        push_cast
        module
      obtain ⟨n, r, e''⟩ := theta_coefficient_phase h four_ne_zero (l + (2 : ℤ) • AdjointGeneratingTriple.up d)
      rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, ← div_pow, e', e'', mul_div_assoc]
      refine mul_mem ?_ (mul_mem (AdjointGeneratingTriple.quadratic_exp_invariant_int_shift _ ▸ zpow_mem (neg_mem (one_mem _)) _) (mul_mem ?_
        (pow_mem (mul_mem (zpow_mem small n) (four r)) 4)))
      · have := phase (-2) ((2 : ℤ) • AdjointGeneratingTriple.up b) ((4 : ℤ) • AdjointGeneratingTriple.up d)
        rwa [← linear_height_estimate, ← mat_110, torsion_card_le_degree_pow, ← AdjointGeneratingTriple.integral_generator_mod_prime, Int.cast_neg, Int.cast_ofNat] at this
      · simpa only [← linear_height_estimate, ← mat_110, Int.cast_one, one_mul] using phase 1 ((4 : ℤ) • AdjointGeneratingTriple.up d) ((2 : ℤ) • l)
    convert div_mem sum value using 1
    field_simp
  have mem : ∀ b, exi_109 2 Ω (torsion_card_le_degree_pow M ((2 : ℤ) • AdjointGeneratingTriple.up r)) b / κ ∈
      Submodule.span K (Set.range fun r => theta_coefficient M Ω r / κ) := fun b => by
    obtain ⟨n, r, e⟩ := normalized_generic_point_eq_exp h M₀ (dvd_trans (by norm_num : 2 ∣ 4) hM) ((2 : ℤ) • AdjointGeneratingTriple.up r) b
    rw [e, mul_div_assoc]
    exact Submodule.smul_mem _ (⟨_, zpow_mem root n⟩ : K) (Submodule.subset_span ⟨r, rfl⟩)
  rw [torsion_card_le_degree_pow, AdjointGeneratingTriple.period_pair_smul_1, smul_comm, ← AdjointGeneratingTriple.integral_generator_mod_prime] at mem
  have e₁ := hc (((2 : ℤ) : ℝ) • field_range_le_of_ratios_generate r)
  rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one_smul] at e₁
  have e : (theta_coefficient M Ω r / κ) ^ 4 = Fintype.card (FiniteRelationWitnesses (Fin g) 2) * EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate r) ^ 4 /
      (κ ^ 4 * Fintype.card (FiniteRelationWitnesses (Fin g) 2)) := by
    rw [theta_coefficient]
    field_simp
  rw [e, e₁, Finset.sum_div]
  refine sum_mem fun b _ => ?_
  convert Submodule.smul_mem _ (⟨_, div_mem (coeff b) (natCast_mem K (Fintype.card (FiniteRelationWitnesses (Fin g) 2)))⟩ : K)
    (mem b) using 1
  simp only [Subfield.smul_def, smul_eq_mul]
  field_simp

theorem exists_field_for_embedded_coordinates (M₀ : M ≠ 0) (h₄ : 4 ∣ M) {k : ℕ} (hk : k ≠ 0) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (h : Siegel_1 Ω) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L)
    (hy : embedded_coordinate_condition i (theta_value_at_level M Ω) y) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (z : AlgebraicPeriodData g (M * k) L'),
      z.Ω = Ω ∧ z.i.comp (algebraMap L L') = i ∧ finrank L L' ≤ dimension_size_bound g (M * k) := by
  obtain ⟨κ, hκ⟩ := hy
  have N₀ : M * k ≠ 0 := mul_ne_zero M₀ hk
  have value : ∀ b : FiniteRelationWitnesses (Fin g) M,
      ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) * theta_coefficient M Ω b = κ * i (y b) := fun b =>
    relation_coefficient_eq_phase_pow b ▸ (theta_value_factorization h.1 b).symm.trans (congrFun hκ b)
  have infinite_place_bounds_1 : κ ≠ 0 := by
    rintro rfl
    refine normalized_point_ne_zero (Ω := Ω) h (even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)) M₀ 0 (funext fun b => ?_)
    have e : EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b) = 0 :=
      (mul_eq_zero.1 ((value b).trans (zero_mul _))).resolve_left (pow_ne_zero _ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _))
    rw [generic_point_eq_orbit_eval h, trdeg_of_independent_coordinate_polynomials, zero_add, e, mul_zero, Pi.zero_apply]
  let := i.toAlgebra
  let u : Unit → ℂ := fun _ => ex (1 / (M * k : ℕ) ^ 2)
  obtain ⟨integrable_point_shift_base, le₁⟩ := finite_adjoin_rank_bound (K := L) (y := u) (n := fun _ => 2 * (M * k) ^ 2)
    (fun _ => Nat.le_mul_of_pos_right 2 (by positivity)) fun _ => by
      have : ((M * k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
      rw [← zpow_natCast, ← ex_int_mul, AdjointGeneratingTriple.ex_eq_of_sub_even (t := 0) 1 (by
        rw [Int.cast_natCast, Nat.cast_mul 2, Nat.cast_pow]
        field_simp
        norm_num), AdjointGeneratingTriple.ex_zero_2]
      exact Submodule.subset_span (Set.mem_insert _ _)
  set E := IntermediateField.adjoin L (Set.range u)
  have root : ex (1 / (M * k : ℕ) ^ 2) ∈ E := IntermediateField.subset_adjoin _ _ ⟨(), rfl⟩
  have frame_root_cubic_eq_zero : ex (1 / M ^ 2) ∈ E := level_phase_refinement N₀ ▸ zpow_mem root _
  have four : ∀ d : FiniteRelationWitnesses (Fin g) 4, EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate d) / κ ∈ E := fun d => by
    obtain ⟨j, hj⟩ := h₄
    have e : field_range_le_of_ratios_generate d = torsion_card_le_degree_pow M ((j : ℤ) • AdjointGeneratingTriple.up d) := by
      have : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
      rw [AdjointGeneratingTriple.integral_generator_mod_prime, torsion_card_le_degree_pow, AdjointGeneratingTriple.period_pair_smul_1, smul_smul, hj]
      congr 1
      push_cast
      field_simp
    obtain ⟨n, r, e'⟩ := theta_coefficient_phase h M₀ ((j : ℤ) • AdjointGeneratingTriple.up d)
    rw [e, e', mul_div_assoc]
    refine mul_mem (zpow_mem frame_root_cubic_eq_zero n) ?_
    convert div_mem (E.algebraMap_mem (y r)) (pow_mem frame_root_cubic_eq_zero (∑ i, (r.1 i : ℕ) * (r.2 i : ℕ))) using 1
    rw [div_eq_div_iff infinite_place_bounds_1 (pow_ne_zero _ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _)), mul_comm, value, mul_comm]
    rfl
  let x : FiniteRelationWitnesses (Fin g) (M * k) → ℂ := fun r => theta_coefficient (M * k) Ω r / κ
  obtain ⟨integrable_base_shift_point, le₂⟩ := finite_adjoin_rank_bound (K := E) (y := x) (n := fun _ => 4) (fun _ => by norm_num) fun r =>
    Submodule.span_mono (Set.subset_insert _ _)
      (theta_ratio_mem_subfield h infinite_place_bounds_1 (K := E.toSubfield) four N₀ (h₄.mul_right k) root r)
  set F := IntermediateField.adjoin E (Set.range x)
  have : FiniteDimensional L F := FiniteDimensional.trans L E F
  refine ⟨F, inferInstance, NumberField.of_module_finite L F, inferInstance,
    ⟨Ω, algebraMap F ℂ, fun r => ⟨x r, IntermediateField.subset_adjoin _ _ ⟨r, rfl⟩⟩, h,
      ⟨algebraMap E F ⟨_, root⟩, rfl⟩, κ, infinite_place_bounds_1, funext fun r => (mul_div_cancel₀ _ infinite_place_bounds_1).symm⟩, rfl, rfl, ?_⟩
  have := Module.Free.of_divisionRing E F
  rw [← finrank_mul_finrank L E F]
  exact Nat.mul_le_mul (le₁.trans_eq (by simp)) (le₂.trans_eq (by simp [two_mul, pow_add]))

end NumberFieldEmbeddings_1
