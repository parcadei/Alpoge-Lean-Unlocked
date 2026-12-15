import P.ExistsHomogeneousFraction_M57400
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace AlgebraicCoordinates_1.admissible_local_sections
open MvPolynomial hiding funext
open IntermediateField E291425
open ValuedFieldExtensions_6 (exists_intermediate_field_with_indep_generators trdeg_of_independent_coordinate_polynomials cardinal_le_trdeg_of_is_algebraic valuation_rank_le_cardinal)
open AlgebraicCoordinates_1.MarkedFrame (Lift TorusCoordinateRealization weighted_witt_matrix_condition opt vanishing_of_monomial_relations)
noncomputable section
variable {κ Ω τ : Type} [Field κ] [Field Ω] [Algebra κ Ω] {x : Fin 3 → Ω}

structure LieComparisonWitness (f : DifferentialLieComparison κ 2) (Y : Set (polynomial_jacobian_condition_1 → κ)) : Type where
  A : GeneratedDegreeBound κ 2
  B : GeneratedDegreeBound κ 2
  z : polynomial_jacobian_condition_1 → κ
  is_term_of_coordinate_selection : respects_degree_bound f A
  pB : respects_degree_bound f B
  deg : A.totalDegree = B.totalDegree
  mem : z ∈ Y
  n746359 : eval (z ∘ .inl) A ≠ 0
  power_bounds_of_rank_le : eval (z ∘ .inl) B ≠ 0
namespace LieComparisonWitness
variable {f : DifferentialLieComparison κ 2} {Y : Set (polynomial_jacobian_condition_1 → κ)}
def a (t : LieComparisonWitness f Y) : GeneratedDegreeBound κ 2 := t.A * C (eval (t.z ∘ .inl) t.B)
def b (t : LieComparisonWitness f Y) : GeneratedDegreeBound κ 2 := t.B * C (eval (t.z ∘ .inl) t.A)
def v (f : DifferentialLieComparison κ 2) (Y : Set (polynomial_jacobian_condition_1 → κ)) (x : Fin 3 → Ω) (t : LieComparisonWitness f Y) : Ω := aeval x t.a / aeval x t.b
theorem exists_polynomial_circuit_coefficients (t : LieComparisonWitness f Y) : t.a ≠ 0 := mul_ne_zero t.is_term_of_coordinate_selection.1.1 (C_ne_zero.2 t.power_bounds_of_rank_le)
theorem norm_bound_operator_action (t : LieComparisonWitness f Y) : t.a.IsHomogeneous t.A.totalDegree ∧ t.b.IsHomogeneous t.A.totalDegree ∧ t.b ≠ 0 :=
  ⟨t.is_term_of_coordinate_selection.1.2.mul (isHomogeneous_C _ _), by rw [t.deg]; exact t.pB.1.2.mul (isHomogeneous_C _ _),
    mul_ne_zero t.pB.1.1 (C_ne_zero.2 t.n746359)⟩
theorem ex (matrix_condition_of_eq_one : LieGeneratingWeights Y) {A B : GeneratedDegreeBound κ 2} (p : respects_degree_bound f A) (q : respects_degree_bound f B) (e : A.totalDegree = B.totalDegree) :
    ∃ t : LieComparisonWitness f Y, t.A = A ∧ t.B = B := by
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := matrix_condition_of_eq_one _ (p.1.mul q.1)
  rw [map_mul] at determinant_product_equations_of_fintype
  exact ⟨⟨A, B, z, p, q, e, map_zeta_ratio_inv_action, left_ne_zero_of_mul determinant_product_equations_of_fintype, right_ne_zero_of_mul determinant_product_equations_of_fintype⟩, rfl, rfl⟩
theorem the_104 [IsAlgClosed κ] (eventually_distance_bound_of_rationality : polynomial_field_relation_condition_1) (matrix_condition_of_eq_one : LieGeneratingWeights Y) {φ : Ω →ₐ[κ] Ω} (l : Lift f.F x φ) : weighted_witt_matrix_condition κ (v f Y x) φ := fun t => by
  obtain ⟨s, eA, eB⟩ := ex matrix_condition_of_eq_one (degree_bound_pullback eventually_distance_bound_of_rationality t.is_term_of_coordinate_selection) (degree_bound_pullback eventually_distance_bound_of_rationality t.pB) (by
    rw [(f.singular_etale_pull_degree t.is_term_of_coordinate_selection.1).2, (f.singular_etale_pull_degree t.pB.1).2, t.deg])
  refine ⟨s, eval (t.z ∘ .inl) t.B / eval (t.z ∘ .inl) t.A * (eval (s.z ∘ .inl) s.A / eval (s.z ∘ .inl) s.B), ?_⟩
  have s1 := (map_ne_zero (algebraMap κ Ω)).2 s.n746359
  have s2 := (map_ne_zero (algebraMap κ Ω)).2 s.power_bounds_of_rank_le
  have mul_vec_eq_zero_of_det_ne_zero := (map_ne_zero (algebraMap κ Ω)).2 t.n746359
  have determinant_product_equations_of_pos : aeval x s.B ≠ 0 := (map_ne_zero_iff _ l.ind).2 s.pB.1.1
  have det_102 : φ (aeval x t.A) = aeval x s.A := (l.ev _).trans (congrArg (aeval x) eA.symm)
  have dominates_ackermann_of_graded_generators : φ (aeval x t.B) = aeval x s.B := (l.ev _).trans (congrArg (aeval x) eB.symm)
  simp only [v, a, b, map_div₀, map_mul, aeval_C, AlgHom.commutes, Algebra.smul_def, det_102, dominates_ackermann_of_graded_generators]
  field_simp
theorem algebraic_independent_of_adjoin_eq_top (hx : AlgebraicIndependent κ x) (many : residue_polynomial_condition f) (matrix_condition_of_eq_one : LieGeneratingWeights Y) : ∃ s : Fin 3 → LieComparisonWitness f Y,
    ∀ (n : Fin 3 → ℤ) (c : κ), ∏ i, v f Y x (s i) ^ n i = algebraMap κ Ω c → n = 0 := by
  obtain ⟨E, e1, e2⟩ := exists_three_pairwise_nonassociate_primes many
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ i n, respects_degree_bound f (E i ^ n) ∧ (E i ^ n).totalDegree = (E i).totalDegree * n := fun i n =>
    have := CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous ((e1 i).2.1.2.pow n) (pow_ne_zero n (e1 i).1.ne_zero)
    ⟨⟨this.1, fun E' p q => (e1 i).2.2 E' p (p.dvd_of_dvd_pow q)⟩, this.2⟩
  choose s hA hB using fun i : Fin 3 => ex matrix_condition_of_eq_one (exists_uniform_valuation_bound_of_is_algebraic (i.1 + 1) (E 0).totalDegree).1 (exists_uniform_valuation_bound_of_is_algebraic 0 (E (i.1 + 1)).totalDegree).1
    (by rw [(exists_uniform_valuation_bound_of_is_algebraic _ _).2, (exists_uniform_valuation_bound_of_is_algebraic _ _).2, mul_comm])
  have d0 : (E 0).totalDegree ≠ 0 := fun z => (e1 0).1.2.1 (by
    have z0 := (e1 0).1.ne_zero
    obtain ⟨c, hc⟩ : ∃ c, E 0 = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 z⟩
    rw [hc] at z0 ⊢
    exact (C_ne_zero.1 z0).isUnit.map C)
  have le := multiplicative_independence_of_distinct_primes hx (fun i => (s i).a) (fun i => (s i).b) (fun i => E (i.1 + 1)) (fun i => ⟨(s i).exists_polynomial_circuit_coefficients, (e1 _).1, by
      have : E (i.1 + 1) ∣ (s i).A := by rw [hA]; exact dvd_pow_self _ d0
      exact this.mul_right _⟩) fun i j => ⟨fun z => by
      have : E (i.1 + 1) ∣ (s j).A := ((s j).power_bounds_of_rank_le.isUnit.map C).dvd_mul_right.1 z
      rw [hA] at this
      exact Fin.ext (Nat.succ_injective (e2 _ _ ((e1 _).1.dvd_of_dvd_pow this))), fun z => by
      have : E (i.1 + 1) ∣ (s j).B := ((s j).n746359.isUnit.map C).dvd_mul_right.1 z
      rw [hB] at this
      exact Nat.succ_ne_zero _ (e2 _ _ ((e1 _).1.dvd_of_dvd_pow this))⟩
  refine ⟨s, fun n c e => funext fun i => le_antisymm (le n c e i) (neg_nonpos.1 (le (-n) c⁻¹ ?_ i))⟩
  simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, map_inv₀]
  exact congrArg Inv.inv e
theorem homogeneous_system_of_integral_extension (hx : AlgebraicIndependent κ x) {kt : Subfield κ} (matrix_condition_of_eq_one : LieGeneratingWeights Y) (tt : cross_ratios_in_subfield f kt Y) : TorusCoordinateRealization kt (v f Y x) := fun P Q p q => by
  obtain ⟨N, D, n, -, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := exists_homogeneous_fraction_2 hx a b _ norm_bound_operator_action P
  obtain ⟨N', D', n', evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ := exists_homogeneous_fraction_2 hx a b _ norm_bound_operator_action Q
  replace le_one_sub_inv_mul : aeval (v f Y x) P * aeval x D = aeval x N := le_one_sub_inv_mul
  replace par_102 : aeval (v f Y x) Q * aeval x D' = aeval x N' := par_102
  obtain rfl : N = 0 := hx (by rw [← le_one_sub_inv_mul, p, zero_mul, map_zero])
  have d0 : aeval x D' ≠ 0 := (map_ne_zero_iff _ hx).2 def_100
  have n0 : N' ≠ 0 := fun z => mul_ne_zero q d0 (by rw [par_102, z, map_zero])
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := matrix_condition_of_eq_one _ (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous ((a2.mul blm_100).mul evr_100) (mul_ne_zero (mul_ne_zero a3 def_100) n0)).1
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at determinant_product_equations_of_fintype
  refine ⟨_, fun t => ?_, (mul_eq_zero.1 ((iterate_two_pow_le_ack _ determinant_product_equations_of_fintype.1.1).trans (map_zero _))).resolve_right determinant_product_equations_of_fintype.1.1,
    left_ne_zero_of_mul ((auxiliary_height_bound _ determinant_product_equations_of_fintype.1.2).trans_ne determinant_product_equations_of_fintype.2)⟩
  simp only [a, b, map_mul, eval_C]
  exact tt _ _ t.is_term_of_coordinate_selection t.pB t.deg z map_zeta_ratio_inv_action _ t.mem
end LieComparisonWitness

theorem intermediate_field_polynomial_criterion_9 : intermediate_field_polynomial_condition_68 := fun eventually_distance_bound_of_rationality log pair_property_of_singleton κ _ _ _ f d2 kt Y hc many matrix_condition_of_eq_one tt => by
  obtain ⟨Ω, _, _, _, x, hx, alg⟩ := exists_transcendence_basis κ
  obtain ⟨φ, -, hφ⟩ := eventually_distance_bound_of_rationality.2 κ Ω f d2 x hx alg
  have l1 := hφ 1
  rw [pow_one] at l1
  have l : Lift f.F x φ := by
    have exists_square_decomposition_of_quartic := l1
    rw [show (f.pow 1).F = f.F from funext fun i => DifferentialLieComparison.pull_identity _] at exists_square_decomposition_of_quartic
    exact exists_square_decomposition_of_quartic
  obtain ⟨W, analytic_tensor_entry, invariant_period_coefficient, wei_121⟩ := homogeneous_quotient_mem_subfield (κ := κ) (hx.ne_zero 0)
  have valuation_specialization_of_integral_generator := LieComparisonWitness.the_104 eventually_distance_bound_of_rationality matrix_condition_of_eq_one l
  obtain ⟨s, ind⟩ := LieComparisonWitness.algebraic_independent_of_adjoin_eq_top hx many matrix_condition_of_eq_one
  have pt := LieComparisonWitness.homogeneous_system_of_integral_extension hx matrix_condition_of_eq_one tt
  have v0 : ∀ t, LieComparisonWitness.v f Y x t ≠ 0 := fun t =>
    div_ne_zero ((map_ne_zero_iff _ hx).2 t.exists_polynomial_circuit_coefficients) ((map_ne_zero_iff _ hx).2 t.norm_bound_operator_action.2.2)
  have twm_100 : adjoin κ (Set.range (LieComparisonWitness.v f Y x)) ≤ W := adjoin_le_iff.2 (by
    rintro _ ⟨t, rfl⟩
    exact wei_121 _ _ _ t.norm_bound_operator_action.1 t.norm_bound_operator_action.2.1)
  generalize LieComparisonWitness.v f Y x = v at valuation_specialization_of_integral_generator ind pt v0 twm_100
  have fin : ∀ u ∈ adjoin κ (Set.range v), Transcendental κ u → IsAlgebraic κ⟮u⟯ (φ u) → cross_ratio_in_subfield f := fun u u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero =>
    pair_property_of_singleton κ Ω f d2 1 x φ u one_pos ⟨l1, isAlgebraic_algebraMap (⟨u, analytic_tensor_entry (twm_100 u1)⟩ : adjoin κ (exists_intermediate_field_with_indep_generators x)), mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ (analytic_tensor_entry (twm_100 u1))
  by_cases c : ∀ r ∈ exists_intermediate_field_with_indep_generators x, IsAlgebraic (adjoin κ (Set.range v)) r
  · exact (log κ _ _ Ω kt f.d f.F x φ v hc ⟨d2, f.hom, f.common_zero_eq_zero⟩ l c pt valuation_specialization_of_integral_generator
      ((trdeg_le_of_injective (inclusion twm_100) (inclusion_injective twm_100)).trans invariant_period_coefficient) ⟨s, fun i => v0 _, ind⟩).imp_right
      fun ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, _⟩ => fin u u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero
  push Not at c
  obtain ⟨_, ⟨i, j, rfl⟩, c⟩ := c
  have u1 : v (s 0) ∈ adjoin κ (Set.range v) := subset_adjoin _ _ ⟨_, rfl⟩
  have mem_subfield_of_algebraic_sequence : φ (v (s 0)) ∈ adjoin κ (Set.range v) := by
    obtain ⟨t, c, e⟩ := valuation_specialization_of_integral_generator (s 0)
    rw [e]
    exact IntermediateField.smul_mem _ (subset_adjoin κ (Set.range v) (Set.mem_range_self t))
  have triple_sub_one_mul_eq_zero : Transcendental κ (v (s 0)) := fun z => by
    obtain ⟨c, e⟩ := vanishing_of_monomial_relations (algebraMap κ Ω) z.isIntegral
    simpa using congrFun (ind ![1, 0, 0] c (by simp [Fin.prod_univ_three, e])) 0
  generalize v (s 0) = u at u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero
  refine .inr (fin _ u1 triple_sub_one_mul_eq_zero (by_contra fun n => ?_))
  have ite_101 : AlgebraicIndependent κ fun o : Option Unit => o.elim (φ u) fun _ => u :=
    opt (y := fun _ : Unit => u) ((algebraicIndependent_singleton_iff ()).2 triple_sub_one_mul_eq_zero) (by rwa [Set.range_const])
  have le : adjoin κ (Set.range fun o : Option Unit => o.elim (φ u) fun _ => u) ≤ adjoin κ (Set.range v) :=
    adjoin_le_iff.2 (by rintro _ ⟨_ | _, rfl⟩; exacts [mem_subfield_of_algebraic_sequence, u1])
  have r : x i / x j ∈ W := by simpa only [aeval_X] using wei_121 _ _ _ (isHomogeneous_X κ i) (isHomogeneous_X κ j)
  refine not_algebraically_independent_triple W invariant_period_coefficient _ (by simp) ?_ (opt (a := x i / x j) ite_101 fun q => c (IsAlgebraic.tower_top_of_subalgebra_le
    (A := (adjoin κ (Set.range fun o : Option Unit => o.elim (φ u) fun _ => u)).toSubalgebra)
    (B := (adjoin κ (Set.range v)).toSubalgebra) le q))
  rintro (_ | _ | _)
  exacts [r, twm_100 mem_subfield_of_algebraic_sequence, twm_100 u1]

end
end AlgebraicCoordinates_1.admissible_local_sections
