import P.FieldRangeLeOfRatiosGenerate_M86899
import P.ExistsMaximalIdealOfValuation_M51192
import P.AdjointSubEqSmulImaginaryUnit_M99945
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.ValuationRestriction_2
open MvPolynomial IntermediateField Set
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J (eval_complexity_bound)

theorem height_data_reindex (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (derivation_of_leibniz_1 : UniformBounds_1.theta_integrality_condition) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (uniform_points_polynomial_condition_1 : UniformPoints_1.subfield_generation_condition) : UniformPoints_1.valuation_conditions_comap_iff := by
  intro k K _ _ _ _ fg σ _ _ u D exists_valuation_comparison_family ac m m0 f polynomial_family_relation_of_det_bound
  obtain ⟨O, bounded_complexity_of_uniform_implication, nonarchimedean_sum_le_one_mul⟩ : ∃ O, UniformBounds_1.DualDerivationBasis k O ∧ ¬ UniformBounds_1.EtaleSolution D O m f 1 := by
    by_contra n
    exact polynomial_family_relation_of_det_bound fun O d => by_contra fun a => n ⟨O, d, a⟩
  obtain ⟨-, a2, a3⟩ := finite_bound_of_analytic_condition k K fg σ u D exists_valuation_comparison_family O bounded_complexity_of_uniform_implication
  obtain ⟨w, i, exists_monic_division_degree_bound, un⟩ := (dvd_of_locally_bounded_ratio k K fg σ u D exists_valuation_comparison_family O bounded_complexity_of_uniform_implication).resolve_left fun h => nonarchimedean_sum_le_one_mul (by
    clear nonarchimedean_sum_le_one_mul polynomial_family_relation_of_det_bound
    induction m, m0 using Nat.le_induction with
    | base => exact h f
    | succ n _ ih => simpa only [mul_one] using (a3 _ _ _ ih).2.1 _ _ _ (h 1))
  rw [a2 w i m f 1 exists_monic_division_degree_bound un, one_mul] at nonarchimedean_sum_le_one_mul
  obtain ⟨⟨D', h_loc_15331, -⟩, ch⟩ := exists_homogeneous_of_bounded_polynomial k K fg σ w exists_monic_division_degree_bound.1
  have derivation_coordinate_eq_sum : eval_complexity_bound D w * eval_complexity_bound D' u = 1 := ((ch u D exists_valuation_comparison_family).2 D' h_loc_15331 u).symm.trans (UniformBounds_1.ValuationMatrixData.eval_complexity_eq_one_of_dual exists_valuation_comparison_family.dual)
  have g1 : f * eval_complexity_bound D' u ^ m ∉ O := fun o => nonarchimedean_sum_le_one_mul (by
    have : f = f * eval_complexity_bound D' u ^ m * eval_complexity_bound D w ^ m := by rw [mul_assoc, ← mul_pow, mul_comm (eval_complexity_bound D' u), derivation_coordinate_eq_sum, one_pow, mul_one]
    rw [this, map_mul, map_pow]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 o))
  generalize hg : f * eval_complexity_bound D' u ^ m = g at g1
  have symmetric_shear_conjugation : g ≠ 0 := fun z => g1 (z ▸ zero_mem O)
  have g2 : (w i * g)⁻¹ ∈ O := by
    have := un.2.2 g⁻¹ (by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 g1)))
    rw [← O.valuation_le_one_iff, mul_inv, mul_comm, ← div_eq_mul_inv, map_div₀]
    exact div_le_one_of_le₀ this zero_le
  obtain ⟨θ, χ₀, top, local_congruence_of_intertwining, e0, c0, d0⟩ := (derivation_of_leibniz_1 k K fg σ O w i exists_monic_division_degree_bound).2 un
  let η : Option σ → K := fun o => o.elim θ w
  have projective_realization_bound : ∀ a : adjoin k (range w), algebraMap _ K a ∈ O → algebraMap _ K a ∈ derivation_order_submodule k O (η ∘ some) := fun a => shear_residue_pair exists_monic_division_degree_bound.2.1 exists_monic_division_degree_bound.2.2 un.1 a a.2
  have mem : ∀ P : MvPolynomial (Option σ) k, aeval η P ∈ O := aeval_mem_valuation_subring_2 bounded_complexity_of_uniform_implication.2 fun o => by
    cases o
    exacts [root_eq_zero_or_mem O local_congruence_of_intertwining e0 c0, UniformBounds_1.ValuationMatrixData.mem_of_valuation_eq_one exists_monic_division_degree_bound.2.1 exists_monic_division_degree_bound.2.2 _]
  obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_column_choice_for_det_product O θ χ₀ (derivation_order_submodule k O η) local_congruence_of_intertwining e0 c0 d0 (fun a o => by
    obtain ⟨P, Q, v, e⟩ := projective_realization_bound a o
    exact ⟨rename some P, rename some Q, by rwa [aeval_rename], by rwa [aeval_rename, aeval_rename]⟩)
    ⟨X none, 1, by rw [map_one, map_one], by rw [map_one, one_mul, aeval_X]; rfl⟩ _ (top.ge mem_top) g2
  obtain ⟨A, B, quadratic_residual_le_two, eA⟩ := mem_derivation_order_submodule s1 s2 mul_vec_eq_zero_of_det_ne_zero
  obtain ⟨ψ, Q, h_loc_2068, e1, d1⟩ := exists_common_denominator η χ₀ fun n => projective_realization_bound _ (c0 n)
  have e2 : aeval η ψ = 0 := e1.trans (mul_eq_zero_of_right _ e0)
  have d2 : O.valuation (aeval η (pderiv none ψ)) = 1 := by
    rw [d1, map_mul, h_loc_2068, one_mul]
    exact d0
  obtain ⟨ist_101, ite_101⟩ := (uniform_points_polynomial_condition_1 k K σ).2 η exists_monic_division_degree_bound.1.1
  obtain ⟨χ, chart_zero, ir⟩ := ite_101 fun z => by
    rw [(Submodule.eq_bot_iff _).1 z ψ (RingHom.mem_ker.2 e2), map_zero, map_zero, map_zero] at d2
    exact zero_ne_one d2
  obtain ⟨ρ, rfl⟩ := Ideal.mem_span_singleton.1 ((ist_101 χ chart_zero ir).le (RingHom.mem_ker.2 e2))
  have h_cont_100 : aeval η χ = 0 := RingHom.mem_ker.1 chart_zero
  rw [pderiv_mul, map_add, map_mul _ χ, h_cont_100, zero_mul, add_zero] at d2
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_maximal_ideal_of_valuation mem (G := pderiv none χ * ρ * B) (by rw [map_mul, map_mul, d2, quadratic_residual_le_two, one_mul])
  rw [map_mul, map_mul] at bracket_quadratic_form_le
  refine ⟨η, q, χ, A, B, i, D', ?_, h_loc_15331, ir, h_cont_100, definable_formula_exists_arrays χ (by rw [h_cont_100, map_zero]; exact zero_lt_one), left_ne_zero_of_mul (left_ne_zero_of_mul bracket_quadratic_form_le), right_ne_zero_of_mul bracket_quadratic_form_le,
    (eval_X _).symm.trans (definable_formula_exists_arrays (X (some i)) (by rw [aeval_X]; exact exists_monic_division_degree_bound.2.1)), ?_⟩
  · have : range η = range w ∪ {θ} := by
      rw [Option.range_eq, union_singleton]
      rfl
    rw [this, ← adjoin_adjoin_left, top]
    rfl
  · rw [mul_assoc, hg, eA]
    change _ = w i * _ * _
    field_simp [un.1, symmetric_shear_conjugation]
end UniformPoints_1.ValuationRestriction_2
