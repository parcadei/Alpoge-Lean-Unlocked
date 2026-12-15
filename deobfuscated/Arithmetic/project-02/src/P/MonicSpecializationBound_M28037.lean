import P.ModelLiftingPrinciples_M25476
import P.StableLiftResolutionOfSectionFrames_M67546
import P.GradientVarSubOne_M53121

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1 w_arith.ValuedFieldExtensions_1 w_arith.Hyperbolic_1 w_arith.dyadic_derivation_condition.FieldPolynomialRelations_1

namespace w_arith.uniform_bombieri_lang

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem normalized_aeval_mem_chart_1 (X : ProjectiveImageCriterion L K) (b : Fin (X.M + 1)) {A : MvPolynomial (Fin (X.M + 1)) L} {d : ℕ}
    (hA : A.IsHomogeneous d) : aeval X.x A / X.x b ^ d ∈ X.exists_chart_for_parameter_fiber b := by
  have h : aeval X.x A / X.x b ^ d = aeval (fun i => X.x i / X.x b) A := by
    simp_rw [div_eq_inv_mul]
    rw [aeval_scaled_algebra_map_of_homogeneous hA, inv_pow]
  rw [h, ProjectiveImageCriterion.exists_chart_for_parameter_fiber, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨A, rfl⟩

theorem monic_specialization_bound (X : ProjectiveImageCriterion L K) (T : Finset K) : ∃ (g : MvPolynomial (Fin (X.M + 1)) L) (d : ℕ),
    g.IsHomogeneous d ∧ aeval X.x g ≠ 0 ∧ ∀ a ∈ T, ∃ A : MvPolynomial (Fin (X.M + 1)) L, A.IsHomogeneous d ∧
      a * aeval X.x g = aeval X.x A := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, 0, isHomogeneous_one _ _, by simp, by simp⟩
  | insert a T _ ih =>
    obtain ⟨g, d, hg, hg0, hT⟩ := ih
    have ha : a ∈ IntermediateField.adjoin L (Set.range X.x) := X.integral_comparison_eq ▸ trivial
    obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff L X.x a).1 ha
    by_cases hQ : aeval X.x Q = 0
    · refine ⟨g, d, hg, hg0, fun c hc => (Finset.mem_insert.1 hc).elim (fun h => ?_) (hT c)⟩
      exact ⟨0, isHomogeneous_zero _ _ _, by simp [h, hQ]⟩
    have hP' := (homogenize_first_variable_is_homogeneous P).mul (isHomogeneous_X_pow (R := L) (0 : Fin (X.M + 1)) Q.totalDegree)
    have hQ' := (isHomogeneous_X_pow (R := L) (0 : Fin (X.M + 1)) P.totalDegree).mul (homogenize_first_variable_is_homogeneous Q)
    refine ⟨_, _, hg.mul hQ', by simp [aeval_homogenize_of_first_eq_one X.x_zero, X.x_zero, hg0, hQ], fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · refine ⟨_, hg.mul hP', ?_⟩
      simp only [map_mul, map_pow, aeval_X, aeval_homogenize_of_first_eq_one X.x_zero, X.x_zero, one_pow, one_mul, mul_one]
      rw [mul_left_comm, div_mul_cancel₀ _ hQ]
    · obtain ⟨A, hA, h⟩ := hT c hc
      exact ⟨_, hA.mul hQ', by rw [map_mul, map_mul _ A, ← h, mul_assoc]⟩

theorem valuation_ideal_criterion_5 : differential_coordinates_and_integrality := by
  rintro L K _ _ _ _ n T ⟨X₀⟩ hn
  obtain ⟨g, d, hg, hg0, hT⟩ := monic_specialization_bound X₀ T
  obtain ⟨X, hX⟩ := Log_1.resolution_condition_holds Log_1.iterate_syzygy_pair_preserves_predicate Log_1.ideal_character_condition_holds scheme_field_result
    (Log_1.finiteness_condition_holds ideal_field_criterion) L K X₀ n 1 d (fun _ => g) hn (fun _ => hg) ⟨0, hg0⟩
  refine ⟨X, fun b => (hX b).1, fun b q hq => ?_⟩
  obtain ⟨-, b₀, hb₀, h⟩ := hX b
  obtain ⟨z, e, l, hz, hD, -, hm, -⟩ := h q hq
  refine ⟨z, fun i => (hz i).1, hD, fun O hO hu a ha => ?_⟩
  obtain ⟨A, hA, h_le_6884⟩ := hT a ha
  have hx := X₀.x_ne b₀
  have h_loc_8439 : ∏ i, z i ^ e i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hz i).2.1
  have h1 : (∏ i, z i ^ e i)⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by simp [map_prod, hu])
  have h2 : a = aeval X₀.x A / X₀.x b₀ ^ d * ((∏ i, z i ^ e i) / (aeval X₀.x g / X₀.x b₀ ^ d)) * (∏ i, z i ^ e i)⁻¹ := by
    rw [← h_le_6884]
    field_simp
  rw [h2]
  exact mul_mem (mul_mem (hO (mem_local_ring_of_mem_ring q (hb₀ (normalized_aeval_mem_chart_1 X₀ b₀ hA)))) (hO hm)) h1

theorem arithmetic_system_holds : arithmetic_system_condition := by
  intro K _ _ X n hn hX
  obtain ⟨C, hC⟩ := bombieri_lang_conjecture_holds_3 ℂ K n X hn hX
  exact ⟨C.count, C.order_2, C.eqn, C.dim, C.homogeneous, fun y => (hC y).symm, fun y hy =>
    C.smooth y hy.1 ((hC y).2 hy).2⟩

end w_arith.uniform_bombieri_lang
