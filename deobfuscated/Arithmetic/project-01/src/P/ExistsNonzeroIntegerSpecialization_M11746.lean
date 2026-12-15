import P.PolynomialConditionOfAdjointRelation_M74797
import P.ValuationComparisonOfLinearForms_M68769
import P.FgAdjoinAndIsTranscendenceBasis_M10022

set_option autoImplicit false
namespace PolynomialMatrix_4.Q
open MvPolynomial SiegelGeometry SiegelGeometry.scalar_extension_condition_1

theorem exists_nonzero_integer_specialization (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) {ι : Type} [Fintype ι] {P : MvPolynomial (Option ι) ℤ} {b : ℕ} {B : ℝ} (p0 : P ≠ 0)
    (h : ClosedProjectiveEmbedding P b B) : ∃ (n : ℤ) (Q : MvPolynomial ι ℤ), Q ≠ 0 ∧ ClosedProjectiveEmbedding Q b (B * (b + 1) ^ b) ∧
      ∀ y : ι → ℂ, aeval y Q = aeval (fun o : Option ι => n * o.elim 1 y) P := by
  have e : ∀ (n : ℤ) (y : ι → ℂ), aeval y (aeval (fun o : Option ι => (C n * o.elim 1 X : MvPolynomial ι ℤ)) P) =
      aeval (fun o : Option ι => n * o.elim 1 y) P := fun n y => (comp_aeval_apply _ _ P).trans
    (congrArg (aeval · P) (funext fun o => by cases o <;> simp))
  by_contra! a
  refine p0 (eq_zero_of_eval_zero_at_prod_finset P (fun _ => Finset.Icc 1 (b + 1 : ℤ)) (fun i => by
    simpa using Nat.lt_succ_of_le ((degreeOf_le_totalDegree P i).trans (p1 _ P _ _ h).1)) fun x hx => ?_)
  obtain ⟨a1, a2⟩ := Finset.mem_Icc.1 (hx none)
  have a3 : (x none : ℂ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have le_one_sub_inv_mul : |(x none : ℝ)| * 1 ≤ b + 1 := by
    rw [mul_one]
    exact_mod_cast abs_le.2 ⟨by omega, a2⟩
  have iterate_two_pow_le_ack := e (x none) fun i => x (some i) / x none
  rw [not_not.1 fun c => (a (x none) _ c ((h.comp (E := 1) (le_add_of_nonneg_left b.cast_nonneg) (Option.rec
    (((ClosedProjectiveEmbedding.C _).mul ClosedProjectiveEmbedding.tendsto_of_flat_valuation_transfer).mono (Nat.zero_le _) le_one_sub_inv_mul) fun i => ((ClosedProjectiveEmbedding.C _).mul (ClosedProjectiveEmbedding.X i)).mono le_rfl le_one_sub_inv_mul)).mono (one_mul b).le
      le_rfl)).elim fun y c => c (e _ y), map_zero] at iterate_two_pow_le_ack
  exact Int.cast_eq_zero.1 ((comp_aeval_apply x (Algebra.ofId ℤ ℂ) P).trans (Eq.trans (congrArg (aeval · P)
    (funext fun o => by cases o <;> simp [mul_div_cancel₀ _ a3])) iterate_two_pow_le_ack.symm))

theorem gen (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (a2' : binary_lie_comparison_property) (p2 : F.BinaryPolynomial_1) (local_congruence_of_intertwining : uniform_valuative_condition) (al : multivariate_polynomial_system_condition) (residue_approximation_of_discrete_norm : PadicIsometricAction) {g M : ℕ}
    {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (lv : Sig_100 g M 𝒯) (g1 : level_action_with_cyclotomic_multiplier g M) {c₀ : FiniteRelationWitnesses g M}
    {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (h0 : number_field_evaluation_estimate M τ c₀ ≠ 0) : ∃ p ∈ exi_130 g, number_field_evaluation_estimate M p c₀ ≠ 0 ∧
      (∃ j : holds_for_admissible_forms.right_index_finset g → FiniteRelationWitnesses g M, AlgebraicIndependent ℚ (tangent_minor_cross_identity M c₀ p ∘ j)) ∧ ∀ Q : MvPolynomial (FiniteRelationWitnesses g M) F.Alg_100,
        aeval (tangent_minor_cross_identity M c₀ p) Q = 0 → ∀ τ ∈ exi_130 g, number_field_evaluation_estimate M τ c₀ ≠ 0 → aeval (tangent_minor_cross_identity M c₀ τ) Q = 0 := by
  classical
  obtain ⟨s1, s2⟩ := (residue_approximation_of_discrete_norm g M _ lv g1).sub _ (residue_approximation_of_discrete_norm g M _ lv g1).top
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := p2 _ _ _ _ _ (local_congruence_of_intertwining g M _ lv)
  obtain ⟨p, hp, ge⟩ := shifted_commutator_sandwich_eq_zero _ F.Alg_100 s1 ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h)
  have p0 : number_field_evaluation_estimate M p c₀ ≠ 0 := fun h => h0 ((ge hτ).2 (number_field_evaluation_estimate M · c₀) ⟨1, X c₀, isHomogeneous_X _ _, fun m => by
    rw [← map_X F.Alg_100.subtype, coeff_map]; exact Subtype.prop _, funext fun _ => (eval_X _).symm⟩ h)
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (mul_106 s2 F.Alg_100 (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed p hp).2 c₀ p0
  rw [← ge.antisymm (Set.sep_subset _ _)] at bracket_quadratic_form_le definable_formula_exists_arrays
  obtain ⟨𝔰, a1, a2, a3⟩ : ∃ 𝔰, SmallRangeSequence 𝔰 p ∧ exists_uniform_specialization_bounds 𝔰 = exi_130 g ∧ dyadic_quadratic_valuation_bound 𝔰 p = g * (g + 1) / 2 := by
    first | exact ((polynomial_matrix_data_5 g p).2.2.2 hp).2.2 | exact ((polynomial_matrix_data_5 g p).2.2.2.2 hp).2.2
  obtain ⟨evr_100, blm_100, -⟩ := (polynomial_matrix_data_5 g p).2.1 𝔰 a1
  have def_100 := ((al g M _ lv).1 𝔰 p evr_100).2
  rw [← blm_100, a2, (a2' g M _ lv).2.2.2.2.2.1 _ s1.1, a3] at def_100
  obtain ⟨j, hj⟩ := (definable_formula_exists_arrays (Fintype.card (holds_for_admissible_forms.right_index_finset g))).1 (le_of_le_of_eq (by
    rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Nat.choose_two_right, Fintype.card_fin, mul_comm]
    rfl) def_100.symm)
  refine ⟨p, hp, p0, ⟨j ∘ Fintype.equivFin _, (hj.restrictScalars (algebraMap ℚ F.Alg_100).injective).comp _ (Equiv.injective _)⟩,
    fun Q h τ a b => (eval_map _ _ Q).symm.trans (bracket_quadratic_form_le.ge (Ideal.subset_span ⟨fun m => ?_, (eval_map _ _ Q).trans h⟩) _
      ⟨τ, ⟨a, b⟩, rfl⟩)⟩
  rw [coeff_map]
  exact Subtype.prop _

theorem polynomial_criterion_of_scaled_corrections (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (a2' : binary_lie_comparison_property) (p2 : F.BinaryPolynomial_1) (local_congruence_of_intertwining : uniform_valuative_condition) (al : multivariate_polynomial_system_condition) (residue_approximation_of_discrete_norm : PadicIsometricAction) (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) : polynomial_condition_of_adjoint_relation :=
    fun eq cut g M b G lv c₀ => by
  by_cases h0 : ∃ τ ∈ exi_130 g, number_field_evaluation_estimate M τ c₀ ≠ 0
  swap
  · exact ⟨{1}, fun _ h => Finset.mem_singleton.1 h ▸ ClosedProjectiveEmbedding.tendsto_of_flat_valuation_transfer.mono (Nat.zero_le _) (one_le_pow₀ one_le_two),
      fun τ a b => absurd ⟨τ, a, b⟩ h0, fun x h => absurd (h 1 (Finset.mem_singleton_self _)) (by simp)⟩
  obtain ⟨τ, h1, h2⟩ := h0
  obtain ⟨p, a1, a2, ⟨j, a3⟩, le_one_sub_inv_mul⟩ := gen polynomial_matrix_data_5 a2' p2 local_congruence_of_intertwining al residue_approximation_of_discrete_norm G.field_tower_polynomial_criterion G.exists_independent_descent h1 h2
  obtain ⟨h_arg_1679, evr_100, blm_100⟩ := eq g M lv c₀
  have M0 : 8 * M ^ 2 ≠ 0 := by have := G.localized_indicator_weight_sub_eq; positivity
  have hz : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    rw [show (8 * M ^ 2 : ℂ) = (8 * M ^ 2 : ℕ) by simp, ex, ← Complex.exp_nat_mul, mul_left_comm,
      mul_one_div_cancel (Nat.cast_ne_zero.2 M0), mul_one, Complex.exp_two_pi_mul_I]
  have a := fun j => Le.measure_singleton_eq_zero (j := j) (le_refl b)
  have l := fun j n (h : n ≤ 65536) => Le.bounded_projection_nat_cast (j := j) (R := b) h
  have n1 := valuation_comparison_of_relations G.exi_138 (((a 0).add (l 0 1 (by norm_num))).mono (by norm_num))
  have power_growth_estimate_of_le_pow := valuation_comparison_of_relations G.exi_138 (((l 2 8 (by norm_num)).mul ((Le.measure_singleton_eq_zero G.le.1).pow (l 0 2 (by norm_num)))).mono (by norm_num))
  have polynomial_bound_by_sixth_power := (valuation_comparison_of_relations G.exi_138 ((((l 1 2 (by norm_num)).pow (a 1)).mul (((a 0).add (l 0 1 (by norm_num))).pow (a 1))).mono
    (by norm_num))).trans Nat.lt_two_pow_self.le
  have eight_mul_sq_le_add_three_cube : E 5 (E 1 b) ≤ E 8 b := (exp_iterate_add 5 1 b).trans_le (exp_bound_mono (by norm_num) b)
  have mixed_sum_le_cube := G.exi_138.E 1
  have triple_mul_le_cube := G.le.2
  generalize ex (1 / (8 * M ^ 2)) = ζ, E 1 b = R, E 8 b = R' at *
  obtain ⟨𝓔, c1, c2⟩ := cut (Option (FiniteRelationWitnesses g M)) _ (fun o => o.elim ζ (tangent_minor_cross_identity M c₀ p)) (some ∘ j) R mixed_sum_le_cube (by
    simp only [Fintype.card_option, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, ← two_mul]
    omega) a3 (by
    rintro (_ | c)
    · exact ⟨X none ^ (8 * M ^ 2) - 1, fun h => by simpa [zero_pow M0] using congrArg constantCoeff h,
        (((ClosedProjectiveEmbedding.X _).pow _).fg_adjoin_and_is_transcendence_basis (ClosedProjectiveEmbedding.tendsto_of_flat_valuation_transfer.mono (Nat.zero_le _) le_rfl)).mono (by omega) (by
          rw [one_pow, one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega)), by simp [hz]⟩
    obtain ⟨P, d1, d2, d3⟩ := G.derivation_comparison_of_transcendence_basis fun o => o.elim c₀ fun o => o.elim c j
    obtain ⟨n, Q, e1, e2, spe_100⟩ := exists_nonzero_integer_specialization p1 d1 d2
    refine ⟨Q, e1, e2.mono (by omega) (by exact_mod_cast polynomial_bound_by_sixth_power), (spe_100 _).trans (Eq.trans (congrArg (aeval · P)
      (funext fun o => ?_)) (d3 p a1 (n / number_field_evaluation_estimate M p c₀)))⟩
    rcases o with _ | _ | i <;> simp [tangent_minor_cross_identity, a2, div_mul_eq_mul_div, mul_div_assoc])
  obtain ⟨z, specialize_integer_variables⟩ : ∃ z : F.Alg_100, algebraMap _ ℂ z = ζ :=
    ⟨⟨ζ, mem_algebraicClosure_iff.2 (.of_pow (Nat.pos_of_ne_zero M0) (hz ▸ isAlgebraic_one))⟩, rfl⟩
  have e : ∀ (x : FiniteRelationWitnesses g M → ℂ) (P : MvPolynomial (Option (FiniteRelationWitnesses g M)) ℤ), aeval (fun o : Option (FiniteRelationWitnesses g M) => o.elim ζ x) P =
      aeval x (aeval (fun o : Option (FiniteRelationWitnesses g M) => o.elim (C z) X) P) := fun x P => Eq.trans (congrArg (aeval · P)
    (funext (Option.rec ((aeval_C x z).trans specialize_integer_variables).symm fun i => (aeval_X (R := F.Alg_100) x i).symm)))
      (comp_aeval_apply _ (aeval (R := F.Alg_100) x).toRingHom.toIntAlgHom P).symm
  exact ⟨𝓔, fun P h => (c1 P h).1.mono eight_mul_sq_le_add_three_cube (pow_le_pow_right₀ one_le_two eight_mul_sq_le_add_three_cube), fun τ a b P h => (e _ P).trans (le_one_sub_inv_mul _
    ((e _ P).symm.trans (c1 P h).2) τ a b), fun x h => blm_100 x fun P h' => c2 _ h P (evr_100 p a1 a2 P h')⟩

end PolynomialMatrix_4.Q
