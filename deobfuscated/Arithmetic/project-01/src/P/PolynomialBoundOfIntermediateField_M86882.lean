import P.BihomogeneousAtlasHypotheses_M32477
import P.ScaledBallMeanLeIntegral_M64263
import P.ExistsLogHeightBoundAeval_M87784
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Height IntermediateField
namespace ProjectiveVarieties_1.D

namespace BinaryPolynomial_1
variable {E K F ι : Type} [Field E] [CharZero E] [Field K] [CharZero K] [Field F]

theorem clear {x : ι → E} (t : adjoin ℚ (Set.range x) = ⊤) (T : Finset E) : ∃ (u : MvPolynomial ι ℚ) (n : E → MvPolynomial ι ℚ),
    aeval x u ≠ 0 ∧ ∀ g ∈ T, aeval x u * g = aeval x (n g) := by
  classical
  choose p q n e using NumberFieldSubextensions.valuation_eval_degree_bound t
  refine ⟨∏ w ∈ T, q w, fun w => (∏ w ∈ T.erase w, q w) * p w, by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun w _ => n w, fun w hw => ?_⟩
  rw [← Finset.prod_erase_mul T q hw, map_mul, map_mul, mul_assoc, e]

theorem lift {x : ι → E} {y : ι → K} {u : MvPolynomial ι ℚ} (s : WeightFiltrationSplitting x y) (n : aeval y u ≠ 0) {B : Subalgebra ℚ K} {ev : K → F}
    (h : evaluation_on_subalgebra_condition B ev) (d : ∀ g, g ∈ B ∨ g⁻¹ ∈ B ∧ ev g⁻¹ = 0) : ∃ (A : Subalgebra ℚ E) (e : E → F), evaluation_on_subalgebra_condition A e ∧
      (∀ (g : E) (P : MvPolynomial ι ℚ) (v : K), aeval x u * g = aeval x P → aeval y P = aeval y u * v → v ∈ B → g ∈ A ∧ e g = ev v) ∧
      ∀ (g : E) (P P' : MvPolynomial ι ℚ), aeval x u * g = aeval x P → aeval x u * g⁻¹ = aeval x P' → g ∈ A ∨ g⁻¹ ∈ A ∧ e g⁻¹ = 0 := by
  have k : ∃ φ : NumberFieldSubextensions.exists_column_choice_for_det_product x u →+* K, ∀ a : NumberFieldSubextensions.exists_column_choice_for_det_product x u, NumberFieldSubextensions.ev x y a = φ a := ⟨NumberFieldSubextensions.hom s n, fun _ => rfl⟩
  obtain ⟨A, m, i⟩ := comp h k
  have l : ∀ (g : E) (P : MvPolynomial ι ℚ), aeval x u * g = aeval x P → g ∈ NumberFieldSubextensions.exists_column_choice_for_det_product x u := fun g P e => ⟨P, 1, by rwa [pow_one]⟩
  refine ⟨A, _, i, fun g P v e f b => ?_, fun g P P' e e' => ?_⟩
  · have o : NumberFieldSubextensions.ev x y g = v := NumberFieldSubextensions.eval_eq_quadratic_remainder s ⟨P, u, n, e, f.symm⟩
    exact ⟨(m g).2 ⟨l g P e, by rwa [o]⟩, congrArg ev o⟩
  · have o := eval_inv_mul_eval k (l g P e) (l _ P' e')
    exact (d (NumberFieldSubextensions.ev x y g)).imp (fun b => (m g).2 ⟨l g P e, b⟩) fun b =>
      ⟨(m _).2 ⟨l _ P' e', by rw [o]; exact b.1⟩, (congrArg ev o).trans b.2⟩

end BinaryPolynomial_1

open BinaryPolynomial_1 in
theorem polynomial_bound_of_intermediate_field : BihomogeneousAtlasHypotheses → finite_enlargement_eval_height_bound → finite_of_specialization_height_bounds → polynomial_tuple_of_value_compatibility := by
  intro _ lie_hom_of_commutator no E ι _ _ _ s p x ψ τ t normalized_coordinate_ratio K _ _ T fg
  classical
  obtain ⟨r, q, b, tb, no⟩ := no K fg
  obtain ⟨T₀, T₁, c, l₀, normalized_coordinate_ratio⟩ := normalized_coordinate_ratio r
  obtain ⟨T', c', s', τ', l', h_loc_2249, h'⟩ := lie_hom_of_commutator E p τ T₀ l₀
  obtain ⟨U, d, sU, -, -, d0, hU⟩ := lie_hom_of_commutator K q b T fun z _ => tb.isAlgebraic_field.isAlgebraic z
  obtain ⟨u, n, u0, hn⟩ := clear t (T' ∪ (T₁ ∪ T₁.image (·⁻¹)))
  obtain ⟨z, homogeneous_frobenius_lift, finite_type_countable_fibre_relations, bounded_complexity_polynomial_locus⟩ : ∃ z : Fin p ⊕ Fin T'.card → E, (∀ a, z (.inl a) = τ a) ∧ (∀ i, z i ∈ T') ∧ ∀ g ∈ T', ∃ i, z i = g :=
    ⟨Sum.elim τ fun i => T'.equivFin.symm i, fun _ => rfl, Sum.rec τ' fun i => (T'.equivFin.symm i).2,
      fun g m => ⟨.inr (T'.equivFin ⟨g, m⟩), congrArg Subtype.val (T'.equivFin.symm_apply_apply ⟨g, m⟩)⟩⟩
  have matrix_transform_complexity : ∀ i, aeval x u * z i = aeval x (n (z i)) := fun i => hn _ (Finset.mem_union_left _ (finite_type_countable_fibre_relations i))
  refine ⟨T'.card, u, fun i => n (z i), u0, fun a => by rw [← matrix_transform_complexity, homogeneous_frobenius_lift], fun i => by
    rw [← matrix_transform_complexity, mul_div_cancel_left₀ _ u0]; exact l' _ (finite_type_countable_fibre_relations i), ?_⟩
  refine Set.Finite.of_injOn (f := fun v => Sum.elim v (Subtype.val : U → K)) ?_
    (fun v _ v' _ e => funext fun i => congrFun e (.inl i)) (no ((Fin p ⊕ Fin T'.card) ⊕ U)
      (max (c' * (r + p * (|c| * (1 + T.card * (d * (r + 1)))))) (d * (r + 1))))
  intro v wed_100 F _ _ B ev fr exists_uniform_adjoint_residual_bound dec add_le_of_power_bounds h_loc_21290
  have bounded_polynomial_projection : ∀ g, g ∈ B ∨ g⁻¹ ∈ B ∧ ev g⁻¹ = 0 := fun g => dec {g} g (Finset.mem_singleton_self g)
  have padic_field_derivation := scaled_ball_mean_le_integral (F := F)
  have S0 : 0 ≤ ∑ j, logHeight₁ (ev (b j)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have P0 : 0 ≤ 1 + Real.log |(discr F : ℝ)| + ∑ j, logHeight₁ (ev (b j)) := by linarith
  have tendsto_inv_pow_at_top_zero : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have fr' : (Module.finrank ℚ F : ℝ) ≤ r := Nat.cast_le.2 fr
  have UniformBounds_1 : (U : Set K) ⊆ B := fun g m => h_loc_21290 (.inr ⟨g, m⟩)
  have hU' := fun g (m : g ∈ U) => (hU F B ev UniformBounds_1 exists_uniform_adjoint_residual_bound g m).trans (sum_height_le d0 tendsto_inv_pow_at_top_zero fr' padic_field_derivation S0)
  obtain ⟨M, M0, exists_uniform_length_of_degree_growth, hM⟩ := den T ev
  have h_le_7753 : Real.log M ≤ T.card * (d * (r + 1)) * (1 + Real.log |(discr F : ℝ)| + ∑ j, logHeight₁ (ev (b j))) := by
    refine exists_uniform_length_of_degree_growth.trans ((Finset.sum_le_card_nsmul _ _ _ fun g m => hU' g (sU m)).trans_eq ?_)
    rw [nsmul_eq_mul, ← mul_assoc]
  have L : ∀ y : ι → K, WeightFiltrationSplitting x y → aeval y u ≠ 0 → (∀ i, aeval y (n (z i)) = aeval y u * v i) → ∃ (A : Subalgebra ℚ E) (e : E → F),
      evaluation_on_subalgebra_condition A e ∧ padic_operator_condition A e T₁ ∧ (∀ i, z i ∈ A ∧ e (z i) = ev (v i)) ∧ ∀ i, y i ∈ B → x i ∈ A ∧ e (x i) = ev (y i) := fun y auxiliary_polynomial_substitution_1 ny specialize_coefficients => by
    obtain ⟨A, e, i, f, g⟩ := lift auxiliary_polynomial_substitution_1 ny exists_uniform_adjoint_residual_bound bounded_polynomial_projection
    exact ⟨A, e, i, fun a m => g a _ _ (hn _ (Finset.mem_union_right _ (Finset.mem_union_left _ m)))
      (hn _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)))),
      fun j => f _ _ _ (matrix_transform_complexity j) (specialize_coefficients j) (h_loc_21290 (.inl j)), fun j m => f _ (u * X j) _ (by rw [map_mul, aeval_X]) (by rw [map_mul, aeval_X]) m⟩
  obtain ⟨y₀, s₀, n₀, -, e₀⟩ := wed_100 ⊤ fun _ _ => ValuationSubring.mem_top _
  obtain ⟨A₀, h_arg_1796, i₀, -, z₀, -⟩ := L y₀ s₀ n₀ e₀
  have root_coroot_compatibility_3 : (T' : Set E) ⊆ A₀ := fun g m => by
    obtain ⟨i, rfl⟩ := bounded_complexity_polynomial_locus g m
    exact (z₀ i).1
  have hτ := normalized_coordinate_ratio F M A₀ h_arg_1796 fr M0 (fun g m => root_coroot_compatibility_3 (s' m)) i₀ fun w e => by
    obtain ⟨O, h_iff_61, distinguished_relation_term_1⟩ := ring exists_uniform_adjoint_residual_bound bounded_polynomial_projection w
    obtain ⟨y, auxiliary_polynomial_substitution_1, ny, ⟨gy, l, admissible_polynomial_family_estimate⟩, specialize_coefficients⟩ := wed_100 O fun g m => (h_iff_61 g).2 ⟨UniformBounds_1 (sU m), hM w e g m⟩
    obtain ⟨A, e, iA, dA, projective_filtration_family, xA⟩ := L y auxiliary_polynomial_substitution_1 ny specialize_coefficients
    have shifted_entries_eq_blocks := fun i => (h_iff_61 _).1 (gy i)
    refine ⟨A, e, iA, dA, fun g m => ?_, fun i => ⟨(xA i (shifted_entries_eq_blocks i).1).1, by rw [(xA i (shifted_entries_eq_blocks i).1).2]; exact (shifted_entries_eq_blocks i).2⟩, l, ?_⟩
    · obtain ⟨i, rfl⟩ := bounded_complexity_polynomial_locus g (s' m)
      exact ⟨(projective_filtration_family i).1, (projective_filtration_family i).2.trans (z₀ i).2.symm⟩
    · have o : e ∘ x = ev ∘ y := funext fun i => (xA i (shifted_entries_eq_blocks i).1).2
      rw [o, ← (valuation_aeval_le_one_and_ev exists_uniform_adjoint_residual_bound (fun i => (shifted_entries_eq_blocks i).1) _).2]
      exact distinguished_relation_term_1 _ admissible_polynomial_family_estimate
  rintro (i | g)
  · refine ((congrArg logHeight₁ (z₀ i).2).ge.trans (h' F A₀ h_arg_1796 root_coroot_compatibility_3 i₀ _ (finite_type_countable_fibre_relations i))).trans
      ((auxiliary_height_estimate h_loc_2249 tendsto_inv_pow_at_top_zero fr' padic_field_derivation S0 ?_).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) P0))
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => (hτ a).trans (dyadic_degree_bounds (Real.log_natCast_nonneg M) padic_field_derivation S0 h_le_7753)).trans_eq ?_
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
  · exact (hU' g g.2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) P0)

end ProjectiveVarieties_1.D
