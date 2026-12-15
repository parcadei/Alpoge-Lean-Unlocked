import P.AdditionFormulaDerivatives_M36306

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PolynomialMethods.analytic_descent_1
open MvPolynomial SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1 finite_scale_index.H finite_scale_index.H.ValuedFieldIntegration
open PolynomialMatrix_4 hiding closed_projective_embedding_mono
open SiegelGeometry.scalar_extension_condition_1 hiding Int_100 rational_polynomial_eval rational_eval_eq_aeval rational_eval_mem
attribute [local irreducible] PolynomialMatrix_4.E
variable {κ L : Type} [Fintype κ] [Field L] [CharZero L] [IsAlgClosed L] {r m X Z N : ℕ} {T : Fin r → L} {ξ : Fin m → L}
  {ev : divisor_section_space_1 T →+* ℂ} {S : Fin m → ℂ}

theorem norm_map_det_le_factorial_mul_pow {K L : Type} [Field K] [Field L] [Algebra K L] {E : IntermediateField K L} [FiniteDimensional K E]
    {a : L} (ha : a ∈ E) : (minpoly K a).natDegree ≤ Module.finrank K E := by
  have := minpoly.natDegree_le (A := K) (⟨a, ha⟩ : E)
  rwa [IntermediateField.minpoly_eq] at this
theorem succ_mul_le_energy_one (hX : PolynomialMatrix_4.ContainsSpecialLinear_1 X) : (X + 1) * X ≤ E 1 X := map_bilinear_expression hX
theorem scaled_coordinate_adjoin_rank_bound (hT : IsTranscendenceBasis ℚ T) (i : Fin m) :
    finrank_adjoin_le_card_of_galois_labels T (N * ξ i) ≤ Module.finrank (matrix_submodule T) (IntermediateField.adjoin (matrix_submodule T) (Set.range ξ)) := by
  have := hT.isAlgebraic_field
  have := finite_dimensional_adjoin_finite (K := matrix_submodule T) ξ
  have q := IntermediateField.subset_adjoin (matrix_submodule T) _ (Set.mem_range_self (f := ξ) i)
  generalize IntermediateField.adjoin (matrix_submodule T) (Set.range ξ) = F at *
  exact norm_map_det_le_factorial_mul_pow (K := matrix_submodule T) (E := F) (F.mul_mem (F.natCast_mem N) q)
theorem weighted_bound_of_projective_image (hX : PolynomialMatrix_4.ContainsSpecialLinear_1 X) (M : ProjectiveImageCriterion S X Z T ξ ev N) (i : Fin m) : WeightedIrreducibilityBounds T (N * ξ i) (E 1 X) :=
  WeightedIrreducibilityBounds.mono (analytic_bound_of_valuation_estimates (T := T) (a := N * ξ i) (Y := X) M.basis (M.hs i) (le_trans (scaled_coordinate_adjoin_rank_bound M.basis i) M.rank)) (succ_mul_le_energy_one hX)
theorem exists_coordinate_polynomial_of_projective_image (M : ProjectiveImageCriterion S X Z T ξ ev N) (e : κ ≃ Fin m) (i : Fin r) : ∃ f : MvPolynomial κ ℤ, IntegralSpecialization_1.ZeroFreePolydisc f X ∧ aeval (fun i => ξ (e i)) f = T i :=
  let ⟨f, a, b⟩ := M.poly i
  ⟨rename e.symm f, zero_free_polydisc_rename_2 _ a, by
    rw [aeval_rename, show (fun i => ξ (e i)) ∘ e.symm = ξ from _root_.funext fun i => congrArg ξ (e.apply_symm_apply i), b]⟩
theorem iterated_growth_bound_mono {k c R : ℕ} (l : c ≤ R) (h : X ≤ E ((k + 7 + c + 2) * c) R) : E 1 X ≤ E ((k + R + 9) * (R + 1)) R := by
  have := Nat.mul_le_mul (show k + 7 + c + 2 ≤ k + R + 9 by omega) l
  refine (bound_mono_right 1 h).trans ((exp_iterate_add _ _ _).trans_le (exp_bound_mono ?_ _))
  rw [mul_add_one]; omega
theorem eq_zero_of_bounded_eval_zero {k : ℕ} (hX : PolynomialMatrix_4.ContainsSpecialLinear_1 X) (M : ProjectiveImageCriterion S X (E (k + 7) X) T ξ ev N) {i : ℕ} (l : i ≤ k + 5) (a : L)
    (h : WeightedIrreducibilityBounds T a (E i (E 1 X))) : val ev a = 0 → a = 0 :=
  prime_ideal_dimension_comparison ((hX.E 1).E i) (indep_mono M.indep (by rw [exp_iterate_add, exp_iterate_add]; exact exp_bound_mono (by omega) _)) a h
theorem projective_image_of_coordinate_bounds {s : κ → ℂ} {ξ : κ → L} (hX : PolynomialMatrix_4.ContainsSpecialLinear_1 X) (hT : IsTranscendenceBasis ℚ T) (is_compatible_lie_extension : 0 < N) (exists_symplectic_action_with_shift : N ≤ X) (r1 : r ≤ X)
    (c : Fintype.card κ ≤ X) (int : ∀ i, WeightedIrreducibilityBounds T (N * ξ i) X) (cont_diff_and_polynomial_of_linear_generators : ∀ i, ∃ f : MvPolynomial κ ℤ, IntegralSpecialization_1.ZeroFreePolydisc f X ∧ aeval ξ f = T i)
    (v : (fun i => val ev (ξ i)) = s) (g : ∀ a, WeightedIrreducibilityBounds T a Z → val ev a = 0 → a = 0)
    (g' : ∀ a, WeightedIrreducibilityBounds T a (E 1 (E 1 (E 1 (E 1 X)))) → val ev a = 0 → a = 0) : ∃ G pt, G.n = r ∧ BoundedSpecialization s G pt X Z := by
  obtain ⟨j, hj⟩ := exists_natural_matrix_embedding hT ev
  subst v
  have p1 : ∀ i, (N : L) * T i ∈ (eval_int_mv_polynomial ξ).range := fun i => let ⟨f, _, b⟩ := cont_diff_and_polynomial_of_linear_generators i; mul_mem (natCast_mem _ _) ⟨f, b⟩
  have p2 : ∀ i, WeightedIrreducibilityBounds ξ (T i) X := fun i => by
    obtain ⟨f, a, b⟩ := cont_diff_and_polynomial_of_linear_generators i
    rw [← b]; exact mem_ideal_span_iff_polynomial_lift hX a
  have rel : ∀ f : MvPolynomial κ ℤ, IntegralSpecialization_1.ZeroFreePolydisc f X → aeval (fun i => val ev (ξ i)) f = 0 → aeval ξ f = 0 := fun f =>
    addition_formula_derivatives hX (fun a h => g' a (((h.up 1).up 1).up 1)) c is_compatible_lie_extension exists_symplectic_action_with_shift int
  have alg : ∀ P : MvPolynomial κ ℂ, ZeroFreePolydisc X P → eval (fun i => val ev (ξ i)) P = 0 → eval (fun i => j (ξ i)) P = 0 := fun P =>
    weighted_bounds_of_iterated_estimate hX c is_compatible_lie_extension exists_symplectic_action_with_shift int g' hj
  exact ⟨⟨r, L, j, T, ξ, N, hT, is_compatible_lie_extension, fun i => (int i).mem_of_automorphic_norm_identity, p1⟩, ev, rfl, ⟨r1, exists_symplectic_action_with_shift⟩, int, p2, fun _ => rfl, g, rel, alg⟩

theorem field_tower_derivation_property_of_uniformity : power_series_subspace_bound_transfer := by
  intro κ _ s k R hR c
  replace hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R := hR
  obtain ⟨e⟩ : Nonempty (κ ≃ Fin (Fintype.card κ)) := ⟨Fintype.equivFin κ⟩
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, matrix_map_mul_1, h_arg_3758, distribution_condition, M⟩ := exists_bounded_projective_presentation _ (k + 7) (s ∘ e.symm) R hR
  have h₀ := hR.mono h_arg_3758
  have b : 2 ^ X ≤ E 1 X := valuation_comparison_of_relations h₀ (Le.pow (j := 97) .exists_exponential_counting_parameters (.measure_singleton_eq_zero le_rfl))
  have l := h_arg_3758.trans (le_expansion 1 X)
  have finitary_prime_condition : E 1 (E 1 (E 1 (E 1 (E 1 X)))) = E 4 (E 1 X) := by simp only [exp_iterate_add]
  obtain ⟨G, pt, q, g⟩ := projective_image_of_coordinate_bounds (s := s) (ξ := fun i => ξ (e i)) (ev := ev) (h₀.E 1) M.basis M.pos (M.le.trans b) (matrix_map_mul_1.trans (c.trans l))
    (c.trans l) (fun i => weighted_bound_of_projective_image h₀ M (e i)) (fun i => (exists_coordinate_polynomial_of_projective_image M e i).imp fun _ h => ⟨closed_projective_embedding_mono h.1 (le_expansion 1 X), h.2⟩)
    (_root_.funext fun i => (M.eval_eq_quadratic_remainder (e i)).trans (congrArg s (e.symm_apply_apply i))) (eq_zero_of_bounded_eval_zero h₀ M (Nat.le_add_right k 5))
    fun a h => eq_zero_of_bounded_eval_zero h₀ M (i := 4) (by omega) a (h.mono finitary_prime_condition.le)
  exact ⟨G, pt, _, l, iterated_growth_bound_mono c distribution_condition, q.le.trans (matrix_map_mul_1.trans c), g⟩

end PolynomialMethods.analytic_descent_1
