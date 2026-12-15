import P.EqZeroOfGridVanishing_M26529
import P.EvalWeightedHomogeneousScale_M64325
import P.SumEqSingleOfEqNeutral_M32620
import P.EventuallyAndOfFieldExtensions_M02356

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.ProjectiveVarieties_1
open Matrix Complex MvPolynomial Filter Topology
open SiegelGeometry is_admissible_matrix SiegelGeometry.finite_place_chordal_distance_properties.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem exists_homogeneous_weight_relation {μ κ : Type} {n e : ℕ} (j : Fin n → κ → μ) (β : Fin (n + 1) → κ →₀ ℕ) (h : ∀ l, (β l).degree = e) :
    ∃ F : MvPolynomial (μ ⊕ κ) ℤ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) e ∧
      (∀ (t : μ ⊕ κ → ℂ) (ρ : ℝ), (∀ i, ‖t i‖ ≤ ρ) → ‖aeval t F‖ ≤ (n + 1).factorial * ρ ^ (e * (n + 1))) ∧
      ∀ ρ : μ → ℂ, ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous e ∧ ∀ x, aeval (Sum.elim ρ x) F = eval x P ∧ eval x P =
        (of fun a l => eval (Fin.cons (α := fun _ => κ → ℂ) x (fun a => ρ ∘ j a) a) (monomial (β l) 1)).det := by
  let v : Fin (n + 1) → κ → μ ⊕ κ := Fin.cons Sum.inr fun a => Sum.inl ∘ j a
  have e1 : ∀ t : μ ⊕ κ → ℂ, aeval t (of fun a l => rename (v a) (monomial (β l) (1 : ℤ))).det =
      (of fun a l => eval (t ∘ v a) (monomial (β l) 1)).det := fun t => by
    rw [AlgHom.map_det]
    congr 1
    ext a l
    simp [aeval_rename, aeval_monomial, eval_monomial]
  refine ⟨(of fun a l => rename (v a) (monomial (β l) 1)).det, ?_, fun t ρ ht => ?_, fun ρ => ⟨∑ l : Fin (n + 1), C ((-1) ^ (l : ℕ) *
    (of fun a k => eval (ρ ∘ j a) (monomial (β (l.succAbove k)) 1)).det) * monomial (β l) 1, IsHomogeneous.sum _ _ _
      fun l _ => (isHomogeneous_monomial 1 (h l)).C_mul _, fun x => ?_⟩⟩
  · rw [← det_transpose, det_apply']
    refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
    convert (IsWeightedHomogeneous.prod Finset.univ _ (Fin.cons e 0) fun a _ => ?_).C_mul (Equiv.Perm.sign σ : ℤ)
    · simp
    · simp [Fin.sum_univ_succ]
    · rw [transpose_apply, of_apply, rename_monomial]
      refine isWeightedHomogeneous_monomial _ _ _ ?_
      rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
      cases a using Fin.cases <;> simp [v, ← h (σ 0), Finsupp.degree_apply, Finsupp.sum]
  · rw [e1, pow_mul]
    refine (det_le (abv := NormedField.toAbsoluteValue ℂ) (x := ρ ^ e) fun a l => ?_).trans_eq (by simp)
    show ‖eval (t ∘ v a) (monomial (β l) 1)‖ ≤ _
    rw [eval_monomial, one_mul, Finsupp.prod, norm_prod, ← h l, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (ht _) _)
  · refine (and_iff_right_of_imp fun h => ?_).2 ?_
    · rw [h, e1]
      congr 1
      ext a l
      cases a using Fin.cases <;> rfl
    · rw [det_succ_row_zero, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, eval_C, mul_right_comm]; rfl

theorem mem_valuation_subring_of_monic (c1 : MatrixSubmoduleGeometry.exists_dvd_of_box_dimension) {M n e d η R : ℕ} {V : Set (WittCoordinateLift (g + r))} (hV : PolynomialMatrix_4.is_relative_polynomial_zero_locus (theta_coordinate_value_pow_four_transform g r) (is_admissible_matrix.co M) Set.univ e V)
    {p : Fin n → WittCoordinateLift (g + r)} (hp : ∀ j, p j ∈ V) (h0 : ∀ k ≤ e, ∀ P : MvPolynomial (is_admissible_complex_matrix g r M) ℂ, P.IsHomogeneous k →
      (∀ j, eval (is_admissible_matrix.co M (p j)) P = 0) → ∀ T ∈ V, eval (is_admissible_matrix.co M T) P = 0)
    (ar : ∀ j, ∃ (k : finite_place_chordal_distance_properties.Equ_100) (s : ℂ), (FiniteDimensional ℚ k ∧ Module.finrank ℚ k ≤ d) ∧ s ≠ 0 ∧ ∀ i, s * is_admissible_matrix.co M (p j) i ∈ k ∧
      IsIntegral ℤ (s * is_admissible_matrix.co M (p j) i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * is_admissible_matrix.co M (p j) i)‖ ≤ Real.exp η)
    (b : n * Fintype.card (is_admissible_complex_matrix g r M) * (η + 1) + (d ^ n + ((n + 1).factorial + e * (n + 1))) ≤ R) :
    ∃ μ ≤ R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ is_admissible_complex_matrix g r M) ℤ)), FiniteMatrixPresentation R 𝒢 ∧ ConjugateIntegralOrder ρ R R ∧
      V = EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) (is_admissible_matrix.co M) 𝒢 ρ := by
  choose k s shifted_commutator_sandwich_eq_zero s0 mul_106 using ar
  obtain ⟨𝒢, g1, g2⟩ := hV
  obtain ⟨μ, hμ, ⟨E⟩⟩ : ∃ μ, μ = n * Fintype.card (is_admissible_complex_matrix g r M) ∧ Nonempty (Fin n × is_admissible_complex_matrix g r M ≃ Fin μ) :=
    ⟨_, rfl, ⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin])⟩⟩
  rw [← hμ, mul_add_one] at b
  let ρ : Fin μ → ℂ := fun i => s (E.symm i).1 * is_admissible_matrix.co M (p (E.symm i).1) (E.symm i).2
  refine ⟨μ, by omega, ρ, {F | FiniteMatrixPresentation R {F} ∧ ∀ T ∈ V, aeval (Sum.elim ρ (is_admissible_matrix.co M T)) F = 0}, fun F h => h.1 F rfl, ?_,
    Set.Subset.antisymm (fun T h => ⟨(g2.le h).1, fun F a => a.2 T h⟩) fun T h => g2.ge ⟨h.1, fun P a => by_contra fun x => ?_⟩⟩
  · obtain ⟨a1, a2⟩ := generated_sup_and_bound k shifted_commutator_sandwich_eq_zero Finset.univ
    have m : ∀ i, ρ i ∈ Finset.univ.sup k := fun i => Finset.le_sup (f := k) (Finset.mem_univ _) (mul_106 _ _).1
    generalize Finset.univ.sup k = K at a1 a2 m
    have : NumberField K := {}
    rw [Finset.card_fin] at a2
    refine ⟨K, this, fun i => ⟨_, m i⟩, by omega, fun _ => rfl, (div_le_iff₀ (Nat.cast_pos.2 Module.finrank_pos)).2
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ => pointed_extension_bound (η := η) ((isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom
        Subtype.val_injective).1 (mul_106 _ _).2.1) η.cast_nonneg fun φ => ?_).trans ?_)⟩
    · obtain ⟨σ, hσ⟩ := MatrixSubmoduleGeometry.exists_complex_automorphism_extending c1 K φ.toRatAlgHom
      exact (congrArg _ (hσ _).symm).trans_le ((mul_106 _ _).2.2 σ)
    · rw [Finset.card_fin, nsmul_eq_mul, mul_left_comm, mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega)) (Nat.cast_nonneg _)
  obtain ⟨⟨m, m1, dot_product_singleton_words⟩, -⟩ := g1 P a
  obtain ⟨c, j, β, a1, a2, a3, le_one_sub_inv_mul⟩ := row_100 (fun j => s j • is_admissible_matrix.co M (p j)) _ dot_product_singleton_words (fun j => by
    rw [exists_polynomial_of_unit_derivative dot_product_singleton_words, (g2.le (hp j)).2 P a, mul_zero]) x
  obtain ⟨F, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_homogeneous_weight_relation (fun a i => E (j a, i)) β a2
  obtain ⟨P', map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := map_ring_bifiltration_exp_mul_exp ρ
  have e : (fun a => ρ ∘ fun i => E (j a, i)) = (fun j => s j • is_admissible_matrix.co M (p j)) ∘ j := by ext; simp [ρ]
  rw [e] at lie_bracket_matrix_intertwine
  rw [Fintype.card_fin] at a1
  refine le_one_sub_inv_mul ((lie_bracket_matrix_intertwine _).2.symm.trans ((lie_bracket_matrix_intertwine _).1.symm.trans (h.2 F ⟨?_, fun T' h' => (lie_bracket_matrix_intertwine _).1.trans (h0 m m1 P' map_ring_bifiltration_exp_mul_exp (fun i =>
    (mul_eq_zero.1 ((exists_polynomial_of_unit_derivative map_ring_bifiltration_exp_mul_exp _ _).symm.trans ((lie_bracket_matrix_intertwine _).2.trans (a3 i)))).resolve_left (pow_ne_zero _ (s0 i))) T' h')⟩)))
  rintro _ rfl
  have := Nat.factorial_le (Nat.succ_le_succ a1)
  have := Nat.mul_le_mul m1 (Nat.succ_le_succ a1)
  exact ⟨fun t y mixed_anticommutator_eq_scaled_delta y2 => (f2 t y y2).trans (mul_le_mul (PolynomialMatrix_4.lt_two_pow_of_le (Nat.cast_le.2 (by
    simp only [Nat.succ_eq_add_one] at *; omega))).le (pow_le_pow_right₀ mixed_anticommutator_eq_scaled_delta (by
    simp only [Nat.succ_eq_add_one] at *; omega)) (by positivity) (by positivity)), m, f1⟩

theorem polynomial_criterion_of_level_bounds (fx : PolynomialMatrix_4.ThetaLevelHypotheses) (f : finite_place_chordal_distance_properties.Frame) (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (fb : ComplexMatrixHypotheses) (h_arg_3059 : PolynomialMatrix_4.analytic_number_field_principle) (ms : lie_submodule_uniform_exponent_bound) (al : indexed_infinite_place_condition 6)
    (go : square_corner_number_field_polynomial_condition) (cn : period_matrix_condition) (dg : orbit_image_count_and_theta_bound) : bounded_equivariant_filtration_presentation := by
  intro g M lv r R exists_common_period_mod_ideal 𝔥 T h sz
  have lo : ∀ k ≤ 8, Ari_100 k g M := fun k e => ⟨lv.1, (Nat.factorial_dvd_factorial (PolynomialMatrix_4.exp_bound_mono e _)).trans lv.2⟩
  have height_succ_le_pow_two := lo 6 (by norm_num)
  have exists_congruent_lift_of_small_coordinates := go g M height_succ_le_pow_two
  have A := exists_congruent_lift_of_small_coordinates.pure.1.1.mono exists_common_period_mod_ideal.1
  have combine_algebra_blocks := fb.adm_100 g r M _ _ exists_congruent_lift_of_small_coordinates.good
  obtain ⟨hR, hκ⟩ := PolynomialMatrix_4.prime_power_window_bounds A
  have hr := (Nat.le_add_left r g).trans exists_common_period_mod_ideal.2
  have local_pair_relation := PolynomialMatrix_4.le_expansion 0 R
  have admissible_of_bounded_matrix_tests : Fintype.card (is_admissible_complex_matrix g r M) ≤ PolynomialMatrix_4.E 1 R := by
    rw [Fintype.card_prod, Fintype.card_option, show Fintype.card (FiniteRelationWitnesses g M) = M ^ (2 * g) by simp [two_mul]]
    refine (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Fintype.card_subtype_le _) 1)).trans (PolynomialMatrix_4.valuation_comparison_of_relations hR ?_)
    simp only [Fintype.card_prod, Fintype.card_fin]
    have := A.le.2
    repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters
  obtain ⟨e, e1, cut⟩ : ∃ e ≤ PolynomialMatrix_4.E 33 R, PolynomialMatrix_4.is_relative_polynomial_zero_locus (theta_coordinate_value_pow_four_transform g r) (is_admissible_matrix.co M) Set.univ e (mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 T)) := by
    obtain ⟨_, dyadic_quadratic_valuation_bound⟩ := (fb.finite_index_condition_24 g r M _ _ exists_congruent_lift_of_small_coordinates.good).1
    obtain ⟨D, ε, d1, d2⟩ := subfield_descent.etale_matrix_lifting l.module_condition_1 combine_algebra_blocks dyadic_quadratic_valuation_bound
    have n1 : D.n ≤ PolynomialMatrix_4.E 1 R := (Fintype.card_fin _).ge.trans ((Fintype.card_congr ε).trans_le admissible_of_bounded_matrix_tests)
    have sp : D.is_subalgebra_orbit_image (mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 T)) := ⟨𝔥, T, h, LieSubalgebra.lieSpan_le.2 (by
      rintro _ ⟨S, rfl, rfl⟩; simp), rfl⟩
    obtain ⟨𝒢, g1, g2⟩ := differentiable_function_integral_estimate.A.global_bound_of_projective_image fx D.model ((al g M height_succ_le_pow_two r ⊥ D).1.sub _ sp).1 (ω := PolynomialMatrix_4.E 32 R)
      (PolynomialMatrix_4.con_101 (k := 31) hR (by rw [Fintype.card_fin]; have := PolynomialMatrix_4.up (k := 31) n1; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)) fun c => ((dg g M (lo 7 (by norm_num)) r ⊥ D _
        ⟨⟨PolynomialMatrix_4.exists_alg_hom_of_relations 1 exists_common_period_mod_ideal.1, PolynomialMatrix_4.exists_alg_hom_of_relations 1 exists_common_period_mod_ideal.2⟩, n1, fun i => (d1 i).trans_le (le_trans (by norm_num) (hR.E 1)), bot_le⟩ R).2 _ sp
        ⟨𝔥, T, h, sz, rfl⟩ c).imp fun P ⟨a, ⟨⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, b⟩, d⟩ => ⟨a, ⟨⟨k, shifted_commutator_sandwich_eq_zero.trans (PolynomialMatrix_4.con_101 (k := 31) hR (by
          have := (PolynomialMatrix_4.exp_iterate_add 30 1 R).le; have := PolynomialMatrix_4.up (k := 31) local_pair_relation; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)), mul_106⟩, b⟩, d⟩
    refine ⟨_, ?_, rename ε '' 𝒢, Set.forall_mem_image.2 fun P a => ⟨(g1 P a).1.imp fun k b =>
      ⟨b.1, b.2.rename_isHomogeneous⟩, fun _ => trivial⟩, g2.trans ?_⟩
    · exact PolynomialMatrix_4.con_101 (k := 32) hR (by rw [differentiable_function_integral_estimate.A.transfer_of_algebraic_independent_images, Fintype.card_fin]; have := le_refl (PolynomialMatrix_4.E 32 R); have := PolynomialMatrix_4.up (k := 32) n1; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)
    · simp only [Set.forall_mem_image, eval_rename, Function.comp_def, ← d2]
      rfl
  obtain ⟨c, -, -, -, c0, hcR, -, red, -⟩ := PolynomialMatrix_4.exists_bounded_period_parameters A
  obtain ⟨a, a1, ms⟩ := ms g r c c0 R hR hκ hr hcR
  have a2 : (R + 2) ^ a ≤ PolynomialMatrix_4.E 11 R := PolynomialMatrix_4.con_101 (k := 10) hR (by have := PolynomialMatrix_4.up (k := 10) local_pair_relation; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)
  have cont_diff_at_smul_fderiv_apply : ∀ {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ}, finite_index_span_condition U N → N ≤ N' → finite_index_span_condition U N' := fun h e =>
    h.trans (Submodule.span_mono fun A ⟨x, B, y, z⟩ => ⟨x, B, fun i j => (y i j).trans (Nat.cast_le.2 e), z⟩)
  have mv : ∀ (𝔨 : Lie (g + r)) T, is_admissible_matrix.SmallRangeSequence 𝔨 T → PolynomialExpressionBound 𝔨 R → ∃ γ 𝔩, laurent_series_compatible γ ∧ period_matrix_bound_3 c (arithmeticAction_1 γ.1 T) ∧ PolynomialExpressionBound 𝔩 R ∧
      is_admissible_matrix.SmallRangeSequence 𝔩 (arithmeticAction_1 γ.1 T) ∧ arithmeticAction_1 γ.1 '' is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔨 T = is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 (arithmeticAction_1 γ.1 T) := fun 𝔨 T h sz => by
    obtain ⟨γ, i, m⟩ := (l.continuous_group_condition g r).2.2.2.2.2.2 c red T h.1
    obtain ⟨𝔩, exists_alg_equiv_of_fixed_values⟩ := exists_rational_local_matrix_data G γ 𝔨
    obtain ⟨t1, -, t2⟩ := transfer_lie_bounds G l i exists_alg_equiv_of_fixed_values
    exact ⟨γ, 𝔩, i, m, t1 _ sz, (t2 T h.1).2.1 h, (t2 T h.1).2.2.1⟩
  obtain ⟨T₁, h₁, hx⟩ : ∃ T₁, is_admissible_matrix.SmallRangeSequence 𝔥 T₁ ∧ ∀ γ, laurent_series_compatible γ → period_matrix_bound_3 c (arithmeticAction_1 γ.1 T₁) → ∀ i j,
      |complex_of_rooted_direction_system (local_component_lifting (arithmeticAction_1 γ.1 T₁)) i j| ≤ PolynomialMatrix_4.E 33 R := by
    obtain ⟨γ, 𝔩, i, m, s, x, y⟩ := mv 𝔥 T h sz
    obtain ⟨q, v₀, s₀, h_arg_6425, -, -, u1, -, -, exists_alg_equiv_of_fixed_values, -, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, -⟩ := ms 𝔩 _ R m (x.exists_spanning_field_generators l) s
    obtain ⟨-, d1, d2⟩ := estimate_of_small_range_sequence f l ((u1.map _).smul _) exists_alg_equiv_of_fixed_values (mem_subfield_of_algebraic_sequence x) x
    obtain ⟨τ, v, S, -, z, z'⟩ := d1 _ x
    have sum_vanishes_iff_on_uniqueness_sets : ∀ (τ : WittCoordinateLift g) (v : is_projective_tensor_power g r ℝ) s, local_component_lifting (field_range_le_of_ratios_generate τ v s) = τ := fun _ _ _ => by ext; simp [local_component_lifting, field_range_le_of_ratios_generate]
    obtain ⟨τ₁, tez_100, twm_100⟩ := exists_valuation_adapted_coordinates f c0 (hR.E 11) (PolynomialMatrix_4.exists_alg_hom_of_relations 11 hκ) (PolynomialMatrix_4.le_iterated_bound 11 hcR) z.1 (sum_vanishes_iff_on_uniqueness_sets τ _ _ ▸ z' ▸ m.2.1)
      fun A hA => Submodule.span_mono (by
        rintro A ⟨x, B, y, z⟩
        exact ⟨x, B, z.symm, fun i j => by exact_mod_cast y i j⟩) (cont_diff_at_smul_fderiv_apply triple_sub_one_mul_eq_zero a2 hA)
    obtain ⟨T₁, def_101, ist_100⟩ := y.ge (x.mem_auxiliary_sequence_of_small_range.2 (d2 τ₁ 0 0 isSymm_zero ⟨tez_100, zero_mem _, zero_mem _⟩))
    refine ⟨T₁, h.mem_auxiliary_sequence_of_small_range.1 def_101, fun δ i' m' => ?_⟩
    obtain ⟨P, hP⟩ := (l.group_field_condition g r).2.1
    have ite_101 := (hP _).1 (P.mul_mem ((hP _).2 i') ((hP _).2 (admissible_inv l i)))
    obtain ⟨-, γ₀, b, c, -, e⟩ := (l.group_field_condition g r).2.2.1 _ ite_101
    have := (exists_lift_of_arithmetic_action f l.continuous_group_condition (symmetric_of_level_decomposition l.group_field_condition ite_101 e) e (matrix_action_mem_of_maps_le G l i def_101.1)).2.1
    rw [← matrix_mul_action_eq_comp_apply G l i ite_101 def_101.1, inv_mul_cancel_right, ist_100, sum_vanishes_iff_on_uniqueness_sets] at this
    rw [PolynomialMatrix_4.exp_iterate_add] at twm_100
    exact fun a b => PolynomialMatrix_4.le_exp_bound_of_le (this ▸ twm_100 γ₀ (this ▸ m'.2.1) a b)
  obtain ⟨γ, 𝔩, i, m, s, x, y⟩ := mv 𝔥 T₁ h₁ sz
  obtain ⟨q, v₀, s₀, h_arg_6425, q0, bracket_quadratic_form_le, u1, v1, v2, exists_alg_equiv_of_fixed_values, -, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, h_loc_20248⟩ := ms 𝔩 _ R m (x.exists_spanning_field_generators l) s
  replace a2 := PolynomialMatrix_4.up (k := 33) a2
  obtain ⟨n, q', n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, p, p1, p2⟩ := eq_zero_of_grid_vanishing f fb.hB1 h_arg_3059 G l cn height_succ_le_pow_two ⟨PolynomialMatrix_4.exists_alg_hom_of_relations 33 exists_common_period_mod_ideal.1, PolynomialMatrix_4.exists_alg_hom_of_relations 33 exists_common_period_mod_ideal.2⟩
    (A.mono (PolynomialMatrix_4.le_expansion 33 R)) combine_algebra_blocks q0 (bracket_quadratic_form_le.trans a2) u1 (fun i j => (v1 i j).trans (by exact_mod_cast a2))
    (fun i j => (v2 i j).trans (by exact_mod_cast a2)) exists_alg_equiv_of_fixed_values (mem_subfield_of_algebraic_sequence x) (cont_diff_at_smul_fderiv_apply triple_sub_one_mul_eq_zero a2) (cont_diff_at_smul_fderiv_apply u4 a2) (cont_diff_at_smul_fderiv_apply h_loc_20248 a2) x (hx γ i m)
  rw [PolynomialMatrix_4.exp_iterate_add] at n1 polynomial_bound_by_sixth_power p1
  choose p' def_101 ist_100 using fun j => y.ge (x.mem_auxiliary_sequence_of_small_range.2 (p1 j).1)
  rw [h.chart_fiber_eq h₁] at def_101 y
  have inv_height_bound_iff_mul_mem := (go g (M * (2 * q')) ⟨Nat.mul_pos lv.1 (by omega), height_succ_le_pow_two.2.mul_right _⟩).pure
  have eight_mul_sq_le_add_three_cube : PolynomialMatrix_4.E 95 (M * (2 * q')) ≤ PolynomialMatrix_4.E 146 R := (PolynomialMatrix_4.bound_mono_right 95 (PolynomialMatrix_4.con_101 (k := 50) hR (by
    have := PolynomialMatrix_4.exists_alg_hom_of_relations 50 A.le.1; have := PolynomialMatrix_4.up (k := 50) polynomial_bound_by_sixth_power; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))).trans_eq (PolynomialMatrix_4.exp_iterate_add 95 51 R)
  refine mem_valuation_subring_of_monic finite_place_chordal_distance_properties.complex_matrix_reduction_consequences.integral_finset cut (fun j => mem_orbit_closure_of_mem _ (def_101 j)) (fun k shifted_commutator_sandwich_eq_zero P hP H => ?_) (fun j => witt_coordinate_bound.auxiliary_quartic_bounds f fb.hB1
    (inv_height_bound_iff_mul_mem.1.1.mono eight_mul_sq_le_add_three_cube) (inv_height_bound_iff_mul_mem.2.mono eight_mul_sq_le_add_three_cube) ?_) (PolynomialMatrix_4.con_101 (k := 179) hR (by
      have := PolynomialMatrix_4.up (k := 179) n1; have := PolynomialMatrix_4.up (k := 179) admissible_of_bounded_matrix_tests; have := PolynomialMatrix_4.up (k := 179) e1; have := PolynomialMatrix_4.up (k := 179) (PolynomialMatrix_4.exp_iterate_add 9 146 R).le; have := PolynomialMatrix_4.up (k := 179) (PolynomialMatrix_4.exp_iterate_add 17 146 R).le; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))
  · rintro _ ⟨δ, hδ, T', h', rfl⟩
    obtain ⟨P', r1, r2⟩ := exists_homogeneous_transform combine_algebra_blocks i hP
    obtain ⟨t, -, ht⟩ := ((combine_algebra_blocks.mem δ).1 hδ).2 T' h'.1
    rw [ht, exists_polynomial_of_unit_derivative hP, (r2 T' h'.1 (matrix_action_mem_of_maps_le G l i h'.1)).1 (p2 k (shifted_commutator_sandwich_eq_zero.trans e1) P' r1 (fun j => ist_100 j ▸
      (r2 _ (def_101 j).1 (matrix_action_mem_of_maps_le G l i (def_101 j).1)).2 (H j)) _ (x.mem_auxiliary_sequence_of_small_range.1 (y.le ⟨_, h', rfl⟩))), mul_zero]
  · have := (p1 j).2.arithmeticAction_1 f l.group_field_condition l.continuous_group_condition (admissible_inv l i)
    rw [← ist_100, inverse_action_action G l i (def_101 j).1] at this
    exact ⟨this.1, this.2.1.imp fun t a => ⟨a.1, a.2.1, a.2.2.trans (Nat.cast_le.2 (PolynomialMatrix_4.exp_bound_mono (by norm_num) R))⟩,
      this.2.2⟩

end differentiable_function_integral_estimate.ProjectiveVarieties_1
