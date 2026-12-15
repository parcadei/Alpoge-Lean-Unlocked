import P.DotProductSingletonWords_M27608
import P.NormKroneckerEqMul_M18682
import P.ExistsExponentialCountingParameters_M48563
import P.PrimeWeightBoundHolds_M75789
import P.FgAdjoinAndIsTranscendenceBasis_M32178
import P.TrdegOfIndependentCoordinatePolynomial_M92900
import P.FgAdjoinAndIsTranscendenceBasis_M63070

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace differentiable_function_integral_estimate.C.intermediate_field_valuation_extension_property
open Filter Topology LinearApproximation MvPolynomial
open PolynomialMatrix_4 (satisfies_lie_constraints mv_polynomial_condition_4 polynomial_index_type_3)
open PolynomialMatrix_4.C (filtration_degree_additivity elim exists_analytic_curve_of_frequent_zeros homogeneous_ideal_vanishes_smul exists_finite_zero_set_basis prime_weight_bound_holds)

theorem exists_polynomial_of_mem_empty_span_power {ι : Type} (D : ℕ) : ∀ f ∈ W ([] : List (Mie_100 ι)) ^ D,
    ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = f x := by
  have ad : ∀ (D : ℕ) (f f' : Mie_100 ι), (∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = f x) →
      (∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = f' x) →
      ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = (f + f') x :=
    fun D f f' ⟨F, a, b⟩ ⟨F', a', b'⟩ => ⟨F + F', (totalDegree_add _ _).trans (max_le a a'), fun x => by simp [b, b']⟩
  induction D with
  | zero =>
    intro f hf
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (pow_zero (W ([] : List (Mie_100 ι))) ▸ hf)
    exact ⟨C y, by simp, fun x => by simp⟩
  | succ D ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun m hm n hn => ?_) (ad _)
    obtain ⟨F, a, b⟩ := ih m hm
    obtain ⟨F', a', b'⟩ : ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ 1 ∧ ∀ x, eval x F = n x := by
      induction hn using Submodule.span_induction with
      | mem u hu =>
        rcases hu with (rfl | ⟨i, rfl⟩) | h
        exacts [⟨1, by simp, fun x => by simp⟩, ⟨X i, by simp, fun x => by simp⟩, absurd h (by simp)]
      | zero => exact ⟨0, by simp, fun x => by simp⟩
      | add u v _ _ p q => exact ad _ _ _ p q
      | smul c u _ p =>
        obtain ⟨F, a, b⟩ := p
        exact ⟨c • F, (totalDegree_smul_le _ _).trans a, fun x => by simp [b]⟩
    exact ⟨F * F', (totalDegree_mul _ _).trans (add_le_add a a'), fun x => by simp [b, b']⟩

section
variable {I A B N ν : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype N] {ψ : N → (A → ℂ) × (B → ℂ) → ℂ}

variable (ψ) in
def ConvexEquivariantParametrization (v : A → ℂ) (p : B → ℂ) : Prop := ∃ (d : ℂ → A → ℂ) (ζ : ℂ → B → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧
  ζ 0 = p ∧ d 0 = v ∧ (¬ ∀ᶠ s in 𝓝 0, ζ s = p) ∧ (∀ᶠ s in 𝓝 0, ∀ n, ψ n (d s, ζ s) = 0) ∧
  ∀ e e', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 0, eval ![d s e, d s e'] H = 0

theorem analytic_polynomial_family_2 (wd : filtration_degree_additivity) {y : (I → ℝ) → B → ℂ} (mixed_anticommutator_eq_scaled_delta : Continuous y) (y2 : y.Injective) {G : Mie_100 (A ⊕ I)}
    {p : A ⊕ I → ℝ} (h1 : ∀ n, AnalyticAt ℂ (ψ n) (fun a => p (.inl a), y (p ∘ .inr)))
    (h3 : ∀ x, G x = 0 → ∀ n, ψ n (fun a => x (.inl a), y (x ∘ .inr)) = 0)
    (h : ¬ AnalyticFieldExtensions_2.lie_word_weight_condition G (Finset.univ.map .inl) p) : ConvexEquivariantParametrization ψ (fun a => p (.inl a)) (y (p ∘ .inr)) := by
  obtain ⟨H, hH⟩ := not_forall.1 h
  have := frequently_iff_neBot.1 (not_eventually.1 hH)
  obtain ⟨U, hU⟩ := @Ultrafilter.exists_le _ _ this
  have u1 := eventually_iff.2 (le_principal_iff.1 (hU.trans inf_le_right))
  have mem_subfield_of_algebraic_sequence := hU.trans inf_le_left
  obtain ⟨t, ht⟩ := (u1.mono fun x c => of_not_imp (not_of_not_imp c)).choice
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.1 (u1.mono fun x c => Function.ne_iff.1 (y2.ne (a₁ := x ∘ .inr)
    (a₂ := p ∘ .inr) fun e => not_of_not_imp (not_of_not_imp c) (by
      rintro (i | i) hi
      exacts [absurd (by simp) hi, congrFun e i])))
  choose R r1 r2 using fun e : A × A => elim U t (fun x i => x (.inl (![e.1, e.2] i))) (fun i => H (.inl (![e.1, e.2] i)))
    fun i => ht.mono fun x c => c _ (by simp)
  have c := fun o => analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := (0 : A ⊕ B → ℂ))) o
  have a1 := fun a => (analyticAt_const (v := (p (.inl a) : ℂ))).add (c (.inl a))
  have a2 := (analyticAt_const (v := y (p ∘ .inr))).add (analyticAt_pi_iff.2 fun b => c (.inr b))
  obtain ⟨γ, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := exists_analytic_curve_of_frequent_zeros wd (A ⊕ B) (N ⊕ A × A) (fun i z => i.elim
    (fun n => ψ n (fun a => p (.inl a) + z (.inl a), y (p ∘ .inr) + fun b => z (.inr b))) fun e => eval (fun i =>
        (p (.inl (![e.1, e.2] i)) : ℂ) + z (.inl (![e.1, e.2] i))) (R e)) (fun z => z (.inr j)) (by
      rintro (n | e)
      exacts [(h1 n).comp_of_eq ((analyticAt_pi_iff.2 a1).prod a2) (Prod.ext (funext fun _ => add_zero _) (add_zero _)),
        (AnalyticOnNhd.eval_mvPolynomial (R e) _ trivial).comp (analyticAt_pi_iff.2 fun i => a1 _)]) (c _)
    (Tendsto.frequently (f := fun x : A ⊕ I → ℝ => Sum.elim (fun a => (x (.inl a) : ℂ) - p (.inl a))
      (y (x ∘ .inr) - y (p ∘ .inr))) (Tendsto.mono_left (Continuous.tendsto' (continuous_pi (by
        rintro (a | b) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply] <;> fun_prop)) p 0 (by
          ext o; cases o <;> simp)) mem_subfield_of_algebraic_sequence) (((u1.and hj).and (eventually_all.2 r2)).mono fun x c => ⟨sub_ne_zero.2 c.1.2, by
      have := h3 x (of_not_imp c.1.1)
      rintro (n | e) <;> simp only [Sum.elim_inl, Sum.elim_inr, add_sub_cancel]
      exacts [this n, c.2 e]⟩).frequently)
  refine ⟨_, _, (analyticAt_pi_iff.2 a1).comp_of_eq g1 g2, a2.comp_of_eq g1 g2, by ext; simp [g2], by ext; simp [g2],
    fun d => level_subgroup_of_matrix_and_polynomial (d.mono fun s e => add_eq_left.1 (congrFun e j)), (eventually_all.2 lift_compatibility_of_intertwining).mono fun s d n => d (.inl n),
      fun e e' => ⟨R (e, e'), r1 _, (lift_compatibility_of_intertwining (.inr (e, e'))).mono
        fun s d => Eq.trans (congrArg (eval · _) (funext fun i => by fin_cases i <;> rfl)) d⟩⟩

theorem count_1 [DecidableEq I] [DecidableEq A] (wd : filtration_degree_additivity) (al : alg_of_size_of_invariant_siegel_quot) (h_loc_1412 : mv_polynomial_condition_4) (bounded_weighted_family_estimate : AnalyticFieldExtensions_2.tripotent_extension_condition) {c S D δ : ℕ} (K : PolynomialListBounds c)
    {L : List (Mie_100 I)} {y : (I → ℝ) → B → ℂ} (mixed_anticommutator_eq_scaled_delta : Continuous y) (y2 : y.Injective)
    (h1 : ∀ n d t, AnalyticAt ℂ (ψ n) (d, y t)) (F : ν → polynomial_index_type_3 I) (Q : N → MvPolynomial (A ⊕ ν) ℂ)
    (h2 : ∀ k, satisfies_lie_constraints L D (F k)) (h3 : ∀ n, (Q n).totalDegree ≤ δ)
    (h4 : ∀ n d t, eval (Sum.elim d fun k => F k t) (Q n) = 0 ↔ ψ n (d, y t) = 0) (D1 : 1 ≤ D) (hD : 2 * (δ * D) ≤ S)
    (ok : K.ok S (L.map (pull (.inr : I → A ⊕ I)))) {T : ℝ} (hT : 1 ≤ T) (P : Finset (I → ℝ)) (v : (I → ℝ) → A → ℤ)
    (hP : ∀ t ∈ P, (∀ n, ψ n (fun a => v t a, y t) = 0) ∧ ∀ a, |(v t a : ℝ)| ≤ T)
    (hc : exists_ring_maps_with_nilpotent_images (Fintype.card A + c + 11) S * T ^ (1 / (S : ℝ)) < P.card) :
    ∃ t ∈ P, ∃ t' ∈ P, ConvexEquivariantParametrization ψ (fun a => v t' a) (y t) := by
  classical
  by_contra hn
  have mem : ∀ (L' : List (Mie_100 (A ⊕ I))) (F' : ν → polynomial_index_type_3 (A ⊕ I)), (∀ k, satisfies_lie_constraints L' D (F' k)) →
      (∑ n, fun x : A ⊕ I → ℝ => ‖eval (Sum.elim (fun a => (x (.inl a) : ℂ)) fun k => F' k x) (Q n)‖ ^ 2) ∈ W L' ^ S :=
    fun L' F' h => sum_mem fun n _ => (al.1 _ L' 0 _).1 S hD (by
      have := ((h_loc_1412 _ L' _ 0 _ 0).2.2.1 ((h_loc_1412 _ L' D δ 0 0).2.2.2.1 _
        (Sum.elim (fun a (x : A ⊕ I → ℝ) => (x (.inl a) : ℂ)) F') (Q n) (by
          rintro (a | k)
          exacts [(h_loc_1412 _ L' D 0 0 0).2.1 (fun x => x (.inl a)) ((al.1 _ L' 0 1).1 D D1 (by
            rw [pow_one]; exact Submodule.subset_span (.inl (.inr ⟨_, rfl⟩)))), h k]) (h3 n))).2.2.2.1
      convert this using 6 with x
      funext o; cases o <;> rfl)
  obtain ⟨G, hG⟩ : ∃ G : Mie_100 (A ⊕ I), G = ∑ n, fun x : A ⊕ I → ℝ =>
    ‖eval (Sum.elim (fun a => (x (.inl a) : ℂ)) fun k => F k (x ∘ .inr)) (Q n)‖ ^ 2 := ⟨_, rfl⟩
  have g1 : ∀ x, G x = 0 ↔ ∀ n, ψ n (fun a => x (.inl a), y (x ∘ .inr)) = 0 := fun x => by
    rw [hG, Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
    simp [h4]
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ x p : A ⊕ I → ℝ, (Finset.univ.map .inl).piecewise x p = Sum.elim (x ∘ .inl) (p ∘ .inr) := fun x p => by
    ext o; cases o <;> simp [Finset.piecewise]
  have := bounded_weighted_family_estimate c K _ S _ G (Finset.univ.map .inl) T (P.image fun t => Sum.elim (fun a => (v t a : ℝ)) t) ⟨ok, ?_, hT,
    fun p => ?_, Finset.forall_mem_image.2 fun t ht => ⟨(g1 _).2 (by simpa using (hP t ht).1),
      fun l hl => ?_, Finset.forall_mem_image.2 fun t' ht' => ⟨fun _ => by_contra fun d => hn ⟨t, ht, t', ht', ?_⟩,
        fun d => by rw [show t = t' from funext fun i => d (.inr i) (by simp)]⟩⟩⟩
  · rw [Finset.card_image_of_injective (f := fun t => Sum.elim (fun a => (v t a : ℝ)) t) _ fun t t' e =>
      congrArg (· ∘ Sum.inr) e, Finset.card_map,
      Finset.card_univ] at this
    exact hc.not_ge this
  · exact hG ▸ mem _ (fun k x => F k (x ∘ .inr)) fun k =>
      ⟨(al.1 I L 0 D).2.2.1 _ _ _ (h2 k).1, (al.1 I L 0 D).2.2.1 _ _ _ (h2 k).2⟩
  · obtain ⟨H, a, b⟩ := exists_polynomial_of_mem_empty_span_power S _ (mem [] (fun k _ => F k (p ∘ .inr)) fun k => (h_loc_1412 _ [] D 0 0 0).1 _)
    exact ⟨H, a, fun x => by rw [b, hG, exists_uniform_valuation_bound_of_is_algebraic, Finset.sum_apply, Finset.sum_apply]; rfl⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hl
    exact ⟨(hP t ht).2 a, _, rfl⟩
  · rw [exists_uniform_valuation_bound_of_is_algebraic] at d
    simpa using analytic_polynomial_family_2 wd mixed_anticommutator_eq_scaled_delta y2 (fun n => h1 n _ _) (fun x => (g1 x).1) d

end

open SiegelGeometry SiegelGeometry.holds_for_admissible_forms is_admissible_matrix Matrix
open PolynomialMatrix_4 (E Le)

theorem analytic_at_symmetric_block_projection {g r : ℕ} (z : invariant_forms_submodule (g + r)) : AnalyticAt ℂ (fun z : invariant_forms_submodule (g + r) => scalar_tower_polynomial_comparison (local_component_lifting (sym z))) z :=
  analyticAt_pi_iff.2 fun _ => analytic_at_sym_entry analyticAt_id _ _

theorem local_lift_action_mem {g r : ℕ} {T : WittCoordinateLift (g + r)} (h : T.IsSymm) : scalar_tower_polynomial_comparison (local_component_lifting T) ∈ weight_submonoid g ↔ T ∈ theta_coordinate_value_pow_four_transform g r := by
  rw [weight_submonoid, Set.mem_setOf_eq, sym_of_symmetric (A := local_component_lifting T) (h.submatrix _)]
  exact (and_iff_right h).symm

theorem analytic_at_symmetric_coordinate (coe : matrix_extension_property) (continuous_matrix_principle : paired_transform_analytic_at_and_fderiv) {g r : ℕ} (M : ℕ) {z : invariant_forms_submodule (g + r)} (h : sym z ∈ theta_coordinate_value_pow_four_transform g r) (k : is_admissible_complex_matrix g r M) :
    AnalyticAt ℂ (fun z => is_admissible_matrix.co M (sym z) k) z := by
  have m : ∀ (n : ℕ) (e : Fin n → Fin (g + r)) (i : Fin n), AnalyticAt ℂ
      (fun z : invariant_forms_submodule (g + r) => ((sym z).submatrix e (Fin.natAdd g) *ᵥ aeval_preserves_congruence k.1) i) z := fun n e i =>
    Finset.analyticAt_fun_sum .univ fun j _ =>
      (analytic_at_sym_entry analyticAt_id (e i) (Fin.natAdd g j)).mul (analyticAt_const (v := aeval_preserves_congruence k.1 j))
  have a := fun a b => (continuous_matrix_principle g 1 a b (fun _ => 1) (scalar_tower_polynomial_comparison (local_component_lifting (sym z)), (2 * Real.pi * Complex.I : ℂ) • adjoint_conjugate_bracket_coordinates (sym z) *ᵥ aeval_preserves_congruence k.1)
    one_pos ⟨1, fun u => by simp⟩ ((local_lift_action_mem h.1).2 h)).1.comp_of_eq ((analytic_at_symmetric_block_projection z).prod
      (analyticAt_pi_iff.2 fun i => (analyticAt_const (v := (2 * Real.pi * Complex.I : ℂ))).mul (m g (Fin.castAdd r) i))) rfl
  simp only [one_mul] at a
  rw [funext fun z => coe g r M (sym z) k (symmetrization_symmetric z)]
  exact (analyticAt_const.mul ((Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
    (m r (Fin.natAdd g) i)).div_const)).cexp.mul (analyticAt_const.mul (a _ _))

theorem valuation_extension_of_derivative_bound (h_loc_1412 : mv_polynomial_condition_4) (bounded_weighted_family_estimate : AnalyticFieldExtensions_2.tripotent_extension_condition) (tensor_valuation_bound : continuous_derivative_bound_3) : valuation_extension_of_local := by
  classical
  intro good coe continuous_matrix_principle arithmetic_variety_of_minpoly g M lv r R exists_common_period_mod_ideal δ e ι ScaledAdjointPair_1 β _ Y S v f Q he hY hf hQ hS hc
  obtain ⟨I, _, _, L, K, τ, s, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation, polynomial_reduction_of_finite_count, polynomial_criterion_of_valuation_bounds⟩ := arithmetic_variety_of_minpoly g r M _ R (good _ M lv.resolution_step_of_smooth)
    ((PolynomialMatrix_4.exp_bound_mono (by norm_num) M).trans exists_common_period_mod_ideal.1) exists_common_period_mod_ideal.2
  obtain ⟨F, f1, f2⟩ := exists_finite_zero_set_basis (Set.range f)
  obtain ⟨F', bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_finite_zero_set_basis (Set.range Q)
  have h_loc_15100 : PolynomialMatrix_4.ContainsSpecialLinear_1 (E 8 R) := (lv.indexed_integral_expression.mono ((PolynomialMatrix_4.le_expansion 95 M).trans exists_common_period_mod_ideal.1)).E 8
  have assemble_block_matrix : E 8 R ≤ E 9 R := PolynomialMatrix_4.exp_bound_mono (by norm_num) R
  generalize E 8 R = b at c1 c2 polynomial_reduction_of_finite_count polynomial_criterion_of_valuation_bounds h_loc_15100 assemble_block_matrix
  generalize E 9 R = b' at hc assemble_block_matrix
  obtain ⟨X, x1, deformed_anticommutator, differential_criterion_of_chordal_bounds⟩ : ∃ X, δ + e + Fintype.card ι + b' ≤ X ∧ 2 * (δ * b) ≤ X ∧
      PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images (Fintype.card ι + 14 + 11) X = PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images (Fintype.card ι + 40) (δ + e + Fintype.card ι + b') :=
    ⟨PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images 15 _, PolynomialMatrix_4.term_le_fibre_bound _ _, (Le.mul Le.exists_exponential_counting_parameters (Le.mul (j := 13) (Le.measure_singleton_eq_zero (by omega)) (Le.measure_singleton_eq_zero (by omega))))
      (h_loc_15100.mono (by omega)), PolynomialMatrix_4.map_polynomial_map _ _ _⟩
  have auxiliary_polynomial_substitution_1 : ∀ t, sym (scalar_tower_polynomial_comparison (τ t)) = τ t := fun t => sym_of_symmetric (curve_point_bound_of_auxiliary_bounds t).1.1
  choose k ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq using fun n : F => show ∃ k ≤ δ, n.1.IsHomogeneous k by
    obtain ⟨j, hj⟩ := f1 n.2
    exact hj ▸ (hf j).1
  choose! tt ht using fun p hp => valuation_extension_of_approximation p (hS p hp).1
  obtain ⟨_, a1, _, a2, d, ζ, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, continuous_polynomial_of_lie_reduction⟩ := count_1 (N := F ⊕ F')
    (ψ := Sum.elim (fun n z => eval (is_admissible_matrix.co M (sym z.2)) n.1) fun n z => eval (Sum.elim z.1 (zpow_mul_mem_padic_int_iff (sym z.2))) n.1)
    prime_weight_bound_holds LinearApproximation.A.number_field_valuation_condition_holds_10 h_loc_1412 bounded_weighted_family_estimate K (y := fun t => scalar_tower_polynomial_comparison (τ t)) (continuous_pi fun p => curve_point_vanishing_of_fiber_hypotheses.matrix_elem _ _)
    (fun t t' h => integer_ring_criterion_of_saturation ((auxiliary_polynomial_substitution_1 t).symm.trans ((congrArg sym h).trans (auxiliary_polynomial_substitution_1 t')))) (by
      rintro (n | n) d t
      · exact (AnalyticOnNhd.eval_mvPolynomial n.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
          (analytic_at_symmetric_coordinate coe continuous_matrix_principle M ((auxiliary_polynomial_substitution_1 t).symm ▸ (curve_point_bound_of_auxiliary_bounds t).1) i).comp_of_eq analyticAt_snd rfl)
      · refine (AnalyticOnNhd.eval_mvPolynomial n.1 _ trivial).comp (analyticAt_pi_iff.2 ?_)
        rintro (i | i)
        exacts [analyticAt_pi_iff.1 analyticAt_fst i, analytic_at_sym_entry analyticAt_snd _ _])
    (Sum.elim (fun i t => s t * is_admissible_matrix.co M (τ t) i) fun (i : double_block_equiv (g + r)) t => τ t i.1 i.2)
    (Sum.elim (fun n => rename (.inr ∘ .inl) n.1) fun n => rename (Sum.map id .inr) n.1)
    (by rintro (i | i); exacts [polynomial_criterion_of_valuation_bounds i, polynomial_reduction_of_finite_count _ _]) (by
      rintro (n | n) <;> refine (totalDegree_rename_le _ _).trans ?_
      · exact (scaled_product_le_scaled_sq n).totalDegree_le.trans (ad_mul_vec_eq_inclusion_mul_ad_mul_projection n)
      · obtain ⟨j, hj⟩ := bracket_quadratic_form_le n.2
        exact hj ▸ hQ j) (by
      rintro (n | n) d t <;> simp only [Sum.elim_inl, Sum.elim_inr, eval_rename, auxiliary_polynomial_substitution_1]
      · exact (congrArg (· = 0) (homogeneous_ideal_vanishes_smul (scaled_product_le_scaled_sq n) _ _)).to_iff.trans (mul_eq_zero_iff_left (pow_ne_zero _ (curve_point_bound_of_auxiliary_bounds t).2))
      · exact (congrArg (eval · n.1 = 0) (funext fun o => by cases o <;> rfl)).to_iff)
    (le_trans (by norm_num) h_loc_15100) deformed_anticommutator (c2 _ .inr X (by omega) (by rw [Fintype.card_sum]; omega)) hY (S.image tt)
    (fun t => v (τ t)) (Finset.forall_mem_image.2 fun p hp => ⟨by
      rintro (n | n) <;> simp only [Sum.elim_inl, Sum.elim_inr, auxiliary_polynomial_substitution_1] <;> rw [ht p hp]
      · obtain ⟨j, hj⟩ := f1 n.2
        exact hj ▸ (hS p hp).2.1 j
      · obtain ⟨j, hj⟩ := bracket_quadratic_form_le n.2
        exact hj ▸ (hS p hp).2.2.1 j, (ht p hp).symm ▸ (hS p hp).2.2.2⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans ((congrArg τ h).trans (ht q hq)),
        ← PolynomialMatrix_4.multilinear_map_list_sum, differential_criterion_of_chordal_bounds]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 (by omega)))) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a1
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 a2
  have s0 : sym (ζ 0) = p := by rw [lift_compatibility_of_intertwining, auxiliary_polynomial_substitution_1, ht p hp]
  obtain ⟨T, d', evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data⟩ := is_admissible_matrix.analytic_matrix_data.symmetric_vanishing_criterion (d₀ := v q) (p := p)
    (Q := fun d T => T ∈ theta_coordinate_value_pow_four_transform g r ∧ (∀ k, eval (is_admissible_matrix.co M T) (f k) = 0) ∧ ∀ l, eval (Sum.elim d (zpow_mul_mem_padic_int_iff T)) (Q l) = 0)
    ⟨d, fun s => sym (ζ s), g1, analytic_at_sym_entry g2, s0, by rw [level_subgroup_of_matrix_and_polynomial, ht q hq], fun h => polynomial_bound_of_joint_filtration (h.mono fun s e =>
      (sym_injective_1 (e.trans s0.symm)).trans lift_compatibility_of_intertwining), (determinant_bounds_of_local_subgroups.and (((analytic_at_symmetric_block_projection _).comp g2).continuousAt.eventually_mem
        ((tensor_valuation_bound g).1.mem_nhds ((local_lift_action_mem (symmetrization_symmetric _)).2 (s0 ▸ (hS p hp).1.1))))).mono fun s h =>
          ⟨symmetrization_symmetric _, (local_lift_action_mem (symmetrization_symmetric _)).1 h.2, fun k => f2 _ (fun n => h.1 (.inl n)) _ ⟨k, rfl⟩,
            fun l => definable_formula_exists_arrays _ (fun n => h.1 (.inr n)) _ ⟨l, rfl⟩⟩, continuous_polynomial_of_lie_reduction⟩ one_pos
  exact ⟨p, hp, q, hq, T, d', ⟨fun i => evr_100 i.1 i.2, fun t ht => (ideal_polynomial_data t ht).2.2.1⟩, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1,
    fun t ht => (ideal_polynomial_data t ht).2.2.2⟩

end differentiable_function_integral_estimate.C.intermediate_field_valuation_extension_property
