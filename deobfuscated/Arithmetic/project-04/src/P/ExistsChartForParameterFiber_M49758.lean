import P.ScaleDominates_M61470
import P.ExistsChartForParameterFiber_M85737
import P.DifferentialValuationFamilyOfCone_M75970
import P.NormSqMulPowLeSumOfSquares_M82055
set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.ValuedFieldExtensions_4.C
open IntermediateField Set Filter
open UniformBounds_1 (OrthogonalTripotentDecomposition extension_valuation_condition)
open UniformPoints_1.W (OrthogonalParitySystem GeneratedFunctionAlgebra has_bounded_polynomial_representation)
open ValuedFieldExtensions_6 (Over)
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J (eval_complexity_bound)
open ValuedFieldExtensions_3.Val (Top)
open UniformPoints_1.IntermediateValuations_1.W (finite_generator_algebra adjoin_eq_top_of_transcendence_basis generated_function_algebra_of_mem over_of_valuation_minimal)
open UniformPoints_1.ValuationIntegrality_7.W (hypersurface_bound_of_jacobian)
open scoped Classical
section
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [Fintype σ] [DecidableEq σ] {h : σ → K} {D : σ → Derivation k K K}

theorem exists_chart_for_parameter_fiber (analytic_estimate_of_homogeneous_cone : UniformPoints_1.W.valued_field_extension_condition) (exists_valuation_comparison_family : OrthogonalTripotentDecomposition h D) (T : Finset K) (t0 : 0 ∉ T) {O : ValuationSubring K} (o : Over k O) :
    ∃ (A : Finset K) (β : K) (h : σ → K), (∀ b ∈ A, b ∈ O) ∧ OrthogonalParitySystem k (T : Set K) A β h := by
  obtain ⟨c, -, hc⟩ := analytic_estimate_of_homogeneous_cone
  obtain ⟨y, θ, tb, e⟩ := exists_primitive_residue_multiple exists_valuation_comparison_family
  obtain ⟨s, s1, s2⟩ := ((eventually_ge_atTop (Fintype.card σ + Module.finrank (adjoin k (range y)) K + T.card)).and
    ((eventually_all_finset (insert θ T)).2 fun τ _ => mollify_support_and_fderiv tb τ)).exists
  obtain ⟨Ξ, -, -, commuting_span_involution_bound⟩ := hc s _ k K y θ T ⟨by omega, tb, e, by omega, by omega, t0, s2⟩
  obtain ⟨A, β, g, -, m, c⟩ := commuting_span_involution_bound O o
  exact ⟨A, β, _, m, UniformPoints_1.ValuedPolynomialExtension_1.W.exists_reindex_transcendence_basis c (Fintype.equivFin σ)⟩

theorem ext (height_pair_one : UniformPoints_1.W.valuation_restriction_condition_6) (iterated_ratio_analytic_criterion : UniformPoints_1.W.stabilizer_index_and_conjugate_bounds) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (fg : extension_valuation_condition k K) (exists_valuation_comparison_family : OrthogonalTripotentDecomposition h D) {T : Set K} {A : Finset K} {β x : K} (c : OrthogonalParitySystem k T A β h)
    (hx : (∀ i a, GeneratedFunctionAlgebra k A a → GeneratedFunctionAlgebra k A (h i * D i a)) → ∀ i, ∃ (r : K) (e : ℕ), GeneratedFunctionAlgebra k A r ∧ h i * D i x = r * x ^ e) : OrthogonalParitySystem k T (insert x A) β h := by
  obtain ⟨D', f', de⟩ := c.aev_100
  obtain rfl : D = D' := (exists_homogeneous_of_bounded_polynomial k K fg σ h exists_valuation_comparison_family.tb).1.unique exists_valuation_comparison_family f'
  have up : ∀ {O : ValuationSubring K}, (∀ b ∈ insert x A, b ∈ O) → ∀ b ∈ A, b ∈ O := fun m b a => m b (Finset.mem_insert_of_mem a)
  have mul_height_le_exp_of_log_height : ∀ i, h i ∈ insert x A := fun i => Finset.mem_insert_of_mem (c.mem.2.2 i)
  refine ⟨⟨Finset.mem_insert_of_mem c.mem.1, c.mem.2.1, mul_height_le_exp_of_log_height⟩, fun O o m => c.unit O o (up m), D, exists_valuation_comparison_family, fun i => ⟨fun O o m => (de i).1 O o (up m),
    fun a ha => height_pair_one k K fg σ h D exists_valuation_comparison_family _ (hypersurface_bound_of_jacobian exists_valuation_comparison_family.tb mul_height_le_exp_of_log_height) _ fun O pa => ?_⟩⟩
  have o : Over k O := pa.2.elim fun _ a => a.elim fun _ d => over_of_valuation_minimal d.1
  refine (iterated_ratio_analytic_criterion k K fg σ _ O (h i • D i) pa).1 (Algebra.adjoin k (insert x (finite_generator_algebra k A : Set K))) (fun b m => Algebra.subset_adjoin ((Finset.mem_insert.1 m).imp id generated_function_algebra_of_mem))
    (top_le_iff.1 ((adjoin_eq_top_of_transcendence_basis exists_valuation_comparison_family.tb c.mem.2.2).ge.trans (adjoin.mono _ _ _ fun a m => Algebra.subset_adjoin (.inr m)))) (trace_span_of_paired_scalars _ o fun w m => ?_) a trivial (ha O o pa.1)
  rcases m with e | m
  · obtain ⟨r, n, p, q⟩ := hx (fun i => (de i).2) i
    rw [e, show (h i • D i) x = _ from q]
    exact ⟨pa.1 _ (Finset.mem_insert_self _ _), mul_mem (Algebra.subset_adjoin (.inr p)) (pow_mem (Algebra.subset_adjoin (.inl rfl)) n)⟩
  · exact ⟨m O o (up pa.1), Algebra.subset_adjoin (.inr ((de i).2 w m))⟩
end

theorem uniform_points_aux (analytic_estimate_of_homogeneous_cone : UniformPoints_1.W.valued_field_extension_condition) (height_pair_one : UniformPoints_1.W.valuation_restriction_condition_6) (iterated_ratio_analytic_criterion : UniformPoints_1.W.stabilizer_index_and_conjugate_bounds) (differential_valuation_family_of_cone : UniformPoints_1.W.valued_intermediate_field_condition_for_iterates) (analytic_condition_of_graded_generators : UniformBounds_1.valuation_subring_cover_condition) (uniform_points_of_dehomogenization_1 : UniformPoints_1.intermediate_field_descent_condition_4) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (d2 : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) : UniformPoints_1.C.scale_dominance_valuation_extension := by
  intro F K _ _ _ _ fg σ _ _ z D exists_valuation_comparison_family ι κ _ _ Θ b f m m0 h_ne_zero_998 H O o
  refine or_iff_not_imp_left.2 fun exists_extension_matrix_data => ?_
  obtain ⟨_, ⟨j₁, rfl⟩, n1⟩ := not_subset.1 exists_extension_matrix_data
  have : Nonempty κ := ⟨j₁⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => O.valuation (f j)
  have v1 : 1 < O.valuation (f j) := (not_le.1 fun a => n1 ((O.valuation_le_one_iff _).1 a)).trans_le (hj j₁)
  have pair_eq_code_of_equality : f j ≠ 0 := fun e => by simp [e] at v1
  suffices s : ∃ (ε l : K) (h : σ → K), eval_complexity_bound D h ≠ 0 ∧ Top O l ∧ (ε = l ∨ ε = 1 ∧ l⁻¹ ∈ range b) ∧ f j * Θ ^ m / (ε * (eval_complexity_bound D h / ∏ a, h a)) ^ m ∈ O by
    obtain ⟨ε, l, h, eventually_eq_of_equal_invariants, t, e, g⟩ := s
    obtain ⟨B, hB⟩ := exists_common_valuation_scaling_1 t (bound_succ_of_transfer eventually_eq_of_equal_invariants)
    refine ⟨ε, l, h, B, eventually_eq_of_equal_invariants, t.1, (O.valuation_le_one_iff _).1 t.2.1.le, e, hB, fun a ha => field_condition_of_adjoint_spectrum pair_eq_code_of_equality ?_ g⟩
    rcases ha with rfl | ⟨i, rfl⟩
    exacts [O.valuation.map_one.trans_le v1.le, hj i]
  obtain ⟨_, -, tb, -⟩ := exists_primitive_residue_multiple exists_valuation_comparison_family
  obtain ⟨a, ta⟩ := ValuedFieldExtensions_3.Val.exists_nonzero_weighted_fiber tb o fun e => n1 (e.ge trivial)
  obtain ⟨O₁, le, ne, sum_vanishes_iff_on_uniqueness_sets⟩ := ta.rescale_ultrascale
  have o₁ : Over F O₁ := fun c => le (o c)
  obtain ⟨y, -, mixed_anticommutator_eq_scaled_delta⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 ne)
  obtain ⟨T, t0, t1, t2, matrix_submodule_bound_combined⟩ : ∃ T : Finset K, 0 ∉ T ∧ y ∈ T ∧ f j ∈ T ∧ ∀ i, b i = 0 ∨ b i ∈ T :=
    ⟨(insert y (insert (f j) (finite_range b).toFinset)).erase 0, Finset.notMem_erase _ _, Finset.mem_erase.2 ⟨fun e => mixed_anticommutator_eq_scaled_delta (e ▸ O₁.zero_mem), Finset.mem_insert_self _ _⟩,
      Finset.mem_erase.2 ⟨pair_eq_code_of_equality, by simp⟩, fun i => or_iff_not_imp_left.2 fun n => Finset.mem_erase.2 ⟨n, by simp⟩⟩
  obtain ⟨A, β, h, image_mem_of_dual_frames, c⟩ := exists_chart_for_parameter_fiber analytic_estimate_of_homogeneous_cone exists_valuation_comparison_family T t0 o
  obtain ⟨D', f', -⟩ := c.aev_100
  have eventually_eq_of_equal_invariants := ((exists_homogeneous_of_bounded_polynomial F K fg σ h f'.tb).2 z D exists_valuation_comparison_family).1
  have C := differential_valuation_family_of_cone F K fg σ h D' f' T
  have P : ∀ A, OrthogonalParitySystem F (T : Set K) A β h → (f j)⁻¹ ∈ A → ∀ U, has_bounded_polynomial_representation F σ A U → f j * Θ ^ m / (eval_complexity_bound D h / ∏ a, h a) ^ m ∈ U ∧
      ((∀ i, b i ∈ U) → U.valuation β < 1 → U.valuation (f j * Θ ^ m / (eval_complexity_bound D h / ∏ a, h a) ^ m) < 1) := fun A c q U pa => by
    obtain ⟨w, i, d, -⟩ := pa.2
    have bounded_complexity_of_uniform_implication := (d2 F K fg σ U w i d).1
    obtain ⟨h1, h2⟩ := H U bounded_complexity_of_uniform_implication j ((exi_138 pair_eq_code_of_equality).1 (pa.1 _ q))
    rcases ((U.valuation_le_one_iff _).2 (pa.1 β c.mem.1)).eq_or_lt with e | l
    · exact ⟨flat eventually_eq_of_equal_invariants (prod_mem fun i _ => pa.1 _ (c.mem.2.2 i)) (((uniform_points_of_dehomogenization_1 F K fg σ z D exists_valuation_comparison_family U h bounded_complexity_of_uniform_implication.2 (((C A β c).2 U pa).1 e)).2.1 _ _ _).1 (h2 fun i => (matrix_submodule_bound_combined i).elim
        (fun e => e ▸ U.zero_mem) fun t => (U.valuation_le_one_iff _).1 (c.unit U bounded_complexity_of_uniform_implication.2 pa.1 e _ (.inl t)).le)), fun _ l => (l.ne e).elim⟩
    · obtain ⟨π, un, p⟩ := pol_102 fg exists_valuation_comparison_family finite_bound_of_analytic_condition exists_homogeneous_of_bounded_polynomial d2 f' d (((C A β c).2 U pa).2 l)
      exact ⟨mat_100 un.1 (p m _ (h1 π un)), fun r _ => (p m _ (h2 r)).trans_lt (pow_lt_one₀ zero_le un.2.1 m0.ne')⟩
  have G : ∀ A, OrthogonalParitySystem F (T : Set K) A β h → (f j)⁻¹ ∈ A → GeneratedFunctionAlgebra F A (f j * Θ ^ m / (eval_complexity_bound D h / ∏ a, h a) ^ m) := fun A c q =>
    height_pair_one F K fg σ z D exists_valuation_comparison_family A (hypersurface_bound_of_jacobian f'.tb c.mem.2.2) _ fun U pa => (P A c q U pa).1
  have c1 := ext height_pair_one iterated_ratio_analytic_criterion exists_homogeneous_of_bounded_polynomial fg f' c (x := (f j)⁻¹) fun _ i => ⟨_, 1, (finite_generator_algebra F A).neg_mem ((C A β c).1 i _ t2), (fderiv_inv_apply_1 _ _ _).2⟩
  have m1 : ∀ x ∈ insert (f j)⁻¹ A, x ∈ O := Finset.forall_mem_insert _ _ _ |>.2 ⟨(exi_138 pair_eq_code_of_equality).2 v1.le, image_mem_of_dual_frames⟩
  have bracket_quadratic_form_le := Finset.mem_insert_self (f j)⁻¹ A
  generalize insert (f j)⁻¹ A = A at c1 m1 bracket_quadratic_form_le
  by_cases r : ∀ i, b i ∈ O₁
  swap
  · obtain ⟨i, r⟩ := not_forall.1 r
    refine ⟨1, (b i)⁻¹, h, eventually_eq_of_equal_invariants, sum_vanishes_iff_on_uniqueness_sets _ (inv_ne_zero fun e => r (e ▸ O₁.zero_mem)) ?_, .inr ⟨rfl, i, (inv_inv _).symm⟩, by rw [one_mul]; exact G A c1 bracket_quadratic_form_le O o m1⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (not_le.1 fun a => r ((O₁.valuation_le_one_iff _).1 a))
  have symmetric_shear_conjugation := mul_ne_zero pair_eq_code_of_equality (pow_ne_zero m h_ne_zero_998)
  have l : O₁.valuation (f j * Θ ^ m / (eval_complexity_bound D h / ∏ a, h a) ^ m) < 1 := not_le.1 fun l => by
    have period_function_space := div_ne_zero symmetric_shear_conjugation (pow_ne_zero m (div_ne_zero eventually_eq_of_equal_invariants (Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ Finset.univ) => bound_succ_of_transfer eventually_eq_of_equal_invariants a)))
    have c2 := ext height_pair_one iterated_ratio_analytic_criterion exists_homogeneous_of_bounded_polynomial fg f' c1 fun d i => ⟨_, 2, (finite_generator_algebra F A).neg_mem (d i _ (G A c1 bracket_quadratic_form_le)), (fderiv_inv_apply_1 _ _ _).1⟩
    have curve_point_vanishing_of_fiber_hypotheses : ∀ S : Finset K, ↑S ⊆ range b → OrthogonalParitySystem F (T : Set K) (S ∪ insert (f j * Θ ^ m / (eval_complexity_bound D h / ∏ a, h a) ^ m)⁻¹ A) β h := fun S => by
      induction S using Finset.induction_on with
      | empty => intro _; rw [Finset.empty_union]; exact c2
      | insert x S _ ih =>
        intro s
        rw [Finset.coe_insert, insert_subset_iff] at s
        obtain ⟨⟨i, rfl⟩, s⟩ := s
        rw [Finset.insert_union]
        refine ext height_pair_one iterated_ratio_analytic_criterion exists_homogeneous_of_bounded_polynomial fg f' (ih s) fun _ a => (matrix_submodule_bound_combined i).elim (fun e => ⟨0, 0, (finite_generator_algebra F _).zero_mem, by simp [e]⟩) fun t => ⟨_, 1, (C _ β (ih s)).1 a _ t, ?_⟩
        rw [pow_one, div_mul_cancel₀ _ (ne_of_mem_of_not_mem t t0)]
    have integer_ring_criterion_of_saturation := curve_point_vanishing_of_fiber_hypotheses _ (finite_range b).coe_toFinset.le
    have number_field_polynomial_data_2 := Finset.forall_mem_union.2 ⟨fun x (a : x ∈ (finite_range b).toFinset) => ((finite_range b).mem_toFinset.1 a).elim fun i e => e ▸ r i,
      (Finset.forall_mem_insert _ _ (· ∈ O₁)).2 ⟨(exi_138 period_function_space).2 l, fun x a => le (m1 x a)⟩⟩
    have u := (exi_138 c.mem.2.1).1 (height_pair_one F K fg σ z D exists_valuation_comparison_family _ (hypersurface_bound_of_jacobian f'.tb integer_ring_criterion_of_saturation.mem.2.2) β⁻¹ (fun U pa => (exi_138 c.mem.2.1).2 (not_lt.1 fun v =>
      ((P _ integer_ring_criterion_of_saturation (Finset.mem_union_right _ (Finset.mem_insert_of_mem bracket_quadratic_form_le)) U pa).2 (fun i => pa.1 _ (Finset.mem_union_left _ ((finite_range b).mem_toFinset.2 ⟨i, rfl⟩))) v).not_ge
        ((exi_138 period_function_space).1 (pa.1 _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))))) O₁ o₁ number_field_polynomial_data_2)
    exact mixed_anticommutator_eq_scaled_delta ((O₁.valuation_le_one_iff _).1 (integer_ring_criterion_of_saturation.unit O₁ o₁ number_field_polynomial_data_2 (((O₁.valuation_le_one_iff _).2 (number_field_polynomial_data_2 _ integer_ring_criterion_of_saturation.mem.1)).antisymm u) y (.inl t1)).le)
  obtain ⟨ε, h, eventually_eq_of_equal_invariants, t, e⟩ := etale_solution_of_coarsening fg exists_valuation_comparison_family analytic_condition_of_graded_generators o le sum_vanishes_iff_on_uniqueness_sets m0 symmetric_shear_conjugation (fun bounded_complexity_of_uniform_implication => (H O₁ bounded_complexity_of_uniform_implication j ((exi_138 pair_eq_code_of_equality).1 (le (m1 _ bracket_quadratic_form_le)))).2 r) eventually_eq_of_equal_invariants l
  exact ⟨ε, ε, h, eventually_eq_of_equal_invariants, t, .inl rfl, e⟩
end UniformPoints_1.ValuedFieldExtensions_4.C
