import P.ScaleDominates_M61470
import P.DifferentialValuationFamilyOfCone_M75970
import P.ExistsChartForParameterFiber_M09188
import P.BoundedWeightedFamilyEstimate_M63506
set_option autoImplicit false

namespace UniformPoints_1.ValuationSubringExtension.C
open UniformBounds_1 Set IntermediateField Filter
open UniformPoints_1.ValuationIntegrality_7.W (exists_bounded_homogeneous_matrix valuation_prod_mul_det_le)
open UniformPoints_1.P (fin_100 analytic_transition_condition)
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J (eval_complexity_bound)
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}

theorem analytic_estimate_of_homogeneous_cone (is_term_eval_section : UniformPoints_1.W.valued_field_extension_condition) (norm_kronecker_eq_mul : UniformBounds_1.multivariate_polynomial_condition_14) (exists_valuation_comparison_family : OrthogonalTripotentDecomposition z D) (T : Finset K) (t0 : 0 ∉ T) : ∃ Ξ : Finset K, UniformPoints_1.W.IterateGrowthBounds k σ (T : Set K) Ξ := by
  classical
  obtain ⟨c, -, al⟩ := is_term_eval_section
  obtain ⟨e⟩ : Nonempty (σ ≃ Fin (Fintype.card σ)) := ⟨Fintype.equivFin σ⟩
  have f := tripotent_decomposition_reindex_1 exists_valuation_comparison_family e.symm
  obtain ⟨θ, top⟩ := exists_primitive_residue_multiple f
  have mollify_support_and_fderiv : ∀ τ, ∀ᶠ s in atTop, UniformPoints_1.W.auxiliary_matrix_minor k (z ∘ e.symm) s ![τ] := fun τ => by
    obtain ⟨d, d0, l, h⟩ := norm_kronecker_eq_mul k K _ _ (z ∘ e.symm) ![τ] fun i => f.tb.isAlgebraic_field.1 _
    exact (eventually_ge_atTop l).mono fun s le => ⟨d, d0, fun O o => (h O o).trans (pow_le_pow_right' (one_le_height _ O) le)⟩
  obtain ⟨s, ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound⟩ := (((eventually_ge_atTop (Fintype.card σ)).and (eventually_ge_atTop (Module.finrank (adjoin k (range (z ∘ e.symm))) K))).and
    ((eventually_ge_atTop T.card).and ((mollify_support_and_fderiv θ).and ((eventually_all_finset T).2 fun τ _ => mollify_support_and_fderiv τ)))).exists
  obtain ⟨Ξ, -, -, commuting_span_involution_bound⟩ := al s _ k K (z ∘ e.symm) θ T ⟨bracket_quadratic_form_le, f.tb, top, definable_formula_exists_arrays, eva_104, t0, fun τ m => by
    rcases (by simpa using m : τ = θ ∨ τ ∈ T) with rfl | q
    exacts [definable_exists_finite_coefficient_data, normal_level_polynomial_bound τ q]⟩
  refine ⟨Ξ, fun O o => ?_⟩
  obtain ⟨A, β, h, a, b, ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩, u, evaluation_hom_condition, exists_support_pairing, d⟩ := commuting_span_involution_bound O o
  exact ⟨A, β, h ∘ e, a, b, ⟨c1, c2, fun i => curve_point_vanishing_of_fiber_hypotheses _⟩, fun O o m q τ w => u O o m q τ (Or.imp_right (fun ⟨i, y⟩ => ⟨e i, y⟩) w), evaluation_hom_condition ∘ e, tripotent_decomposition_reindex_1 exists_support_pairing e, fun i => d _⟩

theorem addition_formula_derivatives (iterated_ratio_analytic_criterion : UniformPoints_1.W.stabilizer_index_and_conjugate_bounds) (differential_valuation_family_of_cone : UniformPoints_1.W.valued_intermediate_field_condition_for_iterates) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exists_valuation_comparison_family : OrthogonalTripotentDecomposition z D) {T : Set K} {A A' : Finset K} {β : K} {h : σ → K} (matrix_reduction_of_auxiliary_bounds : UniformPoints_1.W.OrthogonalParitySystem k T A β h)
    (s1' : A ⊆ A') (s2' : ∀ c ∈ A', c ∈ A ∨ c ∈ T ∨ c = 0) {O : ValuationSubring K} (pa : UniformPoints_1.W.has_bounded_polynomial_representation k σ A' O) {π g : K} (un : siegel_uniformization_1 O π) {m : ℕ} :
    (O.valuation β = 1 → EtaleSolution D O m g 1 → g * ((∏ j, h j) / eval_complexity_bound D h) ^ m ∈ O) ∧
      (O.valuation β < 1 → ∀ r ≤ m, EtaleSolution D O m (g * π ^ (m - r)) 1 → O.valuation (g * ((∏ j, h j) / eval_complexity_bound D h) ^ m) ≤ O.valuation π ^ r) := by
  obtain ⟨evaluation_hom_condition, exists_support_pairing, exists_continuous_polynomial_divided_difference⟩ := matrix_reduction_of_auxiliary_bounds.aev_100
  obtain ⟨complex_block_matrix, blo_104⟩ := (exists_homogeneous_of_bounded_polynomial k K exists_valuation_comparison_family.fg σ h exists_support_pairing.tb).2 z D exists_valuation_comparison_family
  have st := fun i => iterated_ratio_analytic_criterion k K exists_valuation_comparison_family.fg σ A' O (h i • evaluation_hom_condition i) pa
  obtain ⟨a1, u, i, du, -⟩ := pa
  obtain ⟨bounded_complexity_of_uniform_implication, -, -, analytic_complexity_bound, -⟩ := dvd_of_frequently_pow_dvd k K exists_valuation_comparison_family.fg σ O u i du
  obtain ⟨R, r1, r2, add_le_mul_add_div⟩ : ∃ R : Subalgebra k K, (∀ b ∈ A', b ∈ R) ∧ adjoin k (R : Set K) = ⊤ ∧ ∀ i, ∀ a ∈ R, a ∈ O ∧ (h i • evaluation_hom_condition i) a ∈ R := by
    have l : ∀ a, UniformPoints_1.W.GeneratedFunctionAlgebra k A a → a ∈ Algebra.adjoin k ({a | UniformPoints_1.W.GeneratedFunctionAlgebra k A a} ∪ (A' : Set K)) := fun a m => Algebra.subset_adjoin (.inl m)
    refine ⟨Algebra.adjoin k ({a | UniformPoints_1.W.GeneratedFunctionAlgebra k A a} ∪ (A' : Set K)), fun b m => Algebra.subset_adjoin (.inr m),
      top_unique ((IntermediateValuations_1.W.adjoin_eq_top_of_transcendence_basis exists_support_pairing.tb matrix_reduction_of_auxiliary_bounds.mem.2.2).ge.trans (adjoin.mono k _ _ l)), fun i a m => ?_⟩
    induction m using Algebra.adjoin_induction with
    | mem a m =>
      rcases m with m | m
      · exact ⟨m O bounded_complexity_of_uniform_implication.2 fun b q => a1 b (s1' q), l _ ((exists_continuous_polynomial_divided_difference i).2 a m)⟩
      refine ⟨a1 a m, ?_⟩
      rcases eq_or_ne a 0 with rfl | a0
      · rw [map_zero]
        exact zero_mem _
      refine (s2' a m).elim (fun q => l _ ((exists_continuous_polynomial_divided_difference i).2 a fun O _ w => w a q)) fun q => ?_
      rw [← div_mul_cancel₀ ((h i • evaluation_hom_condition i) a) a0]
      exact mul_mem (l _ ((differential_valuation_family_of_cone k K exists_valuation_comparison_family.fg σ h evaluation_hom_condition exists_support_pairing T A β matrix_reduction_of_auxiliary_bounds).1 i a (q.resolve_right a0))) (Algebra.subset_adjoin (.inr m))
    | algebraMap c =>
      rw [Derivation.map_algebraMap]
      exact ⟨bounded_complexity_of_uniform_implication.2 c, zero_mem _⟩
    | add a b _ _ p q =>
      rw [map_add]
      exact ⟨add_mem p.1 q.1, add_mem p.2 q.2⟩
    | mul a b map_tensor_action_1 combine_algebra_blocks p q =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact ⟨mul_mem p.1 q.1, add_mem (mul_mem map_tensor_action_1 q.2) (mul_mem combine_algebra_blocks p.2)⟩
  refine ⟨fun _ ⟨w, h_mem_248, hw⟩ => ?_, fun e r l a => ?_⟩
  · rw [blo_104 evaluation_hom_condition exists_support_pairing w] at hw
    have := exists_bounded_homogeneous_matrix (N := 1) complex_block_matrix one_ne_zero hw (valuation_prod_mul_det_le O _ h (fun _ => 1) i (fun _ => one_mem _) fun a b =>
      ((O.valuation_le_one_iff _).2 ((st a).1 R r1 r2 (add_le_mul_add_div a) _ trivial (h_mem_248 b))).trans_eq (map_one _).symm) (pow_one _).le
    rwa [pow_one, one_pow, div_one] at this
  · have hw := ((finite_bound_of_analytic_condition k K exists_valuation_comparison_family.fg σ z D exists_valuation_comparison_family O bounded_complexity_of_uniform_implication).2.1 _ i m _ 1 (analytic_complexity_bound π un) (by rwa [Function.update_self])).1 a
    rw [blo_104 evaluation_hom_condition exists_support_pairing] at hw
    exact analytic_growth_of_local_bounds l un.1 (exists_bounded_homogeneous_matrix complex_block_matrix un.1 hw ((valuation_prod_mul_det_le O _ h _ i (dvd_of_frequently_pow_dvd k K exists_valuation_comparison_family.fg σ O _ i (analytic_complexity_bound π un)).2.1 fun a b => (st a).2 β matrix_reduction_of_auxiliary_bounds.mem.2.1 e
      (fun c q => (add_le_mul_add_div a _ (add_le_mul_add_div a c (r1 c q)).2).1) ((exists_continuous_polynomial_divided_difference a).1 O bounded_complexity_of_uniform_implication.2 fun b q => a1 b (s1' q)) _).trans_eq (by rw [Function.update_self])) (pow_one _).le)

theorem uniform_points_of_valuation_extension_2 (is_term_eval_section : UniformPoints_1.W.valued_field_extension_condition) (height_pair_one : UniformPoints_1.W.valuation_restriction_condition_6) (iterated_ratio_analytic_criterion : UniformPoints_1.W.stabilizer_index_and_conjugate_bounds) (differential_valuation_family_of_cone : UniformPoints_1.W.valued_intermediate_field_condition_for_iterates) (local_cover_of_torsion_and_valuation_bounds : UniformPoints_1.P.local_cover_coefficient_compatibility) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (derivation_of_leibniz_1 : UniformBounds_1.theta_integrality_condition) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (norm_kronecker_eq_mul : UniformBounds_1.multivariate_polynomial_condition_14) :
    UniformPoints_1.C.local_cover_filtration_membership_criterion := by
  intro k K _ _ _ _ fg σ _ _ z D exists_valuation_comparison_family ι _ b μ w ⟨T₀, h₀⟩ hμ
  classical
  have m1 : ∀ O : ValuationSubring K, (∀ i, b i ∈ O) → 0 < μ O ∧ μ O ≤ w := fun O o => by
    have := hμ O
    rwa [ite_eq_left o] at this
  have dot_product_singleton_words : ∀ O : ValuationSubring K, (¬ ∀ i, b i ∈ O) → μ O = 0 := fun O o => by
    have := hμ O
    rwa [ite_eq_right o] at this
  obtain ⟨B, hB⟩ : ∃ B : Finset K, ∀ c, c ∈ B ↔ c ∈ range b := ⟨_, fun c => (finite_range b).mem_toFinset⟩
  obtain ⟨Ξ, commuting_span_involution_bound⟩ := analytic_estimate_of_homogeneous_cone is_term_eval_section norm_kronecker_eq_mul exists_valuation_comparison_family ((T₀ ∪ B).erase 0) (Finset.notMem_erase _ _)
  obtain ⟨N, is_compatible_lie_extension, hN⟩ := exists_uniform_lattice_bound_1 (σ := σ) exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd derivation_of_leibniz_1 fg (Ξ ∪ B).finite_toSet
  obtain ⟨W, h_loc_5420, tez_100, twm_100⟩ : ∃ W : Set K, W.Finite ∧ (∀ c ∈ Ξ ∪ B, c ∈ W) ∧ ∀ a ∈ Ξ, ∀ c ∈ Ξ, ∀ p ≤ N * w * N, ∀ q ≤ N * w * N, a ^ p / c ^ q ∈ W :=
    have f := Ξ.finite_toSet.image2 (fun (a : K) (p : ℕ) => a ^ p) (finite_Iic (N * w * N))
    ⟨_, (Ξ ∪ B).finite_toSet.union (f.image2 (· / ·) f), fun c m => .inl m, fun a u c v p l q l' => .inr ⟨_, ⟨a, u, p, l, rfl⟩, _, ⟨c, v, q, l', rfl⟩, rfl⟩⟩
  obtain ⟨x, -, -, ch⟩ := EffectiveValuation.W.prods_1 (Subtype.val : h_loc_5420.toFinset → K)
  refine ⟨_, x, {O | ∃ (u : σ → K) (i : σ), is_valuation_minimal k O u i ∧ ∀ j ≠ i, u j ∈ W}, fun O ⟨u, i, d, q⟩ => (ch O).imp fun c e => ⟨e.1, e.2.1, u, i, d, fun j n =>
    e.2.2 _ ⟨⟨_, h_loc_5420.mem_toFinset.2 (q j n)⟩, rfl⟩ ((dvd_of_frequently_pow_dvd k K fg σ O u i d).2.1 j)⟩, (finite_iUnion fun i : {i // b i ≠ 0} => valuation_subring_coordinate_criterion (σ := σ) exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd derivation_of_leibniz_1 fg h_loc_5420 (inv_ne_zero i.2)).subset
      fun O o => ?_, fun m g H => Submodule.subset_span fun O bounded_complexity_of_uniform_implication π un => ?_⟩
  · obtain ⟨i, n⟩ := not_forall.1 fun q : ∀ i, b i ∈ O => (m1 O q).1.ne' o.2
    refine mem_iUnion.2 ⟨⟨i, fun q => n (by rw [q]; exact zero_mem _)⟩, ?_, o.1⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 n))
  obtain ⟨A, β, h, h_loc_21514, distinguished_submodule, matrix_reduction_of_auxiliary_bounds⟩ := commuting_span_involution_bound O bounded_complexity_of_uniform_implication.2
  replace h_loc_21514 := Finset.coe_subset.1 h_loc_21514
  obtain ⟨h_loc_18859, h_ne_zero_720, hA⟩ := matrix_reduction_of_auxiliary_bounds.mem
  obtain ⟨evaluation_hom_condition, exists_support_pairing, -⟩ := matrix_reduction_of_auxiliary_bounds.aev_100
  have h0 : ∀ j, h j ≠ 0 := exists_support_pairing.tb.1.ne_zero
  have loc : ∀ A' : Finset K, A ⊆ A' → A' ⊆ A ∪ B → ∀ O', UniformPoints_1.W.has_bounded_polynomial_representation k σ A' O' → ∃ π', siegel_uniformization_1 O' π' ∧ (∀ a ∈ A, a ≠ 0 → O'.valuation π' ^ N ≤ O'.valuation a) ∧
      ((O'.valuation β = 1 ∧ (∀ j, O'.valuation (h j) = 1) ∧ g * ((∏ j, h j) / eval_complexity_bound D h) ^ m ∈ O') ∨
        O'.valuation β < 1 ∧ O'.valuation (g * ((∏ j, h j) / eval_complexity_bound D h) ^ m) ≤ O'.valuation π' ^ (m ⌈/⌉ μ O')) := fun A' s1' s2' O' pa => by
    have transfer_of_algebraic_independent_images := fun π' u => addition_formula_derivatives iterated_ratio_analytic_criterion differential_valuation_family_of_cone dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition exists_homogeneous_of_bounded_polynomial exists_valuation_comparison_family matrix_reduction_of_auxiliary_bounds s1' (fun c q => (Finset.mem_union.1 (s2' q)).imp_right fun q => or_iff_not_imp_right.2 fun n =>
      Finset.mem_coe.2 (Finset.mem_erase.2 ⟨n, Finset.mem_union_right _ q⟩)) pa (π := π') (g := g) u (m := m)
    obtain ⟨a1, u, i, du, eval_det_mul_det_mem⟩ := pa
    have h_loc_23178 := fun j n => Finset.union_subset_union h_loc_21514 (Finset.Subset.refl B) (s2' (eval_det_mul_det_mem j n))
    obtain ⟨h_loc_1416, -, ⟨π', exists_period_isogeny_data⟩, -⟩ := dvd_of_frequently_pow_dvd k K fg σ O' u i du
    have am := H O' ⟨u, i, du, fun j n => tez_100 _ (h_loc_23178 j n)⟩ π' exists_period_isogeny_data
    refine ⟨π', exists_period_isogeny_data, fun a q a0 => hN a (Finset.mem_coe.2 (Finset.mem_union_left _ (h_loc_21514 q))) a0 O' u i π' du h_loc_23178 exists_period_isogeny_data,
      ((O'.valuation_le_one_iff β).2 (a1 β (s1' h_loc_18859))).eq_or_lt.imp (fun e => ?_) fun e => ⟨e, (transfer_of_algebraic_independent_images π' exists_period_isogeny_data).2 e _ (PrimeExtension.P.ceil_div_le_self _ _) am⟩⟩
    have invariant_form_period := matrix_reduction_of_auxiliary_bounds.unit O' h_loc_1416.2 (fun c q => a1 c (s1' q)) e
    rw [h₀ O' h_loc_1416 fun t q => (eq_or_ne t 0).elim (fun n => by rw [n]; exact zero_mem _) fun n => (O'.valuation_le_one_iff t).1
      (invariant_form_period t (.inl (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨n, Finset.mem_union_left _ q⟩)))).le, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at am
    exact ⟨e, fun j => invariant_form_period _ (.inr ⟨j, rfl⟩), (transfer_of_algebraic_independent_images π' exists_period_isogeny_data).1 e am⟩
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := local_cover_of_torsion_and_valuation_bounds k K fg σ z D exists_valuation_comparison_family μ O h evaluation_hom_condition m g 1 bounded_complexity_of_uniform_implication exists_support_pairing (fun j => distinguished_submodule _ (hA j)) one_ne_zero
  rw [div_one, map_one] at l1 exists_square_decomposition_of_quartic
  generalize g * ((∏ j, h j) / eval_complexity_bound D h) ^ m = G at loc l1 exists_square_decomposition_of_quartic
  have h_loc_4239 : G ∈ O := height_pair_one k K fg σ z D exists_valuation_comparison_family A (ValuationIntegrality_7.W.hypersurface_bound_of_jacobian exists_support_pairing.tb hA) G (fun O' pa => (loc A subset_rfl Finset.subset_union_left O' pa).elim fun π' q => q.2.2.elim (fun e => e.2.2)
    fun e => (O'.valuation_le_one_iff G).1 (e.2.trans (pow_le_one₀ zero_le q.1.2.1.le))) O bounded_complexity_of_uniform_implication.2 distinguished_submodule
  refine (Classical.em (analytic_transition_condition k O h)).elim (fun lp => ?_) fun n => l1 n h_loc_4239 π un
  refine (Classical.em (∀ i, b i ∈ O)).elim (fun unit_subspace => ?_) fun n => (exists_square_decomposition_of_quartic lp).2.2 ⟨h_loc_4239, fun _ => by rw [dot_product_singleton_words O n, ceilDiv_zero]; exact Nat.zero_le _⟩ π un
  have eventually_residue_span_bound : ∀ O', UniformPoints_1.W.has_bounded_polynomial_representation k σ (A ∪ B) O' → G ^ (N * w) / β ^ m ∈ O' ∧ ∀ j, β ^ N / h j ∈ O' := fun O' pa => by
    obtain ⟨π', exists_period_isogeny_data, permuted_coordinate_valuation_gap, q⟩ := loc _ Finset.subset_union_left subset_rfl O' pa
    have mm := m1 O' fun i => pa.1 _ (Finset.mem_union_right _ ((hB _).2 ⟨i, rfl⟩))
    simp only [ValuationIntegrality_7.W.exists_monic_division_degree_bound (pow_ne_zero m h_ne_zero_720), ValuationIntegrality_7.W.exists_monic_division_degree_bound (h0 _), map_pow]
    rcases q with ⟨e, e', e''⟩ | ⟨e, e'⟩
    · exact ⟨(pow_le_one₀ zero_le ((O'.valuation_le_one_iff G).2 e'')).trans_eq (by rw [e, one_pow]), fun j => le_of_eq (by rw [e, e', one_pow])⟩
    · exact ⟨((pow_le_pow_left₀ zero_le e' _).trans_eq (pow_mul _ _ _).symm).trans ((pow_le_pow_of_le_one zero_le exists_period_isogeny_data.2.1.le (bounded_weighted_family_estimate mm.1 mm.2 N)).trans
        ((pow_mul _ _ _).trans_le (pow_le_pow_left₀ zero_le (permuted_coordinate_valuation_gap β h_loc_18859 h_ne_zero_720) m))), fun j => (pow_le_pow_left₀ zero_le (exists_period_isogeny_data.2.2 β e) N).trans (permuted_coordinate_valuation_gap _ (hA j) (h0 j))⟩
  have I := fun a q => height_pair_one k K fg σ z D exists_valuation_comparison_family (A ∪ B) (ValuationIntegrality_7.W.hypersurface_bound_of_jacobian exists_support_pairing.tb fun j => Finset.mem_coe.2 (Finset.mem_union_left _ (hA j))) a q O bounded_complexity_of_uniform_implication.2 fun c q =>
    (Finset.mem_union.1 q).elim (distinguished_submodule c) fun q => ((hB c).1 q).elim fun i e => e ▸ unit_subspace i
  have ist_101 := (ValuationIntegrality_7.W.exists_monic_division_degree_bound (pow_ne_zero m h_ne_zero_720)).1 (I _ fun O' pa => (eventually_residue_span_bound O' pa).1)
  have ite_101 := fun j => (ValuationIntegrality_7.W.exists_monic_division_degree_bound (h0 j)).1 (I _ fun O' pa => (eventually_residue_span_bound O' pa).2 j)
  simp only [map_pow] at ist_101 ite_101
  rcases le_total (O.valuation β) (O.valuation π ^ (N * w)) with q | q
  · refine (exists_square_decomposition_of_quartic lp).2.2 ⟨h_loc_4239, fun period_function_space => (PrimeExtension.P.ceil_div_le_self _ _).trans ((uniformizer_exponent_characterization bounded_complexity_of_uniform_implication.1 un h_loc_4239 period_function_space m).1 (le_of_pow_le_pow_left₀
      (mul_ne_zero is_compatible_lie_extension ((m1 O unit_subspace).1.trans_le (m1 O unit_subspace).2).ne') zero_le ?_))⟩ π un
    exact ist_101.trans ((pow_le_pow_left₀ zero_le q m).trans_eq (pow_right_comm _ _ _))
  obtain ⟨i, y, exists_gl_of_dyadic_inverse, -, r⟩ := lp
  have ol := fun j => (uniformizer_exponent_characterization bounded_complexity_of_uniform_implication.1 un (distinguished_submodule _ (hA j)) (h0 j) (N * w * N)).2 ((pow_mul _ _ _).trans_le ((pow_le_pow_left₀ zero_le q N).trans (ite_101 j)))
  exact H O ⟨y, i, exists_gl_of_dyadic_inverse, fun j n => Set.mem_of_eq_of_mem (r j n) (twm_100 _ (h_loc_21514 (hA j)) _ (h_loc_21514 (hA i)) _ (ol i) _ (ol j))⟩ π un

end UniformPoints_1.ValuationSubringExtension.C
