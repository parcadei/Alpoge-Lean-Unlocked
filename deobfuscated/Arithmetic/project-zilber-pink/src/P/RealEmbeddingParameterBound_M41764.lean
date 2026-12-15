import P.TendstoOfFlatValuationTransfer_M83568

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.A
open Matrix finite_scale_index.L finite_scale_index.Lie Complex
variable {n r : ℕ} {L : IntegralLieBracket n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : complex_coordinate_condition n ℝ}

theorem stabilizer_basis_pairing_bound {e f : Fin r → complex_coordinate_condition n ℂ} {c : Fin r → ℂ} (t : IndicatorDecomposition L E A e f c) (cm : complex_matrix_function_condition E) (operator_relations_of_anticommutation : PairedAnticommutationRelations A ∧ 0 < r) (F : ProjectiveThetaUniformization L E e f) {J : complex_coordinate_condition n ℝ} {μ : InvariantTensorStabilizer → Fin r → ℤ}
    (h : ∀ σ i, B L (block_mem_lie_algebra_iff J) (S σ (e i)) = (I * μ σ i) • S σ (e i))
    (g : ∀ W, Lie.Sub L W → (∀ σ, ∀ x ∈ eventually_zero_of_wronskian_eq_zero L e f, S σ x ∈ W) → ⊤ ≤ W) : ∃ P : ComplexVectorPairData L J E A ⊤, P.Full_1 ∧ P.μ = μ ∧ P.e = e ∧ P.f = f := by
  have sum_vanishes_iff_on_uniqueness_sets : ∀ x, x ∈ exists_uniform_bound_of_small_sq_integral (⊤ : RootCorootAxioms n) := fun x => mem_cell_iff_scaled_bounds.2 fun _ => trivial
  refine ⟨⟨e, f, c, μ, operator_relations_of_anticommutation, fun i => ⟨t.e0 i, fun k => ⟨t.mul_idempotent_both i k, t.matrix_coordinate_polynomial_of_nondegenerate i k⟩, t.matrix_transform_bound_mono_1 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.lie_generators_eq_smul i j⟩, h, fun σ i j => ?_, ⟨⟨fun _ _ _ _ => sum_vanishes_iff_on_uniqueness_sets _, fun _ _ => sum_vanishes_iff_on_uniqueness_sets _⟩,
    fun W w => le_top.trans (g W w.1 fun σ x a => generated_lie_image_mem w.1 (fun i => ⟨w.2 σ i, by
      rw [t.lowering_eq_inv_smul_raising]; exact W.smul_mem _ (w.2 _ i)⟩) a)⟩, fun W tez_100 twm_100 σ i j => (F σ).elim
    (fun p => valuation_mixed_terms_le tez_100 twm_100 (bracket_mem (t.wronskian_locus_stable cm p (basis_vector_mem i)) (basis_vector_mem j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl, rfl, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : PadicComplexValuation E σ (.refl ℂ)
  · rcases PadicComplexValuation.exists_rescaled_parameter_bounds cm p.symm with k | k
    · rw [((t.mul_idempotent_both i).exists_integral_commutator_expansion (t.matrix_coordinate_polynomial_of_nondegenerate i)).congr k]; exact t.transfer_derivation_bounds i j
    · rw [((t.mul_idempotent_both i).exists_integral_commutator_expansion (t.matrix_coordinate_polynomial_of_nondegenerate i)).conj k, show S exists_alg_equiv_of_fixed_values (S (.refl ℂ) (B L (e i) (f i))) = _ from t.valuation_of_directional_difference i, map_neg, LinearMap.neg_apply, t.transfer_derivation_bounds, neg_zero]
  · exact t.adjoint_commutator_estimate F p (bracket_mem (basis_vector_mem i) (coordinate_mem_generated_set i)) (bracket_mem (basis_vector_mem j) (coordinate_mem_generated_set j))
theorem self_adjoint_coordinate_relation {e f : Fin r → complex_coordinate_condition n ℂ} {c : Fin r → ℂ} (t : IndicatorDecomposition L E A e f c) (cm : complex_matrix_function_condition E) {i : Fin r} (Ne : growth_ideal L (e i))
    (Nf : growth_ideal L (f i)) {x l : ℂ} (x1 : x ∈ E) (deformed_anticommutator : star x = x) (l1 : l ∈ E) (exists_square_decomposition_of_quartic : star l = l) (hl : l * (1 - c i * x ^ 2) = 1) :
    ∃ (g : complex_coordinate_condition n ℂ →ₗ[ℂ] complex_coordinate_condition n ℂ) (c' : Fin r → ℂ), (∀ v, g v = X L ((c i * x) • f i) (X L ((x * l) • e i) v)) ∧
      IndicatorDecomposition L E A (g ∘ e) (g ∘ f) c' ∧ (∀ u v, g (B L u v) = B L (g u) (g v)) ∧
      (∀ v ∈ eventually_zero_of_wronskian_eq_zero L e f, g v ∈ eventually_zero_of_wronskian_eq_zero L e f) ∧ eventually_zero_of_wronskian_eq_zero L e f ≤ eventually_zero_of_wronskian_eq_zero L (g ∘ e) (g ∘ f) ∧
      g (B L (e i) (f i)) = (2 * l - 1) • B L (e i) (f i) - (2 * (x * l)) • (e i - c i • f i) ∧
      ∀ (σ : InvariantTensorStabilizer) z v (a : ℂ), B L z (S σ (e i)) = 0 → B L z (S σ (f i)) = 0 → B L z (S σ v) = a • S σ v →
        B L z (S σ (g v)) = a • S σ (g v) := by
  have hf : B L (B L (e i) (f i)) (f i) = -(2 : ℂ) • f i := by rw [t.weighted_product_bound, t.two]; simp
  obtain ⟨g, hg⟩ : ∃ g : complex_coordinate_condition n ℂ →ₗ[ℂ] complex_coordinate_condition n ℂ, ∀ v, g v = X L ((c i * x) • f i) (X L ((x * l) • e i) v) :=
    ⟨X L _ ∘ₗ X L _, fun _ => rfl⟩
  have chart_repr_eventually_eq_comp : ∀ u v, g (B L u v) = B L (g u) (g v) := fun u v => by rw [hg, hg, hg, action_preserves_bracket (Ne.smul _), action_preserves_bracket (Nf.smul _)]
  have h_loc_384 : ∀ v, GeneratedFunctionAlgebra E v → GeneratedFunctionAlgebra E (g v) := fun v a =>
    by rw [hg]; exact generated_algebra_closed_under_action ((t.matrix_coordinate_polynomial_of_nondegenerate i).smul (mul_mem (t.block_matrix_complexity_bound i cm) x1)) (generated_algebra_closed_under_action ((t.mul_idempotent_both i).smul (mul_mem x1 l1)) a)
  have inj : ∀ w v, growth_ideal L w → X L w v = 0 → v = 0 := fun w v N z => by
    have := opposite_actions_cancel (N.smul (-1)) v
    rwa [neg_one_smul, neg_neg, z, map_zero, eq_comm] at this
  have : ∀ j, ∃ s : ℂ, S exists_alg_equiv_of_fixed_values (g (e j)) = s • g (f j) := fun j => by
    obtain ⟨s, hs⟩ : ∃ s : ℂ, X L (x • e i) (X L ((x * l * c i) • f i) (f j)) = s • g (f j) := by
      rw [hg]
      obtain rfl | d := eq_or_ne i j
      exacts [⟨_, (grading_compatibility_of_conjugation rfl hf hl (t.adjoint_intertwining i)).1⟩, exists_root_action_scalar rfl hf hl Nf (t.lie_generators_eq_smul i j d) (t.weighted_product_bound j i)]
    refine ⟨c j * s, ?_⟩
    rw [hg (e j), directional_derivative_eq_mul_variable, directional_derivative_eq_mul_variable, map_smul_semilinear, map_smul_semilinear, t.matrix_transform_bound_mono_1, t.matrix_transform_bound_mono_1, t.sf, mem_even_theta, mem_even_theta, star_mul', star_mul', deformed_anticommutator, exists_square_decomposition_of_quartic, t.siegel_lattice_integrality, smul_smul, smul_smul,
      mul_right_comm, mul_inv_cancel₀ (t.annihilate_creation_prod_of_vanish i), one_mul, map_smul, map_smul, hs, smul_smul]
  choose c' hc using this
  have mul_idempotent_both := fun a : ℂ => (eventually_zero_of_wronskian_eq_zero L e f).smul_mem a (basis_vector_mem i)
  have matrix_coordinate_polynomial_of_nondegenerate := fun a : ℂ => (eventually_zero_of_wronskian_eq_zero L e f).smul_mem a (coordinate_mem_generated_set i)
  refine ⟨g, c', hg, ⟨t.two, fun j z => t.e0 j (inj _ _ (Ne.smul _) (inj _ _ (Nf.smul _) ((hg _).symm.trans z))), fun j => h_loc_384 _ (t.mul_idempotent_both j),
    fun j => h_loc_384 _ (t.matrix_coordinate_polynomial_of_nondegenerate j), hc, fun a b => ?_, fun a b d => ?_⟩, chart_repr_eventually_eq_comp, fun v a => Set.mem_of_eq_of_mem (hg v) (variable_mem_neg_weight mem_span_pow_mono (matrix_coordinate_polynomial_of_nondegenerate _) (variable_mem_neg_weight mem_span_pow_mono (mul_idempotent_both _) a)),
    fun v a => ?_, (hg _).trans (grading_compatibility_of_conjugation rfl hf hl (t.adjoint_intertwining i)).2, fun σ z v a map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le => ?_⟩
  · simp only [Function.comp, ← chart_repr_eventually_eq_comp, t.he, map_smul]
  · simp only [Function.comp, ← chart_repr_eventually_eq_comp, t.lie_generators_eq_smul a b d, map_zero]
  · have : g _ ∈ eventually_zero_of_wronskian_eq_zero L (g ∘ e) (g ∘ f) := valuation_mixed_terms_le (lie_submodule_comap chart_repr_eventually_eq_comp mem_span_pow_mono) (fun j => ⟨basis_vector_mem j, coordinate_mem_generated_set j⟩)
      (variable_mem_neg_weight mem_span_pow_mono (neg_mem (mul_idempotent_both (x * l))) (variable_mem_neg_weight mem_span_pow_mono (neg_mem (matrix_coordinate_polynomial_of_nondegenerate (c i * x))) a))
    rwa [hg, opposite_actions_cancel (Ne.smul _), opposite_actions_cancel (Nf.smul _)] at this
  · rw [hg, directional_derivative_eq_mul_variable, directional_derivative_eq_mul_variable, bracket_action_commute_of_bracket_zero (by rw [map_smul_semilinear, map_smul, determinant_product_equations_of_fintype, smul_zero]), bracket_action_commute_of_bracket_zero (by rw [map_smul_semilinear, map_smul, map_zeta_ratio_inv_action, smul_zero]), unit_equation_ratio_height_le,
      map_smul (X L _), map_smul (X L _)]
open Classical in
theorem conjugate_square_bound (cm : complex_matrix_function_condition E) (σ : InvariantTensorStabilizer) {c x : ℂ} (block_matrix_complexity_bound : c ∈ E) (cr : star c = c) (x1 : x ∈ E) (deformed_anticommutator : star x = x) (cubic_parameter_bound : 1 < (σ c).re * (σ x).re ^ 2)
    (delta_le_initial_mul_pow_two : ∀ ρ, ¬ PadicComplexValuation E ρ σ → |(ρ c).re * (ρ x).re ^ 2| < 1) (T : Finset InvariantTensorStabilizer) : ∃ l ∈ E, star l = l ∧
    l * (1 - c * x ^ 2) = 1 ∧ ∀ ρ ∈ T, ∀ ε : ℝ, (ε = if PadicComplexValuation E ρ σ then -1 else 1) → 0 < ε * (2 * (ρ l).re - 1) ∧
      (ε * (2 * (ρ l).re - 1)) ^ 2 - 4 * (ρ c).re * (ε * ((ρ x).re * (ρ l).re)) ^ 2 = 1 := by
  have rc := fun σ => of_real_re_apply_eq_of_star_eq cm σ block_matrix_complexity_bound cr
  have reindex_sum_matrix := fun σ => of_real_re_apply_eq_of_star_eq cm σ x1 deformed_anticommutator
  obtain ⟨l, l1, exists_square_decomposition_of_quartic, hl⟩ : ∃ l ∈ E, star l = l ∧ l * (1 - c * x ^ 2) = 1 := ⟨_, inv_mem (sub_mem (one_mem E)
    (mul_mem block_matrix_complexity_bound (pow_mem x1 2))), by rw [star_inv₀, star_sub, star_one, star_mul', star_pow, deformed_anticommutator, cr], inv_mul_cancel₀ fun z =>
      cubic_parameter_bound.ne (ofReal_injective (by push_cast; rw [rc, reindex_sum_matrix, ← map_pow, ← map_mul, ← sub_eq_zero.1 z, map_one]))⟩
  refine ⟨l, l1, exists_square_decomposition_of_quartic, hl, fun ρ _ ε e => ?_⟩
  have k : (ρ l).re * (1 - (ρ c).re * (ρ x).re ^ 2) = 1 := ofReal_injective (by
    push_cast; rw [rc, reindex_sum_matrix, of_real_re_apply_eq_of_star_eq cm ρ l1 exists_square_decomposition_of_quartic]; simpa using congrArg ρ hl)
  rw [e]
  split_ifs with p
  · rw [← p _ block_matrix_complexity_bound cr, ← p _ x1 deformed_anticommutator] at cubic_parameter_bound
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
  · obtain ⟨u, v⟩ := abs_lt.1 (delta_le_initial_mul_pow_two ρ p)
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
theorem real_embedding_parameter_bound (cm : complex_matrix_function_condition E) (blo_104 : J ∈ homogeneous_system_of_integral_extension L) (P : ComplexVectorPairData L J E A ⊤) (F : P.Full_1) (σ₀ : InvariantTensorStabilizer) (i : Fin r) {x : ℂ} (x1 : x ∈ E)
    (deformed_anticommutator : star x = x) (cubic_parameter_bound : 0 < (σ₀ (P.c i)).re → 1 < (σ₀ (P.c i)).re * (σ₀ x).re ^ 2)
    (delta_le_initial_mul_pow_two : ∀ ρ, ¬ PadicComplexValuation E ρ σ₀ → |(ρ (P.c i)).re * (ρ x).re ^ 2| < 1) {Q Q' : complex_coordinate_condition n ℂ → Prop} (q0 : ∀ j, Q (P.e j) ∧ Q (P.f j))
    (bracket_quadratic_form_le : ∀ v, Q v → Q' v ∧ Q' (X L ((P.c i * x) • P.f i) (X L ((x * (1 - P.c i * x ^ 2)⁻¹) • P.e i) v))) :
    ∃ J' ∈ prime_quotient_substitution_relations L J, ∃ P' : ComplexVectorPairData L J' E A ⊤, P'.Full_1 ∧ (∀ j, Q' (P'.e j) ∧ Q' (P'.f j)) ∧ (∀ j, P'.μ σ₀ j = P.μ σ₀ j - A j i * P.μ σ₀ i) ∧
      ∀ σ, ¬ PadicComplexValuation E σ σ₀ → P'.μ σ = P.μ σ := by
  by_cases m0 : P.μ σ₀ i = 0
  · exact ⟨J, mem_connectedComponentIn blo_104, P, F, fun j => ⟨(bracket_quadratic_form_le _ (q0 j).1).1, (bracket_quadratic_form_le _ (q0 j).2).1⟩, by simp [m0], fun _ _ => rfl⟩
  classical
  obtain ⟨θ, h_le_4518, -, h_loc_18791, h_loc_8123, T, T1, adjoint_translation_formula⟩ := height_data_reindex cm
  have t := exi_200 P
  replace F : ProjectiveThetaUniformization L E P.e P.f := F
  have rc := fun σ => of_real_re_apply_eq_of_star_eq cm σ (t.block_matrix_complexity_bound i cm) (t.siegel_lattice_integrality i)
  obtain ⟨m1, c1, -⟩ := rat_func_derivation_identity cm P σ₀ i blo_104 (fun _ _ => rfl) m0
  obtain ⟨Ne, Nf⟩ := growth_ideal_of_square_eq_one cm P σ₀ i blo_104 m1
  obtain ⟨l, l1, exists_square_decomposition_of_quartic, hl, xl⟩ := conjugate_square_bound cm σ₀ (t.block_matrix_complexity_bound i cm) (t.siegel_lattice_integrality i) x1 deformed_anticommutator (cubic_parameter_bound c1) delta_le_initial_mul_pow_two T
  rw [← eq_inv_of_mul_eq_one_left hl] at bracket_quadratic_form_le
  have reindex_sum_matrix := fun σ => of_real_re_apply_eq_of_star_eq cm σ x1 deformed_anticommutator
  have partial_derivative_relations := fun σ => of_real_re_apply_eq_of_star_eq cm σ l1 exists_square_decomposition_of_quartic
  obtain ⟨g, c', hg, t', chart_repr_eventually_eq_comp, inv_mem_and_exists_lift, polynomial_coordinate_error, weierstrass_polynomial, exists_factorial_unit_threshold_of_std⟩ := self_adjoint_coordinate_relation t cm Ne Nf x1 deformed_anticommutator l1 exists_square_decomposition_of_quartic hl
  obtain ⟨ε, hε⟩ : ∃ ε : InvariantTensorStabilizer → ℝ, ∀ σ, ε σ = if PadicComplexValuation E σ σ₀ then -1 else 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : InvariantTensorStabilizer → complex_coordinate_condition n ℂ, ∀ σ, Δ σ = (P.μ σ i * I / 2) •
    ((ε σ : ℂ) • S σ (g (B L (P.e i) (P.f i))) - S σ (B L (P.e i) (P.f i))) := ⟨_, fun _ => rfl⟩
  have hW := bracket_mem (L := L) (basis_vector_mem (e := P.e) (f := P.f) i) (coordinate_mem_generated_set i)
  have off : ∀ σ ∈ T, ∀ T' ⊆ T, σ ∉ T' → ∀ z ∈ eventually_zero_of_wronskian_eq_zero L P.e P.f, B L (block_mem_lie_algebra_iff J + ∑ ρ ∈ T', Δ ρ) (S σ z) = B L (block_mem_lie_algebra_iff J) (S σ z) :=
    fun σ m T' s d z w => by
      rw [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, Finset.sum_eq_zero, add_zero]
      intro ρ k
      have p : ¬ PadicComplexValuation E ρ σ := fun p => d (adjoint_translation_formula ρ (s k) σ m (p θ h_le_4518 h_loc_18791) ▸ k)
      simp only [hΔ, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, t.adjoint_commutator_estimate F p hW w, t.adjoint_commutator_estimate F p (inv_mem_and_exists_lift _ hW) w,
        smul_zero, sub_zero]
  have ind : ∀ T' ⊆ T, ∃ y ∈ prime_quotient_substitution_relations L J, block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff J + ∑ σ ∈ T', Δ σ := fun T' => by
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨J, mem_connectedComponentIn blo_104, by simp⟩
    | insert σ T' d ih =>
      intro s
      obtain ⟨m, s⟩ := Finset.insert_subset_iff.1 s
      obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := ih s
      rw [Finset.sum_insert d, add_left_comm, ← y2, hΔ, add_comm]
      by_cases z : P.μ σ i = 0
      · exact ⟨y, mixed_anticommutator_eq_scaled_delta, by simp [z]⟩
      obtain ⟨y', a, b⟩ := (rat_func_derivation_identity cm P σ i (connectedComponentIn_subset _ _ mixed_anticommutator_eq_scaled_delta) (by rw [y2]; exact off σ m T' s d) z).2.2 _ _
        (xl σ m _ (hε σ)).1 (xl σ m _ (hε σ)).2
      refine ⟨y', mem_quotient_relations_trans mixed_anticommutator_eq_scaled_delta a, b.trans ?_⟩
      push_cast
      simp only [weierstrass_polynomial, map_sub, map_smul_semilinear, map_mul, map_one, map_ofNat, rc, reindex_sum_matrix, partial_derivative_relations]
      module
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := ind T subset_rfl
  have hd : ∀ σ ∈ T, ∀ j, B L (block_mem_lie_algebra_iff y) (S σ (g (P.e j))) =
      (I * (P.μ σ j - if PadicComplexValuation E σ σ₀ then A j i * P.μ σ i else 0 : ℤ)) • S σ (g (P.e j)) := fun σ m j => by
    have a := exists_factorial_unit_threshold_of_std σ (block_mem_lie_algebra_iff J - (P.μ σ i * I / 2) • S σ (B L (P.e i) (P.f i))) (P.e j) (I * P.μ σ j - P.μ σ i * I / 2 * A j i) ?_ ?_ ?_
    · have b := congrArg (fun v => S σ (g v)) (t.he j i)
      beta_reduce at b
      rw [chart_repr_eventually_eq_comp, action_map_binary_operation, map_smul, map_smul_semilinear, map_intCast] at b
      rw [y2, ← Finset.add_sum_erase T _ m, add_left_comm, map_add, LinearMap.add_apply,
        off σ m _ (T.erase_subset σ) (T.notMem_erase σ) _ (inv_mem_and_exists_lift _ (basis_vector_mem j)), hΔ, hε]
      simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, b] at a ⊢
      split_ifs <;> push_cast <;> linear_combination (norm := module) a
    all_goals
      simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, bra_100, bracket_cartan_lowering, con_105, transformed_vector_eigenvalue P cm, t.two]
      push_cast; module
  have F' : ∀ σ, ¬ PadicComplexValuation E σ (.refl ℂ) → ∀ u ∈ eventually_zero_of_wronskian_eq_zero L P.e P.f, ∀ v ∈ eventually_zero_of_wronskian_eq_zero L P.e P.f, B L (S σ (g u)) (g v) = 0 := fun σ p u a v b =>
    (t.adjoint_commutator_estimate F p (inv_mem_and_exists_lift u a) (inv_mem_and_exists_lift v b) :)
  have k := stabilizer_basis_pairing_bound t' cm P.operator_relations_of_anticommutation (fun σ => (em _).imp_right fun p a b => ⟨F' σ p _ (basis_vector_mem a) _ (basis_vector_mem b),
    F' σ p _ (basis_vector_mem a) _ (coordinate_mem_generated_set b)⟩) (J := y) (μ := fun σ j => P.μ σ j - if PadicComplexValuation E σ σ₀ then A j i * P.μ σ i else 0)
    (fun ρ j => ?_) fun W s h x _ => gen P s (fun σ j => h σ _ (polynomial_coordinate_error (basis_vector_mem j))) (mem_cell_iff_scaled_bounds.2 fun _ => trivial)
  · obtain ⟨P', a, b, e1, e2⟩ := k
    exact ⟨y, mixed_anticommutator_eq_scaled_delta, P', a, fun j => by rw [e1, e2, Function.comp, Function.comp, hg, hg]; exact ⟨(bracket_quadratic_form_le _ (q0 j).1).2, (bracket_quadratic_form_le _ (q0 j).2).2⟩, fun j => by rw [b]; exact congrArg _ (if_pos fun _ _ _ => rfl), fun σ p => by
      rw [b]; exact funext fun j => by simp only [if_neg p, sub_zero]⟩
  obtain ⟨σ, m, p⟩ := T1 ρ
  replace p := h_loc_8123 _ _ p
  have q : PadicComplexValuation E ρ σ₀ ↔ PadicComplexValuation E σ σ₀ := forall₃_congr fun u v w => by rw [p u v w]
  simp only [q]
  rcases p.exists_rescaled_parameter_bounds cm with k | k
  · rw [(t'.mul_idempotent_both j).congr k, theta_ratio_product_eq P k]; exact hd σ m j
  · rw [(t'.mul_idempotent_both j).conj k, mu_conjugate_eq_neg P k]
    refine (negative_weight_eigenvalue (hd σ m j)).trans (congrArg (fun a : ℤ => (I * a) • _) ?_)
    simp only [Pi.neg_apply]
    split_ifs <;> ring
end finite_scale_index.LT.A
