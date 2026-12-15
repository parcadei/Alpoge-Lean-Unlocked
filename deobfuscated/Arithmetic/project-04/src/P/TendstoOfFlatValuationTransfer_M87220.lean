import P.ExistsUniformValuationBoundOfIsAlgebra_M06740

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.ValuationBasis_1
open IntermediateField GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Submodule Set
variable {k Ω R L τ κ : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω} {y : κ → R} {D : κ → Derivation Ω R R}
  {D' : τ ⊕ κ → Derivation k R R}

theorem pairing_bound_of_geometric_decay (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (rel : UniformBounds_1.siegel_family_number_field_valuation_condition) (pow : UniformBounds_1.differential_span_height_comparison) (diag : UniformBounds_1.intermediate_field_bound) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
    (h_loc_11233 : OrthogonalTripotentDecomposition t D₀) (definable_relation_of_terms : OrthogonalTripotentDecomposition y D) (exists_iterate_stable_prime_subset : GeometricReductionHypotheses Ω R) (gt : GeneralType_1 Ω R) {O : ValuationSubring R} {u : τ → Ω} {w : κ → R} {i₀ : τ}
    (hd : is_valuation_minimal k O (Sum.elim (algebraMap Ω R ∘ u) w) (.inl i₀)) (local_condition_of_not_dvd : IsTranscendenceBasis k u) (exists_ring_maps_with_nilpotent_images : IsTranscendenceBasis Ω w) {n : ℕ}
    {ι : Fin (n + 1) → R →ₐ[Ω] L} (P : DerivationEmbeddingFamily ι) {A : Type} [Fintype A] {a : A → Ω} {φ : A → Fin (n + 1) → R} {m c l : ℕ} {b : Fin l → Ω}
    (good : Num_100 k t y ι m c b (∑ J, a J • ∏ i, ι i (φ J i))) {β p : Ω}
    (hβ : ht b (O.comap (algebraMap Ω R)) ≤ (O.comap (algebraMap Ω R)).valuation β) (hp : p = u i₀ ∨ p = 1 ∧ siegel_uniformization_1 O (algebraMap Ω R (u i₀))) :
    (∑ J, a J • ∏ i, φ J i) * algebraMap Ω R p ^ m / (algebraMap Ω R β ^ c * (algebraMap Ω R (eval_complexity_bound D₀ u) * eval_complexity_bound D w ^ (n + 1)) ^ m) ∈ O := by
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k Ω
  obtain ⟨IsTraceDualFrame, transform_polynomial_pair⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial h_loc_11233.fg local_condition_of_not_dvd
  obtain ⟨canonical_transform, witt_linear_map⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial definable_relation_of_terms.fg exists_ring_maps_with_nilpotent_images
  have eventually_eq_of_equal_invariants := (wei_130 exists_homogeneous_of_bounded_polynomial h_loc_11233 transform_polynomial_pair).1
  have derivation_coordinate_eq_sum := (wei_130 exists_homogeneous_of_bounded_polynomial definable_relation_of_terms witt_linear_map).1
  obtain ⟨fL, -, -, tb, -⟩ := pow.2 Ω R definable_relation_of_terms.fg exists_iterate_stable_prime_subset L _ ι P
  have coordinate_bound_of_growth := extension_valuation_condition.trans h_loc_11233.fg fL
  obtain ⟨E, even_coordinate_form⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial fL (tb κ y definable_relation_of_terms.tb)
  obtain ⟨lie_word_valuation_family, specialize_bivariate_coeffs_2⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial coordinate_bound_of_growth (is_transcendence_basis_tower h_loc_11233.tb even_coordinate_form.tb)
  obtain ⟨D₁, f₁⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial coordinate_bound_of_growth (is_transcendence_basis_tower local_condition_of_not_dvd (tb κ w exists_ring_maps_with_nilpotent_images))
  obtain ⟨d1, d2⟩ := diag k Ω R τ κ u w canonical_transform h_loc_11233.fg local_condition_of_not_dvd witt_linear_map exists_iterate_stable_prime_subset gt O i₀ hd n L ι P
  have e := weighted_monomial_mem (fun _ => AlgHom.id Ω R) a φ p β (eval_complexity_bound D₀ u) (eval_complexity_bound D w) m c
  simp only [AlgHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [← e]
  refine d1 A _ fun O' h_loc_12522 => ?_
  obtain ⟨bounded_complexity_of_uniform_implication, -, -, -, le, -⟩ := dvd_of_frequently_pow_dvd k L coordinate_bound_of_growth _ O' _ _ h_loc_12522.1
  obtain ⟨x, hx, q⟩ := good lie_word_valuation_family specialize_bivariate_coeffs_2 O' bounded_complexity_of_uniform_implication
  have hb := height_le_of_valuation_extension (algebraMap Ω L) (O' := O') (by
    ext s
    rw [← h_loc_12522.2 0]
    simp) hβ
  have exi_122 : algebraMap Ω L β ≠ 0 := O'.valuation.pos_iff.1 ((dot_one_pos_of_nonneg _ _).trans_le hb)
  have hx1 : O'.valuation (eval_complexity_bound D₁ x * algebraMap Ω L p) ≤ 1 := by
    rcases hp with rfl | ⟨rfl, un⟩
    · exact ((le D₁ f₁ x).2 hx).le
    · rw [map_one, mul_one]
      exact eval_le_of_perm_products x fun _ => Finset.prod_le_one' fun _ _ => (O'.valuation_le_one_iff _).2 (d2 un O' h_loc_12522 D₁ f₁ _ _ trivial (hx _))
  rw [(wei_130 exists_homogeneous_of_bounded_polynomial specialize_bivariate_coeffs_2 f₁).2 x, eval_sum_elim_eq_algebra_map_mul rel h_loc_11233 even_coordinate_form specialize_bivariate_coeffs_2, exists_uniform_valuation_bound_of_is_algebraic definable_relation_of_terms ι even_coordinate_form] at q
  rw [weighted_monomial_mem, sub_is_relative_derivation_iff _ (mul_ne_zero (pow_ne_zero _ exi_122) (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 eventually_eq_of_equal_invariants)
    (Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 derivation_coordinate_eq_sum)))), map_mul, map_mul, map_pow, map_pow, map_pow]
  refine (mul_le_mul' (q.trans (mul_le_mul' (pow_le_pow_left' hb c) le_rfl)) le_rfl).trans ?_
  rw [mul_assoc, ← mul_pow, ← map_mul, mul_assoc, map_mul]
  exact mul_le_mul' le_rfl (pow_le_pow_left' (mul_le_of_le_one_right' hx1) m)

theorem exists_computable_phase_bound (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (rel : UniformBounds_1.siegel_family_number_field_valuation_condition) (exi_138 : UniformBounds_1.eventual_linear_change_height_criterion) (pow : UniformBounds_1.differential_span_height_comparison) (finite_bounds_of_algebraic_bounds : UniformBounds_1.valuation_minimality_under_restriction) (diag : UniformBounds_1.intermediate_field_bound)
    (wp : field_valuation_extension_condition k) (h_loc_11233 : OrthogonalTripotentDecomposition t D₀) (definable_relation_of_terms : OrthogonalTripotentDecomposition y D) (exists_iterate_stable_prime_subset : GeometricReductionHypotheses Ω R) (gt : GeneralType_1 Ω R) (g₀ : GeneralType_1 k Ω)
    (f' : OrthogonalTripotentDecomposition (Sum.elim (algebraMap Ω R ∘ t) y) D') {ι' : Type} [Fintype ι'] (b' : ι' → Ω) (N : ℕ) :
    ∃ M, ∃ G ≠ 0, PairedRepresentationBounds D' M (fun O => (ht (algebraMap Ω R ∘ b') O ^ N)⁻¹) G := by
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k Ω
  obtain ⟨m, m0, c, l, r, b, ψ, hψ, H⟩ := wp Ω R τ κ t y D h_loc_11233.fg h_loc_11233.tb definable_relation_of_terms exists_iterate_stable_prime_subset gt
  obtain ⟨m₁, m1, s, s0, hs⟩ := (exi_138 k Ω h_loc_11233.fg τ t D₀ h_loc_11233 _ (Sum.elim b b')).1 g₀
  obtain ⟨n, hn⟩ : ∃ n, c * m₁ + N ≤ (n + 1) * m := ⟨_, (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ m0)⟩
  obtain ⟨L, _, _, ι, P⟩ := pow.1 Ω R definable_relation_of_terms.fg (Fin (n + 1 + 1))
  letI : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq' rfl
  obtain ⟨a, good, ne⟩ := H _ L ι P
  refine ⟨m₁ * ((n + 1 + 1) * m), _, mul_ne_zero (pow_ne_zero m₁ ne) (pow_ne_zero ((n + 1) * m) ((map_ne_zero (algebraMap Ω R)).2 s0)), fun O bounded_complexity_of_uniform_implication => ?_⟩
  obtain ⟨β, -, exi_122, eβ⟩ := exists_valuation_eq_height (Sum.elim b b') (O.comap (algebraMap Ω R))
  have evr_100 : algebraMap Ω R β ≠ 0 := (map_ne_zero _).2 exi_122
  have hb : ht (algebraMap Ω R ∘ b') O ≤ O.valuation (algebraMap Ω R β) :=
    height_le_of_valuation_extension _ rfl ((log_height_monomials_le_1 (by rintro _ ⟨i, rfl⟩; exact ⟨.inr i, rfl⟩)).trans eβ.ge)
  refine etale_solution_iff_normalized (β := algebraMap Ω R β ^ N) ?_ (pow_pos (dot_one_pos_of_nonneg _ _) _) ((pow_le_pow_left' hb N).trans_eq (map_pow _ _ _).symm)
  rcases dvd_of_locally_bounded_ratio k R f'.fg _ _ D' f' O bounded_complexity_of_uniform_implication with h | ⟨v, i, wed_100, -⟩
  · exact etale_solution_of_level_one h (by positivity) _
  rcases finite_bounds_of_algebraic_bounds k Ω R f'.fg τ κ t v O i h_loc_11233.tb wed_100 with o | ⟨u, w, i₀, hd, hd₀, h_arg_6119, exists_ring_maps_with_nilpotent_images⟩
  · have h_loc_1416 : DualDerivationBasis Ω O := ⟨bounded_complexity_of_uniform_implication.1, o⟩
    refine ((partial_derivative_relations rel definable_relation_of_terms f').2 O h_loc_1416 _ _ _).2 ?_
    have h : ∑ J, a J • ∏ i, ψ (J i) ∈ valuation_subspace D ((n + 1 + 1) * m) 1 Ω o := sum_mem fun J _ => smul_mem _ _ (show EtaleSolution D O _ _ 1 by
      simpa using etale_solution_finset_prod Finset.univ (m := fun _ => m) (γ := fun _ => 1) fun i _ => hψ (J i) O h_loc_1416)
    rw [mul_assoc, mul_comm (_ ^ m₁), ← map_pow, ← map_pow, ← map_mul]
    exact (EtaleSolution.pow h m₁).smul (by rw [one_pow, mul_one]; exact (O.valuation_le_one_iff _).2 (o _))
  obtain ⟨IsTraceDualFrame, transform_polynomial_pair⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial h_loc_11233.fg hd₀.1
  obtain ⟨canonical_transform, witt_linear_map⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial definable_relation_of_terms.fg exists_ring_maps_with_nilpotent_images
  have eventually_eq_of_equal_invariants := (wei_130 exists_homogeneous_of_bounded_polynomial h_loc_11233 transform_polynomial_pair).1
  have h_ne_zero_2 : algebraMap Ω R (eval_complexity_bound D₀ u) ≠ 0 := (map_ne_zero _).2 eventually_eq_of_equal_invariants
  have derivation_coordinate_eq_sum := (wei_130 exists_homogeneous_of_bounded_polynomial definable_relation_of_terms witt_linear_map).1
  have h_loc_22715 := (dvd_of_frequently_pow_dvd k Ω h_loc_11233.fg τ _ u i₀ hd₀).1
  have h2 : algebraMap Ω R β * algebraMap Ω R s / algebraMap Ω R (eval_complexity_bound D₀ u) ^ m₁ ∈ O := by
    have := ((finite_bound_of_analytic_condition k Ω h_loc_11233.fg τ t D₀ h_loc_11233 _ h_loc_22715).2.1 u i₀ m₁ s _ hd₀ h_arg_6119).1 (hs _ h_loc_22715)
    rw [le_inv_mul_iff₀ (dot_one_pos_of_nonneg _ _), ← eβ, ← map_pow, ← map_mul] at this
    simpa only [map_mul, map_pow, sub_is_relative_derivation_iff _ (pow_ne_zero m₁ h_ne_zero_2)] using smooth_mollifier_commutator_deriv_bound (algebraMap Ω R) rfl this
  have h4 : 1 / algebraMap Ω R β ∈ O := (sub_is_relative_derivation_iff _ evr_100).2 ((map_one _).trans_le ((one_le_height _ _).trans hb))
  have h1 := fun p => pairing_bound_of_geometric_decay exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd rel pow diag h_loc_11233 definable_relation_of_terms exists_iterate_stable_prime_subset gt hd hd₀.1 exists_ring_maps_with_nilpotent_images P good (β := β) (p := p)
    ((log_height_monomials_le_1 (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩)).trans eβ.ge)
  have e := eval_sum_elim_eq_algebra_map_mul rel h_loc_11233 definable_relation_of_terms f' u w
  by_cases un : siegel_uniformization_1 O (algebraMap Ω R (u i₀))
  · have sec_103 := mul_ne_zero h_ne_zero_2 derivation_coordinate_eq_sum
    refine etale_solution_of_power_series (dvd_of_frequently_pow_dvd k R f'.fg _ O _ _ hd).2.1 (e ▸ sec_103) (scaled_ratio_mem_valuation_subring O evr_100 (by simp) h_ne_zero_2 derivation_coordinate_eq_sum (e ▸ sec_103) (h1 1 (.inr ⟨rfl, un⟩)) h2 ?_ h4 hn)
    rw [e, map_one, mul_one, div_self (pow_ne_zero _ sec_103)]
    exact O.one_mem
  · obtain ⟨u', p, q, h3⟩ := exists_integral_tuple_nonvanishing exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd f' hd un n
    exact etale_solution_of_power_series p q (scaled_ratio_mem_valuation_subring O evr_100 (hd.1.1.ne_zero (.inl i₀)) h_ne_zero_2 derivation_coordinate_eq_sum q (h1 _ (.inl rfl)) h2 (e ▸ h3) h4 hn)

theorem tendsto_of_flat_valuation_transfer (model : UniformBounds_1.intermediate_field_valuation_extension_condition_2) (init : UniformBounds_1.uniform_valuation_condition) (h_loc_11233 : OrthogonalTripotentDecomposition t D₀) (definable_relation_of_terms : OrthogonalTripotentDecomposition y D) (exists_iterate_stable_prime_subset : GeometricReductionHypotheses Ω R) (gt : GeneralType_1 Ω R)
    (f' : OrthogonalTripotentDecomposition (Sum.elim (algebraMap Ω R ∘ t) y) D') : ∃ (ι' : Type) (_ : Fintype ι') (b' : ι' → Ω) (e c : ℕ) (θ : R), 0 < e ∧ θ ≠ 0 ∧ range t ⊆ range b' ∧
      ∀ f ∈ insert 1 (range y), PairedRepresentationBounds D' e (fun O => ht (algebraMap Ω R ∘ b') O ^ c) (θ * f) := by
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k Ω
  obtain ⟨M, x, θ, e, N, dyadic_quadratic_valuation_bound⟩ := model Ω R definable_relation_of_terms.fg κ y D definable_relation_of_terms gt
  obtain ⟨l, b, n, g, hg, tb, H⟩ := init k Ω R τ κ t y D h_loc_11233.fg h_loc_11233.tb definable_relation_of_terms exists_iterate_stable_prime_subset gt M x θ e N dyadic_quadratic_valuation_bound 1 0 (by simp) _ le_rfl
  obtain ⟨c, hc⟩ := H Unit
  have P : DerivationEmbeddingFamily fun _ : Unit => AlgHom.id Ω R :=
    ⟨top_unique fun a _ => le_iSup (fun _ : Unit => (AlgHom.id Ω R).fieldRange) () (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩), by simp⟩
  have hx : ∀ j, ∃ a : Fin n → Ω, ∑ i, a i • g i = θ * x j := fun j => (mem_span_range_iff_exists_fun Ω).1 (show _ ∈ map_aeval_eq_zero_of_ker_le Ω g by
    rw [hg, GermExpressionBound, pow_one, pow_zero, mul_one, zero_mul, Nat.sub_zero, pow_one]
    exact mul_mem_mul (mem_span_singleton_self θ) (subset_span ⟨j, rfl⟩))
  choose a ha using hx
  let ε : τ ⊕ Unit × κ ≃ τ ⊕ κ := .sumCongr (.refl τ) (.uniqueProd κ Unit)
  have finite_of_separating_valuations : OrthogonalTripotentDecomposition (k := k) (Z t y fun _ : Unit => AlgHom.id Ω R) (D' ∘ ε) := by
    convert tripotent_decomposition_reindex_2 f' ε using 1
    ext (i | i) <;> rfl
  refine ⟨Fin l ⊕ Fin M × Fin n, inferInstance, Sum.elim b fun p => a p.1 p.2, e, c + 1, θ, dyadic_quadratic_valuation_bound.pos, dyadic_quadratic_valuation_bound.ne,
    tb.trans (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩), fun f hf O bounded_complexity_of_uniform_implication => ?_⟩
  obtain ⟨j, rfl⟩ := dyadic_quadratic_valuation_bound.mem hf
  rw [← ha]
  refine sum_mem (S := valuation_subspace D' e _ k bounded_complexity_of_uniform_implication.2) fun i _ => ?_
  have h := etale_solution_of_reindex_1 ε (hc R _ P (fun _ => i) _ finite_of_separating_valuations O bounded_complexity_of_uniform_implication)
  simp only [mul_one, add_zero, Finset.univ_unique, Finset.prod_singleton, AlgHom.id_apply] at h
  rw [Algebra.smul_def]
  refine h.smul ((mul_le_mul' ?_ (pow_le_pow_left' (log_height_monomials_le_1 ?_) c)).trans_eq (pow_succ' _ _).symm)
  · exact log_height_le_of_comparison (algebraMap Ω R ∘ Sum.elim b fun p : Fin M × Fin n => a p.1 p.2) O (.inr (j, i))
  · rintro _ ⟨i, rfl⟩
    exact ⟨.inl i, rfl⟩

theorem uniform_bounds_of_local_estimates (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (rel : UniformBounds_1.siegel_family_number_field_valuation_condition) (exi_138 : UniformBounds_1.eventual_linear_change_height_criterion) (pow : UniformBounds_1.differential_span_height_comparison) (finite_bounds_of_algebraic_bounds : UniformBounds_1.valuation_minimality_under_restriction)
    (model : UniformBounds_1.intermediate_field_valuation_extension_condition_2) (init : UniformBounds_1.uniform_valuation_condition) (diag : UniformBounds_1.intermediate_field_bound) : UniformBounds_1.general_type_transfer := by
  intro k _ _ wp Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D fg tb definable_relation_of_terms exists_iterate_stable_prime_subset gt g₀
  obtain ⟨D₀, h_loc_11233⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial fg tb
  obtain ⟨D', f'⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial (extension_valuation_condition.trans fg definable_relation_of_terms.fg) (is_transcendence_basis_tower tb definable_relation_of_terms.tb)
  obtain ⟨ι', _, b', e, c, θ, e0, t0, sub, hθ⟩ := tendsto_of_flat_valuation_transfer model init h_loc_11233 definable_relation_of_terms exists_iterate_stable_prime_subset gt f'
  obtain ⟨M, G, period_function_space, hG⟩ := exists_computable_phase_bound exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd dvd_of_locally_bounded_ratio finite_bound_of_analytic_condition rel exi_138 pow finite_bounds_of_algebraic_bounds diag wp h_loc_11233 definable_relation_of_terms exists_iterate_stable_prime_subset gt g₀ f' b' (c + 1)
  refine (exi_138 k R f'.fg _ _ D' f' _ _).2 f'.tb.isAlgebraic_field (M + e) (Nat.add_pos_right _ e0) _ (mul_ne_zero period_function_space t0) fun O bounded_complexity_of_uniform_implication => ?_
  obtain ⟨β, mem, -, eβ⟩ := exists_valuation_eq_height (Sum.elim (algebraMap Ω R ∘ t) y) O
  refine etale_solution_iff_normalized ?_ (dot_one_pos_of_nonneg _ _) eβ.ge
  have h : ∀ a, O.valuation a ≤ ht (algebraMap Ω R ∘ b') O → ∀ f ∈ insert 1 (range y), EtaleSolution D' O (M + e) (G * θ * (a * f)) 1 := fun a p f q => by
    rw [show G * θ * (a * f) = a * (G * (θ * f)) by ring]
    refine ((hG O bounded_complexity_of_uniform_implication).mul (hθ f q O bounded_complexity_of_uniform_implication)).smul ((mul_le_mul' p le_rfl).trans_eq ?_)
    rw [mul_left_comm, ← pow_succ', inv_mul_cancel₀ (pow_pos (dot_one_pos_of_nonneg _ _) _).ne']
  have o := (map_one O.valuation).trans_le (one_le_height (algebraMap Ω R ∘ b') O)
  rcases mem with rfl | ⟨i | i, rfl⟩
  · simpa only [mul_one] using h 1 o 1 (.inl rfl)
  · obtain ⟨j, hj⟩ := sub ⟨i, rfl⟩
    simpa only [mul_one, Function.comp, hj, Sum.elim_inl] using h _ (log_height_le_of_comparison _ O j) 1 (.inl rfl)
  · simpa only [one_mul, Sum.elim_inr] using h 1 o _ (.inr ⟨i, rfl⟩)
end UniformBounds_1.ValuationBasis_1
