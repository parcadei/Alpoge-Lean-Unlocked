import P.FiniteMatrixBound_M82571
import P.PadicComplexValuation_M67588
import P.ExistsAdjoinCoeffsOfValuationCover_M63792

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.IntermediateFieldMatrix_1
open finite_scale_index Matrix AckermannBounds_1 K K.P finite_scale_index.L finite_scale_index.LT finite_scale_index.LT.A finite_scale_index.ValuationLinearAlgebra.MinimalPolynomialReduction finite_scale_index.integral_matrix_polynomial_bound.AbsoluteValueExtension Submodule
open finite_scale_index.Lie (ComplexVectorPairData exists_integral_commutator_expansion)
open finite_scale_index.Top (BoundedLieFiltration)
variable {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} {F G : Sc} {R n r j : ℕ} {L : IntegralLieBracket n} {E E₀ : BoundedLieFiltration}

theorem common_zero_iff_of_span_eq (c : D.exists_common_valuation_denominator 𝔱 = 𝔱) (a) : a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 :=
  (SetLike.ext_iff.1 c a).symm.trans (L.mem_matrix_centralizer_iff.trans (forall₂_congr fun b _ => by rw [ad_mul_vec_eq_neg_swap, neg_eq_zero]))
theorem submodule_condition_4 : integral_polynomial_principle := fun D 𝔱 y h c => by
  classical
  have a := common_zero_iff_of_span_eq c
  obtain ⟨I, _, β, χ, e, s⟩ := exists_diagonalizing_matrix h a
  refine ⟨fun x => ⟨fun k => mem_span_of_orthogonality a fun t u => (k t u).trans (zero_smul _ _), fun k t u => (bilinear_form_eq_zero_on_subspace a (mem_image_subspace_iff.2 u) k).trans
    (zero_smul ℂ x).symm⟩, fun x _ => normalized_relation_descent β fun j _ => subset_span ⟨fun t => if u : t ∈ 𝔱 then χ ⟨_, mem_image_subspace_iff.2 u⟩ j else 0, fun t u => by
      simp only [dif_pos u]; exact e ⟨_, mem_image_subspace_iff.2 u⟩ j⟩, fun l x w d => ⟨fun t u => (ad_kernel_stable (t := cartier_operator_of_perfect_field t) (connectedComponentIn_subset _ _ h.1)
    (block_map_injective ((coordinates_ad_mul_vec _ _).trans ((bilinear_form_eq_zero_on_subspace a (root_coordinate_mem.2 h.2.2) (mem_image_subspace_iff.2 u)).trans (funext fun _ => rfl))))).1 d (w t u), fun m x' w' => ?_⟩⟩
  obtain ⟨j, p, q⟩ : ∃ j, β.repr x j ≠ 0 ∧ β j ∉ exists_uniform_bound_of_small_sq_integral 𝔱 := by
    by_contra! k
    exact m (normalized_relation_descent β k)
  have k : ∀ z, (∀ t ∈ 𝔱, ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field t)) *ᵥ z = l t • z) → ∃ r : ℂ, r • β j = z := fun z b => mem_span_singleton.1
    (normalized_relation_descent β fun i o => by_contra fun v => ((s j).resolve_left q i fun o => v (o ▸ mem_span_singleton_self _)).elim fun t g => g (by
      have f : ∀ (t : exists_uniform_bound_of_small_sq_integral 𝔱) i, (β.coord i ∘ₗ (B D.L).flip (β i)) t = χ t i := fun t i => by simp [e]
      rw [← f, ← f]
      exact linear_map_mem_of_span (V := LinearMap.eqLocus _ _).2 (fun u d => (f ⟨_, mem_image_subspace_iff.2 d⟩ j).trans (((coefficient_eq_mul_exp β (e ⟨_, mem_image_subspace_iff.2 d⟩) (w u d) p).trans
        (coefficient_eq_mul_exp β (e ⟨_, mem_image_subspace_iff.2 d⟩) (b u d) o).symm).trans (f ⟨_, mem_image_subspace_iff.2 d⟩ i).symm)) t.2))
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (k x w) (k x' w')
  exact ⟨v / u, by rw [smul_smul, div_mul_cancel₀ _ (left_ne_zero_of_smul d)]⟩

section
variable {s : K.Sc} {x y : ℂ} {v w : complex_coordinate_condition n ℂ}
theorem up {i : ℕ} (h : is_dependent_over_set (s.arithmetic_function_family_of_intertwining i) x) (l : i ≤ j := by omega) : is_dependent_over_set (s.arithmetic_function_family_of_intertwining j) x := is_dependent_over_set_mono_1 h (s.up l)
theorem exists_bounded_conjugate_cocharacter (h : is_dependent_over_set (s.arithmetic_function_family_of_intertwining j) x) (h' : is_dependent_over_set (s.arithmetic_function_family_of_intertwining j) y) : is_dependent_over_set (s.arithmetic_function_family_of_intertwining (j + 1)) (x * y) := is_dependent_over_set_mono_1 (dependent_mul h h' (exists_rescaled_parameter_bounds (s.definable_vector_combination j))) (s.optional_place_transition j 4)
theorem exi_101 (h : is_dependent_over_set (s.arithmetic_function_family_of_intertwining j) x) (h' : is_dependent_over_set (s.arithmetic_function_family_of_intertwining j) y) : is_dependent_over_set (s.arithmetic_function_family_of_intertwining (j + 1)) (x + y) := is_dependent_over_set_mono_1 (dependent_add_1 h h' (exists_rescaled_parameter_bounds (s.definable_vector_combination j))) (s.optional_place_transition j 4)
variable (c : projective_point_field_condition L (s.arithmetic_function_family_of_intertwining 0))
include c
theorem det_eq_vandermonde_sum (h : valuation_tuple_equivalent (s.arithmetic_function_family_of_intertwining j) v) (h' : valuation_tuple_equivalent (s.arithmetic_function_family_of_intertwining j) w) : is_dependent_over_set (s.arithmetic_function_family_of_intertwining (j + 2)) (∑ k, v k * w k) :=
  is_dependent_over_set_mono_1 (dependent_sum_of_card_le_1 (((Finset.card_fin n).trans_le c.1).trans s.up) fun k _ => exists_bounded_conjugate_cocharacter (h k) (h' k)) (s.optional_place_transition _ 4)
theorem uniform_bound_self_adjoint_integral_matrix (h : valuation_tuple_equivalent (s.arithmetic_function_family_of_intertwining j) v) : WeightedIrreducibilityBounds (s.arithmetic_function_family_of_intertwining (j + 2)) (ad L ℂ v) := fun p q => by
  rw [ad, Matrix.sum_apply]
  exact det_eq_vandermonde_sum c h fun k => up (exists_int_eq_coordinate (c.2 k p q) (exists_rescaled_parameter_bounds (s.definable_vector_combination 0)))
theorem bilinear_mem_shifted_stage (h : valuation_tuple_equivalent (s.arithmetic_function_family_of_intertwining j) v) (h' : valuation_tuple_equivalent (s.arithmetic_function_family_of_intertwining j) w) : valuation_tuple_equivalent (s.arithmetic_function_family_of_intertwining (j + 4)) (B L v w) := fun p => det_eq_vandermonde_sum c (uniform_bound_self_adjoint_integral_matrix c h p) fun k => up (h' k)
end
theorem fin (h : domain_vector_condition F G) (b : ContainsSpecialLinear_1 R) (j : ℕ) (l : j ≤ 99 := by omega) : (product_coordinate_model_of_automorphic_norm h.1 b).arithmetic_function_family_of_intertwining j ≤ G R := ((product_coordinate_model_of_automorphic_norm h.1 b).up l).trans (h.2 R)

theorem finite_matrix_of_continuity (h : domain_vector_condition F G) (lin : intermediate_field_elimination_condition_1 F) (power_series_lift_comparison : intermediate_field_continuity_condition_3 F) : finite_matrix_family_condition_1 G := fun D R 𝔱 y l x E ⟨b, c⟩ a z u m w => by
  have x0 : x ≠ 0 := fun e => m (e ▸ zero_mem _)
  let s := product_coordinate_model_of_automorphic_norm h.1 b
  have cd : ∀ j, Fintype.card (Fin D.n) ≤ s.arithmetic_function_family_of_intertwining j := fun j => ((Fintype.card_fin _).trans_le c.1).trans (s.up j.zero_le)
  have q : ∀ t, valuation_tuple_equivalent R t → WeightedIrreducibilityBounds (s.arithmetic_function_family_of_intertwining 2) (ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field t))) := fun t v => uniform_bound_self_adjoint_integral_matrix (s := s) (j := 0) c fun k => dependent_map (Rat.castHom ℂ) (v k)
  have p : ∀ t ∈ 𝔱, valuation_tuple_equivalent R t → is_dependent_over_set (s.arithmetic_function_family_of_intertwining 3) (l t) := fun t o v => (s.resolution_step_of_smooth 2).symm ▸ (power_series_lift_comparison _ _ (s.definable_vector_combination 2) (cd 2)).2 _ _ x (q t v) x0 (w t o).1
  refine ⟨fun t o v => is_dependent_over_set_mono_1 (p t o v) (fin h b 3), ?_⟩
  let M : Matrix ({t // t ∈ 𝔱 ∧ valuation_tuple_equivalent R t} × Fin D.n) (Fin D.n) ℂ := of fun i k => ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field i.1.1)) i.2 k +
    l i.1.1 * (if i.2 = k then -1 else 0 : ℤ)
  have e : ∀ v, M *ᵥ v = 0 ↔ ∀ t ∈ 𝔱, valuation_tuple_equivalent R t → ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field t)) *ᵥ v = l t • v := fun v => by
    simp [M, funext_iff, mulVec, dotProduct, add_mul, Finset.sum_add_distrib, add_neg_eq_zero]
  obtain ⟨v, ⟨v1, v2, v3⟩, v0⟩ : ∃ v ∈ {y | M *ᵥ y = 0 ∧ valuation_tuple_equivalent (F (s.arithmetic_function_family_of_intertwining 5)) y ∧ ∀ j, y j ∈ E}, v ≠ 0 := by
    by_contra! k
    exact x0 ((span_eq_bot.2 k).le (((lin _ _ _ M 0 E (s.definable_vector_combination 5) (cd 5) (fun i k => exi_101 (up (q _ i.1.2.2 _ _)) (exists_bounded_conjugate_cocharacter (p _ i.1.2.1 i.1.2.2)
      (exists_int_eq_coordinate (by split_ifs <;> simp [exists_rescaled_parameter_bounds (s.definable_vector_combination 3) (k := 1)]) (exists_rescaled_parameter_bounds (s.definable_vector_combination 3))))) fun _ => zero_is_dependent (exists_rescaled_parameter_bounds (s.definable_vector_combination 5))).1 fun i => ⟨zero_mem _,
      fun k => add_mem (ad_entry_mem_1 (fun _ => SubfieldClass.ratCast_mem E _) _ _) (mul_mem (w _ i.1.2.1).2 (intCast_mem E _))⟩).1 x
      ((e x).2 fun t o _ => (w t o).1)))
  have k : ∀ t ∈ span ℚ {x ∈ 𝔱 | valuation_tuple_equivalent R x}, ∃ c : ℂ, B D.L (rational_to_complex_linear _ t) x = c • x ∧ B D.L (rational_to_complex_linear _ t) v = c • v := fun t o => by
    induction o using span_induction with
    | mem t o => exact ⟨_, rational_coordinate_eq_block t ▸ (w t o.1).1, rational_coordinate_eq_block t ▸ (e v).1 v1 t o.1 o.2⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ f g =>
      obtain ⟨⟨c, f⟩, d, g⟩ := And.intro f g
      exact ⟨c + d, by simp [f, g, add_smul]⟩
    | smul d _ _ f =>
      obtain ⟨c, f⟩ := f
      exact ⟨d * c, by simp only [map_smul, ← Rat.cast_smul_eq_qsmul ℂ d (rational_to_complex_linear _ _), LinearMap.smul_apply, f, smul_smul, and_self]⟩
  obtain ⟨d, rfl⟩ := ((submodule_condition_4 D 𝔱 y a z).2.2 l x (fun t o => (w t o).1) x0).2 m v fun t o => by
    obtain ⟨c, f, g⟩ := k t (u o)
    rw [rational_coordinate_eq_block] at f g
    exact smul_left_injective ℂ x0 (f.symm.trans (w t o).1) ▸ g
  exact ⟨d, left_ne_zero_of_smul v0, fun i => is_dependent_over_set_mono_1 (v2 i) ((s.resolution_step_of_smooth 5).ge.trans (fin h b 6)), v3⟩

theorem eval_weighted_homogeneous_scale {J U} {A : FiniteReductionBounds r} (P : ComplexVectorPairData L J E A U) {s : Fin r → ℂ} (s0 : ∀ i, s i ≠ 0)
    (m : ∀ i k, (s i • P.e i) k ∈ E₀ ∧ ((s i)⁻¹ • P.f i) k ∈ E₀) :
    ∃ P' : ComplexVectorPairData L J E₀ A U, P'.μ = P.μ ∧ ∀ i, P'.e i = s i • P.e i ∧ P'.f i = (s i)⁻¹ • P.f i := by
  have b : ∀ (c d : ℂ) x y, exists_integral_commutator_expansion L ℂ (c • x) (d • y) = (c * d) • exists_integral_commutator_expansion L ℂ x y := fun c d x y => by
    rw [exists_integral_commutator_expansion, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, smul_smul, exists_integral_commutator_expansion]
  have h : ∀ i, exists_integral_commutator_expansion L ℂ (s i • P.e i) ((s i)⁻¹ • P.f i) = exists_integral_commutator_expansion L ℂ (P.e i) (P.f i) := fun i => by
    rw [b, mul_inv_cancel₀ (s0 i), one_smul]
  refine ⟨⟨fun i => s i • P.e i, fun i => (s i)⁻¹ • P.f i, fun i => star (s i) * P.c i * s i, P.μ, P.operator_relations_of_anticommutation, fun i =>
    ⟨smul_ne_zero (s0 i) (P.mem i).1, m i, ?_⟩, fun i k => ⟨?_, fun d => ?_⟩, fun σ i => ?_, fun σ i k => ?_, ?_,
    fun W a u σ i k => ?_⟩, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · rw [star_smul, (P.mem i).2.2, mul_smul, smul_inv_smul₀ (s0 i), mul_smul]
  · rw [h, exists_integral_commutator_expansion, mulVec_smul, smul_comm (A i k)]; exact congrArg _ (P.rel i k).1
  · rw [b, (P.rel i k).2 d, smul_zero]
  · rw [combine_theta_smul, exists_integral_commutator_expansion, mulVec_smul, smul_comm _ (σ _)]; exact congrArg _ (P.con_105 σ i)
  · rw [h, h, P.tor]
  · simpa only [combine_theta_smul, fun (W : Submodule ℂ (complex_coordinate_condition n ℂ)) (σ : InvariantTensorStabilizer) i => W.smul_mem_iff (x := σ ∘ P.e i) ((map_ne_zero σ).2 (s0 i))]
      using P.gen
  · rw [combine_theta_smul, b]
    exact W.smul_mem _ (P.eval_eq_zero_of_mapped_theta_vanishing W a (fun i => ⟨(W.smul_mem_iff (s0 i)).1 (u i).1, (W.smul_mem_iff (inv_ne_zero (s0 i))).1 (u i).2⟩) σ i k)

theorem rep (h : domain_vector_condition F G) (partial_derivative_relations : finite_matrix_family_condition_1 F) : mv_polynomial_relation_condition G := fun D R J E r A U P 𝔱 E₀ c a z u v w => by
  let s := product_coordinate_model_of_automorphic_norm h.1 c.1
  have t := exi_200 P
  have : ∀ i, ∃ d : ℂ, d ≠ 0 ∧ ∀ k, (is_dependent_over_set (G R) ((d • P.e i) k) ∧ is_dependent_over_set (G R) ((d⁻¹ • P.f i) k)) ∧ (d • P.e i) k ∈ E₀ ∧ (d⁻¹ • P.f i) k ∈ E₀ :=
    fun i => by
    choose! l l1 exists_square_decomposition_of_quartic using fun a m => w a m i
    obtain ⟨r1, -, r2⟩ := submodule_condition_4 D 𝔱 J a z
    have exi_119 : ∀ a ∈ 𝔱, B D.L (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a)) (P.f i) = -l a • P.f i := fun a m => by
      have := congrArg (S exists_alg_equiv_of_fixed_values) (exists_square_decomposition_of_quartic a m)
      rw [← bracket_eq_ad_mul_vec_1, action_map_binary_operation, scalar_action_fixes_real, map_smul_semilinear, t.matrix_transform_bound_mono_1, map_smul, mem_even_theta, (r2 l _ exists_square_decomposition_of_quartic (t.e0 i)).1 a m, smul_comm (-l a)] at this
      exact smul_right_injective _ (t.annihilate_creation_prod_of_vanish i) this
    have e0 : P.e i ∉ exists_uniform_bound_of_small_sq_integral 𝔱 := fun m => smul_ne_zero two_ne_zero (t.e0 i) ((t.adjoint_intertwining i).symm.trans (bilinear_form_eq_zero_on_subspace (common_zero_iff_of_span_eq z) ((r1 _).1 fun a m => by
      rw [← bracket_eq_ad_mul_vec_1, eval_complexity_bound, exi_119 a m, bracket_eq_ad_mul_vec_1 (block_mem_lie_algebra_iff _), exists_square_decomposition_of_quartic a m]; simp) m))
    have pair_eq_code_of_equality : P.f i ∉ exists_uniform_bound_of_small_sq_integral 𝔱 := fun m => e0 (by rw [← subspace_image_involution (P.e i), t.matrix_transform_bound_mono_1]; exact stabilizer_maps_root_space exists_alg_equiv_of_fixed_values _ (smul_mem _ _ m))
    obtain ⟨-, d, d0, d1, d2⟩ := partial_derivative_relations D R 𝔱 J l _ E₀ c a z u e0 fun a m => ⟨exists_square_decomposition_of_quartic a m, l1 a m⟩
    obtain ⟨-, d', h_loc_19278, h_loc_7169, h_loc_9581⟩ := partial_derivative_relations D R 𝔱 J (-l) _ E₀ c a z u pair_eq_code_of_equality fun a m => ⟨exi_119 a m, neg_mem (l1 a m)⟩
    replace d1 : valuation_tuple_equivalent (s.arithmetic_function_family_of_intertwining 1) (d • P.e i) := d1
    replace h_loc_7169 : valuation_tuple_equivalent (s.arithmetic_function_family_of_intertwining 1) (d' • P.f i) := h_loc_7169
    obtain ⟨j, o⟩ := Function.ne_iff.1 (t.e0 i)
    have q : ∀ k, (d⁻¹ • P.f i) k = ((d • P.e i) j + (d • P.e i) j) * (B D.L (B D.L (d • P.e i) (d' • P.f i)) (d • P.e i) j)⁻¹ *
        (d' • P.f i) k := fun k => by
      replace o : P.e i j ≠ 0 := o
      simp only [map_smul, LinearMap.smul_apply, t.adjoint_intertwining, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    refine ⟨d, d0, fun k => ⟨⟨is_dependent_over_set_mono_1 (d1 k) (fin h c.1 1), ?_⟩, d2 k, ?_⟩⟩ <;> rw [q]
    · exact is_dependent_over_set_mono_1 (exists_bounded_conjugate_cocharacter (exists_bounded_conjugate_cocharacter (up (exi_101 (d1 j) (d1 j))) (dependent_inv (bilinear_mem_shifted_stage c.2 (bilinear_mem_shifted_stage c.2 d1 h_loc_7169) (fun k => up (d1 k)) j))) (up (h_loc_7169 k)))
        (fin h c.1 _)
    · exact mul_mem (mul_mem (add_mem (d2 j) (d2 j)) (inv_mem (GeneratedFunctionAlgebra.exists_integral_commutator_expansion (GeneratedFunctionAlgebra.exists_integral_commutator_expansion d2 h_loc_9581) d2 j))) (h_loc_9581 k)
  choose d d0 d1 using this
  obtain ⟨P', p, q⟩ := eval_weighted_homogeneous_scale P d0 fun i k => (d1 i k).2
  exact ⟨P', ⟨le_trans v (IntermediateField.adjoin.mono _ _ _ fun _ a => ⟨a.1, is_dependent_over_set_mono_1 a.2 (fin h c.1 0)⟩), fun i =>
    ⟨(q i).1 ▸ fun k => (d1 i k).1.1, (q i).2 ▸ fun k => (d1 i k).1.2⟩⟩, p, fun i => ⟨_, (q i).1, by
      rw [(q i).2, smul_inv_smul₀ (d0 i)]⟩⟩
end PolynomialMethods.prime_finset_condition_6.IntermediateFieldMatrix_1
