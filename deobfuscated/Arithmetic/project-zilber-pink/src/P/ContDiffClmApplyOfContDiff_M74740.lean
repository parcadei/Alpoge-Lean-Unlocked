import P.DerivationFrameBaseChange_M10000
import P.PairOfLieWeightReduction_M81729

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.A.K
open Matrix finite_scale_index.L Module Polynomial
open finite_scale_index.indexed_polynomial_row (polynomial_base wt projection_sum_smul_eq_self exists_spanning_field_generators is_lie_invariant exists_maximal_ideal_of_valuation LieWeightReduction minimal_polynomial_prime_condition_1 minpoly_prime_condition_1)
open Algebra (adjoin)
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] [CharZero K] {A M N : transform_compatible n K} {V W I h_arg_3013 : polynomial_base n K} {a b c s h u v w x y z : complex_coordinate_condition n K}
  {J : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L)
theorem lift (G : ℤ → polynomial_base n K) {l : ℤ} (e : ∀ k, l ≤ k → G k ≤ ⊥) (f : ∀ k, ∀ v ∈ G k, ad L K h *ᵥ v - (k : K) • v ∈ G (k + 1)) (k : ℤ) :
    G k ≤ BoundedCentralizerWitness L h (k ≤ ·) := by
  obtain t | t := le_total l k
  · exact (e k t).trans bot_le
  induction k, t using Int.le_induction_down with
  | base => exact (e l le_rfl).trans bot_le
  | pred k _ ih =>
    intro v m
    obtain ⟨w, tez_100, twm_100⟩ := constant_of_local_ad_invariance ((BoundedCentralizerWitness L h (k - 1 ≤ ·)).map (matrix_reindex_condition L h - ((k - 1 : ℤ) : K) • .id)) (fun i t w g =>
      ⟨((i : K) - (k - 1 : ℤ))⁻¹ • w, Submodule.smul_mem _ _ (mem_weight_space_of_eigenvector (by omega) g), by
        rw [map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, show matrix_reindex_condition L h w = _ from g, ← sub_smul,
          inv_smul_smul₀ (sub_ne_zero.2 (Int.cast_injective.ne (by omega)))]⟩)
      (ih (by simpa only [sub_add_cancel] using f _ v m))
    replace twm_100 : ad L K h *ᵥ w - ((k - 1 : ℤ) : K) • w = _ := twm_100
    rw [← sub_add_cancel v w]
    exact add_mem (mem_weight_space_of_eigenvector le_rfl (by rw [mulVec_sub]; linear_combination (norm := module) -twm_100)) tez_100
omit [CharZero K] in
theorem con_101 {k : ℤ} (m : v ∈ BoundedCentralizerWitness L h (k ≤ ·)) : ad L K h *ᵥ v - (k : K) • v ∈ BoundedCentralizerWitness L h (k + 1 ≤ ·) :=
  constant_of_local_ad_invariance ((BoundedCentralizerWitness L h (k + 1 ≤ ·)).comap (matrix_reindex_condition L h - (k : K) • LinearMap.id (R := K) (M := complex_coordinate_condition n K))) (fun i t w g => by
    rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, show matrix_reindex_condition L h w = _ from g, ← sub_smul]
    obtain rfl | t := t.eq_or_lt
    exacts [by rw [sub_self, zero_smul]; exact zero_mem _, Submodule.smul_mem _ _ (mem_weight_space_of_eigenvector t g)]) m
variable (L h) in
theorem orthogonal_projection_compatibility : ∃ π ∈ adjoin K {ad L K h}, (∀ x ∈ BoundedCentralizerWitness L h (0 ≤ ·), ad L K h *ᵥ π *ᵥ x = 0 ∧ x - π *ᵥ x ∈ BoundedCentralizerWitness L h (· > 0)) ∧
    ∀ x y, ad L K h *ᵥ y = 0 → x - y ∈ BoundedCentralizerWitness L h (· > 0) → π *ᵥ x = y := by
  obtain ⟨π, p1, p2⟩ := proj_comp_smul_add L h (· = 0)
  refine ⟨π, p1, fun x m => ⟨ad_mul_vec_eq_zero (fun _ => And.right) (p2 _ x m).1, centralizer_witness_mono (fun i t => by omega) (p2 _ x m).2⟩, fun x y e m => ?_⟩
  rw [← sub_add_cancel x y, mulVec_add, show π *ᵥ (x - y) = 0 from constant_of_local_ad_invariance ⊥ (fun i t => by omega) (p2 _ _ m).1, zero_add]
  exact (sub_eq_zero.1 (constant_of_local_ad_invariance ⊥ (fun i t => by omega) (p2 (· = 0) y (mem_centralizer_of_ad_zero rfl e)).2)).symm
include blo_104
theorem ad_square_zero_iff_ad_zero (i : OrthogonalIdempotentDecomposition L I) (d : ideal_tuple_condition (ad L K a)) (map_tensor_action_1 : a ∈ I) (f : projection_sum_smul_eq_self L h = ⊤) (m : a ∈ BoundedCentralizerWitness L h (0 ≤ ·)) : ∃ h' ∈ I, projection_sum_smul_eq_self L h' = ⊤ ∧
    ad L K h' *ᵥ a = 0 ∧ ∀ k, BoundedCentralizerWitness L h (k ≤ ·) ⊓ I ≤ BoundedCentralizerWitness L h' (k ≤ ·) := by
  obtain ⟨M, m1, dot_product_singleton_words⟩ := d.weighted_monomial_mem
  have u : M *ᵥ ad L K a *ᵥ h ∈ BoundedCentralizerWitness L h (1 ≤ ·) := trace_span_of_paired_scalars m1 (fun v => bracket_mem_weight_space (fun i j s t => by omega) m) _ (by
    rw [ad_mul_vec_eq_neg_swap]; simpa using con_101 m)
  obtain ⟨h', h1, h2⟩ := exists_orthogonal_centralizing_remainder blo_104 i (h - M *ᵥ ad L K a *ᵥ h)
  have e : ∀ w ∈ I, ad L K h' *ᵥ w = ad L K (h - M *ᵥ ad L K a *ᵥ h) *ᵥ w := fun w t => by
    rw [eq_comm, ← sub_eq_zero, ← sub_mulVec, ← ad_sub_1, (h2 w t).2]
  obtain ⟨l, g⟩ := eventually_eigenspace_eq_bot (ad L K h).mulVecLin
  have k := lift (L := L) (h := h') (fun k => BoundedCentralizerWitness L h (k ≤ ·) ⊓ I) (l := l) (fun k t => inf_le_left.trans
    (iSup₂_le fun j s => (g j (by omega)).le)) fun k v t => ⟨by
      rw [e v t.2, ad_sub_1, sub_mulVec, sub_right_comm]
      exact sub_mem (con_101 t.1) (bracket_mem_weight_space (fun i j s t => by omega) u t.1), sub_mem (i _ v t.2) (I.smul_mem _ t.2)⟩
  refine ⟨h', h1, Submodule.eq_top_iff'.2 fun v => sub_mem_of_ad_mem.2 ?_, (e a map_tensor_action_1).trans (ad_mul_vec_eq_zero_symm (dot_product_singleton_words h).1), k⟩
  obtain ⟨w, tez_100, twm_100⟩ := exists_orthogonal_centralizing_remainder blo_104 i v
  rw [← sub_add_cancel v w]
  exact add_mem (mem_centralizer_of_ad_zero trivial (ad_mul_vec_eq_zero_symm (twm_100 h' h1).2)) (centralizer_witness_mono (fun _ _ => trivial) (k (-l) ⟨constant_of_local_ad_invariance _ (fun j _ x s =>
    (le_or_gt (-l : ℤ) j).elim (fun t => mem_weight_space_of_eigenvector t s) fun t => (g j (by omega)).le.trans bot_le (End.mem_eigenspace_iff.2 s))
    (mem_centralizer_witness_univ f w), tez_100⟩))
omit blo_104
theorem minimal_polynomial_prime_condition_holds : minimal_polynomial_prime_condition_1 := by
  rintro n L K _ _ _ I ⟨J, blo_104⟩ hI h_arg_3013 lt a map_tensor_action_1 s - sp homogeneous_relation_matrix
  have i := span_eq_top_iff_idempotent_decomposition.1 hI.prop.2
  have d := ideal_tuple_of_separable_minpoly sp
  have valuation_eq_uniformizer_pow_2 := exists_orthogonal_remainder blo_104 i d lt.le map_tensor_action_1 homogeneous_relation_matrix (s a map_tensor_action_1)
  have ta : ∀ t ∈ relation_witness_compatible L I a, ad L K a *ᵥ t = 0 := fun s m => ad_mul_vec_eq_zero_symm (adjoint_kernel_of_mem_adjoin blo_104 m.2 (ad_mul_vec_self_1 a))
  have evr_100 : ∀ x ∈ h_arg_3013 ⊔ relation_witness_compatible L I a, ∀ y ∈ h_arg_3013 ⊔ relation_witness_compatible L I a, ad L K x *ᵥ y ∈ h_arg_3013 := fun x e' y f' => by
    obtain ⟨x, e, t, g, rfl⟩ := Submodule.mem_sup.1 e'
    obtain ⟨y, f, u, k, rfl⟩ := Submodule.mem_sup.1 f'
    rw [ad_add_3, add_mulVec, mulVec_add, mulVec_add, adjoint_kernel_of_mem_adjoin blo_104 g.2 (ta u k), add_zero, ad_mul_vec_eq_neg_swap x u]
    exact add_mem (add_mem (s x e y f) (neg_mem (trace_span_of_paired_scalars k.2 (s a map_tensor_action_1) x e))) (trace_span_of_paired_scalars g.2 (s a map_tensor_action_1) y f)
  have l1 : h_arg_3013 ≤ h_arg_3013 ⊔ relation_witness_compatible L I a := le_sup_left
  have exists_square_decomposition_of_quartic : relation_witness_compatible L I a ≤ h_arg_3013 ⊔ relation_witness_compatible L I a := le_sup_right
  have exi_119 : h_arg_3013 ⊔ relation_witness_compatible L I a ≤ I := sup_le lt.le inf_le_left
  have exists_affine_fourth_power_repr : h_arg_3013 ⊔ relation_witness_compatible L I a = h_arg_3013 ⊔ Submodule.span K (exists_maximal_ideal_of_valuation L I a) := congrArg _ (Submodule.span_eq (relation_witness_compatible L I a)).symm
  generalize h_arg_3013 ⊔ relation_witness_compatible L I a = H at valuation_eq_uniformizer_pow_2 evr_100 l1 exists_square_decomposition_of_quartic exi_119 exists_affine_fourth_power_repr
  have blm_100 := fun x e y f => l1 (evr_100 x e y f)
  obtain ⟨o, def_101, ist_100⟩ := exists_involutive_orthogonal_complement (K := K) blo_104
  replace def_101 : ∀ V z, z ∈ o V ↔ ∀ x ∈ V, coordinate_bilinear_form L x z = 0 := def_101
  have galois_valuation_estimate : ∀ w, (∀ x ∈ H, ad L K w *ᵥ x ∈ H) → ∀ x ∈ H ⊓ o H, ad L K w *ᵥ x ∈ H ⊓ o H := fun w e x f =>
    ⟨e x f.1, (def_101 _ _).2 fun y g => neg_eq_zero.1 ((weighted_pullback_transpose w y x).symm.trans ((def_101 _ x).1 f.2 _ (e y g)))⟩
  obtain ⟨M, m1, dot_product_singleton_words⟩ := d.weighted_monomial_mem
  have mul_height_le_exp_of_log_height := fun x e => trace_span_of_paired_scalars m1 (blm_100 a (l1 map_tensor_action_1)) x e
  have bifiltration_and_deriv_compatibility_of_over := fun x e => trace_span_of_paired_scalars m1 (galois_valuation_estimate a (blm_100 a (l1 map_tensor_action_1))) x e
  have nz : ∀ w, (∀ x ∈ H, ad L K w *ᵥ x ∈ H) → ad L K a *ᵥ w = 0 → ∀ x ∈ H ⊓ o H ⊓ LinearMap.ker (matrix_reindex_condition L a),
      ad L K w *ᵥ x ∈ H ⊓ o H ⊓ LinearMap.ker (matrix_reindex_condition L a) := fun w e f x g => ⟨galois_valuation_estimate w e x g.1, show ad L K a *ᵥ ad L K w *ᵥ x = 0 by
    rw [exists_section_derivative_matrix, f, show ad L K a *ᵥ x = 0 from g.2, ad_zero_2, zero_mulVec, mulVec_zero, add_zero]⟩
  obtain ⟨h₀, h1, h2, h3⟩ := invariant_subspace_reduction blo_104 (V := H ⊓ o H) (fun x e => galois_valuation_estimate x (blm_100 x e.1)) fun z e => ad_nilpotent_of_orthogonal blo_104 (blm_100 z e.1) fun w f => by
    have localize_at_element : ad L K a *ᵥ w ∈ H := by rw [ad_mul_vec_eq_neg_swap]; exact neg_mem (f a (l1 map_tensor_action_1))
    have z0 := sub_mem e (bifiltration_and_deriv_compatibility_of_over _ (galois_valuation_estimate a (blm_100 a (l1 map_tensor_action_1)) z e))
    have := minimal_engel_le_of_mem (V := H ⊓ o H ⊓ LinearMap.ker (matrix_reindex_condition L a)) (fun x g => nz x (blm_100 x g.1.1) g.2) (fun x g => by
      obtain ⟨t, t1, t2, matrix_submodule_bound_combined⟩ := valuation_eq_uniformizer_pow_2 x g.1.1 g.2
      rwa [eq_zero_of_pairing_vanishes_3 blo_104 i d t1 fun u k => by simpa [coordinate_bilinear_form_comm t, (def_101 _ x).1 g.1.2 u (exists_square_decomposition_of_quartic k)] using matrix_submodule_bound_combined u (exists_square_decomposition_of_quartic k), sub_zero] at t2)
      (nz _ (fun x g => by rw [ad_sub_1, sub_mulVec]; exact sub_mem (f x g) (blm_100 _ (mul_height_le_exp_of_log_height _ localize_at_element) x g)) (dot_product_singleton_words w).1) ⟨z0, (dot_product_singleton_words z).1⟩
    rw [map_sub (coordinate_bilinear_form L), LinearMap.sub_apply, (def_101 _ _).1 z0.2 _ (mul_height_le_exp_of_log_height _ localize_at_element), sub_zero, map_sub, (dot_product_singleton_words z).2, sub_eq_add_neg, ← weighted_pullback_transpose,
      (def_101 _ _).1 (bifiltration_and_deriv_compatibility_of_over z e).2 _ localize_at_element, add_zero] at this
    exact this
  obtain ⟨h, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := ad_square_zero_iff_ad_zero blo_104 i d (lt.le map_tensor_action_1) h1 (h3 a (galois_valuation_estimate a (blm_100 a (l1 map_tensor_action_1))))
  have hg : ∀ x ∈ H, x ∈ BoundedCentralizerWitness L h (0 ≤ ·) := fun x e => level_subgroup_of_matrix_and_polynomial 0 ⟨h3 x (galois_valuation_estimate x (blm_100 x e)), exi_119 e⟩
  have weierstrass_invariants_and_torsion_mem : ∀ x ∈ H ⊓ o H, x ∈ BoundedCentralizerWitness L h (· > 0) := fun x e => level_subgroup_of_matrix_and_polynomial 1 ⟨h2 e, exi_119 e.1⟩
  obtain ⟨π, p1, p2, projection_eq_of_bracket_eq_zero⟩ := orthogonal_projection_compatibility L h
  have transpose_mul_form_eq_form_mul := fun x e => p2 x (hg x e)
  have closed_pair_orbit_bound : ∀ x ∈ H, π *ᵥ x ∈ BoundedCentralizerWitness L h (0 ≤ ·) := fun x e => mem_centralizer_of_ad_zero le_rfl (transpose_mul_form_eq_form_mul x e).1
  have exists_rational_intertwiner_of_weight_vanishing : ∀ t ∈ relation_witness_compatible L I a, ad L K h *ᵥ t = 0 := fun t e => ad_mul_vec_eq_zero_symm (adjoint_kernel_of_mem_adjoin blo_104 e.2 (ad_mul_vec_eq_zero_symm lift_compatibility_of_intertwining))
  refine ⟨h, H.map π.mulVecLin, ⟨g1, g2, ?_, fun e => lt.not_ge fun x f => (ist_100 h_arg_3013).le ((def_101 _ x).2 fun z g => ?_), ?_⟩,
    ⟨fun x e => Submodule.mem_sup.2 ⟨_, ⟨x, l1 e, rfl⟩, _, (transpose_mul_form_eq_form_mul x (l1 e)).2, add_sub_cancel _ _⟩, ?_⟩, ?_, sp,
    fun b => ⟨fun e => ⟨⟨b, exists_square_decomposition_of_quartic e, projection_eq_of_bracket_eq_zero b b (exists_rational_intertwiner_of_weight_vanishing b e) (by rw [sub_self]; exact zero_mem _)⟩, ta b e⟩, ?_⟩,
    fun t e => mem_subspace_of_adjoin_adjoint blo_104 (d.reindex_bounded_family e.2) fun u f g => Submodule.subset_span ⟨⟨mem_ideal_of_ad_mem_adjoin blo_104 i e.1 f, mem_adjoin_singleton_trans e.2 f⟩, g⟩⟩
  · rintro _ ⟨x, e, rfl⟩
    exact ⟨trace_span_of_paired_scalars p1 (i h) x (exi_119 e), End.mem_eigenspace_iff.2 ((transpose_mul_form_eq_form_mul x e).1.trans (by simp))⟩
  · have ih : ∀ y ∈ I, y ∈ H := fun y k₀ => by
      obtain ⟨y, k, rfl⟩ := e.ge k₀
      obtain ⟨w, k', t⟩ := e.ge (exi_119 k)
      rwa [mulVecLin_apply, projection_eq_of_bracket_eq_zero y y (by rw [← t]; exact (transpose_mul_form_eq_form_mul w k').1) (by rw [sub_self]; exact zero_mem _)]
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := exists_orthogonal_centralizing_remainder blo_104 i z
    obtain rfl := eq_zero_of_ad_annihilates blo_104 i u1 fun y k => ad_mul_vec_eq_zero_symm (coordinate_form_nondegenerate blo_104 i _ (i y u u1) fun w t => by
      have := (mem_subfield_of_algebraic_sequence _ (i y w t)).1
      rwa [map_sub, LinearMap.sub_apply, coordinate_bilinear_form_comm, (def_101 _ z).1 g _ (evr_100 y (ih y k) w (ih w t)), zero_sub, ← weighted_pullback_transpose] at this)
    simpa using (mem_subfield_of_algebraic_sequence x f).1
  · rintro _ ⟨x, e, rfl⟩ _ ⟨y, f, rfl⟩
    refine ⟨_, blm_100 x e y f, projection_eq_of_bracket_eq_zero _ (ad L K (π *ᵥ x) *ᵥ π *ᵥ y) (by
      rw [exists_section_derivative_matrix, (transpose_mul_form_eq_form_mul x e).1, (transpose_mul_form_eq_form_mul y f).1, ad_zero_2, zero_mulVec, mulVec_zero, add_zero]) ?_⟩
    rw [← sub_add_sub_cancel _ (ad L K (π *ᵥ x) *ᵥ y), ← sub_mulVec, ← ad_sub_1, ← mulVec_sub]
    exact add_mem (bracket_mem_weight_space (fun i j s t => by omega) (transpose_mul_form_eq_form_mul x e).2 (hg y f)) (bracket_mem_weight_space (fun i j s t => by omega) (closed_pair_orbit_bound x e) (transpose_mul_form_eq_form_mul y f).2)
  · rintro _ ⟨x, e, rfl⟩
    exact Submodule.mem_sup.2 ⟨x, exists_affine_fourth_power_repr.le e, _, neg_mem (transpose_mul_form_eq_form_mul x e).2, by rw [neg_sub, add_sub_cancel]; rfl⟩
  · rintro _ ⟨x, e, rfl⟩ f
    refine projection_eq_of_bracket_eq_zero x 0 (mulVec_zero _) (by
      rw [sub_zero]
      refine weierstrass_invariants_and_torsion_mem x ⟨e, (def_101 _ x).2 fun y g => ?_⟩
      rw [← sub_add_cancel x (π *ᵥ x), map_add, pairing_eq_zero_of_weight_gap (fun i j s t => by omega) (hg y g) (transpose_mul_form_eq_form_mul x e).2, ← sub_add_cancel y (π *ᵥ y),
        map_add, LinearMap.add_apply, pairing_eq_zero_of_weight_gap (fun i j s t => by omega) (transpose_mul_form_eq_form_mul y g).2 (closed_pair_orbit_bound x e), zero_add, zero_add, coordinate_bilinear_form_comm]
      exact f _ ⟨y, g, rfl⟩)
  · rintro ⟨⟨x, e, rfl⟩, f : ad L K a *ᵥ π *ᵥ x = 0⟩
    have x0 := sub_mem e (mul_height_le_exp_of_log_height _ (blm_100 a (l1 map_tensor_action_1) x e))
    obtain ⟨t, t1, -, matrix_submodule_bound_combined⟩ := valuation_eq_uniformizer_pow_2 _ x0 (dot_product_singleton_words x).1
    have integral_projection_criterion := fun v => bracket_mem_weight_space (r := (· > 0)) (q := (· > 0)) (y := v) (fun i j s t => by omega) (hg a (l1 map_tensor_action_1))
    have := trace_span_of_paired_scalars m1 integral_projection_criterion _ (integral_projection_criterion _ (transpose_mul_form_eq_form_mul x e).2)
    rw [mulVec_sub (ad L K a), f, sub_zero] at this
    rwa [mulVecLin_apply, projection_eq_of_bracket_eq_zero x t (exists_rational_intertwiner_of_weight_vanishing t t1) (by
      rw [← sub_add_cancel (x - t) (M *ᵥ ad L K a *ᵥ x), sub_right_comm]
      exact add_mem (weierstrass_invariants_and_torsion_mem _ ⟨sub_mem x0 (exists_square_decomposition_of_quartic t1), (def_101 _ _).2 matrix_submodule_bound_combined⟩) this)]

theorem indexed_polynomial_row_prime_matrix_condition : indexed_polynomial_row.prime_matrix_condition_12 := by
  rintro n L K _ _ _ I ⟨J, blo_104⟩ - h_arg_3013 a map_tensor_action_1 h V ⟨⟨-, -, v1, -, s⟩, ⟨le, -⟩, nd, sp, tor, -⟩ b m'
  obtain ⟨b, m, u, u1, rfl⟩ := Submodule.mem_sup.1 (le m')
  have s0 : con_103 L (b + u) b := congruent_of_difference_mem_positive_part (mem_weight_space_of_eigenvector le_rfl (End.mem_eigenspace_iff.1 (v1 m).2)) (by rwa [add_sub_cancel_left])
  have measure_estimate_of_continuous_graph := s a ((tor a).1 ⟨map_tensor_action_1, Algebra.self_mem_adjoin_singleton K _⟩).1
  obtain ⟨t, t1, t2, matrix_submodule_bound_combined⟩ := derivation_frame_base_change blo_104 (ideal_tuple_of_separable_minpoly sp)
  obtain ⟨c, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_ad_jordan_decomposition_1 blo_104 b
  obtain ⟨t', r1, r2, add_le_mul_add_div⟩ := derivation_frame_base_change blo_104 c2
  have commuting_span_involution_bound := trace_span_of_paired_scalars c1 (s b m)
  have valuation_det_le_of_span := adjoint_kernel_of_mem_adjoin blo_104 c1 (ad_mul_vec_self_1 b)
  have c0 := adjoint_kernel_of_mem_adjoin blo_104 r1 (ad_mul_vec_self_1 c)
  obtain ⟨w, tez_100, twm_100⟩ := exists_approx_of_decomposition_invariant s nd commuting_span_involution_bound
  have padic_value_prime_zpow : IsNilpotent (ad L K (c - w)) := ad_nilpotent_of_orthogonal blo_104 (N := V) (fun x e => by rw [(twm_100 x e).2]; exact zero_mem _) fun z e => by
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := exists_approx_of_decomposition_invariant s nd e
    have := bilinear_form_eq_zero_of_commuting_nilpotent (x := z - y) (by rw [mulVec_sub, (y2 b m).2, ad_mul_vec_eq_zero_symm (adjoint_kernel_of_mem_adjoin blo_104 c1 (ad_mul_vec_eq_zero_symm (y2 b m).2)), sub_self]) curve_point_vanishing_of_fiber_hypotheses
    rw [map_sub, (y2 b m).1, zero_sub, neg_eq_zero] at this
    show coordinate_bilinear_form L z (c - w) = 0
    rw [← sub_add_cancel z y, map_add, LinearMap.add_apply, coordinate_bilinear_form_comm y, (twm_100 y mixed_anticommutator_eq_scaled_delta).1, map_sub, this, (y2 w tez_100).1, sub_self, add_zero]
  obtain ⟨o, def_101, ist_100⟩ := exists_involutive_orthogonal_complement (K := K) blo_104
  replace def_101 : ∀ V z, z ∈ o V ↔ ∀ x ∈ V, coordinate_bilinear_form L x z = 0 := def_101
  obtain ⟨π, -, p2, -⟩ := orthogonal_projection_compatibility L t'
  obtain ⟨x, ⟨x1, deformed_anticommutator⟩, y, ⟨-, y2⟩, rfl⟩ := Submodule.mem_sup.1 ((ist_100 (V ⊓ BoundedCentralizerWitness L t (0 ≤ ·) ⊔ V ⊓ BoundedCentralizerWitness L t' (· > 0))).le ((def_101 _ w).2
    fun z e => by
      obtain ⟨v, f, g⟩ := exists_orthogonal_projection_1 V nd z
      replace g : ∀ x ∈ V, coordinate_bilinear_form L z x = coordinate_bilinear_form L v x := fun x k => by rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]; exact g x k
      have k := fun x k k' => (g x k).symm.trans ((coordinate_bilinear_form_comm z x).trans ((def_101 _ z).1 e x k'))
      have n1 := is_nilpotent_ad_of_positive_weight (coordinate_eq_zero_of_single_mem_span t2 nd (trace_span_of_paired_scalars t1 measure_estimate_of_continuous_graph) f fun x i j => k x i (Submodule.mem_sup_left ⟨i, centralizer_witness_mono (fun i j => by omega) j⟩))
      obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := p2 v (coordinate_eq_zero_of_single_mem_span r2 nd (trace_span_of_paired_scalars r1 commuting_span_involution_bound) f fun x i j =>
        k x i (Submodule.mem_sup_right ⟨i, centralizer_witness_mono (fun i j => by omega) j⟩))
      have := (twm_100 v f).1
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
      rw [g w tez_100, coordinate_bilinear_form_comm, ← this, ← sub_add_cancel v (π *ᵥ v), map_add, pairing_eq_zero_of_weight_gap (p := (· = 0)) (fun i j s t => by omega) (mem_centralizer_of_ad_zero rfl c0) definable_formula_exists_arrays,
        bilinear_form_eq_zero_of_commuting_nilpotent (add_le_mul_add_div _ bracket_quadratic_form_le) (nilpotent_iff_charpoly_eq_pow.2 ((congruent_of_difference_mem_positive_part (mem_centralizer_of_ad_zero le_rfl bracket_quadratic_form_le) definable_formula_exists_arrays).ad.symm.trans (nilpotent_iff_charpoly_eq_pow.1 n1))), add_zero]))
  obtain ⟨π, p1, p2, -⟩ := orthogonal_projection_compatibility L t
  exact ⟨π *ᵥ x, (tor _).2 ⟨trace_span_of_paired_scalars p1 (trace_span_of_paired_scalars t1 measure_estimate_of_continuous_graph) x x1, matrix_submodule_bound_combined _ (p2 x deformed_anticommutator).1⟩, s0.trans ((congruent_of_commuting_nilpotent_difference blo_104 valuation_det_le_of_span curve_point_vanishing_of_fiber_hypotheses).trans
    ((congruent_of_difference_mem_positive_part (y := c - y) (mem_centralizer_of_ad_zero le_rfl c0) (by rw [sub_sub_cancel_left]; exact neg_mem y2)).symm.trans ((congruent_of_commuting_nilpotent_difference blo_104 (ad_mul_vec_eq_zero_symm (by
      rw [← sub_add_cancel (c - y) x, ad_add_3, add_mulVec, ad_mul_vec_self_1, sub_sub, add_comm y, (twm_100 x x1).2, add_zero]))
      (by rwa [sub_sub, add_comm y])).trans (congruent_of_difference_mem_positive_part (mem_centralizer_of_ad_zero le_rfl (p2 x deformed_anticommutator).1) (p2 x deformed_anticommutator).2))))⟩

end finite_scale_index.LT.A.K
