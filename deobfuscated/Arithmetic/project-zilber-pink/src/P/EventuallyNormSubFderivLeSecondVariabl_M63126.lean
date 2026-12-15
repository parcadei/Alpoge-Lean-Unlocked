import P.MatrixReductionOfAuxiliaryBounds_M17392
import P.ExistsEmbeddingTranscendentalImage_M45664
import P.ExistsBoundedConjugateFields_M18517

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.R
open Matrix Module finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.E finite_scale_index.E.ArithmeticCoordinates_2 SiegelGeometry.scalar_extension_condition_1
open Top (CommonFormallyEtaleHypersurfaceChart hypersurface_root_condition)
variable {D D' D'' : IsHypersurfacePresentation} {U V W Z : RootCorootAxioms D.n} {x y : complex_coordinate_condition D.n ℝ} {N N' : ℕ} {t : complex_coordinate_condition D.n ℤ}

theorem eventually_norm_sub_fderiv_le_second_variable {ι : Type} {s : Set ι} (h : s.Finite) {P : ι → ℕ → Prop} (k : ∀ a ∈ s, ∃ c, P a c) : ∃ c, ∀ a ∈ s, ∃ c' ≤ c, P a c' := by
  choose! f hf using k
  exact (h.image f).bddAbove.imp fun c b a u => ⟨_, b ⟨a, u, rfl⟩, hf a u⟩
theorem integer_vector_cast_nsmul (a : complex_coordinate_condition D.n ℤ) : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N • a) = (N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a := funext fun i => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
theorem det_den_mul_1 (h : D.subalgebra_compatibility U N) (p : 0 < N') : D.subalgebra_compatibility U (N' * N) := ⟨Nat.mul_pos p h.1, fun a => (h.2 a).elim fun b u =>
  ⟨N' • b, integer_vector_cast_nsmul b ▸ U.smul_mem _ u.1, fun x v => by
    rw [integer_vector_cast_nsmul, Nat.cast_mul, mul_smul, ← smul_sub, smul_dotProduct, u.2 x v, smul_zero]⟩⟩
theorem subalgebra_compatibility_sup_1 (h : D.subalgebra_compatibility U N) (h' : D.subalgebra_compatibility V N) (d : D.aev_100 U = U) (c : V ≤ D.exists_common_valuation_denominator U) : D.subalgebra_compatibility (U ⊔ V) N := ⟨h.1, fun a => by
  obtain ⟨b, evr_100, blm_100⟩ := h.2 a
  obtain ⟨b', c1, c2⟩ := h'.2 a
  have o : ∀ u ∈ U, ∀ v ∈ V, u ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ v = 0 := fun u p v q => Rat.cast_eq_zero.1 ((local_approximation_bound.real_cast_bilinear_form u v).symm.trans
    (MatrixNorm_1.killing_pairing_vanishes_on_residues d _ (rational_cast_mem_real_span p) _ (rational_cast_mem_real_span (c q))))
  have e : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (b + b') = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b' := funext fun _ => Int.cast_add _ _
  refine ⟨b + b', e ▸ Submodule.add_mem_sup evr_100 c1, fun x m => ?_⟩
  obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 m
  have := scaled_pairing_comm (L := D.L) u (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b')
  simp only [e, sub_dotProduct, add_dotProduct, mulVec_add, dotProduct_add] at blm_100 c2 ⊢
  linarith [blm_100 u p, c2 v q, o _ evr_100 v q, o u p _ c1]⟩
theorem ad_kernel_stable_under_action {ω : transform_compatible D.n ℚ} (h : ω ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ) {a z : complex_coordinate_condition D.n ℚ} (u : ad D.L ℚ a *ᵥ z = 0) : ad D.L ℚ a *ᵥ ω *ᵥ z = 0 := by
  rw [mulVec_mulVec, ← chain_matrix_conditions_iff_descends.1 h, ← mulVec_mulVec, u, mulVec_zero]
theorem central_specialization_eq_zero (h : U ≤ D.exists_common_valuation_denominator V) : map_aeval_eq_zero_of_ker_le D U ≤ D.exists_common_valuation_denominator V := chart_bound_le_of_column_choice.2 fun _ u _ v => mem_matrix_centralizer_iff.2 fun b w => ad_kernel_stable_under_action u (mem_matrix_centralizer_iff.1 (h v) b w)
theorem ad_vanishes_on_chart : D.exists_common_valuation_denominator (map_aeval_eq_zero_of_ker_le D U) = D.exists_common_valuation_denominator U := le_antisymm (derivation_space_le (le_linearized_chart.trans (derivation_space_le le_rfl))) (derivation_space_le (central_specialization_eq_zero (derivation_space_le le_rfl)))
theorem denominator_at_bot : transcendental_div_of_algebraic_independent D U ⊥ = D.exists_common_valuation_denominator U := rfl
theorem centralizer_le_chart_inf (f : CommonFormallyEtaleHypersurfaceChart D W) (o : D.lie_subspace_compatible W x) (o' : D.lie_subspace_compatible Z x) {A : Set (complex_coordinate_condition D.n ℚ)} (l : A ⊆ W)
    (z : ∀ v, v ∈ Z ↔ ∀ a ∈ A, ad D.L ℚ a *ᵥ v = 0) : Z ≤ map_aeval_eq_zero_of_ker_le D (Z ⊓ W) := fun v m => by
  have c : ∀ ω ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ, ∀ v ∈ Z, ω *ᵥ v ∈ Z := fun ω u v m => (z _).2 fun a k => ad_kernel_stable_under_action u ((z v).1 m a k)
  obtain ⟨v', v1, v2⟩ := exists_orthogonal_projection_1 _ (fun _ => local_approximation_bound.eq_zero_of_residue_pairings (lie_compatible_chart (lie_subspace_compatible_inf o' o))) v
  have v3 : v - v' ∈ Z := sub_mem m ((chart_bound_le_of_column_choice (U := Z ⊓ W)).2 (fun ω u a k => c ω u a k.1) v1)
  refine sub_eq_zero.1 (local_approximation_bound.eq_zero_of_residue_pairings (MatrixNorm_1.normalizer_eq_top_iff_1 o.1) trivial fun b k => (toBilin'_apply' _ _ _).symm.trans ((f.2.trans
    ((Submodule.span_le (p := LinearMap.ker (toBilin' (scaled_mul_mem_filtration D.L ℚ) (v - v')))).2 ?_)) k)) ▸ v1
  rintro _ ⟨ω, u, b, k, rfl⟩
  replace u := chain_matrix_conditions_iff_descends.2 u
  obtain ⟨r, r1, r2⟩ := exists_orthogonal_projection_1 W (fun _ => local_approximation_bound.eq_zero_of_residue_pairings o) (ω *ᵥ (v - v'))
  simp only [sub_dotProduct _ r, sub_eq_zero] at r2
  obtain rfl : r = 0 := local_approximation_bound.eq_zero_of_residue_pairings (lie_subspace_compatible_inf o' o) ⟨(z r).2 fun a m => local_approximation_bound.eq_zero_of_residue_pairings o (o.2.1 a (l m) r r1) fun d n => by
    rw [ad_skew_adjoint, ← r2 _ (o.2.1 a (l m) d n), ← ad_skew_adjoint, (z _).1 (c ω u _ v3) a m, zero_dotProduct], r1⟩ fun d n => by
      rw [← r2 d n.2, mul_vec_pairing_self_adjoint u, v2 _ (mul_vec_mem_linearized_chart u d (le_linearized_chart n))]
  exact (toBilin'_apply' _ _ _).trans ((mul_vec_pairing_self_adjoint u _ _).symm.trans ((r2 b k).trans (zero_dotProduct _)))
theorem scaled_expansion_ad_relation (d : D.aev_100 U = U) (l : U ≤ D.subobject_of_weighted_submodule y) (hy : y ∈ D.X) (o : D.lie_subspace_compatible (D.exists_common_valuation_denominator U) x) (w : x - y ∈ derivation_residue_set (D.exists_common_valuation_denominator U))
    (p : fib_100.ComplexVectorPairData D (D.exists_common_valuation_denominator U) t x) (g : ∀ a ∈ scaled_matrix_product_expansion D U t, ∀ b, ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0) : U ≤ D.subobject_of_weighted_submodule x := by
  have m := small_range_sequence_of_det o.1
  have n := fun a u => mem_centralizer_bot_iff.1 (transform_subobject_le_lie (small_range_sequence_of_admissible o) (x := a) u)
  have k : ∀ u ∈ U, ∃ c ∈ scaled_matrix_product_expansion D U t, u - c ∈ D.subobject_of_weighted_submodule x := fun u v => by
    obtain ⟨a, a1, c, c1, rfl⟩ := Submodule.mem_sup.1 (transform_subobject_le_lie (V := D.subobject_of_weighted_submodule x ⊔ D.exists_common_valuation_denominator U) ⟨hy, fun a u b w => by
      obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 u
      obtain ⟨b, q, b', q', rfl⟩ := Submodule.mem_sup.1 w
      rw [ad_add_3, add_mulVec, mulVec_add, mulVec_add, ad_mul_vec_eq_neg_swap a' b, add_assoc]
      exact Submodule.add_mem_sup (m.2.1 a p b q) (add_mem (n a p b' q') (add_mem (neg_mem (n b q a' p')) (o.2.1 a' p' b' q'))),
      sub_sub_cancel x y ▸ derivation_residue_sup.ge (sub_mem (Submodule.mem_sup_left m.2.2) (Submodule.mem_sup_right w))⟩ (l v))
    refine ⟨c, ⟨c1, (ad_mul_vec_eq_neg_swap _ _).trans (neg_eq_zero.2 ?_)⟩, by rwa [add_sub_cancel_right]⟩
    have := mem_matrix_centralizer_iff.1 p.1 _ v
    rwa [ad_add_3, add_mulVec, mem_matrix_centralizer_iff.1 ((descends_to_subfield.mem_iff_centralizes o.1).2 (InvariantSubmodule.exists_bounded_annihilating_polynomials p)) a a1, zero_add] at this
  refine d.ge.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨u, v, u', v', rfl⟩
  obtain ⟨c, c1, c2⟩ := k u v
  obtain ⟨c', curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := k u' v'
  have := m.2.1 _ c2 _ integer_ring_criterion_of_saturation
  rwa [ad_sub_1, sub_mulVec, mulVec_sub, mulVec_sub, mem_matrix_centralizer_iff.1 curve_point_vanishing_of_fiber_hypotheses.1 u v, ad_mul_vec_eq_neg_swap c u', mem_matrix_centralizer_iff.1 c1.1 u' v', g c c1 c' curve_point_vanishing_of_fiber_hypotheses.2, neg_zero,
    sub_zero, sub_zero, sub_zero] at this
theorem adjoint_mul_vec_eq_zero (h : x ∈ D.X) {X : ℕ} (s : finite_index_span_condition W X) (k : ∀ a ∈ W, centralizes_rational_vector D x a) : ∃ t : complex_coordinate_condition D.n ℤ, (∀ i, |t i| ≤ (D.n * (D.n * X) : ℕ)) ∧
    prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t ∈ W ∧ ∀ a ∈ W, ad D.L ℚ a *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = 0 → ∀ b, ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := by
  obtain ⟨b, evr_100, blm_100, def_100⟩ := exists_linearIndependent ℚ {x ∈ W | ∃ a, x = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∧ ∀ i, |a i| ≤ X}
  haveI := def_100.finite
  haveI := Fintype.ofFinite b
  obtain ⟨c, c1, c2⟩ := gen h (s := ((↑) : b → _)) ((congrArg _ Subtype.range_coe).trans (blm_100.trans (le_antisymm
    (Submodule.span_le.2 fun _ => And.left) s))) k
  choose a a1 a2 using fun v : b => (evr_100 v.2).2
  refine ⟨∑ v, (c v : ℤ) • a v, fun i => ?_, c2 _ (funext fun i => by simp [a1, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero])⟩
  rw [Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((D.n * X : ℕ) : ℤ) fun v _ => ?_).trans ?_)
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (Int.ofNat_le.2 (c1 v)) (a2 v i) (abs_nonneg _) (Nat.cast_nonneg _)
  · rw [nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ (def_100.fintype_card_le_finrank.trans_eq (by simp))
theorem exists_uniform_valuation_exponent_2 (separating_coordinates_smul : unlikely_intersection_height_bound) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (cont_diff_at_smul_fderiv_apply : stabilizer_lift_compatibility) (p0 : graded_fraction_polynomial_condition) (t1 : adjoint_mem_and_neg_eigenvalue) (D : IsHypersurfacePresentation) (P : matrix_transformation_group D.n) {c : ℝ} (hc : 0 < c) :
    ∃ k : ℕ, ∀ y U W (B : ℕ), 2 ≤ B → D.CompatibleValuationFamily P c y → y ∈ derivation_residue_set W → CommonFormallyEtaleHypersurfaceChart D W → U ≤ W → embedded_point_condition D U y → (∃ N ≤ B, D.subalgebra_compatibility (map_aeval_eq_zero_of_ker_le D U) N) →
      (∃ N ≤ B, D.subalgebra_compatibility W N) → ∃ t x, x ∈ D.analytic_sequence_of_auxiliary_hypotheses (D.exists_common_valuation_denominator U) y ∧ x ∈ derivation_residue_set W ∧ BoundedCentralizerWitness D x U t (B ^ k) ∧ |fib_100.killing_pairing_ne_zero D t t| ≤ (B ^ k : ℕ) := by
  obtain ⟨C, hC⟩ := InvariantSubmodule.exists_quadratic_lattice_bound separating_coordinates_smul P hc
  obtain ⟨a, cont_diff_at_smul_fderiv_apply⟩ := cont_diff_at_smul_fderiv_apply D
  obtain ⟨t₀, p0⟩ := p0 D
  obtain ⟨K, hK⟩ := descends_to_subfield.exists_quadratic_killing_pairing_bound D 1
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t₀ i))
  have s2 : ∀ {A V X}, finite_index_span_condition A X → finite_index_span_condition V X → finite_index_span_condition (D.exists_common_valuation_denominator A ⊓ V) (((X + 2) ^ a + X + 2) ^ a) := fun h h' => ((cont_diff_at_smul_fderiv_apply _ _ (bounded_integral_flat_relation.mono
    ((cont_diff_at_smul_fderiv_apply _ _ h).2 ⊥ bot_le).2 le_self_add)).2 _ (bounded_integral_flat_relation.mono h' le_add_self)).1
  obtain ⟨c₁, evr_100⟩ : Int_100 fun B => ((C * B ^ 2 + 2) ^ a + C * B ^ 2 + 2) ^ a := by pb
  obtain ⟨c₂, blm_100⟩ : Int_100 fun B => C * ((B ^ c₁ + 2) ^ a) ^ 2 * T + B ^ c₁ := by pb
  obtain ⟨c₃, def_100⟩ : Int_100 fun B => D.n * (D.n * ((B ^ c₂ + 2) ^ a + B ^ c₂ + 2) ^ a) := by pb
  obtain ⟨k, par_102⟩ : Int_100 fun B => K * (B ^ c₃) ^ 2 + B ^ c₃ + B := by pb
  refine ⟨k, fun y U W B b r m f l ex ⟨N, n1, power_growth_estimate_of_le_pow⟩ ⟨N', polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ => ?_⟩
  have def_101 := lie_compatible_of_small_range (U := W) ⟨r.1, f.1, m⟩
  have ist_100 := (count_le_succ_height_mul_pi D U y ex.1.1).2.2.2.1
  have matrix_criterion_of_valuation_reduction := lie_subspace_compatible_inf ist_100 def_101
  have sq : ∀ {N M : ℕ}, N ≤ M → C * N ^ 2 ≤ C * M ^ 2 := fun h => Nat.mul_le_mul_left C (Nat.pow_le_pow_left h 2)
  have mul_vec_eq_zero_of_det_ne_zero : finite_index_span_condition (D.exists_common_valuation_denominator U ⊓ W) (B ^ c₁) := bounded_integral_flat_relation.mono (ad_vanishes_on_chart (U := U) ▸ s2 (bounded_integral_flat_relation.mono (hC _ y N r (lie_compatible_chart ex.1.1) power_growth_estimate_of_le_pow).1 (sq n1))
    (bounded_integral_flat_relation.mono (hC _ y N' r def_101 eight_mul_sq_le_add_three_cube).1 (sq polynomial_bound_by_sixth_power))) (evr_100 B b)
  obtain ⟨M, m1, dot_product_singleton_words⟩ := (cont_diff_at_smul_fderiv_apply _ _ mul_vec_eq_zero_of_det_ne_zero).1 y matrix_criterion_of_valuation_reduction
  obtain ⟨-, v, v1, v2⟩ := hC _ y M r matrix_criterion_of_valuation_reduction dot_product_singleton_words
  obtain ⟨x, x1, deformed_anticommutator⟩ := t1 D t₀ _ y M v p0 matrix_criterion_of_valuation_reduction v1
  have determinant_product_equations_of_pos : finite_index_span_condition (.span ℚ {prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ t₀)}) (B ^ c₂) := Submodule.span_mono (Set.singleton_subset_iff.2
    ⟨Submodule.mem_span_singleton_self _, _, rfl, fun i => (descends_to_subfield.abs_dot_product_le_1 (v i) t₀ (s := (C * M ^ 2 : ℕ)) fun j => by
      exact_mod_cast v2 i j).trans (by
        rw [hT]; exact_mod_cast (Nat.mul_le_mul_right T (sq m1)).trans (le_self_add.trans (blm_100 B b)))⟩)
  have h1 : ∀ a ∈ D.exists_common_valuation_denominator (.span ℚ {prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ t₀)}) ⊓ (D.exists_common_valuation_denominator U ⊓ W), centralizes_rational_vector D x a := fun a u => deformed_anticommutator.2 a u.2 (descends_to_subfield.mem_line_stabilizer_iff_adjoint_zero.1 u.1)
  obtain ⟨t, g1, g2, lift_compatibility_of_intertwining⟩ := adjoint_mul_vec_eq_zero x1.1 (s2 determinant_product_equations_of_pos (bounded_integral_flat_relation.mono mul_vec_eq_zero_of_det_ne_zero (le_add_self.trans (blm_100 B b)))) h1
  replace g1 : ∀ i, |t i| ≤ (B ^ c₃ : ℕ) := fun i => (g1 i).trans (Int.ofNat_le.2 (def_100 B b))
  have cubic_parameter_bound : x ∈ D.analytic_sequence_of_auxiliary_hypotheses (D.exists_common_valuation_denominator U) y := ⟨x1.1, (derivation_residue_inf.le x1.2).1⟩
  have delta_le_initial_mul_pow_two : x ∈ derivation_residue_set W := sub_add_cancel x y ▸ add_mem (derivation_residue_inf.le x1.2).2 m
  have differential_criterion_of_chordal_bounds := MatrixNorm_1.mem_ad_kernel_of_centralizes (h1 _ g2)
  have al : ∀ {a b : complex_coordinate_condition D.n ℚ}, ad D.L ℚ a *ᵥ b = 0 → ad D.L ℚ b *ᵥ a = 0 := fun h => (ad_mul_vec_eq_neg_swap _ _).trans (neg_eq_zero.2 h)
  have level_subgroup_of_matrix_and_polynomial : scaled_matrix_product_expansion D U t ≤ D.exists_common_valuation_denominator (LinearMap.ker (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)).mulVecLin) := (centralizer_le_chart_inf f (lie_compatible_of_small_range ⟨x1.1, f.1, delta_le_initial_mul_pow_two⟩)
    (lie_subspace_compatible_inf (lie_subspace_compatibility_transfer ist_100 cubic_parameter_bound) (lie_compatible_of_small_range ⟨x1.1, MatrixNorm_1.ad_kernel_is_subalgebra _, differential_criterion_of_chordal_bounds⟩)) (A := insert (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) U) (Set.insert_subset g2.2.2 l) fun v =>
      ⟨fun u => Set.forall_mem_insert.2 ⟨u.2, mem_matrix_centralizer_iff.1 u.1⟩, fun k => ⟨mem_matrix_centralizer_iff.2 fun a m => k a (.inr m), k _ (.inl rfl)⟩⟩).trans
      (central_specialization_eq_zero fun a u => mem_matrix_centralizer_iff.2 fun d w => al
        (lift_compatibility_of_intertwining a ⟨descends_to_subfield.mem_line_stabilizer_iff_adjoint_zero.2 (al (lift_compatibility_of_intertwining _ ⟨descends_to_subfield.mem_line_stabilizer_iff_adjoint_zero.2 (ad_mul_vec_self_1 _), deformed_anticommutator.1⟩ (al (descends_to_subfield.mem_line_stabilizer_iff_adjoint_zero.1 g2.1)) a u.1.2)), u.1.1, u.2⟩ (al u.1.2) d w))
  have polynomial_bound_of_joint_filtration : fib_100.ComplexVectorPairData D (D.exists_common_valuation_denominator U) t x := ⟨g2.2.1, fun a u w => mem_centralizer_iff_ad_mul_vec_eq_zero.1 (rational_cast_mem_real_span (level_subgroup_of_matrix_and_polynomial ⟨u, al w⟩)) x differential_criterion_of_chordal_bounds⟩
  have determinant_bounds_of_local_subgroups : ∀ a ∈ scaled_matrix_product_expansion D U t, ∀ b, ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := fun a u d w => al (mem_matrix_centralizer_iff.1 (level_subgroup_of_matrix_and_polynomial u) d w)
  have continuous_polynomial_of_lie_reduction := (frame_kernel_comparison_one cubic_parameter_bound).eventually_common_zero_condition ex fun a _ u => (one_mulVec a).symm.trans u
  rw [mulVecLin_one, Submodule.map_id] at continuous_polynomial_of_lie_reduction
  have matrix_bound_of_auxiliary_estimates := hK (diagonal t) (B ^ c₃) fun i j => by
    rw [diagonal_apply]
    split_ifs
    exacts [g1 i, by positivity]
  rw [show diagonal t *ᵥ 1 = t from funext fun i => (mulVec_diagonal _ _ i).trans (mul_one _)] at matrix_bound_of_auxiliary_estimates
  exact ⟨t, x, cubic_parameter_bound, delta_le_initial_mul_pow_two, ⟨⟨continuous_polynomial_of_lie_reduction (scaled_expansion_ad_relation ((lie_normalizer_reduction_1 D U y).2 ex.1).2.1 ex.2.1 r.1 (lie_subspace_compatibility_transfer ist_100 cubic_parameter_bound) cubic_parameter_bound.2 polynomial_bound_of_joint_filtration determinant_bounds_of_local_subgroups), N, n1.trans
    (le_add_self.trans (par_102 B b)), power_growth_estimate_of_le_pow⟩, polynomial_bound_of_joint_filtration, fun i => (g1 i).trans (Int.ofNat_le.2 ((le_add_self.trans le_self_add).trans (par_102 B b))),
    determinant_bounds_of_local_subgroups⟩, matrix_bound_of_auxiliary_estimates.trans (Int.ofNat_le.2 ((le_self_add.trans le_self_add).trans (par_102 B b)))⟩
theorem homogenize_mul_2 {α : ThetaOrbitSeparation D D'} {β : ThetaOrbitSeparation D' D''} (h : D.Hom D' α) (h' : D'.Hom D'' β) : D.Hom D'' (β * α) :=
  ⟨fun a => by rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc, h'.1, mulVec_mulVec, Matrix.mul_assoc], fun y u =>
    show exists_positive_trace_ratio (β * α) *ᵥ y ∈ D''.X by rw [matrix_transform_mul_1, ← mulVec_mulVec]; exact h'.2 _ (h.2 y u)⟩
theorem matrix_mul_inv_and_inv_mul (γ : matrix_transformation_group D.n) (a : complex_coordinate_condition D.n ℚ) : inv_height_bound_iff_mul_mem γ⁻¹ *ᵥ inv_height_bound_iff_mul_mem γ *ᵥ a = a :=
  (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a) (lift_mul_inv_and_inv_mul γ).2).trans (one_mulVec a))
theorem modular_condition_map {γ : matrix_transformation_group D.n} (h : real_matrix_condition D.L D.y₀ γ) (s : hypersurface_root_condition D W) (o : D.Sub (W.map (inv_height_bound_iff_mul_mem γ).mulVecLin)) :
    hypersurface_root_condition D (W.map (inv_height_bound_iff_mul_mem γ).mulVecLin) := by
  refine ⟨⟨o, fun v _ => ?_⟩,
    (Submodule.equivMapOfInjective (inv_height_bound_iff_mul_mem γ).mulVecLin (Function.LeftInverse.injective (g := (inv_height_bound_iff_mul_mem γ⁻¹).mulVec) (matrix_mul_inv_and_inv_mul γ))
      W).finrank_eq ▸ s.2⟩
  rw [← matrix_mul_inv_and_inv_mul γ⁻¹ v, inv_inv, ← mulVecLin_apply, ← Submodule.mem_comap]
  refine Submodule.span_le.2 ?_ (s.1.2 trivial)
  rintro _ ⟨ω, u, a, m, rfl⟩
  refine Submodule.subset_span ⟨exists_congruent_lift_of_small_coordinates ℚ γ * ω * exists_congruent_lift_of_small_coordinates ℚ γ⁻¹, fun z => ?_, _, ⟨a, m, rfl⟩, ?_⟩
  · rw [← matrix_mul_inv_and_inv_mul γ⁻¹ z, inv_inv, show ad D.L ℚ (inv_height_bound_iff_mul_mem γ *ᵥ _) = _ from congruent_lift_transformation h _]
    have := u (inv_height_bound_iff_mul_mem γ⁻¹ *ᵥ z)
    have e := (lift_mul_inv_and_inv_mul (R := ℚ) γ).2
    generalize ad D.L ℚ _ = A at this
    linear_combination (norm := noncomm_ring) exists_congruent_lift_of_small_coordinates ℚ γ * (ω * e * A - A * e * ω + this) * exists_congruent_lift_of_small_coordinates ℚ γ⁻¹
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact congrArg (inv_height_bound_iff_mul_mem γ *ᵥ ω *ᵥ ·) (matrix_mul_inv_and_inv_mul γ a).symm
theorem arithmetic_point_action_1 {C : D.LevelIndexedCoordinateFamily} {k η} {γ : matrix_transformation_group D.n} (g : γ ∈ D.norm_kronecker_eq_mul 3) (u : y ∈ D.X) (v : arithmeticAction_1 γ y ∈ D.X) (h : C.arithmetic_point_condition k y η) :
    C.arithmetic_point_condition k (arithmeticAction_1 γ y) η := by
  obtain ⟨r, tendsto_inv_pow_at_top_zero, e⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y u _ v).2 ⟨γ, g, rfl⟩
  obtain ⟨h0, s, s0, h⟩ := h
  exact ⟨h0, s / r, div_ne_zero s0 tendsto_inv_pow_at_top_zero, fun i => by rw [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ tendsto_inv_pow_at_top_zero]; exact h i⟩

end finite_scale_index.indexed_polynomial_row.R
