import P.MemCoordinateSpaceIff_M67246

noncomputable section
namespace w_arith.UniformTestBounds
open has_bounded_polynomial_representation.V Polynomial IntermediateField IsLocalRing Module ValuedPolynomialExtensions_3

theorem affine_local_scheme_criterion (h : LiftedTestData) : residue_specialization_compatible := by
  intro K L _ _ _ _ _ _ W hW f hf
  classical
  have pair_eq_code_of_equality : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨-, -, -, h_le_294, h_arg_11635, h_arg_1039, -, -⟩ := h.closure K L W hW f hf
  obtain ⟨-, -, -, integral_base_eq, -, matrix_submodule_eq, -, -⟩ := h.closure K L ⊤ (fun _ => trivial) f⁻¹ (has_bounded_polynomial_representation.V.ValuationExtension_1.TranscendentalParameter.mk hf).exi_104.tr
  have h_mem_2559 : ∀ x ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring K) f⁻¹, ∃ q : K[X], polynomial_valuation_condition_at_pair f⁻¹ x q := fun x hx =>
    (matrix_submodule_eq x hx).imp fun _ hp => hp.1
  obtain ⟨-, -, β, p, i, hβ, hp, hunit, -⟩ := h.frame K L W hW f hf
  have hb := h.basic K L W hW
  have hfc : ∀ V ∈ exists_bounded_irreducible_cover W f, f ∈ V.V := fun V hV => hV.1
  have h_loc_10644 : ∀ V ∈ exists_bounded_irreducible_cover W f, Transcendental (ResidueField W) (V.dist_le_of_rare_residue_error f) := fun V hV =>
    ((hb.2.2.1 V).2.2.1 f).1 hV
  have h_mem_153 : ∀ m, ∀ x ∈ coordinate_pair_subspace W f m, x ∈ preserves_product_and_polynomial_of_approx W.toSubring f := fun m x hx => by
    refine (h_arg_11635 x).2 ⟨(h_le_294 x).2 fun Q hQ => ?_, hx.2⟩
    have e := exp_pole_order_eq_max pair_eq_code_of_equality Q
    rw [max_eq_left hQ, WithZero.exp_eq_one] at e
    have := (mem_divisor_space_iff.1 hx.1) Q
    rwa [Finsupp.smul_apply, e, smul_zero, WithZero.exp_zero] at this
  have h_exists_66 : ∀ x ∈ preserves_product_and_polynomial_of_approx W.toSubring f, ∀ a, ∃ P : W[X], polynomial_valuation_condition_at_pair f (x * β a) (P.map (algebraMap W K)) :=
    fun x hx a => by
      obtain ⟨q, hq, hqW⟩ := h_arg_1039 _ (mul_mem hx (hβ a))
      obtain ⟨P, rfl⟩ := exists_polynomial_over_valuation_subring hqW
      exact ⟨P, hq⟩
  have exists_bounded_integer_lift_1 : ∀ a a', ∃ P : W[X], P.map (algebraMap W K) = p a a' := fun a a' => by
    obtain ⟨q, hq, hqW⟩ := h_arg_1039 _ (mul_mem (hβ a) (hβ a'))
    obtain ⟨P, rfl⟩ := exists_polynomial_over_valuation_subring hqW
    exact ⟨P, valuation_polynomial_unique f hf hq (hp a a')⟩
  choose p' hp' using exists_bounded_integer_lift_1
  have projection_intertwines_matrix : ∀ a a', polynomial_valuation_condition_at_pair f (β a * β a') ((p' a a').map (algebraMap W K)) := fun a a' => (hp' a a').symm ▸ hp a a'
  have dif_105 : (Matrix.of p').det.map (algebraMap W K) = p.det := by
    have := RingHom.map_det (mapRingHom (algebraMap W K)) (Matrix.of p')
    rw [coe_mapRingHom] at this
    rw [this]; congr 1; exact Matrix.ext fun a a' => hp' a a'
  have hD : (Matrix.of p').det.map (residue W) ≠ 0 := by
    obtain ⟨c0, -, continuous_at_period_matrix⟩ := hunit
    intro e
    have e1 := congrArg (fun q => q.coeff i) e
    simp only [coeff_map, coeff_zero] at e1
    have e2 : (((Matrix.of p').det.coeff i : W) : K) = p.det.coeff i := by
      rw [← dif_105, coeff_map]; rfl
    have hu : IsUnit ((Matrix.of p').det.coeff i) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨_, continuous_at_period_matrix⟩, Subtype.ext ?_⟩
      change ((Matrix.of p').det.coeff i : K) * (p.det.coeff i)⁻¹ = 1
      rw [e2, mul_inv_cancel₀ c0]
    exact (IsLocalRing.notMem_maximalIdeal.2 hu) ((IsLocalRing.residue_eq_zero_iff _).1 e1)
  have h_exists_174 : ∀ a, ∃ c : ℕ, β a ∈ galois_double_theta_translate (c • (exists_monic_division_degree_bound K f)⁻) := fun a =>
    exists_pole_divisor_bound pair_eq_code_of_equality ((h_le_294 _).1 ((h_arg_11635 _).1 (hβ a)).1)
  choose c hc using h_exists_174
  set C := Finset.univ.sup c
  have hC : ∀ a, β a ∈ galois_double_theta_translate (C • (exists_monic_division_degree_bound K f)⁻) := fun a => theta_translate_mono (fun P => by
    have h0 := (inverse_degree_bound_condition (k := K) pair_eq_code_of_equality).nonneg_of_invariant_approximation P
    have h1 : c a ≤ C := Finset.le_sup (Finset.mem_univ a)
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h0
    simp only [Finsupp.smul_apply, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) h0) (hc a)
  obtain ⟨n₀, hn₀⟩ := eventually_filtration_succ_eq (C := C) (T W f β) (fun n v wed_100 a => transcendental_inverse_valuation_criterion W f β hf integral_base_eq h_mem_2559 hC wed_100 a)
    (fun n => transform_mono W f β pair_eq_code_of_equality) (fun n v wed_100 => variable_smul_mem_succ W f β pair_eq_code_of_equality hfc wed_100)
  have exists_kernel_vector_or_bounded_multiplier : ∀ n : ℕ, ∃ (r : ℕ) (e : Fin r → L),
      LinearIndependent (ResidueField W) (fun i (V : exists_bounded_irreducible_cover W f) => V.1.dist_le_of_rare_residue_error (e i)) ∧
        ∀ x, bounded_adjoin_representation W.toSubring e x ↔ x ∈ coordinate_pair_subspace W f n := fun n => by
    obtain ⟨e, -, -, h1, h2⟩ := h.lattice K L W hW f hf (galois_double_theta_translate (n • (exists_monic_division_degree_bound K f)⁻)) inferInstance
    exact ⟨_, e, h1, fun x => (h2 x).trans (exists_pole_bound_and_integral W f).symm⟩
  have step : ∀ n, n₀ ≤ n → coordinate_pair_subspace W f (n + 1) ≤ coordinate_pair_subspace W f n ⊔ (coordinate_pair_subspace W f n).map (valuation_linear_map W f) := fun n hn => by
    obtain ⟨r, e, h1, h2⟩ := exists_kernel_vector_or_bounded_multiplier (n + 1)
    refine independence_of_independent_residues h2 (fun x hx => ((exists_pole_bound_and_integral W f).1 hx).2) h1 fun x hx => ?_
    refine approx β pair_eq_code_of_equality hfc (fun w hw q hq tan_101 V hV => ?_) (hn₀ n hn) hx (h_exists_66 x (h_mem_153 _ x hx))
    exact valuation_of_transcendental_residue β (Matrix.of p') projection_intertwines_matrix V (hfc V hV) (h_loc_10644 V hV) hD
      (fun a => ((h_arg_11635 _).1 (hβ a)).2 V hV) (hw V hV) q hq tan_101
  obtain ⟨r, e₀, -, he₀⟩ := exists_kernel_vector_or_bounded_multiplier n₀
  refine ⟨Finset.univ.image e₀, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨j, -, period_pairing_sequence⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    rw [← period_pairing_sequence]
    exact h_mem_153 n₀ _ ((he₀ (e₀ j)).1 (bounded_adjoin_generator_1 W e₀ j))
  · obtain ⟨m, hm⟩ := exists_pole_divisor_bound pair_eq_code_of_equality ((h_le_294 x).1 ((h_arg_11635 x).1 hx).1)
    refine bounded_adjoin_representation_extension (coordinate_pair_subspace W f) (fun n => coordinate_subspace_le_succ W f pair_eq_code_of_equality) step (fun x hx => (he₀ x).2 hx) _ (fun j => ?_) m x
      ((exists_pole_bound_and_integral W f).2 ⟨hm, ((h_arg_11635 x).1 hx).2⟩)
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem e₀ (Finset.mem_univ j)))

end w_arith.UniformTestBounds
