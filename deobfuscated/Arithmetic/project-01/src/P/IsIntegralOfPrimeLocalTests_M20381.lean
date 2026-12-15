import P.ExistsUniformValuationBoundOfIsAlgebra_M34215
import P.HeightLeProjectedHeightAddConst_M72279
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.ValuationRingExtension_1
open MvPolynomial IntermediateField ValuedFieldExtensions_6 ValuedFieldExtensions_6.lie_subspace_compatible E291425 ValuedFieldExtensions_3 ValuedFieldExtensions_3.DeterminantSemiInvariant ArithmeticPolynomials_5
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images

theorem isi_100 (exists_places_discriminant_bound : kronecker_local_valuation_condition) (cut : polynomial_degree_condition_11) : matrix_descent_1 := fun M κ δ D k G ok G' hG => by
  obtain ⟨L, _, _, x, hx, h⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra base_field L) (x : Fin (M + 1) → L),
      eval_eq_zero_of_mapped_theta_vanishing base_field x = D.I ∧ Top base_field x := by
    obtain ⟨L, _, _, x, hx, -⟩ := exists_generic_evaluation D.I D.prime
    exact ⟨_, _, _, _, annihilator_up.trans hx, adjoin_eq_top_of_tower⟩
  obtain ⟨e, he, Δ, h_ne_zero_33, hΔ, cn⟩ := exists_places_discriminant_bound M κ δ D k G ok
  replace cn : ∀ a ∈ B base_field x 1, ∃ A : OrthogonalTripotentDecomposition M base_field, A.IsHomogeneous (e + 1) ∧ aeval x Δ * a = aeval x A := fun a ha =>
    cn L x a hx ((top_iff_mem_minimal_primes.1 h).ge mem_top) fun O hO => (ha O hO).trans_eq (pow_one _)
  have two := D.two
  have le := ok.le
  have n1 : k + k ≤ G := le_trans (flat_local_transfer_1 1 0 ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0)).add (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0)))) hG
  have power_growth_estimate_of_le_pow : ∀ d ≤ G', e + (e + 1) * (d + 1) ≤ G := fun d l => le_trans (flat_local_transfer_1 3 20 ((Le.measure_singleton_eq_zero (box_integer_coordinates he)).add
    (((Le.measure_singleton_eq_zero (box_integer_coordinates he)).add Le.exists_exponential_counting_parameters).mul ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 20)).add Le.exists_exponential_counting_parameters)))) hG
  have n0 := power_growth_estimate_of_le_pow 0 G'.zero_le
  have hh : Hom (eval_eq_zero_of_mapped_theta_vanishing base_field x) := hx ▸ D.hom
  have hY : ∀ p ∈ D.P G, eval_eq_zero_of_mapped_theta_vanishing base_field x ≤ eval_eq_zero_of_mapped_theta_vanishing base_field p := fun p hp => hx.le.trans hp.2.1
  have fx : ∀ p {l}, p ∈ D.P l → ∀ (τ : base_field ≃+* base_field) i, τ.toRingHom (p i) = p i := fun p _ hp τ i => theta_eq_iff_mem_orbit.1 (hp.2.2.1 i) τ
  have d0 : aeval x Δ ≠ 0 := fun a => h_ne_zero_33 (hx.le a)
  have pt : ∀ (b : L) (d n : ℕ) (A : OrthogonalTripotentDecomposition M base_field), b ≠ 0 → A.IsHomogeneous n → e + n ≤ G → aeval x Δ ^ d * b = aeval x A →
      ∃ p ∈ {p ∈ D.P G | aeval p Δ ≠ 0}, ∀ c, (b, c) ∈ IntegralMatrixHypotheses x p → c ≠ 0 := fun b d n A exi_122 hA l q => by
    obtain ⟨p, hp, a⟩ := ok.dense (Δ * A) ⟨fun m => (D.prime.mem_or_mem m).elim h_ne_zero_33 fun m =>
      mul_ne_zero (pow_ne_zero d d0) exi_122 (q.trans (hx.ge m)), _, l, hΔ.mul hA⟩
    rw [map_mul, mul_ne_zero_iff] at a
    refine ⟨p, ⟨hp, a.1⟩, fun c hc c0 => a.2 ?_⟩
    have : (aeval x Δ ^ d * b, aeval p Δ ^ d * c) ∈ IntegralMatrixHypotheses x p := mul_mem (pow_mem (valuation_aeval_le_one_and_ev mixed_monomial_mul_vec Δ) d) hc
    rw [q, c0, mul_zero] at this
    exact integral_matrix_fiber_unique (hY p hp) (valuation_aeval_le_one_and_ev mixed_monomial_mul_vec A) this
  have val : ∀ p ∈ {p ∈ D.P G | aeval p Δ ≠ 0}, ∀ b ∈ B base_field x 1, ∃ c, (b, c) ∈ IntegralMatrixHypotheses x p := fun p hp b hb =>
    let ⟨A, _, a⟩ := cn b hb; ⟨aeval p A / aeval p Δ, A, Δ, hp.2, a, mul_div_cancel₀ _ hp.2⟩
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    obtain ⟨p, hp, -⟩ := ok.dense Δ ⟨h_ne_zero_33, e, by omega, hΔ⟩
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hp.1
    exact ⟨l, fun h => hl ((aeval_X p l).symm.trans (hY p hp ((aeval_X _ l).trans h)))⟩
  have x0 : x ≠ 0 := Function.ne_iff.2 ⟨l, hl⟩
  have nd : ∀ v : number_field_coordinates M, eval_eq_zero_of_mapped_theta_vanishing base_field x ≤ eval_eq_zero_of_mapped_theta_vanishing base_field v → cont_diff_at_complex_linear_apply D.F v = 0 → v = 0 := fun v a => D.nd v (hx.ge.trans a)
  have dim : Algebra.trdeg base_field (OrthogonalTripotentDecomposition M base_field ⧸ eval_eq_zero_of_mapped_theta_vanishing base_field x) = (κ + 1 : ℕ) := by rw [hx]; exact D.dim
  have chart_linear_comp_eq_transition := coordinate_pow_mem_of_homogeneous_system hh x0 D.induced_element_map nd
  obtain ⟨φ, hφ⟩ := h.exists_alg_hom_of_equal_relations (y := cont_diff_at_complex_linear_apply D.F x) (coordinate_polynomial_base_change (fun i => IsIntegral.of_pow (by omega) (integral_of_mem_bounded_family (chart_linear_comp_eq_transition i)))
    (fun P hP => (aeval_bind₁ x D.F P).symm.trans (hx.ge (D.maps P (hx.le hP)))) dim)
  obtain ⟨V, v1, v2, v3⟩ := exi_138 (B base_field x 1) φ.toLinearMap δ
  have st : ∀ n (u : Fin n → L), (∀ j, u j ∈ B base_field x 1) → (∀ j, φ (u j) ∈ Submodule.span base_field (Set.range u) ^ δ) → ∀ j, u j ∈ V :=
    fun n u a b j => v3 _ (Submodule.span_le.2 (Set.range_subset_iff.2 a)) ((Submodule.map_span_le _ _ _).2 (Set.forall_mem_range.2 b))
      (Submodule.subset_span ⟨j, rfl⟩)
  have xV := st _ x (fun i => span_range_le_first_level (Submodule.subset_span ⟨i, rfl⟩)) fun i => mem_span_iff_exists_homogeneous.2 ⟨_, D.induced_element_map i, (hφ i).symm⟩
  obtain ⟨r, hr⟩ := h.gen hh hl
  haveI : Module.Finite base_field (B base_field x 1) := Module.Finite.iff_fg.2 (hr _).1
  haveI := Submodule.finiteDimensional_of_le v1
  obtain ⟨N, β, q, hq⟩ := valuation_comparison_of_linear_forms V (fun p hp b hb => val p hp b (v1 hb)) fun b hb exi_122 =>
    let ⟨A, a, c⟩ := cn b (v1 hb); pt b 1 _ A exi_122 a (by omega) (by rw [pow_one, c])
  haveI : Nontrivial V := ⟨⟨⟨_, xV l⟩, 0, fun e => hl (congrArg Subtype.val e)⟩⟩
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos_iff_nonempty.2 β.index_nonempty).ne'
  obtain ⟨w, weighted_idempotent_presentation⟩ : ∃ w : Fin (N + 1) → L, w = fun j => (β j : L) := ⟨_, rfl⟩
  have h_mem_587 : ∀ j, w j ∈ V := fun j => weighted_idempotent_presentation ▸ (β j).2
  have hw : ∀ j, w j ∈ B base_field x 1 := fun j => v1 (h_mem_587 j)
  have sp : V ≤ Submodule.span base_field (Set.range w) := by
    rw [weighted_idempotent_presentation, show (Set.range fun j => (β j : L)) = V.subtype '' Set.range β from Set.range_comp _ _,
      ← Submodule.map_span, β.span_eq, Submodule.map_subtype_top]
  have li : LinearIndependent base_field w := weighted_idempotent_presentation ▸ β.linearIndependent.map' V.subtype (Submodule.ker_subtype _)
  choose g hg eg using fun j => mem_span_iff_exists_homogeneous.1 (pow_le_pow_left' sp δ (v2 ⟨w j, h_mem_587 j, rfl⟩))
  replace eg : ∀ j, φ (w j) = cont_diff_at_complex_linear_apply g w j := fun j => (eg j).symm
  choose A hA eA using fun j => cn _ (hw j)
  have ist_101 : ∀ i, IsIntegral (Algebra.adjoin base_field (Set.range w)) (x i) := fun i => is_integral_of_mem_subalgebra_1 (Algebra.span_le_adjoin base_field _ (sp (xV i)))
  have step : ∀ (v : number_field_coordinates M) z, eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim x w) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim v z) →
      eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim x w) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim (cont_diff_at_complex_linear_apply D.F v) (cont_diff_at_complex_linear_apply g z)) := fun v z wed_100 => by
    convert annihilator_le_of_evaluation wed_100 φ (Sum.elim (fun i => rename Sum.inl (D.F i)) fun j => rename Sum.inr (g j)) (by
      rintro (i | j) <;> simp [aeval_rename, cont_diff_at_complex_linear_apply, hφ, eg]) using 2
    ext (i | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, aeval_rename, cont_diff_at_complex_linear_apply, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have scale : ∀ (v : number_field_coordinates M) z (c : base_field), c ≠ 0 → eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim x w) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim v z) →
      eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim x w) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim (c • v) (c ^ 1 • z)) := fun v z c hc wed_100 => by
    obtain ⟨s, s1⟩ := h.eval_weighted_homogeneous_scale hh hc
    have s2 := fun j => h.map_homogeneous_eq_pow_mul hh hl s ((map_ne_zero _).2 hc) s1 (hw j)
    convert annihilator_le_of_evaluation wed_100 s (fun i => C c * X i) (by rintro (i | j) <;> simp [s1, s2]) using 2
    ext (i | j) <;> simp
  have fin := exists_nearby_value_with_bounded_finset fun j => integral_of_mem_bounded_family (hw j)
  have hψ : ∀ τ : base_field ≃+* base_field, ∃ ψ : L →+* L, (∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ.toRingHom P)) ∧ (∀ j, ψ (w j) = w j) ∧
      ∃ u : base_field, ∀ j, g j - u • MvPolynomial.map τ.toRingHom (g j) ∈ eval_eq_zero_of_mapped_theta_vanishing base_field w := fun τ => by
    obtain ⟨ψ, evr_100⟩ := h.lift ((aeval x : OrthogonalTripotentDecomposition M base_field →ₐ[base_field] L).toRingHom.comp (MvPolynomial.map τ.toRingHom)) fun P =>
      ⟨fun a => hx.ge (by
        have := exists_independent_descent ok (by omega) τ.symm (P := MvPolynomial.map τ.toRingHom P) (hx.le a)
        rwa [MvPolynomial.map_map, show τ.symm.toRingHom.comp τ.toRingHom = RingHom.id _ from RingHom.ext τ.symm_apply_apply,
          MvPolynomial.map_id] at this), fun a => hx.ge (exists_independent_descent ok (by omega) τ (hx.le a))⟩
    replace evr_100 : ∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ.toRingHom P) := evr_100
    have def_100 : ∀ c, ψ (algebraMap base_field L c) = algebraMap base_field L (τ.toRingHom c) := fun c => by simpa using evr_100 (C c)
    have par_102 : ∀ i, ψ (x i) = x i := fun i => by simpa using evr_100 (X i)
    obtain ⟨u, hu⟩ := semilinear_degree_transfer h hh hl φ _ ψ def_100 par_102 (fun i O hO => by rw [hφ]; exact valuation_homogeneous_eval_le O hO x (D.induced_element_map i))
      (by rw [funext hφ]; exact chart_linear_comp_eq_transition) fun i i' => by
        have c2 := hx.ge (den ok ((((D.induced_element_map i).map τ.toRingHom).mul (D.induced_element_map i')).sub (((D.induced_element_map i').map τ.toRingHom).mul (D.induced_element_map i)))
          (by omega) fun p hp => by
            obtain ⟨c, hc⟩ := ok.trace_span_of_paired_scalars p (D.dist_le_of_approximates_linear G.zero_le hp)
            refine mul_left_cancel₀ ((map_ne_zero τ.toRingHom).2 (left_ne_zero_of_smul hc.1)) ?_
            have analytic_complexity_bound := fx _ hc τ i
            have valuation_bound_of_zero_free_polydisc := fx _ hc τ i'
            simp only [map_sub, map_mul, ← map_aeval_eq_aeval_map_of_compatible τ.toRingHom τ.toRingHom (fun _ => rfl) (fx p hp τ), cont_diff_at_complex_linear_apply, Pi.smul_apply,
              smul_eq_mul] at analytic_complexity_bound valuation_bound_of_zero_free_polydisc ⊢
            linear_combination aeval p (D.F i') * analytic_complexity_bound - aeval p (D.F i) * valuation_bound_of_zero_free_polydisc)
        rw [mem_vanishing_ideal_iff_aeval_eq_zero, map_sub, map_mul, map_mul, ← evr_100, ← evr_100, sub_eq_zero] at c2
        rw [hφ, hφ]
        exact c2
    have a2 := st _ (fun j => ψ (w j)) (fun j => by
      have := map_mem_bounded_family_1 ψ (fun c => ⟨_, def_100 c⟩) x0 (hw j)
      rwa [funext par_102] at this) fun j => by
        rw [hu _ (hw j), eg]
        exact Submodule.smul_mem _ _ (mem_span_iff_exists_homogeneous.2 ⟨_, (hg j).map _, (map_aeval_eq_aeval_map_of_compatible _ ψ def_100 (fun _ => rfl) _).symm⟩)
    have blm_100 : ∀ j, ψ (w j) = w j := fun j => by
      subst weighted_idempotent_presentation
      refine congrArg Subtype.val (β.ext_elem (x := ⟨_, a2 j⟩) (y := β j) fun i => ?_)
      refine (integral_matrix_fiber_unique (hY _ (hq i).1.1) ((hq i).2 ⟨_, a2 j⟩) (eval_frobenius_scaling _ ψ evr_100 (fx _ (hq i).1.1 τ) ((hq i).2 (β j)))).trans ?_
      rw [β.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    refine ⟨ψ, evr_100, blm_100, u, fun j => ?_⟩
    have := hu _ (hw j)
    rw [blm_100, eg] at this
    rw [mem_vanishing_ideal_iff_aeval_eq_zero, map_sub, map_smul, ← map_aeval_eq_aeval_map_of_compatible _ ψ def_100 blm_100, sub_eq_zero]
    exact this
  have hw' := relations_hom_of_bounded_generators h hh hl (r := 0) hw
  have mp : ∀ P ∈ eval_eq_zero_of_mapped_theta_vanishing base_field w, bind₁ g P ∈ eval_eq_zero_of_mapped_theta_vanishing base_field w := fun P hP => by
    rw [mem_vanishing_ideal_iff_aeval_eq_zero, aeval_bind₁, show (fun i => aeval w (g i)) = fun i => φ (w i) from (funext eg).symm, ← comp_aeval_apply,
      mem_vanishing_ideal_iff_aeval_eq_zero.1 hP, map_zero]
  have eq_zero_of_pairing_vanishes_1 : ∀ z : number_field_coordinates N, eval_eq_zero_of_mapped_theta_vanishing base_field w ≤ eval_eq_zero_of_mapped_theta_vanishing base_field z → cont_diff_at_complex_linear_apply g z = 0 → z = 0 := fun z hz h0 => by
    obtain ⟨u, u1, rfl⟩ := exists_extension_preserving_relations (Sum.elim x w) Sum.inr (by
      rintro (i | j)
      exacts [ist_101 i, is_integral_of_mem_subalgebra_1 (Algebra.subset_adjoin ⟨j, rfl⟩)]) z hz
    rw [← Sum.elim_comp_inl_inr u] at u1
    have a1 := step _ _ u1
    have a2 : u ∘ Sum.inl = 0 := nd _ (fun P hP => by
      have := mem_vanishing_ideal_iff_aeval_eq_zero.1 (u1 (x := rename Sum.inl P) (mem_vanishing_ideal_iff_aeval_eq_zero.2 (by rw [aeval_rename]; exact hP)))
      rwa [aeval_rename] at this) (funext fun i => by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun base_field).1 (sp (xV i))
        have := mem_vanishing_ideal_iff_aeval_eq_zero.1 (a1 (x := ∑ j, c j • X (.inr j) - X (.inl i)) (mem_vanishing_ideal_iff_aeval_eq_zero.2 (by
          simp [-Fintype.sum_sum_type, hc])))
        simpa [-Fintype.sum_sum_type, h0] using this)
    by_contra a3
    refine ((Set.finite_singleton (0 : base_field)).infinite_compl.image (smul_left_injective base_field a3).injOn) ((fin 0).subset ?_)
    rintro _ ⟨c, hc, rfl⟩
    have := scale _ _ c hc u1
    rwa [a2, smul_zero, pow_one] at this
  have polynomial_bound_by_sixth_power : N + 1 ≤ T 23 k := by
    have := elliptic_relation_descent (x := x) hA (by
      rw [← funext eA]
      exact li.map' (LinearMap.mulLeft base_field _) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ d0)))
    rw [Fintype.card_fin, Fintype.card_fin] at this
    exact this.trans (flat_local_transfer_1 3 20 ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 20)).pow ((Le.measure_singleton_eq_zero he).add Le.exists_exponential_counting_parameters)))
  refine ⟨N, ⟨two, D.pos, eval_eq_zero_of_mapped_theta_vanishing base_field w, RingHom.ker_isPrime _, hw', (le_antisymm (quotient_trdeg_le fun j => integral_of_mem_bounded_family (hw j)) (quotient_trdeg_le ist_101)).trans dim,
    g, hg, mp, eq_zero_of_pairing_vanishes_1⟩, ⟨flat_local_transfer_1 1 23 ((Le.measure_singleton_eq_zero (Nat.le_of_succ_le polynomial_bound_by_sixth_power)).add (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 23))), fun z hz => ?_, fun z hz => ?_,
    fun H ⟨H0, d, ld, hH⟩ => ?_⟩, fun P hP h1 => ?_, fun L' _ _ y φ' W hy ty hφ' tez_100 twm_100 a ha => ?_⟩
  · obtain ⟨I, f⟩ := coordinate_bound_of_growth (R := T 23 k) (exists_alg_hom_of_relations 23) (fun _ m => m.2.trans (le_iterate _ _)) (top ok hx) (fun j => (hA j).totalDegree_le.trans
      (flat_local_transfer_1 1 20 ((Le.measure_singleton_eq_zero he).add Le.exists_exponential_counting_parameters))) ((Fintype.card_fin _).trans_le (exists_alg_hom_of_relations 23)) ((Fintype.card_fin _).trans_le polynomial_bound_by_sixth_power)
    have u1 := eval_homogeneous_mul_2 hw' (fun _ _ h _ => h) (aeval x Δ)
    have mem_subfield_of_algebraic_sequence := eval_homogeneous_mul_2 (relations_hom_of_bounded_generators h hh hl (w := fun j => aeval x (A j)) fun j O hO => valuation_homogeneous_eval_le O hO x (hA j))
      (fun _ _ h _ => h) (aeval x Δ)⁻¹
    rw [funext eA] at u1
    rw [show (fun i => (aeval x Δ)⁻¹ * aeval x (A i)) = w from funext fun j => by rw [← eA, inv_mul_cancel_left₀ d0]] at mem_subfield_of_algebraic_sequence
    exact u1.trans (cut base_field L _ _ _ _ _ f base_field z fun P m d => hz P (mem_subfield_of_algebraic_sequence m) (d.trans (box_integer_coordinates (growth_comp_le (growth_comp_le le_rfl)))))
  · have a0 : cont_diff_at_complex_linear_apply g z ≠ 0 := fun h => hz.1 (eq_zero_of_pairing_vanishes_1 z hz.2.1 h)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 a0
    replace hi : aeval z (g i) ≠ 0 := hi
    refine ⟨_, smul_ne_zero (inv_ne_zero hi) a0, eval_homogeneous_mul_2 hw' (fun _ P m _ => (aeval_bind₁ z g P).symm.trans (hz.2.1 (mp P m))) _,
      fun j => theta_eq_iff_mem_orbit.2 fun τ => ?_, EvenHeightInequalities.exists_bounded_local_ideal_expansion⟩
    obtain ⟨-, -, -, u, t⟩ := hψ τ
    replace t : ∀ j, aeval z (g j) = u * τ.toRingHom (aeval z (g j)) := fun j => by
      have := mem_vanishing_ideal_iff_aeval_eq_zero.1 (hz.2.1 (t j))
      rwa [map_sub, map_smul, ← map_aeval_eq_aeval_map_of_compatible τ.toRingHom τ.toRingHom (fun _ => rfl) fun i => theta_eq_iff_mem_orbit.1 (hz.2.2.1 i) τ, sub_eq_zero] at this
    show τ.toRingHom ((aeval z (g i))⁻¹ * aeval z (g j)) = (aeval z (g i))⁻¹ * aeval z (g j)
    rw [inv_mul_eq_div, map_div₀, div_eq_div_iff ((map_ne_zero _).2 hi) hi]
    linear_combination τ.toRingHom (aeval z (g j)) * t i - τ.toRingHom (aeval z (g i)) * t j
  · have hX := hH.mul (isHomogeneous_X base_field 0)
    obtain ⟨τ, _, c, -, fb⟩ := HomogeneousFieldForms.exi_113 (eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim x w)) one_ne_zero scale (fin 0)
    obtain ⟨C, hC⟩ := ValuedPolynomialAlgebra.G.hei_109 (relations_hom_of_bounded_generators h hh hl (r := 0) (w := Sum.elim x w) (Sum.rec (fun i O _ => (Moc_101.valuation_le_coordinate_bound_1 O x i).trans_eq
      (pow_one _).symm) hw)) Sum.inl fun u m z => by
        rw [← Sum.elim_comp_inl_inr u] at m
        refine funext (Sum.rec (congrFun z) fun j => (map_eq_zero (⊤ : ValuationSubring base_field).valuation).1 (le_zero_iff.1
          ((fb _ _ m ⊤ j).trans ((pow_one _).trans_le (Finset.sup_le fun p _ => ?_)))))
        rw [z, Pi.zero_apply, mul_zero, map_zero]
    obtain ⟨p, hp, a2⟩ := pt (aeval w (H * X 0)) (d + 1) _ (bind₁ A (H * X 0))
      (by rw [map_mul, aeval_X]; exact mul_ne_zero H0 (li.ne_zero 0)) (hX.aeval A hA) (power_growth_estimate_of_le_pow d ld)
      (by rw [aeval_bind₁, ← funext eA, aeval_smul_of_homogeneous hX])
    choose z a1 using fun j => val p hp _ (hw j)
    have le_one_sub_inv_mul := a2 _ (valuation_aeval_le_one_and_ev a1 _)
    rw [map_mul, aeval_X, mul_ne_zero_iff] at le_one_sub_inv_mul
    refine ⟨z, ⟨Function.ne_iff.2 ⟨0, le_one_sub_inv_mul.2⟩, aeval_ne_zero_of_eval_ne_zero (hY p hp.1) a1, fun j => theta_eq_iff_mem_orbit.2 fun τ => ?_, (hp.1.2.2.2.mono ((exists_alg_hom_of_relations 60).trans hG)).map step
      (fun v z m => (EmbeddingParameters.affine_height_comp_le (Sum.elim v z) Sum.inr).trans (hC _ m)) (aeval_ne_zero_of_eval_ne_zero (hY p hp.1) (by rintro (i | j); exacts [mixed_monomial_mul_vec i, a1 j]))⟩, le_one_sub_inv_mul.1⟩
    obtain ⟨ψ, evr_100, blm_100, -⟩ := hψ τ
    exact integral_matrix_fiber_unique (hY p hp.1) (blm_100 j ▸ eval_frobenius_scaling _ ψ evr_100 (fx p hp.1 τ) (a1 j)) (a1 j)
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun base_field).1 (homogeneousSubmodule_one_eq_span_X.le h1)
    have := Fintype.linearIndependent_iff.1 li c (by simpa [mem_vanishing_ideal_iff_aeval_eq_zero] using hP)
    simp [this]
  · obtain ⟨ρ, hρ⟩ := (top_iff_mem_minimal_primes.2 ty).exists_alg_hom_of_equal_relations (y := w) hy.symm
    have frame_residual : y ≠ 0 := fun e => li.ne_zero 0 (by rw [← hρ, e]; exact map_zero ρ)
    have cm : ∀ b, ρ (φ' b) = φ (ρ b) := fun b => by
      obtain ⟨P, Q, -, rfl⟩ := top_iff_mem_minimal_primes.2 ty b
      have : ∀ i, ρ (φ' (y i)) = φ (ρ (y i)) := fun i => by
        rw [hρ, eg, show φ' (y i) = aeval y (g i) from congrFun hφ' i, comp_aeval_apply, funext hρ]
        rfl
      simp only [map_div₀, comp_aeval_apply, this]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun base_field).1 (sp (v3 (W.map ρ.toLinearMap) (by
      rintro _ ⟨b, hb, rfl⟩
      have := map_mem_bounded_family_1 ρ.toRingHom (fun c => ⟨c, ρ.commutes c⟩) frame_residual (s := b) (j := 1) fun O h => (tez_100 b hb O h).trans_eq (pow_one _).symm
      rw [show (fun i => ρ.toRingHom (y i)) = w from funext hρ] at this
      exact generated_filtration_le_mul hw this) (by
      rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      rw [← Submodule.map_pow]
      exact ⟨φ' b, twm_100 ⟨b, hb, rfl⟩, cm b⟩) ⟨a, ha, rfl⟩))
    exact (Submodule.mem_span_range_iff_exists_fun base_field).2 ⟨c, ρ.toRingHom.injective (by
      show ρ _ = ρ a
      simpa [hρ] using hc)⟩
end ValuedPolynomialAlgebra.ValuationRingExtension_1
