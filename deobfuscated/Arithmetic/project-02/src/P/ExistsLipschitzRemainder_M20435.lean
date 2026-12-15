import P.NumberFieldCoordinateConditions_M92955
import P.CommuteOrBoundedCommonMultiple_M03498

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem nonempty_weighted_absolute_value_extension {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hC : Bou_101) (hA : ValuationNormMeanHypotheses)
    (ht : TrivialPolynomialReduction L t) : Nonempty (AbsoluteValueExtensionPoint L t) := by
  obtain ⟨_, π, hπ, -⟩ := (hA.mean L Ω t ht).exists_finsupp_finite_place_exponents IterateUpperBound.box_parametrization_bot
  obtain ⟨P⟩ := (hC.algebraic_field_condition_1 L (IterateUpperBound.box_parametrization_bot (L := L) (t := t)).1).nonempty
  exact ⟨(hπ P).choose⟩

theorem exists_lipschitz_remainder {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hA : ValuationNormMeanHypotheses) (ht : TrivialPolynomialReduction L t)
    (T : Finset Ω) : ∃ θ : AbsoluteValueExtensionPoint L t → ℝ≥0, (∀ b, 1 ≤ θ b) ∧ Isn_100 (fun b => eta_100 (θ b)) ∧ ∀ b, ∀ a ∈ T, b.1 a ≤ θ b := by
  have hM := hA.mean L Ω t ht
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => le_rfl, by simp only [multiplier_one]; exact nonsingular_zero_1, by simp⟩
  | insert a T _ ih =>
    obtain ⟨θ, h1, h2, h3⟩ := ih
    by_cases ha : a = 0
    · exact ⟨θ, h1, h2, by simpa [ha] using h3⟩
    refine ⟨fun b => max (θ b) (b.1 a), fun b => le_max_of_le_left (h1 b), ?_, fun b c hc => ?_⟩
    · convert hM.map₂ min _ _ (by simp) h2 (hM.product a ha).1 using 2 with b
      have p1 : 0 < θ b := one_pos.trans_le (h1 b)
      have p2 : 0 < b.1 a := zero_lt_iff.mpr (by simpa using ha)
      beta_reduce
      rcases le_total (θ b) (b.1 a) with h | h
      · rw [max_eq_right h, min_eq_right (fin_104 p1 h)]
      · rw [max_eq_left h, min_eq_left (fin_104 p2 h)]
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · exact le_max_right _ _
      · exact le_max_of_le_left (h3 b c hc)

theorem polynomial_extension_valuation_condition : valued_intermediate_field_specialization := by
  intro ⟨hC, hA⟩ h_loc_16875 h_loc_24243 h_loc_10133 h_loc_4534 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL S₀ S a Z hW h_loc_11894
  have := hx.closed
  have hD := h_loc_4534 L Ω K t x ht hx B hB F y hy E l hL
  obtain ⟨hS, hmul, -⟩ := h_loc_10133 Ω F
  obtain ⟨n0, n1, commuting_matrix_polynomial_relation, hpos, hw⟩ := hW
  obtain ⟨h_arg_1796, u1, -, triple_sub_one_mul_eq_zero, -⟩ := h_loc_24243 Ω F (exists_monic_division_degree_bound Ω S₀) Z
  have u4 := triple_sub_one_mul_eq_zero (by rw [h_loc_11894.card hC]; exact hw)
  have hex : ∀ P : Z, ∃ c : F → Ω, h_arg_1796 (∑ s ∈ S₀, c s • s) = Pi.single P 1 := fun P => by
    obtain ⟨e, he, h⟩ : Pi.single P 1 ∈ (galois_double_theta_translate Ω (exists_monic_division_degree_bound Ω S₀)).map h_arg_1796 := by rw [u4]; trivial
    rw [← commuting_matrix_polynomial_relation] at he
    obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.mp he
    exact ⟨c, h⟩
  choose c hc using hex
  obtain ⟨θ, t1, t2, matrix_submodule_bound_combined⟩ := exists_lipschitz_remainder hA ht (Finset.univ.biUnion fun P : Z => S₀.image (c P))
  refine ⟨-(Z.card * mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (θ b)), fun R N N' nR hP s1 s2 ν ν' U U' hI hr hI' hm hH => ?_⟩
  have e1 := (hL.add _ _ _ hP.1 (absval_matrix_of_finite_lift n1) s1).1
  have e2 := (hL.add _ _ _ (absval_matrix_of_finite_lift n0) (absval_matrix_of_finite_lift nR) s2).1
  rw [(hL.cl S n1).1] at e1
  rw [(hL.cl S₀ n0).1, (hL.cl R nR).1] at e2
  have h_loc_5929 := (hP.1.add (absval_matrix_of_finite_lift n1)).congr s1
  have hP' : AlgebraicCoordinateData L t y B N' := ⟨h_loc_5929, hP.2.trans (by
    rw [hL.deg _ h_loc_5929, hL.deg _ hP.1, e1, CartierDivisor.support_partial_degree_add]; exact_mod_cast by omega)⟩
  have := hC.field_algebra_condition_18 Ω F (E N)
  have log_104 : U = galois_double_theta_translate Ω (E N) :=
    Submodule.eq_of_le_of_finrank_eq ((hD _ hP).2 ν U hI).1 (by exact_mod_cast hr.trans (hD _ hP).1.symm)
  have h_loc_318 := ((hD _ hP').2 ν' U' hI').1
  obtain ⟨ev, tez_100, twm_100, -, -⟩ := h_loc_24243 Ω F (E N') Z
  have projective_family_weight_2 : ∀ P : Z, Pol_100 (l (is_algebraic_of_mem_adjoin_1 K R) P) := fun P => hL.size _ (absval_matrix_of_finite_lift nR) P
  have key : ∀ (b : AbsoluteValueExtensionPoint L t) (z : Z → Ω), ∃ φ ∈ U', ev φ = z ∧ ν' b φ ≤ θ b * exists_rational_shift_diagonal (fun P : Z => l (is_algebraic_of_mem_adjoin_1 K R) P) b z := by
    intro b z
    have hr : ∀ P : Z, ∃ r ∈ R, b.1 (P.1.val (r * P.1.exists_bounded_homogeneous_reduction ^ exists_monic_division_degree_bound Ω R P)) = l (is_algebraic_of_mem_adjoin_1 K R) P b := fun P => by
      obtain ⟨r, -, h⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset R) ⟨⟨_, nR.choose_spec.1⟩, Finset.mem_univ _⟩
        fun i => b.1 (P.1.val (i / P.1.exists_bounded_homogeneous_reduction ^ low (fun s : R => (s : F)) P.1))
      exact ⟨r, r.2, by rw [(hL.cl R nR).2, exists_column_choice_for_det_product, h, ((hS R nR).2.2 P).1, zpow_neg, div_eq_mul_inv]⟩
    choose r r1 r2 using hr
    have add_le_mul_add_div : ∀ P : Z, P.1.val (r P * P.1.exists_bounded_homogeneous_reduction ^ exists_monic_division_degree_bound Ω R P) ≠ 0 := fun P h => by
      have := (projective_family_weight_2 P).localized_indicator_weight_sub_eq b
      rw [← r2, h, map_zero] at this
      exact lt_irrefl _ this
    have exists_kernel_vector_or_bounded_multiplier := hI'.1.1 b
    have m : ∀ P : Z, (∑ s ∈ S₀, c P s • s) * r P ∈ U' ∧ ν' b ((∑ s ∈ S₀, c P s • s) * r P) ≤ θ b := fun P => by
      have q : ∀ s ∈ S₀, c P s • s * r P ∈ U' ∧ ν' b (c P s • s * r P) ≤ θ b := fun s hs => by
        obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := hH _ (Finset.mem_coe.mpr (Finset.mul_mem_mul hs (r1 P)))
        rw [smul_mul_assoc, period_pair_smul_1 exists_kernel_vector_or_bounded_multiplier _ bracket_quadratic_form_le]
        exact ⟨U'.smul_mem _ bracket_quadratic_form_le, (mul_le_of_le_one_right' (definable_formula_exists_arrays b)).trans (matrix_submodule_bound_combined b _ (Finset.mem_biUnion.mpr
          ⟨P, Finset.mem_univ _, Finset.mem_image_of_mem _ hs⟩))⟩
      rw [Finset.sum_mul]
      exact ⟨sum_mem fun s hs => (q s hs).1, valuation_sum_le_2 exists_kernel_vector_or_bounded_multiplier _ q⟩
    refine ⟨∑ P : Z, (z P / P.1.val (r P * P.1.exists_bounded_homogeneous_reduction ^ exists_monic_division_degree_bound Ω R P)) • ((∑ s ∈ S₀, c P s • s) * r P),
      sum_mem fun P _ => U'.smul_mem _ (m P).1, ?_, valuation_sum_le_2 exists_kernel_vector_or_bounded_multiplier _ fun P _ => ⟨U'.smul_mem _ (m P).1, ?_⟩⟩
    · ext Q
      have q : ∀ P : Z, ev ((∑ s ∈ S₀, c P s • s) * r P) Q =
          (Pi.single P 1 : Z → Ω) Q * Q.1.val (r P * Q.1.exists_bounded_homogeneous_reduction ^ exists_monic_division_degree_bound Ω R Q) := fun P => by
        have m0 : ∑ s ∈ S₀, c P s • s ∈ galois_double_theta_translate Ω (exists_monic_division_degree_bound Ω S₀) := sum_mem fun s hs => Submodule.smul_mem _ _ ((hS S₀ n0).1 s hs)
        rw [tez_100 _ (h_loc_318 (m P).1), e2, place_product_power_identity hC m0 ((hS R nR).1 _ (r1 P)), ← u1 _ m0, hc]
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single Q]
      · rw [map_smul, Pi.smul_apply, q, Pi.single_eq_same, one_mul, smul_eq_mul, div_mul_cancel₀ _ (add_le_mul_add_div Q)]
      · intro P _ h
        rw [map_smul, Pi.smul_apply, q, Pi.single_eq_of_ne' h, zero_mul, smul_zero]
      · simp
    · rw [period_pair_smul_1 exists_kernel_vector_or_bounded_multiplier _ (m P).1, map_div₀, r2, mul_comm]
      exact mul_le_mul' (m P).2 (Finset.le_sup (f := fun P : Z => b.1 (z P) / l (is_algebraic_of_mem_adjoin_1 K R) P b) (Finset.mem_univ P))
  obtain ⟨b₀⟩ := nonempty_weighted_absolute_value_extension hC hA ht
  have exists_theta_mem_mul_with_smul_identity : U'.map ev = ⊤ := eq_top_iff.mpr fun z _ => let ⟨φ, h, e, _⟩ := key b₀ z; ⟨φ, h, e⟩
  have prime_bound_of_valuation_reduction : galois_double_theta_translate Ω (E N') ⊓ LinearMap.ker ev = U.map (LinearMap.mulLeft Ω a) := by
    have : E N' - ∑ P ∈ Z, Finsupp.single P 1 = E N - hol_100 Ω a := by rw [e1, ← h_loc_11894.2.2]; abel
    rw [twm_100, this, log_104]
    ext φ
    refine ⟨fun h => ⟨a⁻¹ * φ, (hmul a _ h_loc_11894.1 _).mp ?_, mul_inv_cancel_left₀ h_loc_11894.1 φ⟩, ?_⟩
    · rwa [mul_inv_cancel_left₀ h_loc_11894.1]
    · rintro ⟨ψ, h, rfl⟩
      exact (hmul a _ h_loc_11894.1 _).mpr h
  have h_loc_3652 : U' = galois_double_theta_translate Ω (E N') := le_antisymm h_loc_318 fun ψ hψ => by
    obtain ⟨φ, h, e, -⟩ := key b₀ (ev ψ)
    have : ψ - φ ∈ galois_double_theta_translate Ω (E N') ⊓ LinearMap.ker ev := ⟨sub_mem hψ (h_loc_318 h), by simp [e]⟩
    rw [prime_bound_of_valuation_reduction] at this
    obtain ⟨χ, h1, h2⟩ := this
    have := add_mem (hm χ h1).1 h
    rwa [show a * χ = ψ - φ from h2, sub_add_cancel] at this
  refine ⟨by rw [h_loc_3652]; exact (hD _ hP').1, ?_⟩
  rw [← h_loc_3652] at prime_bound_of_valuation_reduction
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (hA.degree L Ω t ht F (Z → Ω) F).derivation_ratio_eq_shift ν' ev U' hI'.1
  obtain ⟨g1, g2⟩ := h_loc_16875 L Ω t ht Z _ projective_family_weight_2
  rw [exists_theta_mem_mul_with_smul_identity] at bracket_quadratic_form_le definable_formula_exists_arrays
  have shifted_commutator_sandwich_eq_zero := (hA.degree L Ω t ht (Z → Ω) (Z → Ω) F).map_le _ (fun b => exists_factor_cyclic_quotient (ν' b) ev U') LinearMap.id ⊤ θ g1
    (by rw [Submodule.map_id]; exact bracket_quadratic_form_le) (fun b => one_pos.trans_le (t1 b)) t2 fun b z _ => by
      obtain ⟨φ, h, rfl, e⟩ := key b z
      exact (derivation_valuation_div_le ev h).trans e
  rw [LinearMap.ker_id, inf_bot_eq, weighted_subspace_height_bot hA ht, Submodule.map_id, definable_formula_exists_arrays, g2, prime_bound_of_valuation_reduction, finrank_top, finrank_fintype_fun_eq_card,
    Fintype.card_coe, Finset.sum_coe_sort Z fun P => mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (l (is_algebraic_of_mem_adjoin_1 K R) P b)] at shifted_commutator_sandwich_eq_zero
  have mul_106 := valuation_injective_comparison hA ht (ν' := ν') (LinearMap.mulLeft Ω a) hI.1 (bounded_subspace_mono hA ht hI'.1 (prime_bound_of_valuation_reduction ▸ inf_le_left))
    (fun b v wed_100 => (hm v wed_100).2 b) fun v _ h => (mul_eq_zero.mp h).resolve_left h_loc_11894.1
  linarith

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
