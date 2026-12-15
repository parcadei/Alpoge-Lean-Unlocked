import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

private theorem canonical_order_eq_order_sub_one (cl : Bou_101) (hD : valuation_polynomial_condition_3) {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (Y : Frame k F) (R : Place_1 k F) {t : F} (ht : Y.D t = 1) (h : R.valuation_pow_degree_le_of_total_degree_le t ≠ 0) : Y.K R = R.valuation_pow_degree_le_of_total_degree_le t - 1 := by
  have hz := R.rec_101 cl.algebraic_extension_condition_3
  obtain ⟨h0, hK⟩ := Y.canonical_order_of_uniformizer cl.field_algebra_condition cl.continuous_polynomial_eq cl.field_algebra_condition_10 cl.field_extension_condition_11 R hz
  have := (((hD k F Y R _ hz).1 0 _ (restrict_scalars_lifts_zero ((Y.D R.exists_bounded_homogeneous_reduction)⁻¹ • Y.D))).2.2 (by simp [h0])
    (by simp [h0, R.neighborhood_condition_prod cl.intermediate_field_polynomial_condition_holds_6]) t h).2
  rw [hK, ← R.valuation_exponent_inv_3 cl.intermediate_field_polynomial_condition_holds_6 h0, ← this]
  simp [ht]

open IntermediateField in
theorem adjoin_polynomial_valuation : reduction_degree_condition := by
  intro cl hK hD k F _ _ _ hc X hg P Q hPQ
  have := hc.field_identity_eq
  obtain ⟨E, hE⟩ : ∃ E : CartierDivisor k F, E = Finsupp.single P 1 + Finsupp.single Q 1 := ⟨_, rfl⟩
  have deg : E.finrank_adjoin_le_card_of_galois_labels = 2 := by rw [hE, support_partial_degree_add, weight_single_1, weight_single_1]; rfl
  have component_mul_projection_apply : E P = 1 := by simp [hE, hPQ]
  have complex_auxiliary_function_1 : E Q = 1 := by simp [hE, hPQ]
  have projection_relations_vanish : ∀ R, R ≠ P → R ≠ Q → E R = 0 := fun R h h' => by simp [hE, h, h']
  have e0 : ∀ R, 0 ≤ E R := fun R => by
    simp only [hE, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> norm_num
  obtain ⟨-, -, -, -, hex, hsum, -⟩ := (hK k F X).2 E
  obtain ⟨f, hf, eq_zero_of_rat_mul_integral, semiring_polynomial⟩ := hex (by rw [hg, deg]; norm_num) P
  replace semiring_polynomial : P.valuation_pow_degree_le_of_total_degree_le f = -1 := by omega
  have low : ∀ R, -E R ≤ R.valuation_pow_degree_le_of_total_degree_le f := fun R => (R.filtration_iff_le_valuation eq_zero_of_rat_mul_integral).1 ((cl.algebraic_extension_condition_1 k F E f).1 hf R)
  have not_countable_image_ball : ∀ c, f ≠ algebraMap k F c := fun c h => by
    have := cl.field_algebra_condition k F P c (by rintro rfl; exact eq_zero_of_rat_mul_integral (by simpa using h))
    rw [← h] at this
    omega
  have jet_eval : Q.valuation_pow_degree_le_of_total_degree_le f = -1 := by
    by_contra h
    have h1 : (1 : F) ∈ galois_double_theta_translate k (Finsupp.single P 1 : CartierDivisor k F) := (cl.algebraic_extension_condition_1 k F _ _).2 fun R => Or.inr (by
      rw [R.neighborhood_condition_prod cl.intermediate_field_polynomial_condition_holds_6, Finsupp.single_apply]
      split_ifs <;> norm_num)
    have h2 : f ∈ galois_double_theta_translate k (Finsupp.single P 1 : CartierDivisor k F) := (cl.algebraic_extension_condition_1 k F _ _).2 fun R => Or.inr (by
      have := low R
      by_cases hR : R = P
      · simp [hR, semiring_polynomial]
      · rw [Finsupp.single_eq_of_ne hR]
        by_cases hR' : R = Q
        · subst hR'
          omega
        · rwa [projection_relations_vanish R hR hR'] at this)
    have h3 := cl.field_algebra_condition_16 k F (Finsupp.single P 1) (by rw [hg, weight_single_1]; norm_num)
    rw [hg, weight_single_1] at h3
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) (⟨1, h1⟩ : galois_double_theta_translate k (Finsupp.single P 1 : CartierDivisor k F))
      (by simp)).1 (by omega) ⟨f, h2⟩
    exact not_countable_image_ball c (by rw [Algebra.algebraMap_eq_smul_one]; exact (congrArg Subtype.val hc).symm)
  obtain ⟨fin, exists_weighted_homogeneous_monic_relation⟩ := cl.divisor_degree_1 k F f not_countable_image_ball
  have two : finrank k⟮f⟯ F = 2 := by
    have mem : ∀ R, R.valuation_pow_degree_le_of_total_degree_le f = -1 → R ∈ (hol_100 k f).support := fun R h => by
      rw [Finsupp.mem_support_iff, holomorphic_order_eq_valuation_exponent cl.algebraic_relation eq_zero_of_rat_mul_integral]
      omega
    rw [CartierDivisor.divisor_degree_1, Finsupp.sum, Finset.sum_eq_add_of_mem P Q (mem P semiring_polynomial) (mem Q jet_eval) hPQ fun R _ h => by
      have := low R
      rw [projection_relations_vanish R h.1 h.2] at this
      rw [holomorphic_order_eq_valuation_exponent cl.algebraic_relation eq_zero_of_rat_mul_integral]
      omega, holomorphic_order_eq_valuation_exponent cl.algebraic_relation eq_zero_of_rat_mul_integral, holomorphic_order_eq_valuation_exponent cl.algebraic_relation eq_zero_of_rat_mul_integral, semiring_polynomial, jet_eval] at exists_weighted_homogeneous_monic_relation
    omega
  have : Algebra.IsQuadraticExtension k⟮f⟯ F := ⟨two⟩
  have := (cl.integer_intermediate_condition k F k⟮f⟯ fun h => by
    obtain ⟨c, hc⟩ := mem_bot.1 (h ▸ mem_adjoin_simple_self k f)
    exact not_countable_image_ball c hc.symm).1
  have : Nontrivial (F ≃ₐ[k⟮f⟯] F) := Finite.one_lt_card_iff_nontrivial.1 (by
    rw [IsGalois.card_aut_eq_finrank, two]
    norm_num)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : F ≃ₐ[k⟮f⟯] F)
  have σf : σ f = f := σ.commutes (AdjoinSimple.gen k f)
  have h_ne_zero_484 : ∀ c, σ (algebraMap k F c) = algebraMap k F c := (σ.restrictScalars k).commutes
  have tr : ∀ (R : Place_1 k F) g, (R.eventually_siegel_family_estimate (SemilinearFieldEquiv.restrict_scalar_automorphism σ)).valuation_pow_degree_le_of_total_degree_le (σ g) = R.valuation_pow_degree_le_of_total_degree_le g := fun R g =>
    (cl.intermediate_algebra_condition k F F (SemilinearFieldEquiv.restrict_scalar_automorphism σ) R g).1
  have hQ : Q.eventually_siegel_family_estimate (SemilinearFieldEquiv.restrict_scalar_automorphism σ) = P := by
    by_contra h
    by_cases h' : Q.eventually_siegel_family_estimate (SemilinearFieldEquiv.restrict_scalar_automorphism σ) = Q
    · exact hσ ((cl.inertia k k⟮f⟯ F Q f⁻¹ (by rw [Q.valuation_exponent_inv_3 cl.intermediate_field_polynomial_condition_holds_6 eq_zero_of_rat_mul_integral, jet_eval]; rfl)).2 σ 1 h'
        (place_ext_of_ring_eq (by ext; rfl)) (by simp [σf]))
    · have h1 := low (Q.eventually_siegel_family_estimate (SemilinearFieldEquiv.restrict_scalar_automorphism σ))
      have h2 := tr Q f
      rw [projection_relations_vanish _ h h'] at h1
      rw [σf] at h2
      omega
  obtain ⟨D, hD1⟩ := cl.continuous_polynomial_eq k F f not_countable_image_ball
  let Y : Frame k F := ⟨f, D, hD1⟩
  have polynomial_degree_bound_1 := canonical_order_eq_order_sub_one cl hD Y P hD1 (by omega)
  have h_loc_16070 := canonical_order_eq_order_sub_one cl hD Y Q hD1 (by omega)
  have shift : ∀ c, f - algebraMap k F c ∈ galois_double_theta_translate k E := fun c => Submodule.sub_mem _ hf
    ((cl.algebraic_extension_condition_1 k F _ _).2 fun R => R.place_order_antitone (by have := e0 R; omega) (R.constant_regular_at_place cl.field_algebra_condition c))
  have key : ∀ R ∈ (Y.K.support.erase P).erase Q, Y.K R = 1 ∧ R.valuation_pow_degree_le_of_total_degree_le (f - algebraMap k F (R.val f)) = 2 := by
    intro R hR
    simp only [Finset.mem_erase, Finsupp.mem_support_iff] at hR
    have h0 := low R
    rw [projection_relations_vanish R hR.2.1 hR.1] at h0
    have h1 := (R.filtration_iff_le_valuation (sub_ne_zero.2 (not_countable_image_ball _))).1 (R.vanishing_order_sub_value cl (Or.inr h0))
    have h2 := canonical_order_eq_order_sub_one cl hD Y R (t := f - algebraMap k F (R.val f)) (by simp [Y, hD1]) (by omega)
    have h3 := hsum _ (shift (R.val f)) (sub_ne_zero.2 (not_countable_image_ball _)) {R}
    rw [Finset.sum_singleton, projection_relations_vanish R hR.2.1 hR.1] at h3
    omega
  refine ⟨σ.restrictScalars k, fun g => hQ ▸ tr Q g, (Y.K.support.erase P).erase Q, ?_, fun R hR g => ?_⟩
  · have h := cl.algebraic_extension_condition_2 k F Y
    rw [hg, CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum, ← Finset.add_sum_erase _ _ (a := P) (Finsupp.mem_support_iff.2 (by omega)),
      ← Finset.add_sum_erase _ _ (a := Q) (Finset.mem_erase.2 ⟨hPQ.symm, Finsupp.mem_support_iff.2 (by omega)⟩),
      Finset.sum_congr rfl fun R hR => (key R hR).1, Finset.sum_const, nsmul_one] at h
    omega
  · have : R.eventually_siegel_family_estimate (SemilinearFieldEquiv.restrict_scalar_automorphism σ) = R := by
      by_contra h
      have h1 := tr R (f - algebraMap k F (R.val f))
      have h2 := hsum _ (shift (R.val f)) (sub_ne_zero.2 (not_countable_image_ball _)) {R.eventually_siegel_family_estimate (SemilinearFieldEquiv.restrict_scalar_automorphism σ), R}
      rw [map_sub, σf, h_ne_zero_484] at h1
      rw [Finset.sum_pair h, h1, (key R hR).2] at h2
      have := e0 R
      have := e0 (R.eventually_siegel_family_estimate (SemilinearFieldEquiv.restrict_scalar_automorphism σ))
      omega
    have h := tr R g
    rwa [this] at h

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
