import Mathlib
import P.AnalyticCriterionOfFieldTower_M84265
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix Complex

variable {g M : ℕ}

private theorem eval_smul_of_homogeneous_ternary {ι : Type} {Q : MvPolynomial ι ℂ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) (a : ℂ) (x : ι → ℂ) :
    MvPolynomial.eval (a • x) Q = a ^ k * MvPolynomial.eval x Q := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ d.support, d i = k := by
    have := hQ (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    exists_weighted_homogeneous_monic_relation]
  ring

private theorem characteristic_locus_polynomial_vanishing (deriv_eq_sub_base_value : mutual_dependence_and_separation_1) (bracket_eq_zero_of_fixed : analytic_polynomial_hypothesis_1) {c₀ : FiniteRelationWitnesses g M}
    {T : Finset (FiniteRelationWitnesses g M)} (hcard : T.card = 4 ^ g) {W : Set (WittCoordinateLift g)}
    (hW : matrix_domain_condition (level_function_space M) W) (eva_108 : ∃ v ∈ characteristic_locus M c₀ T, sym v ∈ W) :
    (MvPolynomial.vanishingIdeal ℂ (invariant_form_coefficient M c₀ T '' {v ∈ characteristic_locus M c₀ T | sym v ∈ W})).IsPrime := by
  obtain ⟨⟨S, -, h_loc_8291⟩, -, hirr⟩ := hW
  rw [Ideal.isPrime_iff]
  refine ⟨?_, fun {f f'} hff' => ?_⟩
  · obtain ⟨v₀, hv₀, h_arg_387⟩ := eva_108
    rw [Ideal.ne_top_iff_one, MvPolynomial.mem_vanishingIdeal_iff]
    intro h
    simpa using h _ ⟨v₀, ⟨hv₀, h_arg_387⟩, rfl⟩
  · obtain ⟨F, hF, hFf⟩ := (bracket_eq_zero_of_fixed g M c₀ T hcard).1 f
    obtain ⟨F', hF', h_arg_12643⟩ := (bracket_eq_zero_of_fixed g M c₀ T hcard).1 f'
    have hclosed : ∀ G ∈ level_function_space M, Closed_1 (level_function_space M) {τ ∈ exi_130 g | G τ = 0} := fun G hG =>
      ⟨{G}, Set.singleton_subset_iff.2 hG, by ext τ; simp⟩
    have hcover : W ⊆ {τ ∈ exi_130 g | F τ = 0} ∪ {τ ∈ exi_130 g | F' τ = 0} := by
      intro τ hτ
      have h_mem_2368 : τ ∈ exi_130 g := by rw [h_loc_8291] at hτ; exact hτ.1
      have hsym : sym (scalar_tower_polynomial_comparison τ) = τ := ((deriv_eq_sub_base_value g).1 τ h_mem_2368)
      have h_mem_412 : scalar_tower_polynomial_comparison τ ∈ weight_submonoid g := by show sym (scalar_tower_polynomial_comparison τ) ∈ exi_130 g; rw [hsym]; exact h_mem_2368
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at hcon
      obtain ⟨h_mem_495, hfne⟩ := (hFf _ h_mem_412).1 (by rw [hsym]; exact hcon.1 h_mem_2368)
      obtain ⟨-, h_arg_4928⟩ := (h_arg_12643 _ h_mem_412).1 (by rw [hsym]; exact hcon.2 h_mem_2368)
      have := (MvPolynomial.mem_vanishingIdeal_iff.1 hff') _
        ⟨scalar_tower_polynomial_comparison τ, ⟨h_mem_495, by rw [hsym]; exact hτ⟩, rfl⟩
      rw [map_mul, mul_eq_zero] at this
      exact this.elim hfne h_arg_4928
    have hmem : ∀ (G : WittCoordinateLift g → ℂ) (p : MvPolynomial (Option (FiniteRelationWitnesses g M)) ℂ),
        (∀ v ∈ weight_submonoid g, (G (sym v) ≠ 0 ↔ v ∈ characteristic_locus M c₀ T ∧ MvPolynomial.eval (invariant_form_coefficient M c₀ T v) p ≠ 0)) →
        W ⊆ {τ ∈ exi_130 g | G τ = 0} →
        p ∈ MvPolynomial.vanishingIdeal ℂ (invariant_form_coefficient M c₀ T '' {v ∈ characteristic_locus M c₀ T | sym v ∈ W}) := by
      intro G p hlo_121 h_loc_13771
      refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
      rintro _ ⟨v, ⟨h_mem_495, h_le_18⟩, rfl⟩
      by_contra h_ne_zero_207
      exact (hlo_121 v h_mem_495.1).2 ⟨h_mem_495, h_ne_zero_207⟩ (h_loc_13771 h_le_18).2
    rcases hirr _ _ (hclosed F hF) (hclosed F' hF') hcover with h | h
    · exact Or.inl (hmem F f hFf h)
    · exact Or.inr (hmem F' f' h_arg_12643 h)

private theorem invariant_form_coefficient_mem (bracket_eq_zero_of_fixed : analytic_polynomial_hypothesis_1) {c₀ : FiniteRelationWitnesses g M} {T : Finset (FiniteRelationWitnesses g M)}
    (hcard : T.card = 4 ^ g) {W : Set (WittCoordinateLift g)} (hW : matrix_domain_condition (level_function_space M) W) {v : invariant_forms_submodule g}
    (wed_100 : v ∈ characteristic_locus M c₀ T) :
    invariant_form_coefficient M c₀ T v ∈ MvPolynomial.zeroLocus ℂ
            (MvPolynomial.vanishingIdeal ℂ (invariant_form_coefficient M c₀ T '' {u ∈ characteristic_locus M c₀ T | sym u ∈ W})) ↔
      sym v ∈ W := by
  refine ⟨fun hx => ?_, fun h_le_18 => MvPolynomial.zeroLocus_vanishingIdeal_le _ ⟨v, ⟨wed_100, h_le_18⟩, rfl⟩⟩
  obtain ⟨⟨S, hS, h_loc_8291⟩, -, -⟩ := hW
  have hfP : ∀ F ∈ S, ∀ f : MvPolynomial (Option (FiniteRelationWitnesses g M)) ℂ,
      (∀ u ∈ characteristic_locus M c₀ T, (F (sym u) = 0 ↔ MvPolynomial.eval (invariant_form_coefficient M c₀ T u) f = 0)) →
      f ∈ MvPolynomial.vanishingIdeal ℂ (invariant_form_coefficient M c₀ T '' {u ∈ characteristic_locus M c₀ T | sym u ∈ W}) := by
    intro F h_mem_2241 f hf
    refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
    rintro _ ⟨u, ⟨hu, h_loc_18684⟩, rfl⟩
    rw [h_loc_8291] at h_loc_18684
    exact (hf u hu).1 (h_loc_18684.2 F h_mem_2241)
  rw [h_loc_8291]
  refine ⟨wed_100.1, fun F h_mem_2241 => ?_⟩
  obtain ⟨f, hf⟩ := (bracket_eq_zero_of_fixed g M c₀ T hcard).2 F (hS h_mem_2241)
  exact (hf v wed_100).2 (hx f (hfP F h_mem_2241 f hf))

private theorem vanishing_of_polynomial_relations {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (deriv_eq_sub_base_value : mutual_dependence_and_separation_1)
    (hB : Base g M c 𝒯) {c₀ : FiniteRelationWitnesses g M} {T : Finset (FiniteRelationWitnesses g M)} (hT : T ∈ 𝒯)
    (x : Option (FiniteRelationWitnesses g M) → ℂ)
    (hx : ∀ p : MvPolynomial (Option (FiniteRelationWitnesses g M)) ℂ,
      (∀ v ∈ characteristic_locus M c₀ T, MvPolynomial.eval (invariant_form_coefficient M c₀ T v) p = 0) → MvPolynomial.eval x p = 0) :
    x ∈ invariant_form_coefficient M c₀ T '' characteristic_locus M c₀ T := by
  have hcard : T.card = 4 ^ g := hB.card T hT
  have h1 : x (some c₀) = 1 := by
    have := hx (MvPolynomial.X (some c₀) - 1) fun v wed_100 => by
      simp [invariant_form_coefficient, tangent_minor_cross_identity, wed_100.2.1]
    simpa [sub_eq_zero] using this
  have h2 : x none * ∏ i ∈ T, x (some i) = 1 := by
    have := hx (MvPolynomial.X none * ∏ i ∈ T, MvPolynomial.X (some i) - 1) fun v wed_100 => by
      obtain ⟨-, hn, hχ⟩ := wed_100
      unfold exists_bounded_eliminant_of_invariant_family at hχ
      simp only [map_sub, map_mul, map_prod, MvPolynomial.eval_X, map_one, invariant_form_coefficient, Option.elim_none,
        Option.elim_some, tangent_minor_cross_identity, exists_bounded_eliminant_of_invariant_family]
      rw [Finset.prod_div_distrib, Finset.prod_const, hcard]
      field_simp
      ring
    simpa [sub_eq_zero] using this
  have height_bound_prod : ∏ i ∈ T, x (some i) ≠ 0 := fun h => by
    rw [h, mul_zero] at h2
    exact zero_ne_one h2
  have h_mem_816 : ∀ (k : ℕ) (Q : MvPolynomial (FiniteRelationWitnesses g M) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ exi_130 g, MvPolynomial.eval (number_field_evaluation_estimate M τ) Q = 0) →
      MvPolynomial.eval (fun i => x (some i)) Q = 0 := by
    intro k Q hQ house_zero_2
    have := hx (MvPolynomial.rename some Q) fun v wed_100 => by
      rw [MvPolynomial.eval_rename]
      have h_loc_12721 : invariant_form_coefficient M c₀ T v ∘ some = (number_field_evaluation_estimate M (sym v) c₀)⁻¹ • number_field_evaluation_estimate M (sym v) := by
        funext i
        simp [invariant_form_coefficient, tangent_minor_cross_identity, div_eq_inv_mul]
      rw [h_loc_12721, eval_smul_of_homogeneous_ternary hQ, house_zero_2 _ wed_100.1, mul_zero]
    rw [MvPolynomial.eval_rename] at this
    exact this
  obtain ⟨τ, hτ, s, hs, uniform_points_of_torsion_orbit_sum⟩ := hB.image (fun i => x (some i)) ⟨T, hT, height_bound_prod⟩ h_mem_816
  have hsym : sym (scalar_tower_polynomial_comparison τ) = τ := (deriv_eq_sub_base_value g).1 τ hτ
  have hyi : ∀ i, x (some i) = s * number_field_evaluation_estimate M τ i := fun i => congrFun uniform_points_of_torsion_orbit_sum i
  have hn : number_field_evaluation_estimate M τ c₀ = s⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← hyi]; exact h1)
  have hχ : ∏ i ∈ T, x (some i) = s ^ 4 ^ g * exists_bounded_eliminant_of_invariant_family M T τ := by
    simp only [hyi, Finset.prod_mul_distrib, Finset.prod_const, hcard, exists_bounded_eliminant_of_invariant_family]
  refine ⟨scalar_tower_polynomial_comparison τ, ⟨by show sym (scalar_tower_polynomial_comparison τ) ∈ exi_130 g; rw [hsym]; exact hτ, ?_, ?_⟩, ?_⟩
  · rw [hsym, hn]
    exact inv_ne_zero hs
  · rw [hsym]
    intro h
    apply height_bound_prod
    rw [hχ, h, mul_zero]
  · funext j
    cases j with
    | none =>
      simp only [invariant_form_coefficient, Option.elim_none, hsym]
      rw [hn, eq_inv_of_mul_eq_one_left h2, hχ, inv_pow, mul_inv, div_eq_mul_inv]
    | some i =>
      simp only [invariant_form_coefficient, Option.elim_some, tangent_minor_cross_identity, hsym, hn]
      rw [div_inv_eq_mul, mul_comm, ← hyi]

theorem multivariate_analytic_criterion : analytic_polynomial_transfer_of_separation := by
  intro deriv_eq_sub_base_value bracket_eq_zero_of_fixed g M 𝒯 hL c₀ T hT W hW eva_108
  obtain ⟨-, -, _, _, _, -, -, -, -, -, hB⟩ := hL
  have hcard : T.card = 4 ^ g := hB.card T hT
  refine ⟨MvPolynomial.vanishingIdeal ℂ (invariant_form_coefficient M c₀ T '' {v ∈ characteristic_locus M c₀ T | sym v ∈ W}),
    characteristic_locus_polynomial_vanishing deriv_eq_sub_base_value bracket_eq_zero_of_fixed hcard hW eva_108, fun x hx => ?_,
    fun v wed_100 => invariant_form_coefficient_mem bracket_eq_zero_of_fixed hcard hW wed_100⟩
  refine vanishing_of_polynomial_relations deriv_eq_sub_base_value hB hT x fun p hp => hx p ?_
  refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
  rintro _ ⟨v, wed_100, rfl⟩
  exact hp v wed_100.1

end SiegelGeometry.holds_for_admissible_forms
