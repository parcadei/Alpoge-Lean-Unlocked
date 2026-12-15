module
public import P.PlaceOrderMul_M45443
public import P.ExistsBasisOfAlgebraicAdjoin_M33533

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open IsDedekindDomain NumberField MvPolynomial KaehlerDifferential prime_abs_value_condition

private theorem rank_polynomial_field_extension (h_loc_5469 : number_field_integrality_condition_3) (h_loc_18171 : number_field_integral_extension_condition)
    (hLog : number_field_ideal_condition) (h_loc_4133 : relative_place_values_lower_bound) (h_arg_12851 : base_change_volume_forms_proportional)
    (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : Der_100 g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F)
    (m m₀ : AffineFunctionFieldModel L (evaluation_field hM ρ) g) (a : L) (N₁ δ : ℕ) (hN₁ : 0 < N₁)
    (h_lt_505 : ρ (X (standard_derivation_conditions hM)) ≠ 0) (hy : y ≠ 0) (ha : a ≠ 0)
    (hInt : affine_model_bound_condition hM ρ y m₀ N₁) (h_loc_12608 : rank_evaluation_degree_condition hM ρ δ)
    (complex_function_pairing : AffineFunctionFieldModel.gram_form_eq_quadratic_of_sum m = algebraMap L (evaluation_field hM ρ) a • AffineFunctionFieldModel.gram_form_eq_quadratic_of_sum m₀)
    (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L']
    (K' : Type) [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra (evaluation_field hM ρ) K']
    [IsScalarTower L L' K'] [IsScalarTower L (evaluation_field hM ρ) K']
    (w' : HeightOneSpectrum (𝓞 L'))
    (hinj : Function.Injective (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom L (evaluation_field hM ρ) K') (IsScalarTower.toAlgHom L L' K')))
    (htop : IntermediateField.adjoin L' (Set.range (algebraMap (evaluation_field hM ρ) K')) = ⊤)
    (hw' : IsAbovePlace_1 w w') :
    ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
      (∀ x : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ O) ∧
      (m.relative_place_values w w' O).Nonempty ∧ ∀ t ∈ m.relative_place_values w w' O,
        Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
          Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t := by
  set r : Der_100 g M → K' := fun c =>
    algebraMap (evaluation_field hM ρ) K' (evaluation_coordinate hM ρ c) with h_arg_1849
  have h_loc_21796 : IntermediateField.adjoin L' (Set.range r) = ⊤ := evaluation_field_scalar_extension hM ρ htop
  have hr0 : r (standard_derivation_conditions hM) = 1 := by
    simp only [h_arg_1849, evaluation_coordinate_eq_one hM ρ h_lt_505, map_one]
  have hx : IsTranscendenceBasis L' fun j =>
      algebraMap (evaluation_field hM ρ) K' (m.coord j : evaluation_field hM ρ) :=
    transcendence_basis_base_change (fun j => (m.coord j : evaluation_field hM ρ))
      m.isTranscendenceBasis hinj htop
  obtain ⟨L'', _, _, _, K'', _, _, _, _, _, _, w'', directional_valuation_bounds, h_arg_4456, h_arg_1359, idempotent_1, hx0, hu, h_loc_790⟩ :=
    h_loc_18171 L' K' g (Der_100 g M) r (standard_derivation_conditions hM) _ w' h_loc_21796 hr0 hx
  let _ : Algebra L L'' := ((algebraMap L' L'').comp (algebraMap L L')).toAlgebra
  have _ : IsScalarTower L L' L'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra (evaluation_field hM ρ) K'' :=
    ((algebraMap K' K'').comp (algebraMap (evaluation_field hM ρ) K')).toAlgebra
  let _ : Algebra L K'' := ((algebraMap L' K'').comp (algebraMap L L')).toAlgebra
  have _ : IsScalarTower (evaluation_field hM ρ) K' K'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower L L'' K'' := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap L' K'' (algebraMap L L' c) = algebraMap L'' K'' (algebraMap L' L'' (algebraMap L L' c))
    exact IsScalarTower.algebraMap_apply L' L'' K'' _
  have _ : IsScalarTower L (evaluation_field hM ρ) K'' := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap L' K'' (algebraMap L L' c) =
      algebraMap K' K'' (algebraMap (evaluation_field hM ρ) K' (algebraMap L _ c))
    rw [← IsScalarTower.algebraMap_apply L (evaluation_field hM ρ) K',
      IsScalarTower.algebraMap_apply L L' K', ← IsScalarTower.algebraMap_apply L' K' K'']
  have hw'' : IsAbovePlace_1 w w'' := inertia_degree_tower hw' h_arg_4456
  set u : Fin g → K'' := fun j => specialized_rank_value hM ρ (directional_valuation_bounds j.succ) / specialized_rank_value hM ρ (directional_valuation_bounds 0)
    with h_arg_6372
  have hu' : AlgebraicIndependent L'' u := hu
  have h_loc_24277 : specialized_rank_value hM ρ (directional_valuation_bounds 0) ≠ (0 : K'') := hx0
  have h_loc_8061 : IntermediateField.adjoin L''
      (Set.range (algebraMap (evaluation_field hM ρ) K'')) = ⊤ :=
    scalar_tower_base_change (L' := L') (K := evaluation_field hM ρ) (K' := K') htop h_arg_1359
  obtain ⟨hfd, hrank⟩ := h_loc_12608 L'' K'' directional_valuation_bounds h_loc_8061 hu'
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin L'' (Set.range u)) K'' := by
    haveI := hfd
    infer_instance
  obtain ⟨h_arg_3680, h_loc_18737, h_arg_12212, h_arg_10695⟩ := h_loc_5469 L'' K'' g u w'' hu' halg
  obtain ⟨l, hl, h_loc_20566⟩ := exists_prime_valuation_lt_one_1 w
  have h_loc_822 : w''.valuation L'' (l : L'') < 1 := by
    rw [← map_natCast (algebraMap L L'') l]
    exact (hw'' _).2 h_loc_20566
  have hlq : (l : L'') ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  obtain ⟨h_arg_7669, h_arg_8826⟩ := h_arg_10695 (l : L'') hlq h_loc_822
  have exh_100 := hLog L'' K'' g δ l u w'' (l : L'') h_arg_3680 hl h_loc_822 hu' hfd hrank h_loc_18737 h_arg_12212 hlq h_loc_822
    h_arg_7669 h_arg_8826
  obtain ⟨map_polynomial_family_comp, hyb, hsup, h_loc_15048⟩ := exists_maximal_finite_place_coordinate w y hy
  obtain ⟨B, hB⟩ := exists_basis_of_algebraic_adjoin (k := L'') u hu' halg
  have h_loc_16754 : exteriorPower.ιMulti K'' g (fun j => D L'' K'' (u j)) = exteriorPower.ιMulti K'' g B := by
    congr 1
    funext j
    exact (hB j).symm
  obtain ⟨γ, h_arg_2565⟩ : ∃ γ : K'', γ =
      algebraMap (evaluation_field hM ρ) K'' (m₀.coeff : evaluation_field hM ρ) *
        B.det (fun j => D L'' K'' (algebraMap (evaluation_field hM ρ) K''
          (m₀.coord j : evaluation_field hM ρ))) := ⟨_, rfl⟩
  have h_loc_17345 : m₀.base_change_volume_form L'' K'' = γ • exteriorPower.ιMulti K'' g B := by
    rw [AffineFunctionFieldModel.base_change_volume_form, exterior_product_eq_det_smul B, smul_smul, h_arg_2565]
  have hγ : γ ≠ 0 := by
    rw [h_arg_2565]
    refine mul_ne_zero ?_ (det_ne_zero_of_span_eq_top B _ (differentials_of_maximal_ideal_generators _ ?_))
    · refine (map_ne_zero_iff _ (algebraMap (evaluation_field hM ρ) K'').injective).2 ?_
      intro h
      exact m₀.coeff_ne_zero (by simpa using h)
    · exact number_field_tower_base_change (fun j => (m₀.coord j : evaluation_field hM ρ))
        m₀.isTranscendenceBasis.isAlgebraic_field h_loc_8061
  have h_ne_zero_394 : m₀.base_change_volume_form L'' K'' ≠ 0 := by
    rw [h_loc_17345]
    exact smul_ne_zero hγ (exterior_product_basis_ne_zero B)
  obtain ⟨Y, h_arg_7064⟩ : ∃ Y : K'', Y = algebraMap L K'' (y map_polynomial_family_comp ^ 2) := ⟨_, rfl⟩
  have hY : Y ≠ 0 := by
    rw [h_arg_7064]
    exact (map_ne_zero_iff _ (algebraMap L K'').injective).2 (pow_ne_zero 2 hyb)
  obtain ⟨β, h_arg_2672⟩ : ∃ β : K'', β = (Y * γ)⁻¹ := ⟨_, rfl⟩
  have hβ : exteriorPower.ιMulti K'' g (fun j => D L'' K'' (u j)) =
      β • (algebraMap L K'' (y map_polynomial_family_comp ^ 2) • m₀.base_change_volume_form L'' K'') := by
    rw [h_loc_16754, h_loc_17345, ← h_arg_7064, smul_smul, smul_smul, h_arg_2672, mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero hY hγ), one_smul]
  have hI := hInt L'' K'' map_polynomial_family_comp directional_valuation_bounds β hyb h_loc_24277 h_ne_zero_394 hβ
  have hcst : ∀ e : L'', w''.valuation L'' e ≤ 1 → algebraMap L'' K'' e ∈ h_arg_3680 :=
    fun e he => (h_arg_12212 e).2 he
  have h_mem_540 : ∀ j, u j ∈ h_arg_3680 := by
    intro j
    have h := (h_loc_18737 (X j)).2 (by
      intro d
      rw [MvPolynomial.coeff_X']
      split_ifs
      · simp
      · simp)
    simpa using h
  have h_loc_5238 : (N₁ : K'') * β ∈ h_arg_3680 := by
    refine mem_valuation_subring_of_integral_adjoin h_arg_3680 _ ?_ _ hI
    rintro t ((((⟨e, rfl⟩ | ⟨eval_complexity_bound, rfl⟩) | ⟨c, rfl⟩) | ⟨c, rfl⟩))
    · refine hcst _ ?_
      exact w''.valuation_le_one ⟨(e : L''), e.2⟩
    · exact hcst _ (idempotent_1 _ _)
    · show algebraMap L K'' (y c / y map_polynomial_family_comp) ∈ h_arg_3680
      rw [IsScalarTower.algebraMap_apply L L'' K'']
      exact hcst _ ((valuation_map_le_one_iff hw'' _).2 (h_loc_15048 c))
    · refine mem_valuation_subring_of_integral_adjoin h_arg_3680 _ ?_ _ (h_loc_790 c)
      rintro t (⟨e, he, rfl⟩ | ⟨j, rfl⟩)
      · exact hcst e he
      · exact h_mem_540 j
  have h_mem_2487 := h_arg_12851 g L (evaluation_field hM ρ) m m₀ a L'' K'' complex_function_pairing
  have h_mem_1075 : ∀ t ∈ m.relative_place_values w w'' h_arg_3680,
      Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
        Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t := by
    rintro t ⟨c, hc, combine_arithmetic_bounds, rfl⟩
    have hC : algebraMap L'' K'' c ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap L'' K'').injective]
      exact hc
    have hmem := top_form_basis_identity h_arg_3680 u B hB _ _ (algebraMap L K'' a) β Y (algebraMap L'' K'' c)
      ((l : K'') ^ (if δ < l then 0 else g * (2 * padicValNat l δ.factorial + 2))) (N₁ : K'')
      h_mem_2487 (h_arg_7064 ▸ hβ) h_loc_5238 exh_100 hC hY combine_arithmetic_bounds
    set E := if δ < l then 0 else g * (2 * padicValNat l δ.factorial + 2) with hE
    have hint : w''.valuation L'' (algebraMap L L'' (((l ^ E : ℕ) : L) * N₁ * a) /
        (c * algebraMap L L'' (y map_polynomial_family_comp ^ 2))) ≤ 1 := by
      refine (h_arg_12212 _).1 ?_
      convert hmem using 1
      simp only [map_div₀, map_mul, map_natCast, map_pow, Nat.cast_pow, h_arg_7064,
        ← IsScalarTower.algebraMap_apply L L'' K'']
    rw [hsup]
    have hdvd : l ^ E * N₁ ∣ N₁ * δ.factorial ^ (4 * g) := by
      rw [mul_comm (l ^ E)]
      exact mul_dvd_mul_left _ (prime_pow_dvd_factorial_pow g δ l hl)
    exact place_order_scaled_product_bound hw'' a (y map_polynomial_family_comp) c (l ^ E) N₁ _ ha hyb hc
      (pow_ne_zero _ hl.ne_zero) hN₁.ne'
      (mul_ne_zero hN₁.ne' (pow_ne_zero _ (Nat.factorial_ne_zero _))) hdvd hint
  obtain ⟨h_loc_2702, h_arg_1336⟩ := h_loc_4133 g L (evaluation_field hM ρ) m w _ L' L'' K' K'' w' w'' h_arg_3680
    h_arg_4456 h_arg_12212 h_mem_1075
  have h_le_1960 := abs_norm_ne_zero_and_valuation_lt_one w
  have h_loc_21562 : ((Ideal.absNorm w.asIdeal : ℕ) : L'') ≠ 0 := by
    rw [← map_natCast (algebraMap L L'')]
    rw [ne_eq, map_eq_zero_iff _ (algebraMap L L'').injective]
    exact h_le_1960.1
  have h_loc_3474 : w''.valuation L'' ((Ideal.absNorm w.asIdeal : ℕ) : L'') < 1 := by
    rw [← map_natCast (algebraMap L L'')]
    exact (hw'' _).2 h_le_1960.2
  obtain ⟨h_loc_15881, -⟩ := h_arg_10695 _ h_loc_21562 h_loc_3474
  have h_loc_11972 : ∀ x : K', ∃ k : ℕ,
      algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ h_arg_3680.comap (algebraMap K' K'') := by
    intro x
    obtain ⟨k, hk⟩ := h_loc_15881 (algebraMap K' K'' x)
    refine ⟨k, ?_⟩
    change algebraMap K' K'' (algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x) ∈ h_arg_3680
    convert hk using 1
    simp only [map_mul, map_pow, map_natCast]
  refine ⟨h_arg_3680.comap (algebraMap K' K''), h_loc_2702, h_loc_11972, ?_, h_arg_1336⟩
  have h_loc_7303 : ∀ j, algebraMap (evaluation_field hM ρ) K' (m.coord j : evaluation_field hM ρ) ≠ 0 :=
    fun j => hx.1.ne_zero j
  set nilpotent_ad_exp : Fin g → K'ˣ := fun j => Units.mk0 _ (h_loc_7303 j)
  obtain ⟨k, hk⟩ := h_loc_11972 (algebraMap (evaluation_field hM ρ) K' (m.coeff : evaluation_field hM ρ) *
    ∏ j, (nilpotent_ad_exp j : K'))
  have h_loc_10066 : ((Ideal.absNorm w.asIdeal : ℕ) : L') ≠ 0 := by
    rw [← map_natCast (algebraMap L L')]
    rw [ne_eq, map_eq_zero_iff _ (algebraMap L L').injective]
    exact h_le_1960.1
  refine ⟨_, ((Ideal.absNorm w.asIdeal : ℕ) : L')⁻¹ ^ k, pow_ne_zero _ (inv_ne_zero h_loc_10066),
    ⟨1, fun _ => _, fun _ => nilpotent_ad_exp, fun _ => hk, ?_⟩, rfl⟩
  rw [AffineFunctionFieldModel.base_change_volume_form, Fin.sum_univ_one, smul_smul]
  dsimp only
  rw [show (fun j => D L' K' (algebraMap (evaluation_field hM ρ) K'
      (m.coord j : evaluation_field hM ρ))) = fun j => D L' K' ((nilpotent_ad_exp j : K'ˣ) : K') from rfl,
    wedge_eq_prod_smul_log_wedge]
  congr 1
  rw [← mul_assoc, IsScalarTower.algebraMap_apply L L' K', ← map_mul, map_pow, map_natCast,
    ← mul_pow, inv_mul_cancel₀ h_loc_10066, one_pow, map_one, one_mul]

theorem number_field_dedekind_estimate : relative_place_bound_of_ideal_estimates := by
  intro h_loc_5469 h_loc_18171 hLog h_loc_4133 h_arg_12851 g M hM L _ _ y F _ _ ρ m m₀ a N₁ δ h_lt_505 hy ha hN₁ hInt
    h_loc_12608 complex_function_pairing w L' _ _ _ K' _ _ _ _ _ _ w' hinj htop hw'
  exact rank_polynomial_field_extension h_loc_5469 h_loc_18171 hLog h_loc_4133 h_arg_12851 g M hM L y F ρ m m₀ a N₁ δ hN₁ h_lt_505
    hy ha hInt h_loc_12608 complex_function_pairing w L' K' w' hinj htop hw'

end w_arith.AbelianHeights_1
