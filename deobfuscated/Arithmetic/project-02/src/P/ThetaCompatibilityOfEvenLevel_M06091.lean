import P.CommonFormallyEtaleHypersurfaceChart_M76733
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FieldPointFunctor

open Module IntermediateField

theorem the_104 {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (hC : Bou_101)
    (P : Place_1 k F) (a : Derivation ℤ F F) (b : Derivation ℤ k k)
    (hab : ∀ c, a (algebraMap k F c) = algebraMap k F (b c)) (hz : a P.exists_bounded_homogeneous_reduction ∈ P.R) {u : F}
    (hu : u ∈ P.R) : a u ∈ P.R :=
  (hC.field_finset_condition k F P P.exists_bounded_homogeneous_reduction a b (P.rec_101 hC.algebraic_extension_condition_3) hab).1.2 hz u hu

theorem intermediate_field_linear_independence_1 : intermediate_field_independence_condition_3 := by
  intro exists_map_of_projective_relations k F _ _ _ _ X hV
  have hC := exists_map_of_projective_relations.has_100
  have h_loc_6447 := exists_map_of_projective_relations.pairing
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  have hK0 := hC.field_algebra_condition
  have hR := hC.field_algebra_condition_4
  have hP := hC.algebraic_extension_condition_3
  have int_109 := hC.algebraic_relation
  have hI := hC.algebraic_extension_condition_1
  have hE := hC.continuous_polynomial_eq
  have hO := hC.field_algebra_condition_10
  have h_loc_11628 := hC.field_extension_condition_11
  have hnc : ∀ c : k, X.x ≠ algebraMap k F c := by
    intro c h
    have := X.hD
    rw [h, Derivation.map_algebraMap] at this
    exact zero_ne_one this
  have hx0 : X.x ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  have trace_bound_of_entry_bounds : Transcendental k X.x := by
    intro halg
    have : IsAlgClosed k := IsCurveFunctionField.is_alg_closed (F := F)
    have : FiniteDimensional k k⟮X.x⟯ := adjoin.finiteDimensional halg.isIntegral
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := k⟮X.x⟯)).2
      ⟨X.x, mem_adjoin_simple_self k X.x⟩
    exact hnc c (congrArg Subtype.val hc).symm
  let L : CartierDivisor k F := Finsupp.mapRange (fun m : ℤ => max 0 (-m)) (by simp) (hol_100 k X.x)
  have hLP : ∀ P : Place_1 k F, L P = max 0 (-P.valuation_pow_degree_le_of_total_degree_le X.x) := by
    intro P
    simp only [L, Finsupp.mapRange_apply, holomorphic_order_eq_valuation_exponent int_109 hx0 P]
  have hu : ∀ P : Place_1 k F, ∃ u : F, u ∈ P.R ∧ X.D u ≠ 0 ∧
      P.valuation_pow_degree_le_of_total_degree_le (X.D u) = 2 * max 0 (-P.valuation_pow_degree_le_of_total_degree_le X.x) ∧ ∀ a : Derivation ℤ F F, a X.x = 0 → a u = 0 := by
    intro P
    by_cases has_independent_restrictions : P.finrank_le_sum_local_contributions 0 X.x
    · refine ⟨X.x, (hR k F P _).2 has_independent_restrictions, by rw [X.hD]; exact one_ne_zero, ?_, fun a ha => ha⟩
      have h0 := (P.filtration_iff_le_valuation hx0).1 has_independent_restrictions
      rw [X.hD, P.neighborhood_condition_prod hM, max_eq_left (by omega : -P.valuation_pow_degree_le_of_total_degree_le X.x ≤ 0)]
      ring
    · have hlt : P.valuation_pow_degree_le_of_total_degree_le X.x < 0 := by
        by_contra h
        exact has_independent_restrictions (Or.inr (by omega))
      refine ⟨X.x⁻¹, (hR k F P _).2 (Or.inr (by rw [P.valuation_exponent_inv_3 hM hx0]; omega)), ?_, ?_, ?_⟩
      · rw [Derivation.leibniz_inv, X.hD, smul_eq_mul, mul_one, neg_ne_zero]
        exact pow_ne_zero _ (inv_ne_zero hx0)
      · rw [Derivation.leibniz_inv, X.hD, smul_eq_mul, mul_one, P.valuation_neg hM,
          P.valuation_exponent_pow hM (inv_ne_zero hx0), P.valuation_exponent_inv_3 hM hx0,
          max_eq_right (by omega : (0 : ℤ) ≤ -P.valuation_pow_degree_le_of_total_degree_le X.x)]
        push_cast
        ring
      · intro a ha
        rw [Derivation.leibniz_inv, ha, smul_zero]
  have hKL : ∀ P : Place_1 k F, 0 ≤ X.K P + 2 * max 0 (-P.valuation_pow_degree_le_of_total_degree_le X.x) := by
    intro P
    obtain ⟨u, h_mem_55, h_loc_14607, h_loc_6536, -⟩ := hu P
    have coordinate_height_bound_one := P.rec_101 hP
    obtain ⟨hDz, hKP⟩ := Frame.canonical_order_of_uniformizer hK0 hE hO h_loc_11628 X P coordinate_height_bound_one
    let a' : Derivation ℤ F F := ((X.D P.exists_bounded_homogeneous_reduction)⁻¹ • X.D).restrictScalars ℤ
    have ha' : ∀ f, a' f = (X.D P.exists_bounded_homogeneous_reduction)⁻¹ * X.D f := fun f => rfl
    have hk : a' P.exists_bounded_homogeneous_reduction ∈ P.R := by
      rw [ha', inv_mul_cancel₀ hDz]
      exact P.R.one_mem
    have hab : ∀ c, a' (algebraMap k F c) = algebraMap k F ((0 : Derivation ℤ k k) c) := by
      intro c
      rw [ha', Derivation.map_algebraMap, mul_zero, Derivation.zero_apply, map_zero]
    have h1 := the_104 hC P a' 0 hab hk h_mem_55
    rw [hR k F P] at h1
    have eva_108 : a' u ≠ 0 := by rw [ha']; exact mul_ne_zero (inv_ne_zero hDz) h_loc_14607
    have h2 := (P.filtration_iff_le_valuation eva_108).1 h1
    rw [ha', hM k F P _ _ (inv_ne_zero hDz) h_loc_14607, P.valuation_exponent_inv_3 hM hDz, h_loc_6536] at h2
    rw [hKP]
    linarith
  have hq : ∀ h ∈ galois_double_theta_translate k (X.K - (2 : ℤ) • L), h ∈ X.R 2 0 := by
    intro h hh
    rw [hI k F] at hh
    show h ∈ galois_double_theta_translate k ((2 : ℤ) • X.K + 0)
    rw [hI k F]
    intro P
    have h1 := hh P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hLP] at h1
    simp only [add_zero, Finsupp.smul_apply, smul_eq_mul]
    exact P.place_order_antitone (by linarith [hKL P]) h1
  have h_loc_5629 : ∀ (d : Derivation ℤ k k) (a₀ : Derivation ℤ F F), CompatibleReductionLift d a₀ → a₀ X.x = 0 →
      ∀ h ∈ galois_double_theta_translate k (X.K - (2 : ℤ) • L), ∀ P : Place_1 k F,
        X.exists_residue_specialization P (h * a₀ P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) = 0 := by
    intro d a₀ hl ha0 h hh P
    obtain ⟨u, h_mem_55, h_loc_14607, h_loc_6536, hau⟩ := hu P
    have coordinate_height_bound_one := P.rec_101 hP
    obtain ⟨hDz, hKP⟩ := Frame.canonical_order_of_uniformizer hK0 hE hO h_loc_11628 X P coordinate_height_bound_one
    let b₀ : Derivation ℤ F F := a₀ - ((a₀ P.exists_bounded_homogeneous_reduction * (X.D P.exists_bounded_homogeneous_reduction)⁻¹) • X.D).restrictScalars ℤ
    have hb₀ : ∀ f, b₀ f = a₀ f - a₀ P.exists_bounded_homogeneous_reduction * (X.D P.exists_bounded_homogeneous_reduction)⁻¹ * X.D f := fun f => rfl
    have hbz : b₀ P.exists_bounded_homogeneous_reduction ∈ P.R := by
      rw [hb₀, mul_assoc, inv_mul_cancel₀ hDz, mul_one, sub_self]
      exact P.R.zero_mem
    have hbc : ∀ c, b₀ (algebraMap k F c) = algebraMap k F (d c) := by
      intro c
      rw [hb₀, Derivation.map_algebraMap, mul_zero, sub_zero]
      exact hl c
    have hbu := the_104 hC P b₀ d hbc hbz h_mem_55
    rw [hb₀, hau a₀ ha0, zero_sub] at hbu
    have hs : P.finrank_le_sum_local_contributions 0 (a₀ P.exists_bounded_homogeneous_reduction * (X.D P.exists_bounded_homogeneous_reduction)⁻¹ * X.D u) := by
      have h1 := P.R.neg_mem _ hbu
      rw [neg_neg] at h1
      exact (hR k F P _).1 h1
    apply hC.polynomial_algebra_condition_6 k F X P
    have hh' := (hI k F _ h).1 hh P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hLP] at hh'
    have hfac : P.finrank_le_sum_local_contributions 0 (h / (X.D u * X.D P.exists_bounded_homogeneous_reduction)) := by
      by_cases h0 : h = 0
      · exact Or.inl (by simp [h0])
      · refine Or.inr ?_
        rw [P.ord_div hM h0 (mul_ne_zero h_loc_14607 hDz), hM k F P _ _ h_loc_14607 hDz, h_loc_6536]
        have h3 := (P.filtration_iff_le_valuation h0).1 hh'
        linarith
    have heq : h * a₀ P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction =
        (h / (X.D u * X.D P.exists_bounded_homogeneous_reduction)) * (a₀ P.exists_bounded_homogeneous_reduction * (X.D P.exists_bounded_homogeneous_reduction)⁻¹ * X.D u) * X.D P.exists_bounded_homogeneous_reduction := by
      field_simp
    rw [heq, hKP, neg_neg]
    have h4 := P.place_bound_const_mul hM (P.place_bound_const_mul hM hfac hs) ((P.filtration_iff_le_valuation hDz).2 le_rfl)
    simpa using h4
  have hbot : ∀ h ∈ galois_double_theta_translate k (X.K - (2 : ℤ) • L), h = 0 := by
    intro h hh
    have hqm := hq h hh
    refine hV h hqm ?_
    intro d a hla
    obtain ⟨hlift, θ, hθ, -⟩ := h_loc_6447 k F X
    obtain ⟨a₀, ⟨hlo_200, ha0⟩, -⟩ := hlift d 0
    have e1 : translated_coordinate_estimate X a h = θ d ⟨h, hqm⟩ := hθ d a hla ⟨h, hqm⟩
    have e0 : translated_coordinate_estimate X a₀ h = θ d ⟨h, hqm⟩ := hθ d a₀ hlo_200 ⟨h, hqm⟩
    rw [e1, ← e0]
    unfold translated_coordinate_estimate
    rw [finsum_congr (fun P => h_loc_5629 d a₀ hlo_200 ha0 h hh P)]
    exact finsum_zero
  have h_loc_25222 : finrank k (galois_double_theta_translate k (X.K - (2 : ℤ) • L)) = 0 := by
    have h1 : galois_double_theta_translate k (X.K - (2 : ℤ) • L) = ⊥ := (Submodule.eq_bot_iff _).2 hbot
    rw [h1, finrank_bot]
  have h_loc_4634 := hC.chart_compatibility k F X ((2 : ℤ) • L)
  have h_le_2137 : L.finrank_adjoin_le_card_of_galois_labels = (finrank k⟮X.x⟯ F : ℤ) := by
    rw [← (hC.divisor_degree_1 k F X.x hnc).2]
    unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels CartierDivisor.divisor_degree_1
    rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
  rw [h_loc_25222, CartierDivisor.integral_relation_over_fraction_field, h_le_2137] at h_loc_4634
  have := hC.field_algebra_condition_18 k F ((2 : ℤ) • L)
  have hmem : ∀ i : Fin 3, X.x ^ (i : ℕ) ∈ galois_double_theta_translate k ((2 : ℤ) • L) := by
    intro i
    rw [hI k F]
    intro P
    refine Or.inr ?_
    rw [P.valuation_exponent_pow hM hx0]
    simp only [Finsupp.smul_apply, smul_eq_mul, hLP]
    have hi : ((i : ℕ) : ℤ) ≤ 2 := by have := i.isLt; omega
    have mul_vec_mem_kernel : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := by positivity
    rcases le_or_gt 0 (P.valuation_pow_degree_le_of_total_degree_le X.x) with h | h
    · rw [max_eq_left (by omega : -P.valuation_pow_degree_le_of_total_degree_le X.x ≤ 0)]
      nlinarith
    · rw [max_eq_right (by omega : (0 : ℤ) ≤ -P.valuation_pow_degree_le_of_total_degree_le X.x)]
      nlinarith
  have hli : LinearIndependent k (fun i : Fin 3 => X.x ^ (i : ℕ)) := by
    have h1 := (Polynomial.basisMonomials k).linearIndependent.map' (Polynomial.aeval X.x).toLinearMap
      (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 trace_bound_of_entry_bounds))
    have h2 := h1.comp (fun i : Fin 3 => (i : ℕ)) Fin.val_injective
    convert h2 using 1
    funext i
    simp [Polynomial.coe_basisMonomials]
  let v : Fin 3 → galois_double_theta_translate k ((2 : ℤ) • L) := fun i => ⟨X.x ^ (i : ℕ), hmem i⟩
  have wed_100 : LinearIndependent k v := LinearIndependent.of_comp (galois_double_theta_translate k ((2 : ℤ) • L)).subtype hli
  have h3 := wed_100.fintype_card_le_finrank
  simp only [Fintype.card_fin] at h3
  push_cast at h_loc_4634
  omega

end w_arith.IntermediateFieldIndependence_2.FieldPointFunctor
