module
public import P.IntegralFamilyOverFractionField_M65005
public import P.ModelLiftingPrinciples_M92286

@[expose] public section

noncomputable section
open w_arith.AbelianHeights_1.RelativeForm_1 w_arith.AbelianHeights_1.Dual w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39 w_arith.AbelianHeights_1.Neron_1 NumberField IntermediateField
  Polynomial
open scoped NNReal ENNReal
namespace w_arith.AbelianHeights_1.RelativeForm_1
open IntermediateFieldCoordinates

def smooth_multiplier_valuation_bound : Prop := invariant_family_principle fun K _ _ L _ _ ι _ _ _ δ n g _ φ x s t => ∀ (m₀ r : ℕ) (θ θ' : Fin r → base_field),
  m₀ ≠ 0 → IntegralDualFamily K L m₀ θ θ' → ∀ c ∈ smoothMultipliers_1 K (𝓞 K) (gram_form_eq_quadratic_of_sum K φ x),
    s.v ((m₀ * n ^ (Fintype.card ι * δ + 6)) ^ g * c) * t ≤ 1

theorem finite_type_condition_of_witt_hypotheses : WittHomogeneityHypotheses → number_field_ideal_principle → arithmetic_dedekind_polynomial_condition → dedekind_extension_condition_2 → matrix_bound_dedekind_ideal_condition →
    exists_smooth_place_in_valuation_ring → ded_100 → dedekind_integrality_condition_1 → dedekind_factorization_condition_1 → exists_compatible_character_at_point → Tangent_1 → smooth_multiplier_valuation_bound := by
  intro hK h_loc_7162 h_loc_4808 h_loc_16411 h_loc_16078 hSI h_subset_62 h_loc_13705 h_loc_4634 h_loc_22416 h_le_1198 _ K _ A L _ W ι _ _ G δ n 𝒞 g φ x F _ _
    ψ s hψ hx hφ m₀ _ _ _ hm₀ hd c hc
  obtain ⟨u₀, l, Φ, h_loc_5482⟩ := 𝒞.equations
  have hn : n ≠ 0 := 𝒞.ne
  obtain ⟨L', _, J', _, θ, θ', h_mem_1872, hroots, hdiag⟩ := hd.integral_family_over_fraction_field hn fun i => (h_loc_5482 i).1
  obtain ⟨⟨w, T, hT⟩, h_mem_1006⟩ := h_loc_7162 s (Fin G × J')
  obtain ⟨h_loc_22049, hwc, hint, h_arg_14791⟩ := h_mem_1006 w T hT
  have form_nonneg_of_mem : (n : base_field) ≠ 0 := Nat.cast_ne_zero.2 hn
  set u : Fin G → ℂ := fun i => (u₀ i : ℂ) + (n : ℂ) ^ 2 * ∑ j, θ j • T (i, j) with hu
  have h_loc_4203 : AlgebraicIndependent base_field fun i : Fin G =>
      ∑ j, algebraMap base_field ℂ (θ j) * T (i, j) := by
    have h := hdiag.theta_differentiability_estimate (fun _ : Unit => 1) h_loc_22049 (fun _ _ _ => rfl) fun r r' _ => rfl
    exact h.comp (fun i : Fin G => ((), i)) (fun i i' hii => by simpa using hii)
  have h_loc_269 : AlgebraicIndependent base_field u := by
    have h := algebraic_independent_affine h_loc_4203 (fun i => (u₀ i : base_field)) (pow_ne_zero 2 form_nonneg_of_mem)
    convert h using 1
    funext i
    simp [u, Algebra.smul_def]
  obtain ⟨b, χ, analytic_polynomial_condition_of_special_linear, hbu, hχ⟩ := (h_loc_22416 K A L W ι G δ n 𝒞).2 u h_loc_269
  set y : ι → ℂ := fun i => MvPolynomial.aeval u (l i) * tangent_minor_cross_identity 𝒞.p 𝒞.f b i with hy
  have scaled_root_bound : ∀ i, (Φ i).eval₂ (MvPolynomial.aeval u).toRingHom (y i) = 0 := by
    intro i
    have h := (h_loc_5482 i).2 b analytic_polynomial_condition_of_special_linear
    rw [hbu] at h
    exact h
  have h_loc_6735 := fun i => h_loc_4634 L L' G δ n u₀ (l i) (Φ i) J' θ s w T u (y i) (h_loc_5482 i).1 hn h_mem_1872
    (hroots i)
    (fun j => (hdiag.exists_int_of_linear_tests j).2.1) hT (fun i => rfl) (scaled_root_bound i)
  have h_loc_19280 : s.v (n : base_field) ≠ 0 := (Valuation.ne_zero_iff _).2 form_nonneg_of_mem
  have hlu : ∀ i, MvPolynomial.aeval u (l i) ≠ 0 := by
    intro i h
    have h1 := (h_loc_6735 i).1
    rw [h, map_zero] at h1
    exact h_loc_19280 (le_antisymm h1 zero_le)
  have h_loc_12721 : ∀ i, s.v n * w (tangent_minor_cross_identity 𝒞.p 𝒞.f b i) ≤ 1 := by
    intro i
    calc s.v n * w (tangent_minor_cross_identity 𝒞.p 𝒞.f b i)
          ≤ w (MvPolynomial.aeval u (l i)) * w (tangent_minor_cross_identity 𝒞.p 𝒞.f b i) := by
          gcongr; exact (h_loc_6735 i).1
      _ = w (y i) := (map_mul w _ _).symm
      _ ≤ 1 := (h_loc_6735 i).2.1
  set m : ℕ := m₀ * n ^ (Fintype.card ι * δ) with hm
  have hm0 : (m : base_field) ≠ 0 :=
    Nat.cast_ne_zero.2 (mul_ne_zero hm₀ (pow_ne_zero _ hn))
  have h_loc_18188 : s.v (m : base_field) ≠ 0 := (Valuation.ne_zero_iff _).2 hm0
  set β : ℝ≥0 := (s.v (m : base_field) * s.v (n : base_field) ^ 2)⁻¹ with hβ
  choose E hE using fun k : Fin G => exists_normalized_derivation h_loc_4808 h_loc_22049
    (fun a : Fin G × J' => if a.1 = k then algebraMap base_field ℂ (θ' a.2 / (n : base_field) ^ 2) else 0)
  have h_loc_22855 : ∀ k i, E k (u i) = if k = i then 1 else 0 := by
    intro k i
    have h1 : u i = algebraMap base_field ℂ (u₀ i : base_field) + ((n : base_field) ^ 2) • ∑ j, θ j • T (i, j) := by
      simp [u, Algebra.smul_def]
    rw [h1, map_add, Derivation.map_algebraMap, zero_add, Derivation.map_smul, map_sum]
    simp only [Derivation.map_smul, hE]
    by_cases hki : k = i
    · subst hki
      simp only [ite_true, Algebra.smul_def, ← map_mul, ← map_sum]
      rw [← map_one (algebraMap base_field ℂ)]
      congr 1
      rw [← hdiag.one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    · simp [Ne.symm hki, hki]
  have h_le_3631 : ∀ k a, w (E k (T a)) ≤ β := by
    intro k a
    rw [hE]
    split_ifs
    · rw [hwc, map_div₀, map_pow, hβ, div_eq_mul_inv, mul_inv]
      gcongr
      have h1 : s.v ((m : base_field) * θ' a.2) ≤ 1 := hint _ (hdiag.exists_int_of_linear_tests a.2).2.2
      rw [map_mul] at h1
      exact (NNReal.le_inv_iff_mul_le h_loc_18188).2 (by rwa [mul_comm])
    · simp
  set E₀ : Subfield ℂ := Subfield.closure (Set.range (exists_valuation_adapted_coordinates K) ∪ Set.range T) with h_loc_16118
  have h_ne_zero_976 : ∀ a, T a ∈ E₀ := fun a => Subfield.subset_closure (Or.inr ⟨a, rfl⟩)
  have h_loc_1907 : ∀ c, exists_valuation_adapted_coordinates K c ∈ E₀ := fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
  have h_loc_9399 : Countable E₀ := by
    have := number_field_countable_2 K
    exact countable_subfield_closure ((Set.countable_range _).union (Set.countable_range _))
  have h_loc_1774 : ∀ i, u i ∈ adjoin base_field (Set.range T) := fun i =>
    add_mem (_root_.intCast_mem _ _) (mul_mem (pow_mem (_root_.natCast_mem _ _) _)
      (sum_mem fun j _ =>
        IntermediateField.smul_mem _ (subset_adjoin _ _ (Set.mem_range_self (i, j)))))
  have h_loc_18858 : ∀ i, bounded_algebraic_relation_1 u (y i) := fun i => bounded_relation_of_monic_root (h_loc_5482 i).1.monic (scaled_root_bound i)
  obtain ⟨Z, h_loc_23255, h_loc_20193⟩ := exists_factorial_multiple_mem_span L'
  obtain ⟨N, M, I, h_loc_13491, h_loc_5409, hIN, h_le_7173, hMI, h_arg_5564⟩ := h_loc_16411 w E₀ (Finset.univ.image y ∪ Z) h_loc_9399 (by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact algebraic_of_bounded_relation h_ne_zero_976 (bounded_relation_trans h_loc_1774 (h_loc_18858 i))
    · obtain ⟨q, rfl⟩ := h_loc_23255 z hz
      exact algebraic_of_bounded_relation h_ne_zero_976 (bounded_relation_of_coordinate_ratios (IntermediateField.algebraMap_mem _ q)))
  have hIM : ∀ σ ∈ I, ∀ z ∈ M, σ z = z := fun σ hσ z hz => (hMI z).1 hz σ hσ
  have h_le_1328 : ∀ σ ∈ I, ∀ a, σ (T a) = T a := fun σ hσ a => hIM σ hσ _ (h_le_7173 (h_ne_zero_976 a))
  have hIK : ∀ σ ∈ I, ∀ c, σ (exists_valuation_adapted_coordinates K c) = exists_valuation_adapted_coordinates K c := fun σ hσ c => hIM σ hσ _ (h_le_7173 (h_loc_1907 c))
  have h_loc_15040 : ∀ σ ∈ I, ∀ i,
      σ (u i) = (u₀ i : ℂ) + (n : ℂ) ^ 2 * ∑ j, σ (algebraMap base_field ℂ (θ j)) * T (i, j) := by
    intro σ hσ i
    simp [u, map_add, map_mul, map_sum, Algebra.smul_def, h_le_1328 σ hσ]
  have h_loc_1582 : ∀ ρ : ℂ ≃+* ℂ, preserves_edge_data ρ L' → preserves_edge_data ρ L := fun ρ h c => h ⟨c, h_mem_1872 c.2⟩
  have h_loc_19392 : ∀ ρ ∈ I, preserves_edge_data ρ L' → ∀ i, ρ (u i) = u i := by
    intro ρ hρ h_loc_14869 i
    rw [h_loc_15040 ρ hρ i]
    simp only [u, Algebra.smul_def]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show algebraMap base_field ℂ (θ j) = exists_valuation_adapted_coordinates L' ⟨θ j, (hdiag.exists_int_of_linear_tests j).1⟩ from rfl, h_loc_14869]
  have hPL := hK.finite_valuation_data K ℂ A (exists_valuation_adapted_coordinates K)
  have h_loc_5592 : χ.comp (algebraMap K A.coordinate_field_of_two_families) = exists_valuation_adapted_coordinates K := (hPL.2.1 _ _ hχ).1
  have h_mem_2544 : ∀ ρ ∈ I, preserves_edge_data ρ L' → (ρ : ℂ →+* ℂ).comp χ = χ := by
    intro ρ hρ h_loc_14869
    have h_loc_23522 : ∀ i, ρ (y i) = y i := fun i => (h_loc_6735 i).2.2 N ρ
      (h_loc_5409 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      (h_loc_20193 N fun z hz => h_loc_5409 _ (Finset.mem_union_right _ hz)) h_loc_14869 (h_loc_19392 ρ hρ h_loc_14869) (hIN ρ hρ)
    have h_loc_5812 : ∀ i, ρ (tangent_minor_cross_identity 𝒞.p 𝒞.f b i) = tangent_minor_cross_identity 𝒞.p 𝒞.f b i := by
      intro i
      have h1 : tangent_minor_cross_identity 𝒞.p 𝒞.f b i = y i / MvPolynomial.aeval u (l i) := by
        rw [eq_div_iff (hlu i)]
        simp only [y]
        ring
      rw [h1, map_div₀, h_loc_23522 i, fixed_aeval_of_coeff_mem (h_loc_1582 ρ h_loc_14869) (h_loc_19392 ρ hρ h_loc_14869) (h_loc_5482 i).1.exists_int_of_linear_tests.1]
    have hsend : paired_label_condition 𝒞.p ρ b b := by
      refine ⟨ρ (𝒞.p b (𝒞.f none)) / 𝒞.p b (𝒞.f none), funext fun i => ?_⟩
      have h2 : 𝒞.p b i = tangent_minor_cross_identity 𝒞.p 𝒞.f b i * 𝒞.p b (𝒞.f none) := by
        simp [tangent_minor_cross_identity, div_mul_cancel₀ _ analytic_polynomial_condition_of_special_linear]
      rw [Pi.smul_apply, smul_eq_mul, h2, map_mul, h_loc_5812 i]
      field_simp
    obtain ⟨h, hh⟩ := 𝒞.differential_action_condition ρ (h_loc_1582 ρ h_loc_14869) b b hsend
    have h3 := (hPL.2.2.2 ℂ (ρ : ℂ →+* ℂ) (exists_valuation_adapted_coordinates K) h).2 _ _ hχ
    rw [hh] at h3
    exact (hPL.2.1 _ _ hχ).2 _ h3
  have h_loc_4975 : ∀ i, bounded_algebraic_relation_1 u (tangent_minor_cross_identity 𝒞.p 𝒞.f b i) := by
    intro i
    have hl : bounded_algebraic_relation_1 u (MvPolynomial.aeval u (l i)) := bounded_relation_of_coordinate_ratios
      (IntermediateField.algebra_adjoin_le_adjoin base_field _ (by
        rw [← MvPolynomial.aeval_range]; exact ⟨l i, rfl⟩))
    have h1 : tangent_minor_cross_identity 𝒞.p 𝒞.f b i = y i / MvPolynomial.aeval u (l i) := by
      rw [eq_div_iff (hlu i)]
      simp only [y]
      ring
    rw [h1]
    refine bounded_relation_closure (S := {y i, MvPolynomial.aeval u (l i)}) ?_ _
      (div_mem (Subfield.subset_closure (by simp)) (Subfield.subset_closure (by simp)))
    rintro z (rfl | rfl)
    exacts [h_loc_18858 i, hl]
  have h_loc_10025 : ∀ z, bounded_algebraic_relation_1 u (χ z) := by
    have hBc : Countable (Subfield.closure (Set.range (exists_valuation_adapted_coordinates L) ∪
        Set.range fun a : ι × ι => 𝒞.p b a.1 / 𝒞.p b a.2)) := by
      have := number_field_countable_2 L
      exact countable_subfield_closure ((Set.countable_range _).union (Set.countable_range _))
    have h_loc_989 := (h_loc_22416 K A L W ι G δ n 𝒞).1 _ hBc (fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩))
      |>.1 b χ hχ (fun i j => Subfield.subset_closure (Or.inr ⟨(i, j), rfl⟩))
    intro z
    refine bounded_relation_closure ?_ _ (h_loc_989 z)
    rintro z (⟨c, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact bounded_relation_of_coordinate_ratios (IntermediateField.algebraMap_mem _ _)
    · have h1 : 𝒞.p b i / 𝒞.p b j = tangent_minor_cross_identity 𝒞.p 𝒞.f b i / tangent_minor_cross_identity 𝒞.p 𝒞.f b j := by
        simp only [tangent_minor_cross_identity]
        rw [div_div_div_cancel_right₀ analytic_polynomial_condition_of_special_linear]
      simp only
      rw [h1]
      refine bounded_relation_closure (S := {tangent_minor_cross_identity 𝒞.p 𝒞.f b i, tangent_minor_cross_identity 𝒞.p 𝒞.f b j}) ?_ _
        (div_mem (Subfield.subset_closure (by simp)) (Subfield.subset_closure (by simp)))
      rintro z (rfl | rfl)
      exacts [h_loc_4975 i, h_loc_4975 j]
  obtain ⟨R, _, τ, hτ1, h_loc_13156, h_inj_106, h_arg_9324⟩ := exists_edge_representatives I L'
  set t : Option R → Fin G → ℂ := fun r i => ∑ j, τ r (algebraMap base_field ℂ (θ j)) * T (i, j) with ht
  have h_loc_23521 : AlgebraicIndependent base_field (Function.uncurry t) :=
    hdiag.theta_differentiability_estimate τ h_loc_22049 (fun r r' => hIK _ (mul_mem (inv_mem (h_loc_13156 r')) (h_loc_13156 r))) h_inj_106
  set h_loc_9821 : Option R → A.coordinate_field_of_two_families →+* ℂ := fun r => (τ r : ℂ →+* ℂ).comp χ with h_loc_18004
  have h_loc_10030 : ∀ r, (h_loc_9821 r).comp (algebraMap K A.coordinate_field_of_two_families) = exists_valuation_adapted_coordinates K := by
    intro r
    rw [h_loc_18004, RingHom.comp_assoc, h_loc_5592]
    ext c
    exact hIK _ (h_loc_13156 r) c
  choose P hP using fun r => (hPL.1 (h_loc_9821 r) (h_loc_10030 r)).exists
  have h_loc_24763 : ∀ r z, bounded_algebraic_relation_1 (t r) (h_loc_9821 r z) := by
    intro r z
    refine bounded_relation_trans (fun i => ?_) (algebraic_relation_map (τ r) (h_loc_10025 z))
    rw [h_loc_15040 _ (h_loc_13156 r) i]
    exact add_mem (_root_.intCast_mem _ _) (mul_mem (pow_mem (_root_.natCast_mem _ _) _)
      (subset_adjoin _ _ (Set.mem_range_self i)))
  obtain ⟨ζ, hζ, com_102⟩ := h_loc_13705 K A g φ x R (Fin G) t P h_loc_9821 hx hφ h_loc_23521 (fun r => ⟨hP r, h_loc_24763 r⟩)
  have h_mem_2469 : ∀ σ ∈ I, ∀ z, σ (ζ z) = ζ z := by
    intro σ hσ z
    obtain ⟨π, hπ⟩ := h_arg_9324 σ hσ
    have h_loc_20373 : (σ : ℂ →+* ℂ).comp (exists_valuation_adapted_coordinates K) = exists_valuation_adapted_coordinates K := RingHom.ext (hIK σ hσ)
    have h_loc_9292 : ∀ r, A.map_points (σ : ℂ →+* ℂ) h_loc_20373 (P r) = P (π r) := by
      intro r
      have h_mem_2123 : (τ (π r))⁻¹ * (σ * τ r) ∈ I := mul_mem (inv_mem (h_loc_13156 _)) (mul_mem hσ (h_loc_13156 r))
      have h_loc_2656 := h_mem_2544 _ h_mem_2123 (hπ r)
      have h1 := (hPL.2.2.2 ℂ (σ : ℂ →+* ℂ) (exists_valuation_adapted_coordinates K) h_loc_20373).2 _ _ (hP r)
      have h2 : (σ : ℂ →+* ℂ).comp (h_loc_9821 r) = h_loc_9821 (π r) := by
        ext y
        have h4 := congrArg (fun f => τ (π r) (f y)) h_loc_2656
        change σ (τ r (χ y)) = τ (π r) (χ y)
        rw [← h4]
        change σ (τ r (χ y)) = τ (π r) ((τ (π r)).symm (σ (τ r (χ y))))
        rw [RingEquiv.apply_symm_apply]
      rw [h2] at h1
      exact (hPL.1 _ (h_loc_10030 (π r))).unique h1 (hP (π r))
    have hsum : A.map_points (σ : ℂ →+* ℂ) h_loc_20373 (∑ r, P r) = ∑ r, P r := by
      rw [map_sum]
      simp_rw [h_loc_9292]
      exact Equiv.sum_comp π P
    have h3 := (hPL.2.2.2 ℂ (σ : ℂ →+* ℂ) (exists_valuation_adapted_coordinates K) h_loc_20373).2 _ _ hζ
    rw [hsum] at h3
    exact congrArg (fun f => f z) ((hPL.2.1 _ _ hζ).2 _ h3)
  have h_mem_1411 : ∀ k (r : R) i, E k (t (some r) i) = 0 := by
    intro k r i
    have exists_bounded_lattice_generators_1 : ¬ preserves_edge_data (τ (some r)) L' := by
      intro h
      have h' := h_inj_106 (some r) none (by rw [hτ1, inv_one, one_mul]; exact h)
      exact Option.some_ne_none r h'
    have h_loc_5629 : ∀ j, E k (τ (some r) (algebraMap base_field ℂ (θ j)) * T (i, j)) =
        τ (some r) (algebraMap base_field ℂ (θ j)) * E k (T (i, j)) := by
      intro j
      obtain ⟨q, hq⟩ := map_laurent_series_algebra_map (τ (some r)) (θ j)
      rw [hq, ← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def]
    simp only [t, map_sum, h_loc_5629, hE]
    by_cases hik : i = k
    · subst hik
      simp only [ite_true]
      calc ∑ j, τ (some r) (algebraMap base_field ℂ (θ j)) * algebraMap base_field ℂ (θ' j / (n : base_field) ^ 2)
          = (∑ j, τ (some r) (algebraMap base_field ℂ (θ j)) * algebraMap base_field ℂ (θ' j)) *
              algebraMap base_field ℂ ((n : base_field) ^ 2)⁻¹ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [div_eq_mul_inv, map_mul, mul_assoc]
        _ = 0 := by rw [hdiag.zero _ (hIK _ (h_loc_13156 _)) exists_bounded_lattice_generators_1, zero_mul]
    · simp [hik]
  have h_loc_22117 : ∀ z, ζ z ∈ M := fun z => (hMI _).2 fun σ hσ => h_mem_2469 σ hσ z
  have h_mem_989 : ζ.comp (algebraMap K A.coordinate_field_of_two_families) = exists_valuation_adapted_coordinates K := (hPL.2.1 _ _ hζ).1
  obtain ⟨O, hO, h_iff_29⟩ :=
    hSI K (Fin G × J') s w T E₀ M hT rfl h_le_7173 h_arg_5564 A.coordinate_field_of_two_families g x ζ hx h_mem_989 h_loc_22117
  have hreg := hc O hO (fun r => O.algebraMap_mem r)
  have h_loc_14862 := fun k => h_loc_16078 K (Fin G × J') s w T E₀ M hT rfl h_le_7173 h_arg_5564 (E k) β (h_le_3631 k)
  have h_loc_9316 : h_loc_9821 none = χ := by
    rw [h_loc_18004]
    simp only [hτ1]
    rfl
  have hbound : ∀ I' : Fin g → Fin G, s.v (c : base_field) * w (value_1 φ x χ (E ∘ I')) ≤ β ^ g := by
    intro I'
    have h_loc_5765 : ∀ k (c' : K), (E ∘ I') k (ζ (algebraMap K A.coordinate_field_of_two_families c')) = 0 := by
      intro k c'
      rw [← RingHom.comp_apply, h_mem_989]
      exact Derivation.map_algebraMap _ _
    have h1 :=
      ((h_subset_62 K A.coordinate_field_of_two_families g (algebraMap K A.coordinate_field_of_two_families c * φ) x ζ (E ∘ I') w β).1 h_loc_5765).2
      (O : Set A.coordinate_field_of_two_families) (fun z hz => ⟨h_iff_29 z hz, fun k => h_loc_14862 (I' k) _ (h_loc_22117 z) (h_iff_29 z hz)⟩)
      (by simpa only [gram_form_eq_quadratic_of_sum, mul_smul] using hreg)
    have h2 : value_1 (algebraMap K A.coordinate_field_of_two_families c * φ) x ζ (E ∘ I') =
        exists_valuation_adapted_coordinates K c * value_1 φ x ζ (E ∘ I') := by
      simp only [value_1, map_mul, mul_assoc]
      rw [← RingHom.comp_apply ζ, h_mem_989]
    rw [h2, map_mul, show w (exists_valuation_adapted_coordinates K c) = s.v (c : base_field) from hwc _] at h1
    rcases com_102 (E ∘ I') (fun k r i => h_mem_1411 _ r i) with h | h <;> rw [h_loc_9316] at h
    · rwa [h] at h1
    · rwa [h, Valuation.map_neg] at h1
  have h_loc_17045 := h_le_1198 K A L W ι G δ n 𝒞 g φ x F ψ s hψ hx hφ w b χ E analytic_polynomial_condition_of_special_linear (by rw [hbu]; exact h_loc_269) hχ
    hwc
    (fun z hz => h_arg_14791 z (bounded_relation_trans h_loc_1774 (by rw [hbu] at hz; exact hz))) h_loc_12721
    (fun i j => by rw [hbu]; exact h_loc_22855 i j)
  set V : ℝ≥0 := Finset.univ.sup fun I' : Fin g → Fin G => w (value_1 φ x χ (E ∘ I')) with hV
  have h_mem_256 : s.v (c : base_field) * V ≤ β ^ g := by
    by_cases hc0 : s.v (c : base_field) = 0
    · simp [hc0]
    · rw [mul_comm, ← le_div_iff₀ (pos_iff_ne_zero.2 hc0)]
      exact Finset.sup_le fun I' _ =>
        (le_div_iff₀ (pos_iff_ne_zero.2 hc0)).2 (by rw [mul_comm]; exact hbound I')
  have key : s.v (m : base_field) ^ g * s.v (n : base_field) ^ (2 * g) * (s.v (c : base_field) * V) ≤ 1 := by
    calc _ ≤ s.v (m : base_field) ^ g * s.v (n : base_field) ^ (2 * g) * β ^ g := by gcongr
      _ = 1 := by
        rw [hβ, inv_pow, pow_mul, ← mul_pow,
          mul_inv_cancel₀ (pow_ne_zero _ (mul_ne_zero h_loc_18188 (pow_ne_zero _    h_loc_19280)))]
  have hsplit :
      s.v (((m₀ : base_field) * (n : base_field) ^ (Fintype.card ι * δ + 6)) ^ g * (c : base_field)) =
        (s.v (m : base_field) ^ g * s.v (n : base_field) ^ (2 * g) * s.v (c : base_field)) *
          s.v (n : base_field) ^ (4 * g) := by
    simp only [hm, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
    ring
  rw [hsplit, ENNReal.coe_mul, mul_assoc, ENNReal.coe_pow]
  calc _ ≤ ((s.v (m : base_field) ^ g * s.v (n : base_field) ^ (2 * g) * s.v (c : base_field) : ℝ≥0) : ℝ≥0∞) * V := by
        gcongr
    _ ≤ 1 := by
        rw [← ENNReal.coe_mul, ENNReal.coe_le_one_iff]
        calc _ = s.v (m : base_field) ^ g * s.v (n : base_field) ^ (2 * g) * (s.v (c : base_field) * V) := by ring
          _ ≤ 1 := key

open Module in
theorem SeparatingFormFamily.invariant_family_regular_bound (k : WittHomogeneityHypotheses) [Algebra base_field ℂ] {K L : Ground_1} [NumberField K] [NumberField L]
    {A : AbelianVariety_1 K} {W ι : Type} [AddCommGroup W] [Fintype ι] {G δ n : ℕ} (𝒞 : SeparatingFormFamily A L W ι G δ n)
    (h0 : A.dim ≠ 0) {m} (hm : m.Regular_1) {H : ℝ} (hH : affine_model_height_bound m H) :
    lang_silverman_height_bound_1 K A m (H + A.dim * (finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L -
      Real.log |(discr K : ℝ)| / finrank ℚ K) + (Fintype.card ι * δ + 6 : ℕ) * Real.log n)) := by
  have S := model_lifting_principles_1
  have extend : exists_complex_valuation_extension_1 := S.valuation_of_minpoly k
  have pow_dvd_of_mem_sup_span : number_field_ideal_principle := S.integral_of_valuation k extend
  have basis : valuation_range_and_basis_condition := S.finite_indices_of_integral k pow_dvd_of_mem_sup_span
  have fields : exists_compatible_character_at_point := S.finite_algebra_of_dedekind k S.uniform_points_dedekind_property
  have hD : smooth_multiplier_valuation_bound := finite_type_condition_of_witt_hypotheses k pow_dvd_of_mem_sup_span S.prime_absolute_value_condition_1 (S.prime_stabilizer S.uniform_points_dedekind_property (S.inertia S.decomposition))
    (S.dedekind_of_integral k pow_dvd_of_mem_sup_span) (S.dedekind_of_finite_indices k pow_dvd_of_mem_sup_span basis (S.refine_finite_indices k pow_dvd_of_mem_sup_span basis)) S.dual_integrality_2
    (S.finite_data_of_polynomials k S.prime_absolute_value_condition_1 S.exchange) (S.integral_polynomial_of_integral pow_dvd_of_mem_sup_span) fields
    (S.tangent k S.prime_absolute_value_condition_1 S.exchange S.dual_integrality_2 fields S.finite_algebra_hypothesis (S.mapped_polynomial_witt_lift k extend) S.finite_valuation_condition_37)
  have hx := ((k.dual_additive_lattice_condition K A.coordinate_field_of_two_families A.dim).1 m).1
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
  obtain ⟨m₀, r, θ, θ', hm₀, hd, e⟩ := exists_relative_discriminant_log_formula 𝒞.le
  obtain ⟨F, _, _, ψ, nonvanishing_on_closed_ball_of_frequently, hcov, trace_bound_of_entry_bounds⟩ := S.invariant k S.prime_absolute_value_condition_1 S.dual_integrality_2 (S.extend_rational_coordinates k) K A m hm h0
  have h := S.prime_field_constant k K A.coordinate_field_of_two_families F (algebraMap K base_field) ψ nonvanishing_on_closed_ball_of_frequently A.dim m
    ((m₀ * n ^ (Fintype.card ι * δ + 6)) ^ A.dim) H _ (pow_ne_zero _ (mul_ne_zero hm₀ (pow_ne_zero _ 𝒞.ne))) hcov
    (fun c hc s => by
      simpa [Function.comp_def] using hD K A L W ι G δ n 𝒞 A.dim (m.coeff : A.coordinate_field_of_two_families) _ F ψ s nonvanishing_on_closed_ball_of_frequently hx trace_bound_of_entry_bounds m₀ r θ θ'
        hm₀ hd c hc) hH le_rfl
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Real.log_pow, Real.log_mul (Nat.cast_ne_zero.2 hm₀)
    (pow_ne_zero _ (Nat.cast_ne_zero.2 𝒞.ne)), Real.log_pow, e] at h
  exact ⟨h, fun 𝒩 hN => by rwa [k.exists_scalar_transform_of_homogeneous K (𝓞 K) ⊥ A 𝒩 (Or.inl hN) A.dim (IndependentDifferentials.finrank_differentials_of_dual_tangents k.dual_intermediate_valuation_restriction hx)]⟩

end w_arith.AbelianHeights_1.RelativeForm_1
