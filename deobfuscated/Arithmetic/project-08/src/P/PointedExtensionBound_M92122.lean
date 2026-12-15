module
public import P.ConjugateEntryNormBound_M69478
public import P.FinitePlaceOrderAlgebraMap_M44089

@[expose] public section

noncomputable section

namespace w_arith.Variants_1.is_surjective_mod_prime

open AbcStatement_1 Corollaries_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

namespace integral_weierstrass_condition_1

variable {F : Type} [Field F] [NumberField F]

theorem formally_etale_derivation_extension {K : Type} [Field K] (σ : K →+* ℂ) :
    ∃ ι : AlgebraicClosure K →+* ℂ, ∀ a, ι (algebraMap K _ a) = σ a := by
  let _ := σ.toAlgebra
  exact ⟨(IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).toRingHom,
    fun a ↦ (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).commutes a⟩

theorem map_rational_shadow_estimate (W : WeierstrassCurve F) (φ : F →+* ℂ) :
    1728 * φ W.Δ = φ W.c₄ ^ 3 - φ W.c₆ ^ 2 := by
  have h := congrArg φ W.c_relation
  simpa [map_ofNat] using h

theorem map_c_four_cube_ne_c_six_sq_1 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (φ : F →+* ℂ) :
    φ W.c₄ ^ 3 ≠ φ W.c₆ ^ 2 := by
  intro h
  have h1 := map_rational_shadow_estimate W φ
  rw [h, sub_self, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · norm_num at h1
  · exact hΔ ((map_eq_zero φ).1 h1)

theorem map_j_invariants (W : WeierstrassCurve F) (φ : F →+* ℂ) :
    φ (jInv_1 W) = 1728 * φ W.c₄ ^ 3 / (φ W.c₄ ^ 3 - φ W.c₆ ^ 2) := by
  rw [← map_rational_shadow_estimate, jInv_1, map_div₀, map_pow, mul_div_mul_left _ _ (by norm_num : (1728 : ℂ) ≠ 0)]

theorem embedded_j_mul_discriminant (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (φ : F →+* ℂ) (τ : ℍ)
    (μ : ℂ) (hM : vojta_estimate_condition (φ W.c₄) (φ W.c₆) τ μ) :
    φ (jInv_1 W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 := by
  obtain ⟨hμ, h4, abv_100⟩ := hM
  have hD : φ W.Δ = μ ^ 12 * ModularForm.discriminant τ := by
    have h1 := map_rational_shadow_estimate W φ
    rw [h4, abv_100, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq] at *
    linear_combination h1 / 1728
  have h_loc_21985 : φ W.Δ ≠ 0 := (map_ne_zero φ).2 hΔ
  have hd : ModularForm.discriminant τ ≠ 0 := by
    intro h; rw [h, mul_zero] at hD; exact h_loc_21985 hD
  rw [jInv_1, map_div₀, map_pow, hD, h4]
  field_simp

theorem prime_order_le_finrank (w : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime)
    (wed_100 : w.valuation F (p : F) < 1) : finite_place_order w (p : F) ≤ finrank ℚ F := by
  rw [w_arith.number_field_dedekind_domain_condition.number_field_valuation_comparison_condition_1.fractional_ideal_criterion F w p hp wed_100]
  have := w_arith.number_field_dedekind_domain_condition.number_field_valuation_comparison_condition_1.order_of_prime_eq_ramification_idx.lies_over_span_prime_of_valuation w hp wed_100
  have : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  let _ : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)) := Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 F)
  rw [NumberField.RingOfIntegers.rank] at hsum
  have hle : w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ ≤ finrank ℚ F := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F) ↦
      P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨w.asIdeal, w.isPrime, inferInstance⟩ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F)))
  have hf : 0 < w.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos _ ℤ
  have : w.asIdeal.ramificationIdx ℤ ≤ finrank ℚ F := le_trans (Nat.le_mul_of_pos_right _ hf) hle
  exact_mod_cast this

theorem finite_place_eval_bound {x : F} (h : ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F x ≤ 1)
    (v : FinitePlace F) : v x ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal _)).2 (h _)

theorem prime_reduction_large_j (h_loc_24474 : modular_torsion_condition) (W : WeierstrassCurve F) {p : ℕ}
    (w : HeightOneSpectrum (𝓞 F)) (hΔ : W.Δ ≠ 0) (hp : p.Prime) (h_le_6587 : 20 ≤ p)
    (hd : 2 * finrank ℚ F + 1 < p) (hN : weierstrass_reduction_condition_at_nat W p)
    (hj : 1 < w.valuation F (jInv_1 W)) (wed_100 : w.valuation F (p : F) ≠ 1) : False := by
  have hle : w.valuation F (p : F) ≤ 1 := by
    simpa using w.valuation_le_one (K := F) (p : 𝓞 F)
  have hlt := lt_of_le_of_ne hle wed_100
  have h1 := h_loc_24474 F W p w hΔ hp h_le_6587 hd hN hlt
  have h2 := prime_order_le_finrank w hp hlt
  have h3 : finite_place_order w (jInv_1 W) ≤ -1 := by
    have h0 : w.valuation F (jInv_1 W) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hj)
    have h4 := (WithZero.log_lt_log one_ne_zero h0).2 hj
    rw [WithZero.log_one] at h4
    unfold finite_place_order
    omega
  have hp2 : (20 : ℤ) ≤ p := by exact_mod_cast h_le_6587
  have hd' : 2 * (finrank ℚ F : ℤ) + 1 < p := by exact_mod_cast hd
  have hP : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hP]

theorem pointed_extension_bound {x : F} {M : ℝ} (hfin : ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F x ≤ 1)
    (hinf : ∀ σ : F →+* ℂ, log (max 1 ‖σ x‖) ≤ M) : ht x ≤ M := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hf : ∑ᶠ v : FinitePlace F, log⁺ (v x) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun v ↦ (posLog_eq_zero_iff _).2 (by
      rw [abs_of_nonneg (apply_nonneg _ _)]; exact finite_place_eval_bound hfin v)
  have hi : ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v x) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * M := by
    refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [posLog_eq_log_max_one (apply_nonneg _ _), ← InfinitePlace.norm_embedding_eq]
    exact hinf _
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * M = finrank ℚ F * M := by
    rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq]
    push_cast
    rfl
  unfold ht
  rw [NumberField.logHeight₁_eq, hf, add_zero, div_le_iff₀ hd, mul_comm]
  exact hi.trans hsum.le

private def field_cardinality_bound (m : ℕ) : ℕ := 2 ^ m

private theorem two_pow_le_field_bound (m : ℕ) (h : 16 ≤ m) : (2 : ℕ) ^ 16 ≤ field_cardinality_bound m :=
  Nat.pow_le_pow_right (by norm_num) h

theorem le_recursive_complexity_bound : (2 : ℕ) ^ 16 ≤ weierstrass_degree_bound_1 := two_pow_le_field_bound (2 ^ 160) (by norm_num)

theorem log_prime_ge_eight {p : ℕ} (hp : weierstrass_degree_bound_1 ≤ p) : 8 ≤ log p := by
  have h_lt_382 : (2 : ℝ) ^ 16 ≤ p := by
    exact_mod_cast le_recursive_complexity_bound.trans hp
  have h := Real.log_le_log (by positivity) h_lt_382
  rw [Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h
  linarith

theorem twenty_mul_le_scaled_square {p : ℕ} (hp : weierstrass_degree_bound_1 ≤ p) : 20 ≤ p := by
  have := le_recursive_complexity_bound
  omega

theorem tagged_matrix_transfer {L : ℝ} (hL : 8 ≤ L) : 7 * L ^ 20 + 100 ≤ L ^ 21 := by
  have h1 : (100 : ℝ) ≤ L ^ 20 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 20)
  have h2 : 8 * L ^ 20 ≤ L * L ^ 20 := mul_le_mul_of_nonneg_right hL (by positivity)
  have h3 : L ^ 21 = L * L ^ 20 := by ring
  linarith

theorem representation_neg_one_square {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) :
    ρ (-1) * ρ (-1) = 1 := by
  rw [← map_mul]; simp

theorem tensor_action_mul_right {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (g : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    tensor_action_1 ρ g (fun y ↦ φ y * c) x = tensor_action_1 ρ g φ x * c := by
  simp only [tensor_action_1, Finset.sum_mul, mul_assoc]

theorem tensor_neg_one_period_action {p n s k : ℕ} [Fact p.Prime] (hMod : weierstrass_character_condition_1) {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (h_le_6587 : 20 ≤ p) (hT : torsion_bound_condition_1 p n s k)
    (hS : modular_weight_condition_1 n κ) (hW : representation_condition ρ) (τ : ℍ) :
    tensor_action_1 ρ (-1) (period_coordinate_value κ τ) = period_coordinate_value κ τ := by
  have hk : Even k := by
    rcases hT.2.2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  funext x
  have h := (hMod p n s k κ ρ h_le_6587 hT hS hW).1 (-1) τ x
  have hη : ModularForm.eta τ ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.2)
  have hl : ((fun τ ↦ torsion_coordinate_value κ s τ x) ∣[(k : ℤ)] (-1 : SL(2, ℤ))) τ = torsion_coordinate_value κ s τ x := by
    have hd : denom (SpecialLinearGroup.toGL (-1 : SL(2, ℤ))) (τ : ℂ) = -1 := by
      simp [denom, SpecialLinearGroup.toGL]
    have hz : (-1 : ℂ) ^ (-(k : ℤ)) = 1 := by
      rw [_root_.zpow_neg, zpow_natCast, hk.neg_one_pow, inv_one]
    rw [ModularForm.SL_slash_apply, hd, ModularGroup.SL_neg_smul, one_smul, hz, mul_one]
  have hm : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    ext i j; simp
  rw [hl, hm] at h
  have h' := tensor_action_mul_right ρ (-1) (period_coordinate_value κ τ) (ModularForm.eta τ ^ s) x
  have h'' : period_coordinate_value κ τ x * ModularForm.eta τ ^ s =
      tensor_action_1 ρ (-1) (period_coordinate_value κ τ) x * ModularForm.eta τ ^ s := by
    rw [← h']; exact h
  exact (mul_right_cancel₀ hη h'').symm

end integral_weierstrass_condition_1

open integral_weierstrass_condition_1 in
theorem integral_weierstrass_condition_holds : integral_weierstrass_condition_1 := by
  intro filtered_interpolant h_loc_24474 h_loc_16694 hMod h_loc_2794 F _ _ W p n s k _ κ ρ hΔ h_le_2507 hd hN hT hS hW
  have h_le_6587 := twenty_mul_le_scaled_square h_le_2507
  have hp : p.Prime := Fact.out
  by_cases h_loc_23654 : ∃ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (jInv_1 W)
  · obtain ⟨w, hw⟩ := h_loc_23654
    by_cases wed_100 : w.valuation F (p : F) = 1
    · right
      obtain ⟨ι, -⟩ := formally_etale_derivation_extension (Classical.arbitrary (InfinitePlace F)).embedding
      obtain ⟨τ, μ, hτ, hM, -, -⟩ := hMod (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆))
        (map_c_four_cube_ne_c_six_sq_1 W hΔ (ι.comp (algebraMap F _)))
      exact ⟨ι, τ, μ, hτ, hM, fun J blo_104 ↦ filtered_interpolant p n s k κ ρ J F (ι.comp (algebraMap F _)) (jInv_1 W) τ w
        h_le_2507 hT hS hW blo_104 (embedded_j_mul_discriminant W hΔ (ι.comp (algebraMap F _)) τ μ hM) hw wed_100⟩
    · exact (prime_reduction_large_j h_loc_24474 W w hΔ hp h_le_6587 hd hN hw wed_100).elim
  · push Not at h_loc_23654
    by_cases h_loc_18716 : ∀ σ : F →+* ℂ, log (max 1 ‖σ (jInv_1 W)‖) ≤ 7 * log p ^ 20 + 100
    · exact Or.inl ((pointed_extension_bound h_loc_23654 h_loc_18716).trans (tagged_matrix_transfer (log_prime_ge_eight h_le_2507)))
    · right
      push Not at h_loc_18716
      obtain ⟨σ, hσ⟩ := h_loc_18716
      obtain ⟨ι, hι⟩ := formally_etale_derivation_extension σ
      obtain ⟨τ, μ, hτ, hM, -, exh_100⟩ := hMod (σ W.c₄) (σ W.c₆) (map_c_four_cube_ne_c_six_sq_1 W hΔ σ)
      rw [← map_j_invariants] at exh_100
      have has_fderiv_at_im_of_has_deriv_at : log p ^ 20 ≤ τ.im := by linarith
      refine ⟨ι, τ, μ, hτ, by rw [hι, hι]; exact hM, fun J blo_104 ↦ ?_⟩
      exact h_loc_16694 p n κ ρ J τ h_le_2507 hT.1 hS hW (representation_neg_one_square ρ) (tensor_neg_one_period_action h_loc_2794 h_le_6587 hT hS hW τ)
        blo_104 hτ has_fderiv_at_im_of_has_deriv_at

end w_arith.Variants_1.is_surjective_mod_prime
