import P.MajorantIterateMono_M40982
import P.HeightMulLe_M26584
import P.NumberFieldPolynomialBoundHolds_M93010

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V.is_adapted_family PrimePowerWindowBounds
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Fintype (card)

set_option maxHeartbeats 400000 in
open analytic_image_condition_3 in
theorem arithmetic_specialization : polynomial_specialization_condition_4 := by
  intro denominator G G' hGG' bounded_representation_of_valuation_tests merge presentation_relation input h_arg_8081 quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d
    g δ C0 r hW hn h_arg_10366 h_loc_17562 hsize hcov hδ analytic_geometry hr
  classical
  have exists_bihomogeneous_coordinates := number_field_polynomial_bound_holds_6
  have hG := hGG'.1
  have it : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => maj_100 hG g h
  have hle : ∀ i, g ≤ G^[i] g := fun i => it (Nat.zero_le i)
  have hsucc : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have h_loc_23712 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have prime_bound_le : 0 < δ := by by_contra! h; nlinarith
  have hr0 : 0 < r := by by_contra! h; nlinarith
  have h0 : ∀ x, x ≤ g → x ≤ G^[0] g := fun _ h => h
  have hnk : n * k ≤ G^[1] g :=
    (add_mul_le_later_iterate_1 hG (h0 n (by omega)) (h0 k (by omega)) (m := 1) (by norm_num)
      (by norm_num)).2
  have h_loc_8005 : n * k + e + card ζ + card φ ≤ G^[2] g := by
    have := (add_mul_le_later_iterate_1 hG hnk (h0 (e + card ζ + card φ) (by omega)) (m := 2)
      (by norm_num) (by norm_num)).1
    omega
  obtain ⟨den, cof, num, hden, h_loc_11972, hnum, hpres⟩ :=
    presentation_relation γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (G^[2] g) hW h_loc_8005 (invariant_family_condition_mono (hle 2) hcov)
  rw [hsucc] at hden h_loc_11972 hnum
  have hk' := input γ σ ν ζ φ 𝒜 n k e (G^[3] g) den cof num hn hW hpres
    (by have := hle 3; omega) (invariant_family_condition_mono (hle 3) hcov) hden h_loc_11972 hnum
  rw [hsucc] at hk'
  obtain ⟨FiniteReductionBounds, h_loc_13822⟩ : ∃ FiniteReductionBounds : ℕ, FiniteReductionBounds = G (2 * g) * (1 + card (Option (γ ⊕ (σ ⊕ ν))) * g) := ⟨_, rfl⟩
  have h_le_3336 : FiniteReductionBounds ≤ G^[4] g := by
    have h2g := (add_mul_le_later_iterate_1 hG (h0 g le_rfl) (h0 g le_rfl) (m := 1) (by norm_num)
      (by norm_num)).1
    have differential_eq : G (2 * g) ≤ G^[2] g := by rw [← hsucc]; exact hG.1 (by omega)
    have hm : card (Option (γ ⊕ (σ ⊕ ν))) ≤ G^[1] g := by
      have := (add_mul_le_later_iterate_1 hG (h0 g le_rfl) (h0 1 hg1) (m := 1) (by norm_num)
        (by norm_num)).1
      simp only [Fintype.card_option, Fintype.card_sum]
      omega
    have exists_homogeneous_specialization := (add_mul_le_later_iterate_1 hG hm (h0 g le_rfl) (m := 2) (by norm_num) (by norm_num)).2
    have h_loc_5121 := (add_mul_le_later_iterate_1 hG (h0 1 hg1) exists_homogeneous_specialization (m := 3) (by norm_num) (by norm_num)).1
    rw [h_loc_13822]
    exact (add_mul_le_later_iterate_1 hG differential_eq h_loc_5121 (m := 4) (by norm_num) (by norm_num)).2
  have h_le_2714 : card ζ + card φ + d + n * k ≤ G^[4] g := by
    have := (add_mul_le_later_iterate_1 hG hnk (h0 (card ζ + card φ + d) (by omega)) (m := 2)
      (by norm_num) (by norm_num)).1
    have := it (show 2 ≤ 4 by norm_num)
    omega
  obtain ⟨NormalizedWeightCoordinates, h_arg_6057, h_loc_4948⟩ := merge ζ φ d (n * k) (G^[4] g) (FiniteReductionBounds : ℝ) h_le_2714 (by exact_mod_cast h_le_3336)
  rw [hsucc] at h_arg_6057
  obtain ⟨km, global_bound_of_local_estimates_1⟩ : ∃ km : ℕ, km = G^[6] g := ⟨_, rfl⟩
  have hkk' : G^[4] g ≤ km := global_bound_of_local_estimates_1 ▸ it (by norm_num)
  have h_le_515 : k + 1 ≤ km := by
    have := (add_mul_le_later_iterate_1 hG (h0 k (by omega)) (h0 1 hg1) (m := 1) (by norm_num)
      (by norm_num)).1
    have := it (show 1 ≤ 6 by norm_num)
    omega
  have h_lt_412 : 0 < km := by omega
  have h_le_8793 : NormalizedWeightCoordinates ≤ km := global_bound_of_local_estimates_1 ▸ h_arg_6057.trans (it (by norm_num))
  have h_le_8638 : 2 * d * card (σ ⊕ ν) * g ≤ km := by
    have h_loc_17252 := (add_mul_le_later_iterate_1 hG (h0 d (by omega)) (h0 d (by omega)) (m := 1) (by norm_num)
      (by norm_num)).1
    have hc := (add_mul_le_later_iterate_1 hG (show 2 * d ≤ G^[1] g by omega)
      (h0 (card (σ ⊕ ν)) (by rw [Fintype.card_sum]; omega)) (m := 2) (by norm_num) (by norm_num)).2
    have := (add_mul_le_later_iterate_1 hG hc (h0 g le_rfl) (m := 3) (by norm_num) (by norm_num)).2
    have := it (show 3 ≤ 6 by norm_num)
    omega
  have h_le_4912 : d * card γ ≤ km := by
    have := (add_mul_le_later_iterate_1 hG (h0 d (by omega)) (h0 (card γ) (by omega)) (m := 1)
      (by norm_num) (by norm_num)).2
    have := it (show 1 ≤ 6 by norm_num)
    omega
  have h_loc_6575 : 2 * g ≤ km := by
    have := (add_mul_le_later_iterate_1 hG (h0 g le_rfl) (h0 g le_rfl) (m := 1) (by norm_num)
      (by norm_num)).1
    have := it (show 1 ≤ 6 by norm_num)
    omega
  have h_loc_4368 : n + km + d + e + card (Option γ) + card (IndependentTriple (σ ⊕ ν) φ) +
      card (pol_104 ζ φ) + card (Option σ) ≤ G^[7] g := by
    have h_loc_14487 : (g + 2) ^ 3 ≤ G^[1] g :=
      (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ g + 2)).trans (hG.2 g)
    have h_loc_8490 : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    have h_mem_588 : n + d + e + card (Option γ) + card (IndependentTriple (σ ⊕ ν) φ) + card (pol_104 ζ φ) +
        card (Option σ) ≤ G^[1] g := by
      simp only [is_adapted_family.IndependentTriple, is_adapted_family.pol_104, Fintype.card_option, Fintype.card_sum,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      nlinarith
    have := (add_mul_le_later_iterate_1 hG (le_of_eq global_bound_of_local_estimates_1) h_mem_588 (m := 7) (by norm_num) (by norm_num)).1
    omega
  have hrM : 1 ≤ ((G^[7] g : ℕ) : ℝ) * r := by
    have : (g : ℝ) ≤ G^[7] g := by exact_mod_cast hle 7
    nlinarith
  obtain ⟨h_arg_8200, h_le_5234, h_arg_723⟩ := bounded_representation_of_valuation_tests (Option γ) (IndependentTriple (σ ⊕ ν) φ) (pol_104 ζ φ) (Option σ) den num
    IndependentTriple.exists_torsion_scalar_translate (.inr (.inr 0)) n km d e (G^[7] g) r hn h_lt_412 h_loc_4368
    (bounded_of_lift (it (by norm_num)) hden) (fun l => bounded_of_lift (it (by norm_num)) (hnum l)) hrM
  rw [hsucc] at h_le_5234
  have h_lt_453 : 0 < h_arg_8200 := by
    by_contra! h
    have : ((G^[8] g : ℕ) : ℝ) * h_arg_8200 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_le_5247 : G^[99] g ≤ G' g := hGG'.2 g
  have h_le_3571 : (2 * d * card γ + 1) * G^[8] g ≤ G' g := by
    have h1 : 2 * d * card γ + 1 ≤ G^[8] g := by
      have h_loc_17252 := (add_mul_le_later_iterate_1 hG (h0 d (by omega)) (h0 d (by omega)) (m := 1)
        (by norm_num) (by norm_num)).1
      have hc := (add_mul_le_later_iterate_1 hG (show 2 * d ≤ G^[1] g by omega) (h0 (card γ) (by omega))
        (m := 2) (by norm_num) (by norm_num)).2
      have := (add_mul_le_later_iterate_1 hG hc (h0 1 hg1) (m := 3) (by norm_num) (by norm_num)).1
      have := it (show 3 ≤ 8 by norm_num)
      omega
    exact ((add_mul_le_later_iterate_1 hG h1 le_rfl (m := 9) (by norm_num) (by norm_num)).2.trans
      (it (by norm_num))).trans h_le_5247
  have h_le_337 : g * (2 * (d + 1) * NormalizedWeightCoordinates + 1) ≤ G' g := by
    have h_loc_17252 := (add_mul_le_later_iterate_1 hG (h0 (d + 1) (by omega)) (h0 (d + 1) (by omega)) (m := 1)
      (by norm_num) (by norm_num)).1
    have hN := (add_mul_le_later_iterate_1 hG (show 2 * (d + 1) ≤ G^[1] g by omega) h_arg_6057 (m := 6)
      (by norm_num) (by norm_num)).2
    have hN1 := (add_mul_le_later_iterate_1 hG hN (h0 1 hg1) (m := 7) (by norm_num) (by norm_num)).1
    exact ((add_mul_le_later_iterate_1 hG (h0 g le_rfl) hN1 (m := 8) (by norm_num) (by norm_num)).2.trans
      (it (by norm_num))).trans h_le_5247
  have h_loc_21313 : (NormalizedWeightCoordinates : ℝ) ≤ km := by exact_mod_cast h_le_8793
  have det_ne_zero_1 : 2 * d * Fintype.card (σ ⊕ ν) * (g : ℝ) ≤ km := by exact_mod_cast h_le_8638
  have h_loc_24560 : (d : ℝ) * Fintype.card γ ≤ km := by exact_mod_cast h_le_4912
  have h_loc_21150 : (0 : ℝ) < km := by exact_mod_cast h_lt_412
  have h_loc_21883 : 1 / (km : ℝ) ≤ δ / 2 := by
    have : (2 * g : ℝ) ≤ km := by exact_mod_cast h_loc_6575
    rw [div_le_div_iff₀ h_loc_21150 two_pos]
    nlinarith
  obtain ⟨family_projection_1, h_lt_505⟩ : ∃ family_projection_1 : ℝ,
      family_projection_1 = min 1 (min (h_arg_8200 / (2 * d * Fintype.card γ + 1)) (δ / (2 * (d + 1) * NormalizedWeightCoordinates + 1))) := ⟨_, rfl⟩
  have h_lt_546 : 0 < family_projection_1 := by rw [h_lt_505]; positivity
  have h_le_7990 : family_projection_1 ≤ 1 := by rw [h_lt_505]; exact min_le_left _ _
  have h_le_193 : family_projection_1 ≤ h_arg_8200 / (2 * d * Fintype.card γ + 1) := by
    rw [h_lt_505]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h_le_3403 : family_projection_1 ≤ δ / (2 * (d + 1) * NormalizedWeightCoordinates + 1) := by
    rw [h_lt_505]; exact (min_le_right _ _).trans (min_le_right _ _)
  have h_le_418 : 2 * d * Fintype.card γ * family_projection_1 ≤ h_arg_8200 := by
    have := (le_div_iff₀ (by positivity)).mp h_le_193
    linear_combination this + h_lt_546.le
  have h_loc_320 : ((d : ℝ) + 1) * NormalizedWeightCoordinates * family_projection_1 ≤ δ / 2 := by
    have := (le_div_iff₀ (by positivity)).mp h_le_3403
    linear_combination this / 2 + h_lt_546.le / 2
  refine ⟨family_projection_1, ?_, ?_⟩
  · have h_loc_23953 : ((G^[8] g : ℕ) : ℝ) * (2 * d * card γ + 1) ≤ G' g := by
      rw [mul_comm]; exact_mod_cast h_le_3571
    have h_loc_943 : (g : ℝ) * (2 * (d + 1) * NormalizedWeightCoordinates + 1) ≤ G' g := by exact_mod_cast h_le_337
    have h_le_6531 : (1 : ℝ) ≤ G' g := by exact_mod_cast hg1.trans ((hle 99).trans h_le_5247)
    have h_ne_zero_454 : (0 : ℝ) ≤ G' g := by linarith
    rw [h_lt_505, mul_min_of_nonneg _ _ h_ne_zero_454, mul_min_of_nonneg _ _ h_ne_zero_454, mul_one]
    refine le_min h_le_6531 (le_min ?_ ?_)
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
      calc (2 * d * card γ + 1 : ℝ) ≤ (2 * d * card γ + 1) * ((G^[8] g : ℕ) * h_arg_8200) :=
            le_mul_of_one_le_right (by positivity) h_le_5234
        _ = ((G^[8] g : ℕ) * (2 * d * card γ + 1)) * h_arg_8200 := by ring
        _ ≤ G' g * h_arg_8200 := mul_le_mul_of_nonneg_right h_loc_23953 h_lt_453.le
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
      calc (2 * (d + 1) * NormalizedWeightCoordinates + 1 : ℝ) ≤ (2 * (d + 1) * NormalizedWeightCoordinates + 1) * (g * δ) :=
            le_mul_of_one_le_right (by positivity) hδ
        _ = (g * (2 * (d + 1) * NormalizedWeightCoordinates + 1)) * δ := by ring
        _ ≤ G' g * δ := mul_le_mul_of_nonneg_right h_loc_943 prime_bound_le.le
  intro F _ _ hd J c t ϑ a b hdisc hI hc h_loc_16547 theta_pos_1 hD scaled_root_bound hβ hfin hinf horder
  have h_le_2929 : number_field_log_bound F ≤ family_projection_1 * J := hdisc
  have h_le_1291 : 1 ≤ number_field_log_bound F := (exists_bihomogeneous_coordinates F).1
  have h_loc_16021 : 0 < J := by
    by_contra h
    have : family_projection_1 * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_lt_546.le (not_lt.mp h)
    linarith
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left h_loc_16021.le h_le_7990
    linarith
  have h_le_323 : number_field_log_bound F ≤ J := h_le_2929.trans (mul_le_of_le_one_left h_loc_16021.le h_le_7990)
  have h_loc_18220 : ∀ x : 𝓞 F, 0 ≤ lie_hom_of_commutator x := fun x => ((exists_bihomogeneous_coordinates F).2 x 0).2.2.2.1
  have h_loc_12947 : ∀ m : ℤ, lie_hom_of_commutator (m : 𝓞 F) = derivation_finset_prod m := fun m => ((exists_bihomogeneous_coordinates F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have h_loc_14347 : J ≤ g * J := le_mul_of_one_le_left h_loc_16021.le h_loc_23712
  have hcg : ∀ j, ht (c j) ≤ g * J := fun j =>
    ((hc j).trans (mul_le_of_le_one_left h_loc_16021.le h_le_7990)).trans h_loc_14347
  have polynomial_growth_of_matrix_bounds : ∀ l, ht (t l) ≤ g * J := fun l =>
    (h_loc_16547 l).trans (mul_le_mul_of_nonneg_right analytic_geometry h_loc_16021.le)
  have h_le_7987 : ht ϑ ≤ g * J := theta_pos_1.trans (mul_le_mul_of_nonneg_right analytic_geometry h_loc_16021.le)
  have hz : ∀ f i, ht (eval_polynomial_mv_polynomial c t ϑ (𝒜.z f i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ FiniteReductionBounds * J := fun f i => by
    rw [h_loc_13822]; exact bounded_quotient_specialization quot hJ1 hcov.1 (hcov.2.2.1 f i) hcg polynomial_growth_of_matrix_bounds h_le_7987 hD
  have h_ne_zero_376 : ∀ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D ≠ 0 ∧
      ht (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) ≤ FiniteReductionBounds * J := fun f => ⟨div_ne_zero (hβ f) hD,
    by rw [h_loc_13822]; exact bounded_quotient_specialization quot hJ1 hcov.1 (hcov.2.2.2 f) hcg polynomial_growth_of_matrix_bounds h_le_7987 hD⟩
  obtain ⟨UnitRatioConditions, derivation_expansion_with_integral_remainder, h_arg_13163, h_arg_5703, hyc⟩ := denominator F γ c
  obtain ⟨GeometricallyPrimeLinearPresentation, matrix_condition_of_principal_part, h_arg_11125, h_arg_3687, field_condition_of_dehomogenization_1⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (family_projection_1 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, family_projection_1 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * (g * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, g * J := Finset.sum_le_sum fun l _ => polynomial_growth_of_matrix_bounds l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_le_3247 : Real.log UnitRatioConditions ≤ d * (Fintype.card γ * (family_projection_1 * J)) := by
    rw [← hdR]; exact h_arg_5703.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have h_le_3845 : ∀ g, lie_hom_of_commutator (derivation_expansion_with_integral_remainder g) ≤ 2 * d * (Fintype.card γ * (family_projection_1 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have h_le_6854 : Real.log GeometricallyPrimeLinearPresentation ≤ d * (Fintype.card (σ ⊕ ν) * (g * J)) := by
    rw [← hdR]; exact h_arg_3687.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have h_le_5724 : ∀ l, lie_hom_of_commutator (matrix_condition_of_principal_part l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * (g * J)) := fun l => by
    rw [← hdR]; exact (field_condition_of_dehomogenization_1 l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have h_loc_6633 : lie_hom_of_commutator (UnitRatioConditions : 𝓞 F) = Real.log UnitRatioConditions := by
    rw [← log_int_cast_nat UnitRatioConditions h_arg_13163, ← h_loc_12947]; norm_cast
  have h_loc_21725 : lie_hom_of_commutator (GeometricallyPrimeLinearPresentation : 𝓞 F) = Real.log GeometricallyPrimeLinearPresentation := by
    rw [← log_int_cast_nat GeometricallyPrimeLinearPresentation h_arg_11125, ← h_loc_12947]; norm_cast
  have h_le_6394 : 2 * d * (Fintype.card (σ ⊕ ν) * (g * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right det_ne_zero_1 h_loc_16021.le
    linarith
  obtain ⟨nn, ww, analytic_jet_coordinates, gg, U, M, μ, h_arg_11546, h_arg_10419, h_loc_16518, hyg, h_lt_461, h_arg_14643, h_loc_10578, h_le_3004, first_period_eq, h_loc_13404, h_loc_12434, hS0, local_valuation_transfer_of_variable_family,
      hnorm⟩ :=
    h_loc_4948 F hd J (fun f i => eval_polynomial_mv_polynomial c t ϑ (𝒜.z f i) / eval_nested_mv_polynomial c t 𝒜.D)
      (fun f => eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) a b h_le_323 hz h_ne_zero_376 hfin hinf
  obtain ⟨pair_eq_code_of_equality, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have h_loc_5653 : 0 ≤ h_arg_11546 := (h_loc_18220 _).trans (h_loc_16518 pair_eq_code_of_equality true).2.1
  have h_le_7619 : 0 ≤ h_arg_10419 := (h_loc_18220 _).trans (hyg pair_eq_code_of_equality).1
  let x : IndependentTriple (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (GeometricallyPrimeLinearPresentation : 𝓞 F) matrix_condition_of_principal_part)
    (Sum.elim
      (fun q => if q.2 = 2 then analytic_jet_coordinates q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : pol_104 ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let adjoint_conjugate_bracket_coordinates : IndependentTriple (σ ⊕ ν) φ ⊕ pol_104 ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (UnitRatioConditions : 𝓞 F) derivation_expansion_with_integral_remainder
  let τ : IndependentTriple (σ ⊕ ν) φ ⊕ pol_104 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then h_arg_10419 / J else if q.2 = 3 then (km : ℝ) else h_arg_11546 / J)
        (fun j => if j = 0 then (km : ℝ) else lie_hom_of_commutator M / J)))
    (fun o => o.elim (km : ℝ) fun _ => h_arg_11546 / J)
  have hxd : ∀ f s, x (IndependentTriple.exists_denominator_of_polynomial_relation f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = analytic_jet_coordinates f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP :=
    (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      change algebraMap (𝓞 F) F (derivation_expansion_with_integral_remainder g) = algebraMap (𝓞 F) F (UnitRatioConditions : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      change algebraMap (𝓞 F) F (matrix_condition_of_principal_part l) = algebraMap (𝓞 F) F (GeometricallyPrimeLinearPresentation : 𝓞 F) * t l
      rw [map_natCast]; exact (field_condition_of_dehomogenization_1 l).1) scaled_root_bound
  dsimp only at hP
  obtain ⟨h_arg_3665, -, h_arg_4236⟩ := hP
  have h_loc_8291 := fun j s =>
    triple_coordinate_term_eq_sum (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (eval_nested_mv_polynomial c t 𝒜.D)
    (fun f => eval_polynomial_mv_polynomial c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ^ (n * k)
      / (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) =
      ∑ f, (analytic_jet_coordinates f : F) * nn f true ^ (n * k) / (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have root_relations : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (IndependentTriple.exists_denominator_of_polynomial_relation f false)) ^ (n * k)
      / (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have height_bound_prod : ∏ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have eva_108 : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h =>
    hu (inj (by rw [h, map_zero]))
  have hunit :
      IsUnit (eval_nested_mv_polynomial (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))
        den) := by
    refine h_arg_3665.mpr
      ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (eva_108 (Nat.cast_ne_zero.mpr h_arg_13163.ne'))
    · exact isUnit_iff_ne_zero.mpr (eva_108 (Nat.cast_ne_zero.mpr h_arg_11125.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (eva_108 (h_loc_16518 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (eva_108 h_loc_10578)
      · exact isUnit_iff_ne_zero.mpr (eva_108 first_period_eq)
    · rw [h_loc_8291, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero height_bound_prod hS0)
  have hden : algebraMap (𝓞 F) F (eval_nested_mv_polynomial c' x den) =
      eval_nested_mv_polynomial (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    algebra_map_eval_nested_mv_polynomial _ _ _
  have hrel := (h_arg_4236 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change eval_nested_mv_polynomial c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (eval_polynomial_mv_polynomial c t ϑ (𝒜.z f i) / eval_nested_mv_polynomial c t 𝒜.D) := ((h_loc_16518 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_loc_8291, h_loc_8291, hS, root_relations]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f)) * local_valuation_transfer_of_variable_family⟩
  have h_loc_581 : (NormalizedWeightCoordinates : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right h_loc_21313 h_loc_16021.le
  have h_loc_7048 : 2 * ((d : ℝ) * (Fintype.card γ * (family_projection_1 * J))) ≤ h_arg_8200 * J := by
    have := mul_le_mul_of_nonneg_right h_le_418 h_loc_16021.le
    linear_combination this
  have h_le_5131 : 0 ≤ (d : ℝ) * (Fintype.card γ * (family_projection_1 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * (g * J)) := by positivity
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ArithmeticCoordinateBounds den num km h_arg_8200 J c' adjoint_conjugate_bracket_coordinates τ (UnitRatioConditions : ℤ) := by
    refine ⟨h_le_2929.trans (mul_le_mul_of_nonneg_right ?_ h_loc_16021.le), ?_, ?_, ?_, ?_, ?_⟩
    · have : family_projection_1 ≤ h_arg_8200 := h_le_193.trans (div_le_self h_lt_453.le
        (by linarith [show (0 : ℝ) ≤ 2 * d * Fintype.card γ by positivity]))
      exact this
    · intro o
      cases o with
      | none =>
        change lie_hom_of_commutator (UnitRatioConditions : 𝓞 F) ≤ h_arg_8200 * J
        rw [h_loc_6633]
        linear_combination h_le_3247 + h_le_5131 + h_loc_7048
      | some g =>
        change lie_hom_of_commutator (derivation_expansion_with_integral_remainder g) ≤ h_arg_8200 * J
        linear_combination h_le_3845 g + h_loc_7048
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change lie_hom_of_commutator (GeometricallyPrimeLinearPresentation : 𝓞 F) ≤ km * J
          rw [h_loc_21725]
          linear_combination h_le_6854 + hpost + h_le_6394
        | some l =>
          exact ⟨(h_le_5724 l).trans h_le_6394, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change lie_hom_of_commutator (nn f false) ≤ h_arg_11546 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact (h_loc_16518 f false).2.1
          · change h_arg_11546 / J ≤ km
            rw [div_le_iff₀ h_loc_16021]; exact h_lt_461.trans h_loc_581
        · refine ⟨?_, ?_⟩
          · change lie_hom_of_commutator (nn f true) ≤ h_arg_11546 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact (h_loc_16518 f true).2.1
          · change h_arg_11546 / J ≤ km
            rw [div_le_iff₀ h_loc_16021]; exact h_lt_461.trans h_loc_581
        · refine ⟨?_, ?_⟩
          · change lie_hom_of_commutator (analytic_jet_coordinates f) ≤ h_arg_10419 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact (hyg f).1
          · change h_arg_10419 / J ≤ km
            rw [div_le_iff₀ h_loc_16021]; exact h_arg_14643.trans h_loc_581
        · refine ⟨?_, le_rfl⟩
          change lie_hom_of_commutator (gg f) ≤ km * J
          exact (hyg f).2.trans h_loc_581
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change lie_hom_of_commutator U ≤ km * J
          exact h_le_3004.trans h_loc_581
        · refine ⟨?_, ?_⟩
          · change lie_hom_of_commutator M ≤ lie_hom_of_commutator M / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']
          · change lie_hom_of_commutator M / J ≤ km
            rw [div_le_iff₀ h_loc_16021]
            exact (h_loc_13404.trans (mul_le_mul_of_nonneg_left h_le_323 (Nat.cast_nonneg NormalizedWeightCoordinates))).trans h_loc_581
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change lie_hom_of_commutator μ ≤ km * J
          exact h_loc_12434.trans h_loc_581
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change lie_hom_of_commutator (ww f s i) ≤ h_arg_11546 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact ((h_loc_16518 f s).2.2 i).2
          · change h_arg_11546 / J ≤ km
            rw [div_le_iff₀ h_loc_16021]; exact h_lt_461.trans h_loc_581
    · intro h0
      have h_loc_23187 : eval_nested_mv_polynomial c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h_loc_23187, map_zero])
    · intro l
      change eval_nested_mv_polynomial c' x den * w' l = eval_nested_mv_polynomial c' x (num l)
      apply inj
      rw [map_mul, hden, algebra_map_eval_nested_mv_polynomial]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr h_arg_13163.ne', ?_⟩
      rw [log_int_cast_nat UnitRatioConditions h_arg_13163]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h_loc_16021.le h_le_7990)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right h_loc_24560 h_loc_16021.le
      linear_combination h_le_3247 + h1 + h2
  have h_le_8437 : 0 ≤ lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J) := by
    have := h_loc_18220 M
    positivity
  have h_loc_14545 : ((d : ℝ) * (lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J)) + 1 / km) * J ≤
      derivation_finset_prod (Algebra.norm ℤ (adjoint_conjugate_bracket_coordinates (.inl (.inr (.inr 0))))) := by
    change _ ≤ derivation_finset_prod (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J)) + 1 / km) * J =
        d * lie_hom_of_commutator M + d * (h_arg_10419 + ((n * k : ℕ) : ℝ) * h_arg_11546) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * lie_hom_of_commutator M ≤ d * (NormalizedWeightCoordinates * number_field_log_bound F) := mul_le_mul_of_nonneg_left h_loc_13404 (Nat.cast_nonneg d)
    have h_loc_24678 : ((d : ℝ) + 1) * NormalizedWeightCoordinates * number_field_log_bound F ≤ ((d : ℝ) + 1) * NormalizedWeightCoordinates * (family_projection_1 * J) :=
      mul_le_mul_of_nonneg_left h_le_2929 (by positivity)
    have h_c : ((d : ℝ) + 1) * NormalizedWeightCoordinates * family_projection_1 * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_loc_320 h_loc_16021.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_loc_21883 h_loc_16021.le
    linear_combination hnorm + horder + h_a + h_loc_24678 + h_c + h_e
  have extended_function_family : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (UnitRatioConditions : ℤ) →
      ∀ s : 𝓞 F →+* WittVector p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p),
      witt_homogeneous_certificate p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) IndependentTriple.exists_torsion_scalar_translate
        (.inr (.inr 0)) τ
        (lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J)) e km := by
    intro p _ hp h_loc_6042 s
    have h_loc_10833 : ¬ p ∣ UnitRatioConditions := fun h => h_loc_6042 (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (UnitRatioConditions : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (UnitRatioConditions : WittVector p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)).coeff 0 =
          WittVector.constantCoeff (UnitRatioConditions : WittVector p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => h_loc_10833 ((CharP.cast_eq_zero_iff (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) p UnitRatioConditions).mp h0)
    have hu : s (UnitRatioConditions : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_exists_135 := specialization_of_cleared_denominators hI UnitRatioConditions derivation_expansion_with_integral_remainder (fun g => (hyc g).1) s _ hu
    obtain ⟨m, Q, A, R, h, log_height_linear_family, h_le_6853, h_arg_12484, hQ⟩ := h_loc_17562 p (by omega) _ h_exists_135
    have h_loc_17032 : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (derivation_expansion_with_integral_remainder g)) := fun g => by
      change s (derivation_expansion_with_integral_remainder g) = s (UnitRatioConditions : 𝓞 F) * (↑hsN.unit⁻¹ * s (derivation_expansion_with_integral_remainder g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ≤ h_arg_11546 / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ h_arg_10419 / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ h_arg_11546 / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ h_loc_17032 m Q A R h log_height_linear_family h_le_6853 h_arg_12484 hQ τ (h_arg_11546 / J) (h_arg_10419 / J)
      (div_nonneg h_loc_5653 h_loc_16021.le) hτ km hkk'
  have complex_function_pairing := h_arg_723 F hd J _ c' adjoint_conjugate_bracket_coordinates τ (UnitRatioConditions : ℤ) exists_ad_nilpotent_eigenvector_of_row_pairings h_le_8437 h_loc_14545 extended_function_family
  exact normalized_integral_coordinates exists_bihomogeneous_coordinates _ (GeometricallyPrimeLinearPresentation : 𝓞 F) (Nat.cast_ne_zero.mpr h_arg_11125.ne')
    (fun l => matrix_condition_of_principal_part (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => by rw [map_natCast]; exact (field_condition_of_dehomogenization_1 (.inl l)).1) complex_function_pairing


end w_arith.V.EffectiveForm_1.FiniteIndexData
