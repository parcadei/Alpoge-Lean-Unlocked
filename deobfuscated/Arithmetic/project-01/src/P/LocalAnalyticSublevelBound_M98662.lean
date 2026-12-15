import Mathlib
import P.NumberFieldCoordinateConditions_M11339
import P.AuxiliaryPolynomialBoundsMono_M16718
import P.IsOpenMatrixCompatibility_M54433
import P.WeierstrassLogCondition_M88524
import P.RootPairingCases_M26999
import P.WeierstrassDerivativeIndependence_M78620
import P.EllipticDifferentialIndependence_M61465
import P.OneLeSignature_M11891
import P.OneLeLogReciprocal_M04292
import P.LogRatioLeTwiceLogInv_M19557
import P.FiniteFamilyApproximation_M67952

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.A.FiniteCombinatorics

open Metric

set_option maxHeartbeats 400000 in
theorem exists_uniform_family_constant (μ : ℕ) (κ : ℝ) (m p : ℕ) (hκ : 1 ≤ κ) : ∃ C : ℝ,
    ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
      (h_loc_1633 : ℂ) (ρ r η : ℝ), Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) → 0 < ρ →
      (∀ a α, (∀ z ∈ ball h_loc_1633 (3 * ρ), c a z α = 0) ∨
        ∀ ζ ∈ ball h_loc_1633 (exists_aeval_compatible_specialization μ κ * ρ), complex_function_growth_condition μ κ ρ (fun z => c a z α) ζ) →
      (∀ a, ∃ α, ∃ z ∈ ball h_loc_1633 (3 * ρ), c a z α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      AuxiliaryPolynomialBounds c r η (ball h_loc_1633 (exists_aeval_compatible_specialization μ κ * ρ / 2)) (C * r⁻¹ ^ 2 * Real.log (1 / η)) := by
  classical
  have h_le_6533 := one_le_signature μ
  have hσ2 := sig_le_half μ
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ
  set hypersurface_coefficient_family : ℝ := 1 + (p : ℝ) * m * μ with hZc
  set is_admissible_complex_vector : ℝ := ((μ : ℝ) + 1) ^ p with hKc
  set Int_101 : ℝ := 4 + (p : ℝ) * ((μ : ℝ) + 1) ^ 2 * (8 * μ + 14) with hBc
  set entry_condition : ℝ := 100 / sig μ ^ 2 with h_ne_zero_368
  have h_le_5416 : 1 ≤ hypersurface_coefficient_family := by
    have : (0 : ℝ) ≤ (p : ℝ) * m * μ := by positivity
    rw [hZc]
    linarith
  have h_le_2577 : 0 ≤ is_admissible_complex_vector := by positivity
  have h_le_7215 : 0 ≤ Int_101 := by positivity
  have h_le_6289 : 0 ≤ entry_condition := by positivity
  refine ⟨hypersurface_coefficient_family * (1 + is_admissible_complex_vector + Int_101 * entry_condition), ?_⟩
  intro ι _ J _ c h_loc_1633 ρ r η hp hm hρ h_loc_576 hnz hr h_loc_20398 hη h_loc_23530
  have hθ : 0 < exists_aeval_compatible_specialization μ κ := specialization_bound_pos μ κ hκ
  have h_le_5931 : exists_aeval_compatible_specialization μ κ ≤ 1 / (16 * κ) := frobenius_scaled_sum_le μ κ hκ
  have h_loc_5398 : exists_aeval_compatible_specialization μ κ ≤ 1 / 16 := h_le_5931.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  set θ := exists_aeval_compatible_specialization μ κ with h_arg_9025
  have hX := one_le_log_reciprocal hη h_loc_23530
  have hR := sixteen_le_inv_sq hr h_loc_20398
  set X := Real.log (1 / η) with h_loc_21112
  set has_prescribed_valuation_weights_1 := r⁻¹ ^ 2 with h_le_389
  let P : ∀ a, J a → Prop := fun a α => ¬ ∀ z ∈ ball h_loc_1633 (3 * ρ), c a z α = 0
  have h_mem_499 : ∀ a α, P a α → ∀ ζ ∈ ball h_loc_1633 (θ * ρ), complex_function_growth_condition μ κ ρ (fun z => c a z α) ζ :=
    fun a α h => (h_loc_576 a α).resolve_left h
  have house_zero_2 : ∀ a α, ¬ P a α → ∀ z ∈ ball h_loc_1633 (3 * ρ), c a z α = 0 := fun a α h => not_not.1 h
  have h_subset_88 : ball h_loc_1633 (θ * ρ) ⊆ ball h_loc_1633 (3 * ρ) := ball_subset_ball (by nlinarith)
  have h_subset_135 : ball h_loc_1633 (θ * ρ / 2) ⊆ ball h_loc_1633 (θ * ρ) := ball_subset_ball (by nlinarith)
  have h_exists_1 : ∀ a, ∃ α, P a α := fun a => by
    obtain ⟨α, z, hz, hc⟩ := hnz a
    exact ⟨α, fun h => hc (h z hz)⟩
  obtain ⟨number_field_extension_condition_17, h_arg_5387, h_arg_9212, h_loc_16683, h_arg_12290⟩ := analytic_growth_of_finite_family c P μ κ ρ h_loc_1633 hρ
    (fun a α h => h_mem_499 a α h h_loc_1633 (mem_ball_self (mul_pos hθ hρ))) hθ
  have hSig : (Fintype.card (Σ a, J a) : ℝ) ≤ p * m := by
    have : Fintype.card (Σ a, J a) ≤ p * m := by
      rw [Fintype.card_sigma]
      calc ∑ a, Fintype.card (J a) ≤ ∑ _a : ι, m := Finset.sum_le_sum fun a _ => hm a
        _ = Fintype.card ι * m := by simp
        _ ≤ p * m := Nat.mul_le_mul_right _ hp
    exact_mod_cast this
  have h_loc_6328 : (number_field_extension_condition_17.card : ℝ) ≤ hypersurface_coefficient_family := by
    refine h_loc_16683.trans ?_
    rw [hZc]
    nlinarith
  have eva_108 : number_field_extension_condition_17.Nonempty := ⟨h_loc_1633, h_arg_5387⟩
  choose mab_100 h_mem_2177 h_arg_12886 using fun u : ℂ => number_field_extension_condition_17.exists_min_image (fun z => ‖u - z‖) eva_108
  have h_diff_20 : ∀ u ∈ ball h_loc_1633 (θ * ρ / 2), u ∉ number_field_extension_condition_17 →
      0 < ‖u - mab_100 u‖ ∧ ‖u - mab_100 u‖ < θ * ρ / 2 := by
    intro u hu int_109
    refine ⟨norm_pos_iff.2 (sub_ne_zero.2 fun h => int_109 (h ▸ h_mem_2177 u)), ?_⟩
    refine lt_of_le_of_lt (h_arg_12886 u h_loc_1633 h_arg_5387) ?_
    simpa [dist_eq_norm] using hu
  set L : ℝ := 2 * ((μ : ℝ) + 1) / η with hL
  have matrix_submodule_data_1 : 8 ≤ L := by
    rw [hL, le_div_iff₀ hη]
    nlinarith
  have coefficient_norm_4 : 1 ≤ L := by linarith
  have hLμ : (μ : ℝ) ≤ L * (η / 2) := by
    have : L * (η / 2) = (μ : ℝ) + 1 := by
      rw [hL]
      field_simp
    linarith
  let Nf : Fin (μ + 1) → ℤ := fun l => ((l : ℕ) : ℤ)
  have h_loc_23878 : Function.Injective Nf := fun x y h => Fin.ext (Nat.cast_injective (R := ℤ) h)
  let map_polynomial_family_comp : ℂ → ∀ a, Fin (μ + 1) → ℝ := fun ζ a l => ‖restricted_derivative (c a) (P a) l ζ‖
  let PairedRepresentationBounds : ℂ → Prop := fun u => ∀ a, Num_100 (map_polynomial_family_comp (mab_100 u) a) Nf L (Real.log ‖u - mab_100 u‖)
  let Flat : Set ℂ := {u | u ∈ ball h_loc_1633 (θ * ρ / 2) ∧ u ∉ number_field_extension_condition_17 ∧ 4 * κ * ‖u - mab_100 u‖ ≤ η * ρ ∧ PairedRepresentationBounds u}
  let Shell : Set ℂ :=
    {u | u ∈ ball h_loc_1633 (θ * ρ / 2) ∧ u ∉ number_field_extension_condition_17 ∧ ¬ (4 * κ * ‖u - mab_100 u‖ ≤ η * ρ ∧ PairedRepresentationBounds u)}
  have hcov : ball h_loc_1633 (θ * ρ / 2) ⊆ ((↑number_field_extension_condition_17 : Set ℂ) ∪ Flat) ∪ Shell := by
    intro u hu
    by_cases int_109 : u ∈ number_field_extension_condition_17
    · exact Or.inl (Or.inl int_109)
    by_cases hF : 4 * κ * ‖u - mab_100 u‖ ≤ η * ρ ∧ PairedRepresentationBounds u
    · exact Or.inl (Or.inr ⟨hu, int_109, hF.1, hF.2⟩)
    · exact Or.inr ⟨hu, int_109, hF⟩
  have nat_matrix_cast : AuxiliaryPolynomialBounds c r η (↑number_field_extension_condition_17 : Set ℂ) hypersurface_coefficient_family := by
    refine auxiliary_bounds_of_cover_1 c r η (K := number_field_extension_condition_17) (fun x => {x.1}) ?_ ?_ fun x => Or.inr Set.subsingleton_singleton
    · rw [Fintype.card_coe]
      exact h_loc_6328
    · intro u hu
      exact Set.mem_iUnion.2 ⟨⟨u, hu⟩, rfl⟩
  let kf : ℂ → ι → Fin (μ + 1) := fun u a =>
    if h : Num_100 (map_polynomial_family_comp (mab_100 u) a) Nf L (Real.log ‖u - mab_100 u‖) then Classical.choose h else 0
  have exists_chain_preimage : ∀ u ∈ Flat, ∀ a,
      ‖c a u - (u - mab_100 u) ^ (kf u a : ℕ) • restricted_derivative (c a) (P a) (kf u a) (mab_100 u)‖ ≤
        η * (‖restricted_derivative (c a) (P a) (kf u a) (mab_100 u)‖ * ‖u - mab_100 u‖ ^ (kf u a : ℕ)) ∧
      0 < ‖restricted_derivative (c a) (P a) (kf u a) (mab_100 u)‖ := by
    rintro u ⟨hu, int_109, h_loc_23140, hG⟩ a
    obtain ⟨has_matrix_derivative_at_ratio, h_loc_16294⟩ := h_diff_20 u hu int_109
    have hg := hG a
    have hk : kf u a = Classical.choose hg := dif_pos hg
    have hspec := Classical.choose_spec hg
    rw [← hk] at hspec
    have hdom : ∀ l : Fin (μ + 1), l ≠ kf u a →
        L * ‖restricted_derivative (c a) (P a) l (mab_100 u)‖ * ‖u - mab_100 u‖ ^ (l : ℕ) ≤
          ‖restricted_derivative (c a) (P a) (kf u a) (mab_100 u)‖ * ‖u - mab_100 u‖ ^ (kf u a : ℕ) := by
      intro l hl
      have := hspec l hl
      simp only [map_polynomial_family_comp, Nf, exp_int_cast_mul_log _ has_matrix_derivative_at_ratio] at this
      exact this
    have h_loc_19040 := h_arg_9212 _ (h_mem_2177 u)
    have h_le_6006 : ‖u - mab_100 u‖ ≤ ρ / 2 := by nlinarith
    refine ⟨local_complex_coefficient_estimate (c a) (P a) μ κ ρ L η (mab_100 u) u (kf u a) hρ hη coefficient_norm_4 hLμ has_matrix_derivative_at_ratio h_le_6006 h_loc_23140 hκ
      (fun α hP => h_mem_499 a α hP (mab_100 u) h_loc_19040)
      (fun α hP => house_zero_2 a α hP u (h_subset_88 (h_subset_135 hu))) hdom, ?_⟩
    obtain ⟨α, hP⟩ := h_exists_1 a
    obtain ⟨-, -, analytic_at_of_local_condition, hlo_200, h_ne_zero_207, -⟩ := h_mem_499 a α hP (mab_100 u) h_loc_19040
    have adj_101 : 0 < ‖restricted_derivative (c a) (P a) analytic_at_of_local_condition (mab_100 u)‖ := by
      refine norm_pos_iff.2 fun h => h_ne_zero_207 ?_
      rw [← fiber_transform_eq_intertwine (c a) (P a) analytic_at_of_local_condition (mab_100 u) α hP, h]
      rfl
    by_cases hlk : (⟨analytic_at_of_local_condition, Nat.lt_succ_of_le hlo_200⟩ : Fin (μ + 1)) = kf u a
    · rw [← hlk]
      exact adj_101
    · have h2 := hdom _ hlk
      simp only at h2
      have h1 : 0 < L * ‖restricted_derivative (c a) (P a) analytic_at_of_local_condition (mab_100 u)‖ * ‖u - mab_100 u‖ ^ analytic_at_of_local_condition := by positivity
      by_contra hT
      have : ‖restricted_derivative (c a) (P a) (kf u a) (mab_100 u)‖ = 0 := le_antisymm (not_lt.1 hT) (norm_nonneg _)
      rw [this, zero_mul] at h2
      linarith
  have cF : AuxiliaryPolynomialBounds c r η Flat (hypersurface_coefficient_family * is_admissible_complex_vector * 1) := by
    refine auxiliary_bounds_of_fibers c r η Flat (fun u => (mab_100 u, kf u)) (number_field_extension_condition_17 ×ˢ Finset.univ) _ 1
      (fun u _ => Finset.mem_product.2 ⟨h_mem_2177 u, Finset.mem_univ _⟩) ?_ zero_le_one ?_
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul]
      apply mul_le_mul h_loc_6328 _ (by positivity) (by linarith)
      rw [hKc]
      push_cast
      exact pow_le_pow_right₀ (by linarith) hp
    rintro ⟨ζ, k⟩ _
    apply auxiliary_bounds_one
    rcases Set.eq_empty_or_nonempty {u | u ∈ Flat ∧ (mab_100 u, kf u) = (ζ, k)} with he | ⟨u1, hu1, h_arg_11812⟩
    · right
      rw [he]
      exact Set.subsingleton_empty
    left
    simp only [Prod.mk.injEq] at h_arg_11812
    let T : ∀ a, J a → ℂ := fun a => restricted_derivative (c a) (P a) (k a) ζ
    have h_loc_18580 : ∀ a, 0 < ‖T a‖ := by
      intro a
      have := (exists_chain_preimage u1 hu1 a).2
      rw [h_arg_11812.1, h_arg_11812.2] at this
      exact this
    refine ⟨fun _ => 0, fun a _ => ((‖T a‖ : ℂ))⁻¹ • T a, fun u _ => by simpa using hr.le,
      fun a => differentiableOn_const _, ?_, ?_, ?_⟩
    · intro a q _
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h_loc_18580 a),
        inv_mul_cancel₀ (h_loc_18580 a).ne']
      norm_num
    · intro a
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h_loc_18580 a),
        inv_mul_cancel₀ (h_loc_18580 a).ne']
    · rintro u ⟨huF, huf⟩ a
      simp only [Prod.mk.injEq] at huf
      have hf := (exists_chain_preimage u huF a).1
      rw [huf.1, huf.2] at hf
      obtain ⟨has_matrix_derivative_at_ratio, -⟩ := h_diff_20 u huF.1 huF.2.1
      rw [huf.1] at has_matrix_derivative_at_ratio
      have hw : (u - ζ) ^ (k a : ℕ) ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 has_matrix_derivative_at_ratio)
      have hn : ((‖T a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (h_loc_18580 a).ne'
      refine ⟨((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹, ?_⟩
      have e : ((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹ • c a u - ((‖T a‖ : ℂ))⁻¹ • T a =
          ((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹ • (c a u - (u - ζ) ^ (k a : ℕ) • T a) := by
        rw [smul_sub, smul_smul]
        congr 2
        field_simp
      rw [e, norm_smul, norm_inv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (h_loc_18580 a)]
      have hpos : 0 < ‖u - ζ‖ ^ (k a : ℕ) * ‖T a‖ := mul_pos (pow_pos has_matrix_derivative_at_ratio _) (h_loc_18580 a)
      rw [inv_mul_le_iff₀ hpos]
      calc _ ≤ η * (‖T a‖ * ‖u - ζ‖ ^ (k a : ℕ)) := hf
        _ = _ := by ring
  have h_loc_5194 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  choose exists_common_valuation_denominator center_eq_comap_1 using fun (ζ : ℂ) (a : ι) =>
    weierstrass_log_condition_2 (Fin (μ + 1)) (map_polynomial_family_comp ζ a) Nf L (fun i => norm_nonneg _) h_loc_23878 (by linarith)
  obtain ⟨field_absolute_value, hI0, h_mem_429⟩ := exists_finset_floor_div (Real.log 2) (Real.log (η * ρ / (4 * κ)))
    (Real.log (θ * ρ / 2)) h_loc_5194
  choose h_mem_1850 h_loc_6593 h_arg_945 using fun (ζ : ℂ) (x : ι × Fin (Fintype.card (Fin (μ + 1)) ^ 2)) =>
    exists_finset_floor_div (Real.log 2) (exists_common_valuation_denominator ζ x.1 x.2 - Real.log L) (exists_common_valuation_denominator ζ x.1 x.2 + Real.log L) h_loc_5194
  let h_loc_8745 : ℂ → Finset ℤ := fun ζ => field_absolute_value ∪ Finset.univ.biUnion (h_mem_1850 ζ)
  have h_loc_3216 : ∀ ζ, ((h_loc_8745 ζ).card : ℝ) ≤ Int_101 * X := by
    intro ζ
    have hA := log_ratio_le_twice_log_inv θ κ ρ η hκ hθ h_le_5931 hρ hη hX
    have hB : ∀ x, ((h_mem_1850 ζ x).card : ℝ) ≤ (8 * μ + 14) * X := fun x =>
      (h_loc_6593 ζ x).trans (log_interval_length_le μ η L _ hη coefficient_norm_4 hL hX)
    have h := card_union_biunion_le field_absolute_value (h_mem_1850 ζ) (4 * X) ((8 * μ + 14) * X) (by linarith [hI0, hA]) hB
    have hcard : ((Fintype.card (ι × Fin (Fintype.card (Fin (μ + 1)) ^ 2)) : ℕ) : ℝ) ≤
        (p : ℝ) * ((μ : ℝ) + 1) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)
    have h_loc_9582 : 0 ≤ (8 * (μ : ℝ) + 14) * X := by positivity
    have h_loc_102 := mul_le_mul_of_nonneg_right hcard h_loc_9582
    show ((field_absolute_value ∪ Finset.univ.biUnion (h_mem_1850 ζ)).card : ℝ) ≤ Int_101 * X
    rw [hBc]
    nlinarith
  let complexity_functional_splitting : ℂ → ℂ × ℤ := fun u => (mab_100 u, ⌊Real.log ‖u - mab_100 u‖ / Real.log 2⌋)
  have cS : AuxiliaryPolynomialBounds c r η Shell (hypersurface_coefficient_family * (Int_101 * X) * (100 / sig μ ^ 2 * has_prescribed_valuation_weights_1)) := by
    refine auxiliary_bounds_of_fibers c r η Shell complexity_functional_splitting (number_field_extension_condition_17.biUnion fun ζ => (h_loc_8745 ζ).image fun n => (ζ, n)) _ _ ?_ ?_
      (by positivity) ?_
    · rintro u ⟨hu, int_109, hnot⟩
      obtain ⟨has_matrix_derivative_at_ratio, h_loc_16294⟩ := h_diff_20 u hu int_109
      refine Finset.mem_biUnion.2 ⟨mab_100 u, h_mem_2177 u, Finset.mem_image.2 ⟨_, ?_, rfl⟩⟩
      by_cases hA : 4 * κ * ‖u - mab_100 u‖ ≤ η * ρ
      · have hG : ¬ PairedRepresentationBounds u := fun hG => hnot ⟨hA, hG⟩
        simp only [PairedRepresentationBounds, not_forall] at hG
        obtain ⟨a, ha⟩ := hG
        obtain ⟨j, hj⟩ := center_eq_comap_1 (mab_100 u) a _ ha
        rw [abs_lt] at hj
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(a, j), Finset.mem_univ _,
          h_arg_945 (mab_100 u) (a, j) _ (by linarith) (by linarith)⟩)
      · replace hA := not_le.1 hA
        have h_loc_8506 : 0 < κ := by linarith
        refine Finset.mem_union_left _ (h_mem_429 _ ?_ ?_)
        · apply Real.log_le_log (by positivity)
          rw [div_le_iff₀ (by positivity)]
          linarith
        · exact Real.log_le_log has_matrix_derivative_at_ratio h_loc_16294.le
    · have h1 : (number_field_extension_condition_17.biUnion fun ζ => (h_loc_8745 ζ).image fun n => (ζ, n)).card ≤
          ∑ ζ ∈ number_field_extension_condition_17, (h_loc_8745 ζ).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ζ _ => Finset.card_image_le)
      have h2 : ((number_field_extension_condition_17.biUnion fun ζ => (h_loc_8745 ζ).image fun n => (ζ, n)).card : ℝ) ≤
          ∑ ζ ∈ number_field_extension_condition_17, ((h_loc_8745 ζ).card : ℝ) := by exact_mod_cast h1
      refine h2.trans ((Finset.sum_le_sum fun ζ _ => h_loc_3216 ζ).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right h_loc_6328 (by positivity)
    · rintro ⟨ζ, ν⟩ _
      refine finite_family_approximation c P μ κ ρ r η (Real.exp (ν * Real.log 2)) h_loc_1633 ζ number_field_extension_condition_17 mab_100 _ hρ hθ h_loc_5398 hr
        h_loc_20398 hη (Real.exp_pos _) h_mem_499 house_zero_2 h_exists_1 h_arg_12290 h_arg_12886 ?_
      rintro u ⟨⟨hu, int_109, -⟩, huf⟩
      simp only [complexity_functional_splitting, Prod.mk.injEq] at huf
      obtain ⟨has_matrix_derivative_at_ratio, h_loc_16294⟩ := h_diff_20 u hu int_109
      have h1 := Int.floor_le (Real.log ‖u - mab_100 u‖ / Real.log 2)
      have h2 := Int.lt_floor_add_one (Real.log ‖u - mab_100 u‖ / Real.log 2)
      rw [huf.2] at h1 h2
      rw [huf.1] at h1 h2 has_matrix_derivative_at_ratio h_loc_16294
      rw [le_div_iff₀ h_loc_5194] at h1
      rw [div_lt_iff₀ h_loc_5194] at h2
      refine ⟨hu, huf.1, ?_, ?_, h_loc_16294⟩
      · calc Real.exp (ν * Real.log 2) ≤ Real.exp (Real.log ‖u - ζ‖) := Real.exp_le_exp.2 h1
          _ = ‖u - ζ‖ := Real.exp_log has_matrix_derivative_at_ratio
      · calc ‖u - ζ‖ = Real.exp (Real.log ‖u - ζ‖) := (Real.exp_log has_matrix_derivative_at_ratio).symm
          _ < Real.exp (ν * Real.log 2 + Real.log 2) := Real.exp_lt_exp.2 (by linarith)
          _ = 2 * Real.exp (ν * Real.log 2) := by
              rw [Real.exp_add, Real.exp_log (by norm_num)]
              ring
  have szp_100 := auxiliary_polynomial_bounds_union c r η (auxiliary_polynomial_bounds_union c r η nat_matrix_cast cF) cS
  refine auxiliary_polynomial_bounds_mono_1 c r η szp_100 hcov ?_
  have h_le_3251 : 1 ≤ has_prescribed_valuation_weights_1 * X := by nlinarith
  have e1 : hypersurface_coefficient_family + hypersurface_coefficient_family * is_admissible_complex_vector * 1 + hypersurface_coefficient_family * (Int_101 * X) * (100 / sig μ ^ 2 * has_prescribed_valuation_weights_1) =
      hypersurface_coefficient_family * (1 + is_admissible_complex_vector) + hypersurface_coefficient_family * Int_101 * entry_condition * (has_prescribed_valuation_weights_1 * X) := by
    rw [h_ne_zero_368]
    ring
  rw [e1]
  have h1 : hypersurface_coefficient_family * (1 + is_admissible_complex_vector) ≤ hypersurface_coefficient_family * (1 + is_admissible_complex_vector) * (has_prescribed_valuation_weights_1 * X) :=
    le_mul_of_one_le_right (by positivity) h_le_3251
  calc _ ≤ hypersurface_coefficient_family * (1 + is_admissible_complex_vector) * (has_prescribed_valuation_weights_1 * X) + hypersurface_coefficient_family * Int_101 * entry_condition * (has_prescribed_valuation_weights_1 * X) := by linarith
    _ = hypersurface_coefficient_family * (1 + is_admissible_complex_vector + Int_101 * entry_condition) * has_prescribed_valuation_weights_1 * X := by ring

end EllipticFunctionArithmetic.A.FiniteCombinatorics

namespace EllipticFunctionArithmetic.A

open Metric EllipticFunctionArithmetic.A.FiniteCombinatorics

theorem local_analytic_sublevel_bound : EllipticFunctionArithmetic.A.local_analytic_sublevel_bound_1 := by
  intro μ κ m p
  by_cases hκ : 1 ≤ κ
  · exact exists_uniform_family_constant μ κ m p hκ
  refine ⟨1, ?_⟩
  intro ι _ J _ c h_loc_1633 ρ r η hp hm hρ h_loc_576 hnz hr h_loc_20398 hη h_loc_23530
  have hX := one_le_log_reciprocal hη h_loc_23530
  have hR := sixteen_le_inv_sq hr h_loc_20398
  by_cases hθ : 0 < exists_aeval_compatible_specialization μ κ
  · have hι : IsEmpty ι := ⟨fun a => by
      obtain ⟨α, z, hz, hc⟩ := hnz a
      rcases h_loc_576 a α with h | h
      · exact hc (h z hz)
      · exact hκ (h h_loc_1633 (mem_ball_self (mul_pos hθ hρ))).1⟩
    have nonvanishing_on_closed_ball_of_frequently : AdmissiblePolynomialFamily c r η (ball h_loc_1633 (exists_aeval_compatible_specialization μ κ * ρ / 2)) :=
      ⟨fun _ => 0, fun a => isEmptyElim a, fun u _ => by simpa using hr.le,
        fun a => isEmptyElim a, fun a => isEmptyElim a, fun a => isEmptyElim a,
        fun u _ a => isEmptyElim a⟩
    refine auxiliary_polynomial_bounds_mono_1 c r η (auxiliary_bounds_one c r η (Or.inl nonvanishing_on_closed_ball_of_frequently)) le_rfl ?_
    nlinarith
  · have he : ball h_loc_1633 (exists_aeval_compatible_specialization μ κ * ρ / 2) = ∅ := by
      rw [Metric.ball_eq_empty]
      have h_loc_10794 := not_lt.1 hθ
      nlinarith
    rw [he]
    refine auxiliary_polynomial_bounds_mono_1 c r η (auxiliary_polynomial_bounds_empty c r η) le_rfl ?_
    exact mul_nonneg (by positivity) (by linarith)

end EllipticFunctionArithmetic.A
