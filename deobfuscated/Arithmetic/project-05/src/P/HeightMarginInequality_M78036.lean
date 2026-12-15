module
public import P.MapNormalizedResidue_M48281
public import P.MvPolynomialMulBoundedAdd_M12979
public import P.MemBinaryPadicWeightFiltrationOfLe_M16663
public import P.MapNormalizedResidue_M70312
public import P.BivariateTotalDegreeMapLe_M12010
public import P.DifferentialExactness_M49865
public import P.CoeffEqIffTruncateEq_M89633
public import P.DifferentialExactnessCriterion_M33854
public import P.ShiftedDifferentialExactness_M19478
public import P.PowCoeffZero_M23004
public import P.FinrankMonomialSpanLe_M15438
public import P.PlaceExtensionRelation_M89336
public import P.IntNotMemPrimeAbove_M07371
public import P.ValuationEqOneIffExponentZero_M89840
public import P.NumberFieldIntegralBound_M51561
public import P.MemPrimeSupportIffDvd_M90320
public import P.SumLogPrimesLeLogAbs_M67154
public import P.NormMapInvNat_M78116
public import P.AbsoluteValueComparisonConditionHolds_M71255

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.four_term_bounds.AnalyticPolynomial_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.DifferentialExactness w_arith.exists_symplectic_action_with_shift.DifferentialExactness.NumberFieldIntegrality

theorem auxiliary_parameter_estimate_2 {J X h_arg_3450 : ℝ} {k k' l D₀ c s C₁ W A dg : ℕ} (hk : 0 < k)
    (hl : k * ((2 * D₀ + c + s + 3) * C₁ + 3) ≤ l) (hk' : 1 ≤ k') (h_loc_16021 : 0 ≤ J)
    (h_loc_15676 : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J) (hE : (A : ℝ) * h_arg_3450 ≤ J) (hX : J / k ≤ X) :
    J / k' ≤ l * X - (2 * (D₀ : ℝ) + c + s + 3) * ((C₁ : ℝ) * J) - D₀ - W - A * (h_arg_3450 + (dg : ℝ) ^ 2) := by
  have local_exponent_sum_sub_correction := height_bound_of_local_bounds J X h_arg_3450 k k' _ D₀ c s C₁ W A dg hk rfl hk' h_loc_16021 h_loc_15676 hE hX
  have more := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hl)
    ((div_nonneg h_loc_16021 (Nat.cast_nonneg k)).trans hX)
  linarith

theorem archimedean_integral_estimate (h_loc_12429 : archimedean_bound_4) (hM : number_field_integrality_condition_38) {γ Φ B : Type} [Fintype B] {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B)
    {k c D₀ C₁ l W dg C A k' κ m J₀ J₁ : ℕ} (hs : 0 < s) (hk : 0 < k) (h_ne_zero_699 : 0 < W)
    (hl : k * ((2 * D₀ + c + s + 3) * C₁ + 3) ≤ l) (con_105 : k ≤ dg) (hA : W + C * (4 * W + 1) ≤ A)
    (hk' : k + 2 * C₁ + 1 + 2 * 2 ^ l + A + D₀ + 4 * W ≤ k') (hJ₁ : J₀ + (D₀ + W + A * dg ^ 2 + A + 1) ≤ J₁)
    (h_arg_14732 : ∀ (J : ℝ) (cp : γ → ℤ) (t : Fin s → ℚ) (L : Type) [Field L] [NumberField L] (ϑ : L), 1 ≤ J →
      (∀ g, derivation_finset_prod (cp g) ≤ J) → (∀ i, Height.logHeight₁ (t i) ≤ k * J) → normalized_residue_map cp t 𝓜.dl ≠ 0 →
      residue_weighted_subobject cp (fun i => (t i : L)) ϑ 𝓜.W = 0 →
      ∃ v : ℤ, v ≠ 0 ∧ derivation_finset_prod v ≤ C₁ * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val cp t ϑ a) ∧
        ∀ τ : L →+* ℂ, ‖τ (𝓜.val cp t ϑ a)‖ ≤ Real.exp (C₁ * J))
    (𝒜 : FramedExponentData B s A → integral_parameter_family γ Φ B s A) (h_arg_14805 : ∀ group_action_of_lie_data, (𝒜 group_action_of_lie_data).inf = group_action_of_lie_data)
    (h𝒜 : ∀ group_action_of_lie_data, projective_image_bound_1 𝓜 l c W D₀ (𝒜 group_action_of_lie_data))
    (h_loc_2306 : ∀ group_action_of_lie_data cp, 𝓜.PolynomialTraceRealization cp → ∀ (p : ℕ) [Fact p.Prime], 2 * 2 ^ l ≤ p → A < p →
      ∃ (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin s => 2 ^ l + 1)
        (R : FramedExponentData B s A → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
        Q₀ ≠ 0 ∧ Q₀ ∈ weight_filtration_1 p _ _ 1 (4 * W : ℕ) ∧ ∀ f, R f ∈ weight_filtration_1 p _ _ 1 (D₀ + 4 * W : ℕ) ∧
          R f ∈ weight_filtration_1 p _ _ (Sum.elim 0 1) (4 * W : ℕ) ∧ (𝒜 group_action_of_lie_data).CommonFormallyEtaleHypersurfaceChart cp p (2 ^ l + 1) f Q₀ (R f))
    (h_loc_10616 : ∀ group_action_of_lie_data, parametric_height_bounds (𝒜 group_action_of_lie_data) dg (2 ^ l + 1) C (4 * W) k' κ m J₀ J₀) : projective_image_height_bounds 𝓜 k κ m J₁ J₁ := by
  intro J cp t E blo_104 hQ h_arg_197 ht hdl hsep hE h_le_784 L _ _ _ ϑ w β τ βi hcard h_arg_6041 h_arg_14221 h_ne_zero_73 hw h_loc_4271
  have mul_map_div_of_fixed : ∀ x : ℤ, 0 ≤ derivation_finset_prod x := fun x => Real.log_nonneg (le_max_left _ _)
  have h_loc_15676 : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J :=
    le_trans (by exact_mod_cast (show D₀ + W + A * dg ^ 2 ≤ J₁ by omega)) blo_104
  have h_loc_3705 : (1 : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show 1 ≤ J₁ by omega)
  have h_loc_19459 : (A : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show A ≤ J₁ by omega)
  have hJ₀ : (J₀ : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show J₀ ≤ J₁ by omega)
  have hJ1 : (1 : ℝ) ≤ J := h_loc_3705.trans blo_104
  have h_loc_16021 : (0 : ℝ) ≤ J := zero_le_one.trans hJ1
  have h_le_1688 : ∀ g, derivation_finset_prod (cp g) ≤ J := fun g =>
    le_trans (by simpa using mul_le_mul_of_nonneg_right h_loc_3705 (mul_map_div_of_fixed (cp g))) (hQ g)
  have h_loc_3018 : (A : ℝ) * derivation_finset_prod E ≤ J := (mul_le_mul_of_nonneg_right h_loc_19459 (mul_map_div_of_fixed E)).trans h_le_784
  have hkk' : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  have h_loc_20302 : (C₁ : ℝ) ≤ k' := by exact_mod_cast (show C₁ ≤ k' by omega)
  have h_loc_9970 : 2 * (C₁ : ℝ) + 1 ≤ k' := by exact_mod_cast (show 2 * C₁ + 1 ≤ k' by omega)
  have h_loc_19976 : normalized_residue_map cp (fun i => ((t i : ℚ) : L)) 𝓜.dl ≠ 0 := by
    rw [normalized_residue_map_cast]
    exact_mod_cast hdl
  obtain ⟨-, hinv, scaled_root_bound, -, -⟩ := h_arg_197 L (fun i => ((t i : ℚ) : L)) ϑ (𝓜.val cp t ϑ)
    (isUnit_iff_ne_zero.mpr h_loc_19976) h_ne_zero_73 (fun f => by rw [ProjectiveImageCriterion.val]; field_simp)
  have h_ne_zero_68 : ∀ y, 𝓜.val cp t ϑ y ≠ 0 := fun y => left_ne_zero_of_mul_eq_one (hinv y).1
  obtain ⟨v, height_cons_one_le_sum, h_le_771, h_mem_1743⟩ := h_arg_14732 J cp t L ϑ hJ1 h_le_1688 ht hdl h_ne_zero_73
  obtain ⟨a, Ps, cls, group_action_of_lie_data, ha, hPs, h_mem_1036, hfi, hineq⟩ := h_loc_12429 Φ B s A l c W D₀ (C * (4 * W + 1)) dg L
    (𝓜.val cp t ϑ) 𝓜.inv 𝓜.fr 𝓜.normalized_coordinate_ratio w β τ βi v E ((C₁ : ℝ) * J) hs h_ne_zero_699 hA height_cons_one_le_sum hE h_le_771
    (fun y => ⟨(hinv y).1, (h_mem_1743 y).1, (h_mem_1743 y).2 τ⟩) hw
  beta_reduce at h_mem_1036 hfi hineq
  obtain ⟨h_loc_16502, h_loc_15393, hnone, hsome, -⟩ := h𝒜 group_action_of_lie_data
  have h_ne_126 := fun f => projective_image_specialization (h𝒜 group_action_of_lie_data) cp t a ϑ h_loc_19976 (fun n => (ha n).1) f
  have hif : ∀ f : FramedExponentData B s A, (if (𝒜 group_action_of_lie_data).ideal_multiplicity_le f then (C : ℝ) * (((4 * W : ℕ) : ℝ) + 1) else 0) =
      if f.2.1 = 0 then 0 else ((C * (4 * W + 1) : ℕ) : ℝ) := by
    intro f
    cases hb : (𝒜 group_action_of_lie_data).ideal_multiplicity_le f
    · simp [(h_loc_16502 f).mp hb]
    · have : f.2.1 ≠ 0 := fun h0 => by simp [(h_loc_16502 f).mpr h0] at hb
      simp [this]
  refine h_loc_10616 group_action_of_lie_data J cp (Sum.elim t a) 1 ?_ ?_ (polynomial_trace_realization_transfer (h𝒜 group_action_of_lie_data) h_arg_197) ?_ ?_ ?_ one_ne_zero ?_
    L ϑ Ps cls w τ (hcard.trans con_105) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hJ₀.trans blo_104
  · exact fun g => (mul_le_mul_of_nonneg_right hJ₀ (mul_map_div_of_fixed _)).trans (hQ g)
  · rintro (i | n)
    · exact (ht i).trans (mul_le_mul_of_nonneg_right hkk' h_loc_16021)
    · have h2 := (ha n).2
      have h3 := mul_le_mul_of_nonneg_right h_loc_9970 h_loc_16021
      simp only [Sum.elim_inr]
      linarith
  · obtain ⟨-, -, -, -, exi_115⟩ := h𝒜 group_action_of_lie_data
    obtain ⟨hD, -⟩ := exi_115 cp ℚ (Sum.elim t a) 0
    exact (hD.mpr ⟨isUnit_iff_ne_zero.mpr hdl, fun n => isUnit_iff_ne_zero.mpr (ha n).1⟩).ne_zero
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.separable_X
    · rw [(hsome f i).1, weighted_residue_rename]
      exact hsep _
  · exact (le_of_eq (by simp [derivation_finset_prod] : derivation_finset_prod 1 = 0)).trans (mul_nonneg (Nat.cast_nonneg _) h_loc_16021)
  · rw [h_loc_15393, weighted_residue_rename]
    exact h_arg_6041
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.Splits.X
    · rw [(hsome f i).1, weighted_residue_rename]
      exact h_arg_14221 _
  · rw [h_loc_15393, NumberFieldIntegrality.map_rename_sum_variables]
    exact h_ne_zero_73
  · intro f
    rw [(h_ne_126 f).2.1]
    exact div_ne_zero (pow_ne_zero _ (h_ne_zero_68 _))
      (mul_ne_zero (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)) (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)))
  · intro q hq i
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hint : IsIntegral ℤ ((((v : ℚ) * t i : ℚ)) : L) := by
      have := (h_mem_1743 (𝓜.fr 𝓜.root i)).1
      rw [scaled_root_bound i] at this
      rw [Rat.cast_mul, Rat.cast_intCast]
      exact this
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algHom_iff (x := (v : ℚ) * t i) ((Algebra.ofId ℚ L).restrictScalars ℤ)
        (algebraMap ℚ L).injective).mp (by simpa using hint))
    exact padic_val_nonneg_of_denominator_unit height_cons_one_le_sum (fun h => hq ((hPs q).mpr h)) (by simpa using hz)
  · exact (sum_log_prime_divisors_le_2 hM height_cons_one_le_sum hPs).trans (h_le_771.trans (mul_le_mul_of_nonneg_right h_loc_20302 h_loc_16021))
  · intro q hq
    obtain ⟨hβ, projective_residue_value_3, h_cont_47⟩ := h_mem_1036 q hq
    have hyz := (h_ne_126 (cls q)).1 (fun y => (w q).valuation L y ≤ 1) projective_residue_value_3
    refine ⟨(hw q).1, hyz.1, hyz.2, fun hc0 => ?_⟩
    obtain ⟨hδ, hle_121⟩ := h_cont_47 ((h_loc_16502 (cls q)).mp hc0)
    refine ⟨hδ, ?_⟩
    rintro (_ | j) g hg
    · rw [(h_ne_126 (cls q)).2.2.1, map_zero]
    · rw [(h_ne_126 (cls q)).2.2.2 j, hβ, normalized_residue_map_cast, map_mul, map_ratCast, (hw q).2 hle_121 j g hg]
  · rw [h_arg_14805 group_action_of_lie_data]
    intro i
    have hn := ((h_ne_126 group_action_of_lie_data).1 (fun y => ‖τ y‖ ≤ 1) hfi).1 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact h_loc_16021
  · rw [h_arg_14805 group_action_of_lie_data]
    intro i
    have hn := ((h_ne_126 group_action_of_lie_data).1 (fun y => ‖τ y‖ ≤ 1) hfi).2 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact h_loc_16021
  · rw [h_arg_14805 group_action_of_lie_data]
    simp only [fun f => (h_ne_126 f).2.1, hif]
    refine le_trans ?_ hineq
    exact auxiliary_parameter_estimate_2 hk hl (by omega) h_loc_16021 h_loc_15676 h_loc_3018 h_loc_4271
  · intro p _ hp _
    obtain ⟨Q₀, R, h_ne_zero_368, h_le_3407, hR⟩ := h_loc_2306 group_action_of_lie_data cp h_arg_197 p (by omega) (by omega)
    refine ⟨Q₀, R, h_ne_zero_368, mem_binary_padic_weight_filtration_of_le h_le_3407 (by exact_mod_cast (show 4 * W ≤ k' by omega)), fun f =>
      ⟨mem_binary_padic_weight_filtration_of_le (hR f).1 (by exact_mod_cast (show D₀ + 4 * W ≤ k' by omega)), (hR f).2.1, (hR f).2.2⟩⟩

def integer_size_bound (b : ℕ) : ℕ := rank_power_bound b (factorial_two_pow_mul_self b) b b

def height_margin_bound (b : ℕ) : ℕ := 27 * factorial_two_pow_mul_self b * b ^ 2 * (4 * integer_size_bound b)

def integral_degree_bound_6 (b : ℕ) : ℕ := b * ((2 * height_margin_bound b + 4 * integer_size_bound b + b + 3) * integral_degree_bound_1 b + 3)

def prime_local_pole_data (b : ℕ) : ℕ := 2 ^ integral_degree_bound_6 b * b * (integral_degree_bound_6 b + 4 * integer_size_bound b) + 4 * integer_size_bound b

def iterated_height_majorant (local_log_height : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  prime_local_pole_data b + local_log_height b (2 ^ integral_degree_bound_6 b + 1) * (4 * prime_local_pole_data b + 1)

def height_margin_inequality (local_log_height : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  b + 2 * integral_degree_bound_1 b + 1 + 2 * 2 ^ integral_degree_bound_6 b + iterated_height_majorant local_log_height b + height_margin_bound b + 4 * prime_local_pole_data b

def iterated_height_majorant_bound (local_log_height : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := b * (3 * (2 * iterated_height_majorant local_log_height b + 1) ^ b)

end w_arith.exists_symplectic_action_with_shift.four_term_bounds.AnalyticPolynomial_1

namespace w_arith.exists_symplectic_action_with_shift.four_term_bounds
open Ari_102 w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.DifferentialExactness AnalyticPolynomial_1

def local_height_majorant (local_log_height : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  polynomial_degree_majorant b (iterated_height_majorant_bound local_log_height b) (integral_degree_bound_6 b) (iterated_height_majorant local_log_height b + prime_local_pole_data b + height_margin_bound b + 1) +
    (5 * b + 2 ^ integral_degree_bound_6 b + 4 * prime_local_pole_data b + height_margin_inequality local_log_height b + 3 * iterated_height_majorant_bound local_log_height b + 3) +
    (height_margin_bound b + prime_local_pole_data b + iterated_height_majorant local_log_height b * b ^ 2 + iterated_height_majorant local_log_height b + 1)

theorem local_log_height_integral_condition (h_arg_8497 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], WittAuxiliaryPolynomial.witt_lift_polynomial_condition p K)
    (local_log_height : ℕ → ℕ → ℕ) : local_log_height_bound local_log_height (local_height_majorant local_log_height) := by
  intro exists_integral_lift_of_integer intertwining_operator_comparison h_arg_10355 γ Φ B _ _ _ s 𝓜 k b m hs hk hb h_arg_14705
  have h_le_8086 : ∀ (p : ℕ) [Fact p.Prime], comparison_map_specialization_condition p (PrimeLocalAnalysis.padic_matrix_set_transform p) := fun p _ =>
    prime_char_polynomial_relation p _ (h_arg_8497 p _) (differential_exactness_criterion p _ differential_exactness) (shifted_differential_exactness p _ (ideal_norm_character p) differential_exactness)
      (differential_exactness_condition p _ (ideal_norm_character p) differential_exactness) (polynomial_criterion_over_field _)
  have qua_113 : s ≤ b := by omega
  have residue_matrix_finset_property : k ≤ b := by omega
  have hB : Fintype.card B ≤ b := by omega
  have hg : 1 ≤ factorial_two_pow_mul_self b := by
    rw [factorial_two_pow_mul_self]
    omega
  have hc : 1 ≤ integer_size_bound b := Nat.le_add_left 1 _
  have h_loc_18314 : 100 * Fintype.card B * ((𝓜.W.natDegree + 1) * factorial_two_pow_mul_self b ^ s) *
      (2000 * factorial_two_pow_mul_self b * s ^ 3) ^ s < 2 ^ integer_size_bound b := by
    refine lt_of_le_of_lt ?_ (power_product_lt_two_pow b (factorial_two_pow_mul_self b) b b)
    have analytic_polynomial_condition_of_special_linear : 0 < b := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 hB)
      (Nat.mul_le_mul (Nat.succ_le_succ h_arg_14705.2.1.1) (Nat.pow_le_pow_right hg qua_113)))
      ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left qua_113 3)) s).trans
        (Nat.pow_le_pow_right (by positivity) qua_113))
  obtain ⟨D₀, h_loc_8654⟩ : ∃ D₀, D₀ = 27 * factorial_two_pow_mul_self b * s ^ 2 * (4 * integer_size_bound b) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ integral_degree_bound_6 b * s * (integral_degree_bound_6 b + 4 * integer_size_bound b) + 4 * integer_size_bound b :=
    ⟨_, rfl⟩
  have h_le_3096 : D₀ ≤ height_margin_bound b := by
    rw [h_loc_8654, height_margin_bound]
    gcongr
  have h_le_5096 : W ≤ prime_local_pole_data b := by
    rw [hW, prime_local_pole_data]
    gcongr
  have hn := card_framed_exponent_data_le (B := B) (s := s) hB qua_113 (le_refl (iterated_height_majorant local_log_height b))
  rw [← iterated_height_majorant_bound] at hn
  have hsize : local_height_majorant local_log_height b = _ := local_height_majorant.eq_1 local_log_height b
  have h_loc_13610 : 0 < 2 ^ integral_degree_bound_6 b := Nat.two_pow_pos _
  have h_le_6630 : 0 ≤ iterated_height_majorant local_log_height b * b ^ 2 := Nat.zero_le _
  refine archimedean_integral_estimate (absolute_value_comparison_condition_holds number_field_galois_property_2 measure_scale_4 rational_field_property_2 number_field_integral_bound_4 root_relation_subgroup finite_prime_estimate_11 (number_field_integral_estimate_3 number_field_integral_bound_4))
    root_relation_subgroup 𝓜 (c := 4 * integer_size_bound b) (D₀ := D₀) (C₁ := integral_degree_bound_1 b) (l := integral_degree_bound_6 b) (W := W) (dg := b)
    (C := local_log_height b (2 ^ integral_degree_bound_6 b + 1)) (A := iterated_height_majorant local_log_height b) (k' := height_margin_inequality local_log_height b)
    (J₀ := intertwining_operator_comparison (local_height_majorant local_log_height b) m) hs hk (by omega) ?_ residue_matrix_finset_property ?_ ?_ ?_
    (fun _ _ _ _ _ _ _ blo_104 hκ ht hdl theta_pos_1 => presentation_specialization_bound 𝓜 hk residue_matrix_finset_property qua_113 h_arg_14705.1 h_arg_14705.2.1 h_arg_14705.2.2.1 blo_104 hκ ht hdl theta_pos_1)
    (framed_exponent_presentation 𝓜 _ (integral_degree_bound_6 b) (4 * integer_size_bound b) W D₀) (fun _ => rfl) (polynomial_model_compatibility 𝓜 _ _ _ _) ?_
    fun group_action_of_lie_data => h_arg_10355 b _ γ (Fin s) _ _ _ _ _ (4 * W) _ (local_height_majorant local_log_height b) m (Nat.succ_pos _) ?_
      (Polynomial.natDegree_map_le.trans h_arg_14705.2.1.1) ?_ ?_
      (framed_polynomial_bound h_arg_14705 hn (E := iterated_height_majorant local_log_height b + prime_local_pole_data b + height_margin_bound b + 1) (by omega)
        (by omega) group_action_of_lie_data)
  · rw [integral_degree_bound_6]
    gcongr
  · rw [iterated_height_majorant]
    gcongr
  · rw [height_margin_inequality]
    omega
  · have hpos : 0 < local_height_majorant local_log_height b := by omega
    have hmul := Nat.le_mul_of_pos_right (intertwining_operator_comparison (local_height_majorant local_log_height b) m) hpos
    rw [comparison_size_bound, add_one_mul]
    omega
  · intro group_action_of_lie_data cp hcp p _ hp hA
    subst h_loc_8654 hW
    exact projective_count_estimate h_le_8086 𝓜 hs (projective_size_le_extension_bound h_arg_14705) hc h_loc_18314 _ (polynomial_model_compatibility 𝓜 _ _ _ _ group_action_of_lie_data) cp hcp p hp hA
  · rw [height_margin_inequality]
    omega
  · rintro f (_ | i)
    · exact Polynomial.natDegree_X_le.trans (by omega)
    · exact Polynomial.natDegree_map_le.trans (h_arg_14705.2.2.2.1 _).1
  · rw [Fintype.card_prod (FramedExponentData B s (iterated_height_majorant local_log_height b)) Bool, Fintype.card_bool, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_option, Fintype.card_unit, Fintype.card_fin]
    omega

end w_arith.exists_symplectic_action_with_shift.four_term_bounds
