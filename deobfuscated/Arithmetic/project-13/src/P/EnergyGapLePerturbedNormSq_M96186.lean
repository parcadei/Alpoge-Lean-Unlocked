import P.LogResidueNormNonneg_M89280
import P.AbsBSubLe_M65945
import P.IndependentSumMatrixEstimate_M99878
import P.MatrixFamilyPairingComm_M10674
import P.ExistsSeqLiftWithAlgebraicExtension_M03765
import P.FieldRangeLeOfRatiosGenerate_M19092
import P.IntegralBlockFormInjective_M84051
import P.DistNormalizeLeOfZero_M88122

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100

namespace place_midpoint_bound
theorem valuation_data_sum {L : Type*} [CompleteValuedLattice L] (u w : Mri_100 L) : (u ⊞₂ w).exists_maximal_ideal_of_valuation = u.exists_maximal_ideal_of_valuation ⊞₂ w.exists_maximal_ideal_of_valuation := by
  symm
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm,
    Mri_100.shift_shift_1, Mri_100.filtration_sum_projection, neg_add_rev]

theorem sq_sub_twice_error_le_sq {s D e : ℝ} (h : s ^ 2 - e ≤ s * D) : s ^ 2 - 2 * e ≤ D ^ 2 := by
  nlinarith [sq_nonneg (D - s)]

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏)
theorem filtration_pairing_lower_bound {x x' : Mri_100 𝔏} {c : ℝ} (h : v.b x' (v.exists_fixed_tripotent_of_idempotent x) - matrix_family_bilinear_form x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation ≤ c)
    (h' : v.b x (v.exists_fixed_tripotent_of_idempotent x') - matrix_family_bilinear_form x'.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation ≤ c) :
    dist x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation ^ 2 - 6 * c - 4 * (isi_100 x.exists_maximal_ideal_of_valuation * √c) ≤ dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent x') ^ 2 := by
  have short : ∀ y z, dist (v.exists_fixed_tripotent_of_idempotent y) (v.exists_fixed_tripotent_of_idempotent z) ≤ dist y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation := fun y z => (v.filtration_projection_properties y z).1
  have two : (x ⊞₂ (2 : ℝ≥0) • x').exists_maximal_ideal_of_valuation = x.exists_maximal_ideal_of_valuation ⊞₂ (2 : ℝ≥0) • x'.exists_maximal_ideal_of_valuation := by
    rw [valuation_data_sum, Mri_100.filtration_value_smul]
  have h_le_7402 : matrix_family_bilinear_form x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation + 2 * isi_100 x'.exists_maximal_ideal_of_valuation ^ 2 ≤ matrix_family_bilinear_form x'.exists_maximal_ideal_of_valuation (x.exists_maximal_ideal_of_valuation ⊞₂ (2 : ℝ≥0) • x'.exists_maximal_ideal_of_valuation) := by
    have := pairing_box_add_of_opposite x'.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation ((2 : ℝ≥0) • x'.exists_maximal_ideal_of_valuation)
    rwa [matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, matrix_family_pairing_comm, NNReal.coe_ofNat] at this
  have d₀₁ : dist (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ x')) (v.exists_fixed_tripotent_of_idempotent x) ≤ isi_100 x'.exists_maximal_ideal_of_valuation := E.BlockNormalForm.integral_estimate_le_maximal v x x'
  have d₁₂ : dist (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ x')) (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ (2 : ℝ≥0) • x')) ≤ isi_100 x'.exists_maximal_ideal_of_valuation := by
    refine (short _ _).trans ?_
    have e : (2 : ℝ≥0) • x'.exists_maximal_ideal_of_valuation = x'.exists_maximal_ideal_of_valuation ⊞₂ x'.exists_maximal_ideal_of_valuation := by
      simpa only [one_smul, one_add_one_eq_two] using (smul_add_smul_same 1 1 x'.exists_maximal_ideal_of_valuation).symm
    rw [two, valuation_data_sum, e]
    simpa only [dist_self, zero_add, dist_add_right_1] using dist_translate_scaled_sum x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation
        (x'.exists_maximal_ideal_of_valuation ⊞₂ x'.exists_maximal_ideal_of_valuation)
  have h_le_2231 : isi_100 x'.exists_maximal_ideal_of_valuation ^ 2 - 2 * (c / 2) ≤
      (dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ (2 : ℝ≥0) • x')) / 2) ^ 2 := by
    refine sq_sub_twice_error_le_sq ?_
    have exists_eval_growth_lipschitz := (abs_le.1 (E.BlockNormalForm.abs_b_sub_le v x' (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ (2 : ℝ≥0) • x')))).1
    have low := (v.pairing_le_and_dist_sq_le x' (x ⊞₂ (2 : ℝ≥0) • x')).1
    rw [two] at low
    linarith
  have mab_100 : dist (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ x')) (mid (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ (2 : ℝ≥0) • x'))) ≤ √c := by
    refine Real.le_sqrt_of_sq_le ((dist_midpoint_sq_le _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₀₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₁₂ 2
    linarith
  have nonproportional_of_distinct_unit_residues : isi_100 x.exists_maximal_ideal_of_valuation ^ 2 - 2 * (c + isi_100 x.exists_maximal_ideal_of_valuation * √c) ≤
      dist (v.exists_fixed_tripotent_of_idempotent x') (mid (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ (2 : ℝ≥0) • x'))) ^ 2 := by
    refine sq_sub_twice_error_le_sq ?_
    have exists_eval_growth_lipschitz := (abs_le.1 (E.BlockNormalForm.abs_b_sub_le v x (v.exists_fixed_tripotent_of_idempotent x') (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ x')))).1
    have low := (v.pairing_le_and_dist_sq_le x (x ⊞₂ x')).1
    have sup := pairing_box_add_of_opposite x.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation
    have exi_200 := mul_le_mul_of_nonneg_left ((dist_triangle_right (v.exists_fixed_tripotent_of_idempotent x') (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ x')) _).trans
      (add_le_add le_rfl mab_100)) (matrix_norm_nonneg x.exists_maximal_ideal_of_valuation)
    rw [valuation_data_sum] at low
    rw [pairing_self_eq_norm_sq] at sup
    rw [matrix_family_pairing_comm] at h'
    linarith
  have side : dist (v.exists_fixed_tripotent_of_idempotent x') (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ (2 : ℝ≥0) • x')) ^ 2 ≤
      isi_100 x.exists_maximal_ideal_of_valuation ^ 2 + isi_100 x'.exists_maximal_ideal_of_valuation ^ 2 + 2 * matrix_family_bilinear_form x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation := by
    refine (pow_le_pow_left₀ dist_nonneg (short _ _) 2).trans ?_
    rw [two, dist_sq_eq_symm_integral, norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, NNReal.coe_ofNat]
    linarith
  have cn := dist_midpoint_sq_le (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ (2 : ℝ≥0) • x')) (v.exists_fixed_tripotent_of_idempotent x')
  rw [dist_sq_eq_symm_integral, dist_comm]
  linarith
end place_midpoint_bound

theorem place_midpoint_bound_holds : place_midpoint_bound_hypothesis := by
  intro 𝔏 _ v x x' T c h h'
  have c0 : 0 ≤ c := le_trans (sub_nonneg.2 (v.pairing_le_and_dist_sq_le x x').1)
      (matrix_family_pairing_comm x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation ▸ h')
  have mean : ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')).exists_maximal_ideal_of_valuation = mid x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation := by
    rw [Mri_100.filtration_value_smul, place_midpoint_bound.valuation_data_sum, midpoint_eq_half_smul_sum, one_div]
  have mat_110 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have d₁ : dist (v.exists_fixed_tripotent_of_idempotent ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.exists_fixed_tripotent_of_idempotent x) ≤ 1 / 2 * dist x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation := by
    refine (v.filtration_projection_properties _ _).1.trans_eq ?_
    rw [mean, dist_comm, mid, dist_interpolate_1 _ _ mat_110]
  have d₂ : dist (v.exists_fixed_tripotent_of_idempotent ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.exists_fixed_tripotent_of_idempotent x') ≤ (1 - 1 / 2) * dist x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation := by
    refine (v.filtration_projection_properties _ _).1.trans_eq ?_
    rw [mean, mid, dist_segment_right_1 _ _ mat_110]
  have mab_100 : dist (v.exists_fixed_tripotent_of_idempotent ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent x')) ≤
      √(2 * c + isi_100 x.exists_maximal_ideal_of_valuation * √c) := by
    refine Real.le_sqrt_of_sq_le ((dist_midpoint_sq_le _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₂ 2
    have h₃ := place_midpoint_bound.filtration_pairing_lower_bound v h h'
    linarith
  have labelled_row_relation := v.busemann_function_condition T (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent x') _ mat_110
  have exists_eval_growth_lipschitz := (abs_le.1 (E.BlockNormalForm.abs_b_sub_le v T (v.exists_fixed_tripotent_of_idempotent ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')))
      (mid (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent x')))).1
  have := mul_le_mul_of_nonneg_left mab_100 (matrix_norm_nonneg T.exists_maximal_ideal_of_valuation)
  rw [mid] at exists_eval_growth_lipschitz this
  linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition translated_modular_norm
open w_arith.E (augmented_index_sum uniform_polynomial_criterion permute_configuration)

namespace finite_set_arithmetic_condition_1

variable {R 𝒜 𝒜' σ σ' : Type} [CommRing R]

theorem uniform_criterion_refl {τ : Type} (Z : τ → augmented_index_sum) : uniform_polynomial_criterion Z Z 0 := by
  simp [uniform_polynomial_criterion, PrimeLocalAnalysis.thi_100]

theorem weight_map_compatible_with_inclusion [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    weight_map_compatible (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inl) w (block_sum_weights w w' ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim v 0, rfl⟩⟩, fun α v => ?_⟩
  simp [gram_form_eq_quadratic_of_sum, Fintype.sum_sum_type, block_sum_weights]

theorem restrict_relation_to_right_summand [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    weight_map_compatible (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inr) w' (block_sum_weights w w' ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim 0 v, rfl⟩⟩, fun α v => ?_⟩
  simp [gram_form_eq_quadratic_of_sum, Fintype.sum_sum_type, block_sum_weights]

theorem projective_direction_block_sum {A : MaskedCoefficientBounds} (P : A.IntegralFieldRealization) (w : σ → 𝒜 → A.Pol_101) (w' : σ' → 𝒜' → A.Pol_101)
    (hw : projective_direction_relation P w) (hw' : projective_direction_relation P w') : projective_direction_relation P (block_sum_weights w w') := by
  unfold projective_direction_relation IntegralDifferentialBasis at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (PrimeLocalAnalysis.padic_matrix_set_transform (P.1 : ℕ))
    (PrimeLocalAnalysis.padic_matrix_set_transform (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, block_sum_weights]

end finite_set_arithmetic_condition_1

theorem finite_nonnegative_sum_bound : boundedness_hypothesis_3 := by
  intro scale_compatibility scale_condition_6 A n S P 𝒜 σ 𝒜' σ' _ _ _ _ _ _ _ _ Z Z' w w' a a' y y' e e' p t hP int_109 hZ' h
    h' ht
  have hF := finite_set_arithmetic_condition_1.projective_direction_block_sum P w w' h.1 h'.1
  have exists_uniform_rank_threshold : ∀ {τ : Type} [Fintype τ] (X : τ → augmented_index_sum), permute_configuration 1 X = X :=
    fun X => funext fun _ => PrimeLocalAnalysis.FiniteSetMeasure.residue_reindex_one _
  have hl : S.weighted_realization_estimate P (Sum.elim Z Z') (block_sum_weights w w' ∘ Sum.inl) a y e p := by
    have := (scale_condition_6 S P Z w a y e p hP h).carry (Sum.elim Z Z') (fun v => v ∘ Sum.inl) _ 1 0 int_109
      (by rw [exists_uniform_rank_threshold]; exact finite_set_arithmetic_condition_1.uniform_criterion_refl Z) (finite_set_arithmetic_condition_1.weight_map_compatible_with_inclusion w w')
    simpa only [one_smul, sub_zero] using this
  have hr : S.weighted_realization_estimate P (Sum.elim Z Z') (block_sum_weights w w' ∘ Sum.inr) a' y' e' p := by
    have := (scale_condition_6 S P Z' w' a' y' e' p hP h').carry (Sum.elim Z Z') (fun v => v ∘ Sum.inr) _ 1 0
      hZ' (by rw [exists_uniform_rank_threshold]; exact finite_set_arithmetic_condition_1.uniform_criterion_refl Z') (finite_set_arithmetic_condition_1.restrict_relation_to_right_summand w w')
    simpa only [one_smul, sub_zero] using this
  have hL : S.weighted_realization_estimate P (Sum.elim Z Z') (block_sum_weights w w') (sum_weights a (0 : σ' × Fin n → ℝ≥0)) y e
      p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((scale_compatibility S P (block_sum_weights w w') E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
      (fun _ _ => rfl) ?_).2]
    · exact hl.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · exact absurd ⟨α, rfl⟩ hx
      · rfl
  have hR : S.weighted_realization_estimate P (Sum.elim Z Z') (block_sum_weights w w') (sum_weights (0 : σ × Fin n → ℝ≥0) a') y'
      e' p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((scale_compatibility S P (block_sum_weights w w') E hP hF hE.1).sub Sum.inr _ a' Sum.inr_injective
      (fun _ _ => rfl) ?_).2]
    · exact hr.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · rfl
      · exact absurd ⟨α, rfl⟩ hx
  have hsum := (scale_condition_6 S P _ _ _ y e p hP hL).box _ y' e' t hR ht
  have hw : sum_weights a (0 : σ' × Fin n → ℝ≥0) + sum_weights 0 a' = sum_weights a a' := by
    funext x
    rcases x with ⟨α | α, j⟩ <;> simp [sum_weights]
  rwa [hw] at hsum

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end

end

namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets

private theorem log_scale_bounds_3 {z : ℝ} (hz : 0 ≤ z) :
    z / 2 ≤ z - Real.log (ArithmeticScaleData.encard_ge_of_short_vector z) ∧
      z - Real.log (ArithmeticScaleData.encard_ge_of_short_vector z) ≤ z / 2 + Real.log 2 := by
  have hm : ArithmeticScaleData.encard_ge_of_short_vector z = ⌊Real.exp (z / 2)⌋₊ := rfl
  have hy0 : 0 < Real.exp (z / 2) := Real.exp_pos _
  have hy1 : 1 ≤ Real.exp (z / 2) := Real.one_le_exp (by positivity)
  have hm1 : (1 : ℝ) ≤ ArithmeticScaleData.encard_ge_of_short_vector z := by
    rw [hm]
    exact_mod_cast Nat.le_floor (by simpa using hy1)
  have h_loc_12911 : (ArithmeticScaleData.encard_ge_of_short_vector z : ℝ) ≤ Real.exp (z / 2) := by
    rw [hm]
    exact Nat.floor_le hy0.le
  have h_loc_22616 : Real.exp (z / 2) < ArithmeticScaleData.encard_ge_of_short_vector z + 1 := by
    rw [hm]
    exact Nat.lt_floor_add_one _
  have exh_100 : Real.log (Real.exp (z / 2)) = z / 2 := Real.log_exp _
  constructor
  · have := Real.log_le_log (by linarith) h_loc_12911
    linarith
  · have h2 : Real.exp (z / 2) / 2 ≤ ArithmeticScaleData.encard_ge_of_short_vector z := by linarith
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_div hy0.ne' two_ne_zero] at this
    linarith

private theorem arithmetic_scale_identity (x : ℝ) :
    ∀ (p : ℕ) (z : ℝ), (ArithmeticScaleData.complex_matrix_reduction_consequences x p z).card ≤ 2 ^ p
  | 0, z => by simp [ArithmeticScaleData.complex_matrix_reduction_consequences]
  | p + 1, z => by
    simp only [ArithmeticScaleData.complex_matrix_reduction_consequences]
    rw [pow_succ, mul_two]
    exact (Finset.card_union_le _ _).trans
      (add_le_add (arithmetic_scale_identity x p _) (arithmetic_scale_identity x p _))

private theorem iterated_scale_bounds {x : ℝ} (hx : 1 ≤ x) (p : ℕ) :
    ∀ z : ℝ, 0 ≤ z → ∀ z' ∈ ArithmeticScaleData.complex_matrix_reduction_consequences x p z,
      z ≤ 2 ^ p * z' ∧ 2 ^ p * z' ≤ z + 6 * x * (2 ^ p - 1) := by
  induction p with
  | zero =>
    intro z _ z' hz'
    simp only [ArithmeticScaleData.complex_matrix_reduction_consequences, Finset.mem_singleton] at hz'
    subst hz'
    simp
  | succ p ih =>
    intro z hz z' hz'
    have step : ∀ w : ℝ, z / 2 ≤ w → w ≤ z / 2 + 3 * x → z' ∈ ArithmeticScaleData.complex_matrix_reduction_consequences x p w →
        z ≤ 2 ^ (p + 1) * z' ∧ 2 ^ (p + 1) * z' ≤ z + 6 * x * (2 ^ (p + 1) - 1) := by
      intro w hw₁ hw₂ hw
      obtain ⟨h₁, h₂⟩ := ih w (by linarith) z' hw
      rw [pow_succ', mul_assoc]
      constructor <;> linarith
    simp only [ArithmeticScaleData.complex_matrix_reduction_consequences, Finset.mem_union] at hz'
    obtain ⟨h₁, h₂⟩ := log_scale_bounds_3 hz
    rcases hz' with hz' | hz'
    · exact step _ (by linarith) le_rfl hz'
    · exact step _ h₁ (by linarith [Real.log_two_lt_d9]) hz'

theorem finite_log_sum_bound : finite_arithmetic_structure := by
  intro x p z hx hz
  refine ⟨arithmetic_scale_identity x p z, fun z' hz' => ?_⟩
  obtain ⟨h₁, h₂⟩ := iterated_scale_bounds hx p z hz z' hz'
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  constructor
  · rw [div_le_iff₀ hp]
    linarith
  · calc z' = 2 ^ p * z' / 2 ^ p := by field_simp
      _ ≤ (z + 6 * x * 2 ^ p) / 2 ^ p := by gcongr; linarith
      _ = z / 2 ^ p + 6 * x := by field_simp

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

section

open NumberField Module
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets

private theorem sum_padic_orders_mul_log_two_le_log_abs (s : Finset Nat.Primes) {D : ℤ} (hD : D ≠ 0) :
    ((∑ P ∈ s, padicValInt P D : ℕ) : ℝ) * Real.log 2 ≤ Real.log |(D : ℝ)| := by
  have hdvd : (∏ P ∈ s, ((P : ℕ) : ℤ) ^ padicValInt P D) ∣ D := by
    refine Finset.prod_dvd_of_coprime (fun P _ Q _ hPQ => ?_) fun P _ => ?_
    · refine IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.2 ?_)
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_primes P.2 Q.2).2 fun h => hPQ (Subtype.ext h)
    · have := Fact.mk P.2
      exact padicValInt_dvd D
  have hle : (2 : ℤ) ^ (∑ P ∈ s, padicValInt P D) ≤ |D| := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun P _ => ?_).trans
      (Int.le_of_dvd (abs_pos.2 hD) ((dvd_abs _ _).2 hdvd))
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast P.2.two_le) _
  have hle' : (2 : ℝ) ^ (∑ P ∈ s, padicValInt P D) ≤ |(D : ℝ)| := by exact_mod_cast hle
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) hle'

theorem auxiliary_condition_holds_2 : arithmetic_prime_condition_of_splitting := by
  intro h_arg_2270 A n S₀ ξ exists_bihomogeneous_coordinates hκ cont
  obtain ⟨-, h_loc_18314, -⟩ := h_arg_2270 A.F
  choose s hs using h_loc_18314
  have mem : ∀ P ∈ S₀.W.sigma s, P.1 ∈ S₀.W := fun P hP => (Finset.mem_sigma.1 hP).1
  refine ⟨
    { c₀ := 2000
      exists_bihomogeneous_coordinates := exists_bihomogeneous_coordinates
      W := S₀.W.sigma s
      pmin := S₀.pmin
      residue_polynomial_1 := S₀.residue_polynomial_1
      hP := fun P hP => S₀.hP P.1 (mem P hP)
      lam := S₀.lam
      κ := S₀.κ'
      parameter_nonneg_4 := hκ
      ζ := S₀.ζ'
      ξ := ξ
      cont := fun P hP => cont P.1 (mem P hP)
      ThetaAdditionLaw := S₀.ThetaAdditionLaw
      auxiliary_matrix_minor := S₀.auxiliary_matrix_minor
      η := S₀.η
      one_le := S₀.one_le
      inv_sq_pos := S₀.inv_sq_pos },
    { mem := mem
      card := ?_
      eq := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      zeta := rfl }⟩
  have hD := discr_ne_zero A.F
  have hsum : S₀.W.card * finrank ℚ A.F ≤
      (S₀.W.sigma s).card + 2 * ∑ P ∈ S₀.W, padicValInt P (discr A.F) :=
    calc S₀.W.card * finrank ℚ A.F = ∑ _P ∈ S₀.W, finrank ℚ A.F := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ P ∈ S₀.W, ((s P).card + 2 * padicValInt P (discr A.F)) :=
          Finset.sum_le_sum fun P _ => hs P
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_sigma]
  have hsum' : (S₀.W.card : ℝ) * finrank ℚ A.F ≤
      (S₀.W.sigma s).card + 2 * ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have wed_100 := sum_padic_orders_mul_log_two_le_log_abs S₀.W hD
  have hL : 0 ≤ Real.log |(discr A.F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs hD)
  have exc_100 := Real.log_two_gt_d9
  have hd : (0 : ℝ) < finrank ℚ A.F := Nat.cast_pos.2 finrank_pos
  have height_cons_one_le_sum : (0 : ℝ) ≤ ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [SubobjectIntervalQuotient.card, MaskedCoefficientBounds.dim, log_discriminant]
  rw [mul_div_assoc', sub_le_iff_le_add, ← add_div, le_div_iff₀ hd]
  nlinarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100

namespace local_factor_prime_norm_bound
section Weights
variable {n : ℕ} (j : Fin n)
theorem coordinate_weight_false (l : ℕ) : norm_kronecker_eq_mul (fun i => signed_coordinate_weight_1 j (false, i)) l = if l ≤ j then 1 else 0 := by
  rw [norm_kronecker_eq_mul, Finset.sum_eq_single j (fun i _ h => by simp [signed_coordinate_weight_1, h]) (by simp)]
  simp [signed_coordinate_weight_1]
theorem sum_ite_succ_eq {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = j then f i else 0) = if 0 < (j : ℕ) then f (j - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n)
        (fun i _ hi => if_neg fun e => hi (Fin.ext (by simp; omega))) (by simp),
      if_pos (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
theorem coordinate_weight_true (l : ℕ) : norm_kronecker_eq_mul (fun i => signed_coordinate_weight_1 j (true, i)) l = if l + 1 ≤
    j then 1 else 0 := by
  rw [norm_kronecker_eq_mul, Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 =
      j then (if l ≤ (i : ℕ) then 1 else 0) else 0)
    fun i _ => by simp only [signed_coordinate_weight_1, if_true]; split_ifs <;> rfl, sum_ite_succ_eq j fun i => if l ≤
                    i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega
theorem successive_measure_bounds : weight_vector_condition (fun i => signed_coordinate_weight_1 j (false, i)) fun i =>
    signed_coordinate_weight_1 j (true, i) := fun l => by
  simp only [coordinate_weight_false, coordinate_weight_true]
  refine ⟨?_, ?_, le_rfl⟩ <;> split_ifs <;> first | omega | simp
theorem paired_diagonal_sub_eq (κ : ℝ) :
    number_field_zeta_condition.paired_integrals_eq_diagonal n κ (fun i => signed_coordinate_weight_1 j (false, i)) - number_field_zeta_condition.paired_integrals_eq_diagonal n κ
        (fun i => signed_coordinate_weight_1 j (true, i)) = κ := by
  rw [number_field_zeta_condition.paired_integrals_eq_diagonal, number_field_zeta_condition.paired_integrals_eq_diagonal, Finset.sum_eq_single j (fun i _ h => by simp [signed_coordinate_weight_1, h])
      (by simp),
    Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 =
        j then (((i : ℕ) : ℝ) + 1) * κ else 0)
      fun i _ => by simp only [signed_coordinate_weight_1, if_true]; split_ifs <;> simp, sum_ite_succ_eq j fun i =>
                      ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    simp [signed_coordinate_weight_1]
    ring
  · simp [signed_coordinate_weight_1, Nat.eq_zero_of_not_pos h]
theorem signed_weight_sq_le {A : MaskedCoefficientBounds} (S : SubobjectIntervalQuotient A n) :
    S.κ ≤ g_of_lefschetz_and_symmetric_operators S (signed_coordinate_weight_1 j) 0 ^ 2 ∧ g_of_lefschetz_and_symmetric_operators S (signed_coordinate_weight_1 j) 0 ^ 2 ≤
        n * S.κ * (∑ q, (signed_coordinate_weight_1 j q : ℝ)) ^ 2 := by
  have com_109 := S.parameter_nonneg_4
  have symmetric_shear_conjugation : ∀ x y, 0 ≤ sum_100 Bool n S.κ x y := fun x y => by unfold sum_100; split_ifs <;> positivity
  have g1 : ∀ x y, sum_100 Bool n S.κ x y ≤ n * S.κ := fun x y => by
    unfold sum_100
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ com_109
      exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by have := x.2.2; omega)
    · positivity
  have t0 : ∀ x y, 0 ≤ (signed_coordinate_weight_1 j x : ℝ) * sum_100 Bool n S.κ x y * signed_coordinate_weight_1 j y := fun x y =>
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (symmetric_shear_conjugation x y)) (NNReal.coe_nonneg _)
  simp only [g_of_lefschetz_and_symmetric_operators, map_111, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => t0 x y)]
  constructor
  · refine le_trans ?_ ((Finset.single_le_sum (fun y _ => t0 (false, j) y)
        (Finset.mem_univ (false, j))).trans
      (Finset.single_le_sum (f := fun x => ∑ y,
          (signed_coordinate_weight_1 j x : ℝ) * sum_100 Bool n S.κ x y * signed_coordinate_weight_1 j y)
        (fun x _ => Finset.sum_nonneg fun y _ => t0 x y) (Finset.mem_univ (false, j))))
    simp only [signed_coordinate_weight_1, sum_100, Bool.false_eq_true, if_false, if_true, NNReal.coe_one, one_mul,
        mul_one, min_self]
    exact le_mul_of_one_le_left com_109 (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (g1 x y)
        (mul_nonneg (signed_coordinate_weight_1 j x).coe_nonneg (signed_coordinate_weight_1 j y).coe_nonneg)
    linarith
end Weights

def energy_gap_le_perturbed_norm_sq {R 𝒜 : Type} [CommRing R] (w : 𝒜 → R) (s : R) : Bool → 𝒜 ⊕ 𝒜 → R :=
  fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => s * w l)
def shift {𝒜 : Type} (N : ℤ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 ⊕ 𝒜 → ℤ := Sum.elim (fun α => N * v (.inr α)) 0
def equivariant_prime_family_bound {K : ℕ} (v : Fin (K + 2)) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 2⁻¹

theorem augmented_weight_shift {R 𝒜 : Type} [CommRing R] [Fintype 𝒜] (w : 𝒜 → R) (N : ℤ) :
    weight_map_compatible (fun v => v + shift N v) (energy_gap_le_perturbed_norm_sq w 0) (energy_gap_le_perturbed_norm_sq w N) := by
  refine ⟨⟨fun v v' => funext fun x => ?_, fun v => ⟨v + shift (-N) v, funext fun x => ?_⟩⟩,
      fun b v => ?_⟩
  · cases x <;> simp [shift]
    ring
  · cases x <;> simp [shift]
  · cases b <;> simp [gram_form_eq_quadratic_of_sum, energy_gap_le_perturbed_norm_sq, shift, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib,
        mul_left_comm, mul_assoc]
theorem masked_coefficient_matrix_identity {A : MaskedCoefficientBounds} {𝒜 : Type} (P : A.IntegralFieldRealization) (w : 𝒜 → A.Pol_101) (s : A.Pol_101) :
    (Matrix.of fun α l => P.2 (energy_gap_le_perturbed_norm_sq w s α l)) =
      paired_row_transform (fun _ : Unit => false) (fun _ => true) (P.2 s)
          (Matrix.of fun α l => P.2 (energy_gap_le_perturbed_norm_sq w 0 α l)) := by
  ext b l : 1
  cases b <;> cases l <;> simp [energy_gap_le_perturbed_norm_sq, paired_row_transform]
theorem sum_first_two_constant {K : ℕ} (a b : ℝ) : ∑ v : Fin (K + 2), (if (v : ℕ) < 2 then a else b) =
    2 * a + K * b := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => if_neg (by simp)]
  simp
  ring
theorem sum_min_shift_div_pow (K : ℕ) : ∑ v : Fin (K + 2), (equivariant_prime_family_bound v : ℝ) = 2 + K / 2 := by
  rw [Finset.sum_congr rfl (g := fun v : Fin (K + 2) => if (v : ℕ) < 2 then (1 : ℝ) else 2⁻¹)
    fun v _ => by unfold equivariant_prime_family_bound; split_ifs <;> simp, sum_first_two_constant]
  ring
theorem hadamard_cone_matrix_estimate (mat_110 : dist_half_smul_le_of_dist_le) {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {K : ℕ}
    {u y z : Fin (K + 2) → X}
    {r ρ e : ℝ} (tendsto_inv_pow_at_top_zero : 0 < r) (he : 2 * e ≤ r) (hz : ∀ v, isi_100 (z v) = r) (hy : ∀ v, isi_100 (y v) = ρ)
    (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (equivariant_prime_family_bound v • y v) ≤ 2) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e) - K * e ^ 2 ≤ ∑ v, r * (r - dist (u v) (z v)) := by
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (f := fun v : Fin (K + 2) =>
    if (v : ℕ) < 2 then r * (ρ - 2 * e - 2) else r * (ρ / 2 - e ^ 2 / r - 2)) fun v _ => ?_)
  · rw [sum_first_two_constant]
    field_simp
    ring
  · have exi_200 := dist_triangle (u v) (equivariant_prime_family_bound v • y v) (z v)
    have hu := hu v
    unfold equivariant_prime_family_bound at exi_200 hu
    split_ifs at exi_200 hu ⊢
    · have : ρ ≤ e + r := hy v ▸ (dist_triangle (y v) (z v) 0).trans (add_le_add (hd v) (hz v).le)
      rw [one_smul] at exi_200 hu
      exact mul_le_mul_of_nonneg_left (by linarith [hd v]) tendsto_inv_pow_at_top_zero.le
    · have := mat_110 (y v) (z v) r e (hz v) (hd v) tendsto_inv_pow_at_top_zero he
      rw [hy v] at this
      exact mul_le_mul_of_nonneg_left (by linarith) tendsto_inv_pow_at_top_zero.le
theorem quadratic_estimate_of_gap {h S k r e G lam κ₁ : ℝ} (h0 : 0 ≤ h) (com_109 : 0 ≤ k) (e0 : 0 ≤ e) (exists_add_hom_ne_zero_on_family : 0 < lam)
    (hr : lam / 2 ≤ r)
    (hh : h ≤ k * (r + e)) (hG : (S - h) * r ≤ G) (period_function_space : 0 ≤ G) (extend_with_witnesses : G ≤ lam ^ 2 / 2)
    (hκ : G + e * lam ≤ κ₁) :
    h * (S - h) ≤ k * κ₁ := by
  rcases le_total (S - h) 0 with d | d
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 d).trans (mul_nonneg com_109 (le_trans (by positivity) hκ))
  · have h₁ : S - h ≤ lam := le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hr d])
        (half_pos exists_add_hom_ne_zero_on_family)
    have h₂ := mul_le_mul_of_nonneg_left h₁ e0
    calc h * (S - h) ≤ k * (r + e) * (S - h) := mul_le_mul_of_nonneg_right hh d
      _ = k * ((S - h) * r + e * (S - h)) := by ring
      _ ≤ k * κ₁ := mul_le_mul_of_nonneg_left (by linarith) com_109
end local_factor_prime_norm_bound

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end

end
