module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ConfigurationMapNormalization_M39691
public import P.FlatSumLe_M33625

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisOrbit

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ceil_interval_bounds {x : ℝ} (hx : 3 ≤ x) :
    1 ≤ ⌈x * Real.log x ^ 2⌉₊ / 2 ∧ (⌈x * Real.log x ^ 2⌉₊ : ℝ) ≤ x ^ 4 := by
  have hx0 : 0 < x := by linarith
  have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
  have h_loc_12726 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have h_loc_23286 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have exc_100 : 1 ≤ Real.log x ^ 2 := one_le_pow₀ h_loc_12726
  have hy : (1 : ℝ) < x * Real.log x ^ 2 := by nlinarith
  have h2 : 1 < ⌈x * Real.log x ^ 2⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hy)
  refine ⟨by omega, ?_⟩
  have hc := Nat.ceil_lt_add_one (mul_nonneg hx0.le (sq_nonneg (Real.log x)))
  have hsq : Real.log x ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) h_loc_23286 2
  have h3 : x * Real.log x ^ 2 ≤ x ^ 3 := by
    calc x * Real.log x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_left hsq hx0.le
      _ = x ^ 3 := by ring
  have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ (by linarith)
  have h4 : x ^ 4 = x * x ^ 3 := by ring
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hx3)]

theorem quartic_le_majorant {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ^ 4 ≤ x ^ (4 * (a + 30)) := by
  have h := Real.rpow_le_rpow_of_exponent_le hx (show (4 : ℝ) ≤ 4 * (a + 30) by linarith)
  have e : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rwa [e] at h

theorem self_le_rpow_add_thirty {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ≤ x ^ (a + 30) := by
  have h := Real.rpow_le_rpow_of_exponent_le hx (show (1 : ℝ) ≤ a + 30 by linarith)
  rwa [Real.rpow_one] at h

variable (E : BlowupSequenceOpenCover L)

theorem measure_scale_pos (j : ℕ) : 0 < E.measure_scale_2 j :=
  mul_pos E.g.beta_condition (Real.exp_pos _)

theorem measure_scale_mono_2 {i j : ℕ} (h : i ≤ j) : E.measure_scale_2 i ≤ E.measure_scale_2 j := by
  unfold BlowupSequenceOpenCover.measure_scale_2
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) E.g.beta_condition.le
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have hij : (i : ℝ) ≤ j := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hij hN) E.g.inv_sq_pos.le

theorem measure_scale_lt_of_mem_slice {j : ℕ} {μ : ℝ} (h : μ ∈ E.real_slice j) : E.measure_scale_2 j < μ := by
  simp only [BlowupSequenceOpenCover.real_slice, Set.mem_iUnion, exists_prop] at h
  obtain ⟨t, ht, hμ⟩ := h
  simp only [BlowupSequenceOpenCover.eli_100, Finset.mem_Ico] at ht
  have hη := E.g.inv_sq_pos
  have hβ := E.g.beta_condition
  obtain ⟨h1, -⟩ := hμ
  refine lt_of_le_of_lt ?_ h1
  unfold BlowupSequenceOpenCover.measure_scale_2
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
  have h_loc_6798 : ((j : ℝ) * E.N₁) ≤ t := by exact_mod_cast ht.1
  exact mul_le_mul_of_nonneg_right h_loc_6798 hη.le

end ExtendedRiemannHypothesis_1.GaloisOrbit

namespace ExtendedRiemannHypothesis_1.GaloisPlaceAction

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open ExtendedRiemannHypothesis_1.GaloisOrbit

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eventual_algebra_threshold :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x → ∀ p : R.supp,
      1 ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 ∧ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) ≤ (R.L' p).Z ∧ 0 < ((R.L' p).A : ℝ) ∧
      ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) * (2 * GeneratedFunctionAlgebra.a₀) / (R.L' p).P ≤ (R.L' p).A ∧
      ∀ (k : R.FinitePadicDifferentialData) (τ : L ≃ₐ[ℚ] L) (j : ℕ), (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k) τ j ≠ 0 →
        j + (R.L' p).m₁ < (R.L' p).preserves_product_and_polynomial ∧ (R.L' p).measure_scale_2 (j + 1) ≤ 2 * GeneratedFunctionAlgebra.a₀ := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := AuxiliaryParameterBounds.configuration_map_normalization (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₀ h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max x₁ 3, fun GeneratedFunctionAlgebra R hx p => ?_⟩
  have hx3 : (3 : ℝ) ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) hx
  have hF := (hx₁ GeneratedFunctionAlgebra R (le_trans (le_max_left _ _) hx)).1
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have ha := R.parameter_nonneg
  obtain ⟨h_arg_9911, parabolic_lie_automorphism_iff_real⟩ := ceil_interval_bounds hx3
  have h_loc_2278 : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) ≤ GeneratedFunctionAlgebra.x ^ 4 := parabolic_lie_automorphism_iff_real
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.one_lt.le
  have hcard : 3 ≤ 10 * Fintype.card (L ≃ₐ[ℚ] L) := by
    have := Fintype.card_pos_iff.2 ⟨(1 : L ≃ₐ[ℚ] L)⟩
    omega
  have hq3 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ tangent_size_one_of_height_axioms hcard
  have h_le_4468 := quartic_le_majorant (by linarith : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x) ha
  have h_loc_12561 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ tangent_size_one_of_height_axioms
  have h_le_4896 : 0 ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
  have h_loc_23255 : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) * (R.q₀ : ℝ) ^ 3 ≤ R.Z := by
    calc (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) * (R.q₀ : ℝ) ^ 3 ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) * (R.q₀ : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (h_loc_2278.trans h_le_4468) (by positivity)
      _ = (R.q₀ : ℝ) ^ 3 * GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := mul_comm _ _
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) :=
          mul_le_mul_of_nonneg_right hq3 h_le_4896
      _ ≤ R.Z := R.power_product_le_z
  have h_loc_4474 : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) ≤ R.Z := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible) (sub_nonneg.2 h_loc_12561)]
  have h_diff : 0 < R.Z := by linarith [R.number_field_measure_eq]
  have hh : 0 < GeneratedFunctionAlgebra.h := lt_of_lt_of_le (pow_pos h_diff _) R.scale_pow_le_height
  have h_loc_18794 : GeneratedFunctionAlgebra.a₀ = GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x := rfl
  have ha₀ : 0 < GeneratedFunctionAlgebra.a₀ := by rw [h_loc_18794]; exact mul_pos hh hx0
  have tan_101 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := pow_pos (by linarith) 3
  have h_lt_1188 : 0 < R.β := by rw [R.β_eq]; exact div_pos (mul_pos hh hx0) tan_101
  have h_subset_72 : (R.L' p).Z = R.Z := rfl
  have h_le_3631 : (R.L' p).g.β = R.β := R.place_beta_eq p.1 p.2
  have hA : ((R.L' p).A : ℝ) = R.β * R.Z := by
    show (((R.L' p).g.β * (R.L' p).Z).toNNReal : ℝ) = _
    rw [h_le_3631, h_subset_72, Real.coe_toNNReal _ (mul_pos h_lt_1188 h_diff).le]
  refine ⟨h_arg_9911, h_loc_4474, by rw [hA]; exact mul_pos h_lt_1188 h_diff, ?_, ?_⟩
  · rw [hA]
    have hP : (1 : ℝ) ≤ ((R.L' p).P : ℝ) := by
      have h5 : 1 ≤ (R.L' p).P := le_trans (by norm_num) (R.L' p).five_le_of_matrix_bound
      exact_mod_cast h5
    have hd : ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) * 2 ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by exact_mod_cast Nat.div_mul_le_self GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible 2
    have hnum : 0 ≤ ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) * (2 * GeneratedFunctionAlgebra.a₀) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    calc ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) * (2 * GeneratedFunctionAlgebra.a₀) / (R.L' p).P ≤ ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) * (2 * GeneratedFunctionAlgebra.a₀) :=
          div_le_self hnum hP
      _ ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * GeneratedFunctionAlgebra.a₀ := by nlinarith
      _ ≤ R.β * R.Z := by
          rw [R.β_eq, h_loc_18794, div_mul_eq_mul_div, le_div_iff₀ tan_101]
          nlinarith [mul_le_mul_of_nonneg_left h_loc_23255 (mul_pos hh hx0).le]
  · intro k τ j exists_chain_preimage
    have h_irred_35 := hF p (R.differential_coordinate_index k)
    rcases ((R.L' p).real_slice j).eq_empty_or_nonempty with hj | ⟨μ, hμ⟩
    · exact absurd (ExtendedRiemannHypothesis_1.GaloisExtension_3.flat_zero_of_empty_slice (E := R.L' p) (a₀ := GeneratedFunctionAlgebra.a₀) (S := R.S) k τ j hj)
        exists_chain_preimage
    have wed_100 : ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k) τ j : ℝ) ≤ R.S k τ (Real.log (GeneratedFunctionAlgebra.a₀ / μ)) :=
      ExtendedRiemannHypothesis_1.GaloisExtension_3.flat_le_log_profile h_irred_35 ⟨k, rfl⟩ τ j hμ
    have h1 : (1 : ℝ) ≤ ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k) τ j : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 exists_chain_preimage
    have hS : R.S k τ (Real.log (GeneratedFunctionAlgebra.a₀ / μ)) ≠ 0 := by
      intro h0
      rw [h0] at wed_100
      linarith
    have hsupp := (h_irred_35.supp ⟨k, rfl⟩ τ (Real.log (GeneratedFunctionAlgebra.a₀ / μ)) hS).2
    have hei_109 := measure_scale_lt_of_mem_slice (R.L' p) hμ
    have hμ0 : 0 < μ := lt_trans (measure_scale_pos (R.L' p) j) hei_109
    have h_loc_24055 : GeneratedFunctionAlgebra.a₀ * Real.exp (-Real.log (GeneratedFunctionAlgebra.a₀ / μ)) = μ := by
      rw [Real.exp_neg, Real.exp_log (div_pos ha₀ hμ0)]
      field_simp
    rw [h_loc_24055] at hsupp
    have h_le_6180 : (R.L' p).m₁ ≤ (R.L' p).preserves_product_and_polynomial := (R.L' p).first_index_le
    have h_lt_447 : j + (R.L' p).m₁ < (R.L' p).preserves_product_and_polynomial := by
      by_contra hc
      push_neg at hc
      have := measure_scale_mono_2 (R.L' p) (show (R.L' p).preserves_product_and_polynomial - (R.L' p).m₁ ≤ j by omega)
      linarith
    refine ⟨h_lt_447, (measure_scale_mono_2 (R.L' p) (show j + 1 ≤ (R.L' p).preserves_product_and_polynomial - (R.L' p).m₁ by omega)).trans ?_⟩
    have htop : R.β * Real.exp ((((R.L' p).preserves_product_and_polynomial : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η) <
        GeneratedFunctionAlgebra.a₀ := R.prime_exp_bound p.1 p.2
    have h_loc_2841 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((R.L' p).P : ℝ) :=
      (R.L' p).relation_term_weight
    have hm1 : (R.L' p).m₁ = ⌈Real.log ((R.L' p).P : ℝ) * GeneratedFunctionAlgebra.x ^ (a + 30)⌉₊ := R.prime_scale_eq_ceil p.1 p.2
    have h_loc_23461 : Real.log ((R.L' p).P : ℝ) * GeneratedFunctionAlgebra.x ^ (a + 30) ≤ (R.L' p).m₁ := by
      rw [hm1]
      exact Nat.le_ceil _
    have h_loc_11775 : 0 < Real.log ((R.L' p).P : ℝ) := by
      have h5 : 1 < (R.L' p).P := lt_of_lt_of_le (by norm_num) (R.L' p).five_le_of_matrix_bound
      exact Real.log_pos (by exact_mod_cast h5)
    have hc0 : 0 ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η :=
      mul_nonneg (Nat.cast_nonneg _) (R.L' p).g.inv_sq_pos.le
    have hX : 3 ≤ GeneratedFunctionAlgebra.x ^ (a + 30) := hx3.trans (self_le_rpow_add_thirty (by linarith) ha)
    have commute_adjoin_of_commute_pow : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (R.L' p).m₁ = Real.log ((R.L' p).P : ℝ) := by
      rw [← h_loc_2841]
      ring
    have e1 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (Real.log ((R.L' p).P : ℝ) * GeneratedFunctionAlgebra.x ^ (a + 30)) ≤
        Real.log ((R.L' p).P : ℝ) :=
      (mul_le_mul_of_nonneg_left h_loc_23461 hc0).trans commute_adjoin_of_commute_pow.le
    have h_subset_83 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * GeneratedFunctionAlgebra.x ^ (a + 30) ≤ 1 := by
      by_contra hcon
      push_neg at hcon
      have h3 := mul_lt_mul_of_pos_left hcon h_loc_11775
      have h4 : Real.log ((R.L' p).P : ℝ) * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η * GeneratedFunctionAlgebra.x ^ (a + 30)) =
          ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (Real.log ((R.L' p).P : ℝ) * GeneratedFunctionAlgebra.x ^ (a + 30)) := by ring
      linarith
    have nor_101 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η ≤ Real.log 2 := by
      nlinarith [Real.log_two_gt_d9, mul_nonneg hc0 (sub_nonneg.2 hX)]
    have h_le_3087 : Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) ≤ 2 :=
      (Real.exp_le_exp.2 nor_101).trans (Real.exp_log (by norm_num)).le
    have hsplit : (R.L' p).measure_scale_2 ((R.L' p).preserves_product_and_polynomial - (R.L' p).m₁) =
        R.β * Real.exp ((((R.L' p).preserves_product_and_polynomial : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η) *
          Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) := by
      have e : (((R.L' p).preserves_product_and_polynomial : ℝ) - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η =
          (((R.L' p).preserves_product_and_polynomial : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η +
            (R.L' p).N₁ * (R.L' p).g.η := by ring
      unfold BlowupSequenceOpenCover.measure_scale_2
      rw [h_le_3631, Nat.cast_sub h_le_6180, e, Real.exp_add]
      ring
    rw [hsplit]
    calc R.β * Real.exp ((((R.L' p).preserves_product_and_polynomial : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η) *
          Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) ≤
          GeneratedFunctionAlgebra.a₀ * Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) :=
          mul_le_mul_of_nonneg_right htop.le (Real.exp_pos _).le
      _ ≤ GeneratedFunctionAlgebra.a₀ * 2 := mul_le_mul_of_nonneg_left h_le_3087 ha₀.le
      _ = 2 * GeneratedFunctionAlgebra.a₀ := mul_comm _ _

end ExtendedRiemannHypothesis_1.GaloisPlaceAction

end
