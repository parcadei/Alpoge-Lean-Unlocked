import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ModularGeneratingConditionHolds_M11885

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply incidence_update FilteredValuationUnit)

namespace prime_place_condition

variable {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n}

theorem scale_sqrt_bounds (hK : K.ScaleSeparationBounds_1) :
    √(4 * (K.k * K.ρ₀) * K.S.η) ≤ K.k * K.eval_append_rename_right 60 / 3 ∧
      √(2 * K.k * (n * K.S.κ)) ≤ K.k * K.eval_append_rename_right 60 / 3 := by
  obtain ⟨h_le_6249, -⟩ := hK.nodes
  obtain ⟨h_loc_10500, h_le_7006, -, h_loc_4956⟩ := hK.dist_segment_le_max
  have hQ := hK.hundred_le_scale_1
  have h_loc_12087 := hK.prime_pow_pos 60
  have h_loc_15978 : (K.Q : ℝ) ^ 122 ≤ K.k := by exact_mod_cast h_le_6249
  have val_151 : (1 : ℝ) ≤ K.k := (hK.one_le_relation_prime_pow 122).trans h_loc_15978
  have he := hK.scale_function_pos 60
  have h_lt_505 : (0 : ℝ) ≤ K.ρ₀ := Nat.cast_nonneg _
  have hsq : (36 : ℝ) * K.ρ₀ ≤ K.eval_append_rename_right 60 ^ 2 := by
    have abv_100 := Real.sq_sqrt h_lt_505
    nlinarith [Real.sqrt_nonneg (K.ρ₀ : ℝ)]
  have hη := K.S.inv_sq_pos
  have h_le_3447 := hK.eta_le_one
  have h_le_274 : 0 ≤ K.k * K.eval_append_rename_right 60 / 3 := by positivity
  refine ⟨Real.sqrt_le_iff.2 ⟨h_le_274, ?_⟩, Real.sqrt_le_iff.2 ⟨h_le_274, ?_⟩⟩
  · have h1 : 4 * (K.k * K.ρ₀) * K.S.η ≤ 4 * (K.k * K.ρ₀) := by
      have : 0 ≤ 4 * ((K.k : ℝ) * K.ρ₀) := by positivity
      nlinarith
    have h2 : 4 * ((K.k : ℝ) * K.ρ₀) ≤ 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) := by
      have : (K.k : ℝ) ≤ (K.k : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h3 : 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) ≤ (K.k * K.eval_append_rename_right 60 / 3) ^ 2 := by
      have : (0 : ℝ) ≤ (K.k : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  ·
    have homogeneous_pred : K.lam = (K.Q : ℝ) ^ 60 * K.eval_append_rename_right 60 := by
      rw [hK.scale_pow_mul_shift (a := 60) (i := 0) (j := 60) rfl, BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1]
    have hnk := hK.mul_kappa_le
    rw [homogeneous_pred] at hnk
    have h_loc_14400 : (K.Q : ℝ) ^ 122 = (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 := by ring
    have h_le_3344 : 18 * (2 / 5 * (K.Q : ℝ)) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
    have double_block_equiv_1 : 0 ≤ ((K.Q : ℝ) ^ 60 * K.eval_append_rename_right 60) ^ 2 := sq_nonneg _
    have key : 18 * (n * K.S.κ) ≤ K.k * K.eval_append_rename_right 60 ^ 2 := by
      calc 18 * (n * K.S.κ) ≤ 18 * (2 / 5 * K.Q * ((K.Q : ℝ) ^ 60 * K.eval_append_rename_right 60) ^ 2) := by linarith
        _ = 18 * (2 / 5 * (K.Q : ℝ)) * ((K.Q : ℝ) ^ 60) ^ 2 * K.eval_append_rename_right 60 ^ 2 := by ring
        _ ≤ (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 * K.eval_append_rename_right 60 ^ 2 := by
          gcongr
        _ = (K.Q : ℝ) ^ 122 * K.eval_append_rename_right 60 ^ 2 := by rw [h_loc_14400]
        _ ≤ K.k * K.eval_append_rename_right 60 ^ 2 := by gcongr
    have matrix_comparison_of_local_data : (0 : ℝ) ≤ K.k := by positivity
    calc 2 * K.k * (n * K.S.κ) = K.k * (18 * (n * K.S.κ)) / 9 := by ring
      _ ≤ K.k * (K.k * K.eval_append_rename_right 60 ^ 2) / 9 := by gcongr
      _ = (K.k * K.eval_append_rename_right 60 / 3) ^ 2 := by ring

theorem auxiliary_power_bound (hK : K.ScaleSeparationBounds_1) :
    4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η + 2 * K.k * (5 * K.J) ≤ K.μ := by
  obtain ⟨-, h_loc_15566, -, -, -, -, -, h_loc_7538⟩ := hK.nodes
  have h_loc_10990 : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ K.ρ := by exact_mod_cast h_loc_15566
  push_cast at h_loc_10990
  have hη := K.S.inv_sq_pos
  have h_le_3447 := hK.eta_le_one
  have hD := hK.base_constant_pos
  have h_loc_5792 := hK.low.2.2.1
  have h_le_2407 := hK.prime_density_constant.2.2
  have h_loc_20573 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hK.mul_pow_le_of_mul_le (i := 0) (j := 20) (by norm_num)
  have h_lt_505 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have hμ := hK.first_scale_nonneg
  have hk : (K.k : ℝ) ≤ K.k * K.ρ₀ := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨h_loc_10500, h_le_7006, -⟩ := hK.dist_segment_le_max
      exact_mod_cast le_trans h_le_7006 (le_trans (Nat.le_mul_of_pos_left _ (hK.one_le_q_pow 45)) h_loc_10500)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  have h_le_6790 : 100 * (K.ρ * K.D₀) ≤ K.S.η * K.μ :=
    (mul_le_mul_of_nonneg_right h_loc_20573 (mul_nonneg h_lt_505 hD.le)).trans h_le_2407
  have h_le_6080 : K.S.η * K.μ ≤ K.μ := mul_le_of_le_one_left hμ h_le_3447
  have h1 : 4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η ≤ K.μ / 2 := by
    rw [div_le_iff₀ hη]
    nlinarith
  have h2 : 2 * K.k * (5 * K.J) ≤ K.μ / 2 := by
    have : (K.k : ℝ) * K.J ≤ K.ρ * K.D₀ := by
      have blo_104 := hK.scale_j_pos
      nlinarith
    nlinarith
  linarith

end prime_place_condition

open prime_place_condition in
theorem core_hypothesis_holds_3 : prime_place_of_norm_and_ramification := by
  intro field_condition_of_adjoint_spectrum _ mat_109 fibre A n K hK 𝒜 σ _ _ _ _ Z w w' α γ a y N g φ hloc eva_108 intermediate_valuation_condition_holds_2 hinj h_le_6503 h_loc_4630
    hrep hframe h_cont_63
  obtain ⟨hfin, outside_exceptional_primes, hlo_117⟩ := h_loc_4630
  obtain ⟨h_le_6249, h_loc_15566, h_ne_93, h_le_2342, -, h_loc_1826, h_arg_3229, h_loc_7538⟩ := hK.nodes
  have val_151 : 1 ≤ K.k := le_trans (hK.one_le_q_pow 122) h_le_6249
  have h_loc_5154 : ∀ v, A.D (g v • y) = A.D y := fun v => A.degree_invariant_of_weight_parity (g v) hfin
  obtain ⟨C⟩ := K.S.exists_bihomogeneous_coordinates.has_100.exists_of_small_exception K.k K.ρ₀ K.k N (fun v => g v • y) hinj h_le_6503 val_151
    fun v => ⟨hfin.aeval_preserves_congruence (g v), RealScaleEstimates.bounded_filtration_permute outside_exceptional_primes (g v)⟩
  have hsum : ∑ v, A.D (g v • y) = K.k * A.D y := by simp [h_loc_5154]
  refine ⟨C, hsum, fun s hs hsN => ?_⟩
  have blo_104 := hK.eventually_one_le_scale
  have h_loc_8654 := hK.base_constant_pos
  have h_loc_5792 := hK.low.2.2.1
  have h_le_5827 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hK.one_le_power_representation
  have h_loc_10990 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast h_loc_15566
  have h_loc_2691 : (0 : ℝ) ≤ K.k * K.ρ₀ := by positivity
  have h_loc_663 : (K.k : ℝ) * A.D y ≤ K.D₀ :=
    (mul_le_mul_of_nonneg_left hlo_117 (Nat.cast_nonneg _)).trans h_ne_93
  have h_loc_9060 : (K.k : ℝ) ≤ K.J := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨h_loc_10500, h_le_7006, -⟩ := hK.dist_segment_le_max
      exact_mod_cast le_trans h_le_7006 (le_trans (Nat.le_mul_of_pos_left _ (hK.one_le_q_pow 45)) h_loc_10500)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨hf, hl, hd⟩ := K.S.exists_bihomogeneous_coordinates.has_100.height C s hsN
    refine ⟨hf, hl.mono (h_loc_15566.trans (Nat.le_mul_of_pos_left _ two_pos)), hd.trans ?_⟩
    rw [hsum]
    have h1 : 4 * ((K.k : ℝ) * K.ρ₀) ^ 2 * lie_hom_of_commutator s ≤ 12 * (K.ρ : ℝ) ^ 2 * K.J := by
      have hsq : ((K.k : ℝ) * K.ρ₀) ^ 2 ≤ (K.ρ : ℝ) ^ 2 := pow_le_pow_left₀ h_loc_2691 h_loc_10990 2
      nlinarith [sq_nonneg ((K.k : ℝ) * K.ρ₀)]
    have h2 : 2 * ((K.k : ℝ) * K.ρ₀) * number_field_prime_constant A.F ≤ 2 * K.ρ * K.J := by
      have := hK.field.1
      nlinarith
    have h_loc_8969 : (K.ρ : ℝ) ≤ (K.ρ : ℝ) ^ 2 := by nlinarith
    have h_loc_16021 : (0 : ℝ) ≤ K.J := by linarith
    have h3 : 2 * (K.ρ : ℝ) * K.J ≤ 2 * (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right h_loc_8969 h_loc_16021]
    have h4 : K.J ≤ (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right (h_le_5827.trans h_loc_8969) h_loc_16021]
    push_cast
    linarith
  ·
    have e : ((100 : ℕ) : ℝ) * K.π - K.π = (99 : ℕ) * K.π := by push_cast; ring
    have szp_100 : K.S.hol_101 ((1 : ℕ) * K.μ) fun P => projective_direction_relation P w' ∧ ∀ v, K.S.weighted_realization_estimate P Z
        (weighted_incidence_operator (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.Pol_101)) w') a (g v • y) (K.eval_append_rename_right 60)
          ((99 : ℕ) * K.π) :=
      (field_condition_of_adjoint_spectrum K.S).mono hrep.2 le_rfl fun P hP hR => ⟨hframe P, fun v => by
        simpa only [e] using (mat_109 K.S P Z w a y _ _ hP hR).carry Z (φ v) _ (g v) K.π hloc
          (h_cont_63 v).1 (h_cont_63 v).2⟩
    have h_inj_109 : Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
      rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h
      · rfl
      · exact absurd h eva_108
      · exact absurd h.symm eva_108
      · rfl
    have h_loc_18941 : ∑ _β : Unit, (paired_integrals_eq_diagonal n K.S.κ (fun j => a (α, j)) - paired_integrals_eq_diagonal n K.S.κ fun j => a (γ, j)) ≤
        n * K.S.κ := by
      simpa using (w_arith.E.ResidueIndices.prime_residue_condition_holds_1.2.2.2.2.2.2.2.2 n K.S.κ _ _ K.S.parameter_nonneg_4 intermediate_valuation_condition_holds_2).2
    have hX : ∑ v, A.D (g v • y) + prime_counting_scale K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      rw [hsum]
      linarith
    have hT : lie_hom_of_commutator s + K.k + 1 ≤ 5 * K.J := by linarith
    have h_loc_13598 := fibre K.S Z w' a (fun _ : Unit => α) (fun _ => γ) C s (K.eval_append_rename_right 60) ((99 : ℕ) * K.π)
      ((1 : ℕ) * K.μ) (2 * K.D₀) (5 * K.J) (n * K.S.κ) h_inj_109 (fun _ => intermediate_valuation_condition_holds_2) h_loc_18941 hsN h_le_2342 hX hT
      szp_100
    obtain ⟨hη₁, hη₂⟩ := scale_sqrt_bounds hK
    have hm := auxiliary_power_bound hK
    refine (field_condition_of_adjoint_spectrum K.S).mono h_loc_13598 ?_ fun P _ hR => ⟨hR.1, fun E hE => (hR.2 E hE).trans ?_⟩
    · push_cast
      linarith
    · have : (0 : ℝ) ≤ K.k * K.eval_append_rename_right 60 := mul_nonneg (Nat.cast_nonneg _) (hK.scale_function_pos 60).le
      linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
