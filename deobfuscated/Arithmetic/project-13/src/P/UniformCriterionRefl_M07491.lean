import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.LogarithmicBoundData_M65696
import P.ModularGeneratingConditionHolds_M11885
import P.ResidueMeasureTheorem_M77512

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm

theorem nonnegative_height_bound_1 : disjoint_blocks_core_boundedness_condition := by
  intro h_loc_21951 h_loc_12706 h_le_3460 h_arg_11436 h_arg_7523 A n K hK 𝒜 σ _ _ _ _ Z w a b y y' e e' i i' c c' hF hy hy'
    hi hi' hc
  have hμ := hK.first_scale_nonneg
  have h_le_2407 := hK.prime_density_constant_le
  have h_le_5602 : 0 ≤ K.S.trdeg_of_independent_coordinate_polynomials := Real.sqrt_nonneg _
  have h_loc_4509 := hK.valuation_bound_le_one
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.mul_pow_le_of_mul_le (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.one_le_relation_prime_pow 59
    push_cast at h₁
    linarith
  have h_loc_2028 : (c : ℝ) * K.μ + c' * K.μ + K.S.prime_density_constant < K.S.card := by
    refine hK.lt_card_of_cons_linear_independent ?_
    calc (c : ℝ) * K.μ + c' * K.μ + K.S.prime_density_constant ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have h_le_6697 : c + c' ≤ K.Q ^ 200 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [hK.hundred_le_Q]) (by norm_num))
  have hei_109 := (h_arg_7523 K hK).low c y hy.1 (le_trans (Nat.le_add_right c c') h_le_6697)
  have h_loc_3292 := (h_arg_7523 K hK).low c' y' hy'.1 (le_trans (Nat.le_add_left c' c) h_le_6697)
  have hπ := hK.analytic_component_size.1
  have lower : ∀ (d : σ × Fin n → ℝ≥0) (x : A.M.F) (f : ℝ) (j m : ℕ), 10 ≤ j → K.LieRepresentationData Z w d x f j m →
      K.S.PeriodicSubmodule Z w d x f ((10 : ℕ) * K.π) (m * K.μ) := by
    intro d x f j m hj hx
    refine (h_loc_21951 K.S).mono hx.2 le_rfl fun P hP hR => (h_le_3460 K.S P Z w d x f _ hP hR).mab_100 x f _
      (by simp) ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have hM := h_arg_11436 K.S Z w a b y y' e e' _ _ _ hF hei_109 h_loc_3292 (lower a y e i c hi hy)
    (lower b y' e' i' c' hi' hy') h_loc_2028
  refine ⟨hM.1.trans (by linarith), hM.2.1.trans (by nlinarith), hM.2.2.1, hM.2.2.2.2,
    (h_loc_12706 K.S a b).2.2⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open w_arith.E.RationalUltrascale (weighted_monomial_index cont_diff_at_complex_linear_apply)
open w_arith.E (augmented_index_sum uniform_polynomial_criterion permute_configuration)
open Ari_102 Ari_102.number_field_zeta_condition

private theorem uniform_criterion_refl {σ : Type} [Fintype σ] (Z : σ → augmented_index_sum) : uniform_polynomial_criterion Z Z 0 := by
  simp [uniform_polynomial_criterion, PrimeLocalAnalysis.thi_100]

private theorem locality_of_linear_combination {σ τ : Type} [Fintype σ] (φ : (σ → ℤ) → τ → ℤ) (Z : σ → augmented_index_sum)
    (int_109 : ∀ α, PrimeLocalAnalysis.Loc (Z α)) (β : τ) : PrimeLocalAnalysis.Loc (cont_diff_at_complex_linear_apply φ Z β) :=
  (PrimeLocalAnalysis.Loc.wei_100 int_109).comp fun v => φ v β

theorem finite_weight_bound : disjoint_blocks_core_bound := by
  intro X _ _ _ σ _ Z pt int_109
  obtain ⟨-, -, -, -, h_arg_6218, -, -, -, -, h_arg_14450, hComp, -, -, -, -, -, -, -, -, -, -, -, -,
      h_loc_15387, h_arg_12723,
    -, -, -, -, -⟩ := E.RationalUltrascale.logarithmic_bound_data.var
  refine ⟨⟨1, ?_, by simp⟩, ?_, ?_, ?_⟩
  · exact uniform_criterion_refl Z
  · rintro φ p δ p' δ' ⟨g, hg, hd⟩ hp hδ
    exact ⟨g, le_trans hg hp, hd.trans hδ⟩
  · rintro φ φ' p δ p' δ' ⟨g, hg, hd⟩ ⟨g', hg', hd'⟩
    refine ⟨g * g', ?_, ?_⟩
    · have h1 : uniform_polynomial_criterion (permute_configuration g (permute_configuration g' Z)) (permute_configuration g (cont_diff_at_complex_linear_apply φ' Z)) p' :=
        h_arg_14450 _ _ _ g (fun α => (int_109 α).prime_power_lift_condition_reindex g') (locality_of_linear_combination φ' Z int_109) hg'
      have h2 : uniform_polynomial_criterion (cont_diff_at_complex_linear_apply φ' (permute_configuration g Z)) (cont_diff_at_complex_linear_apply φ' (cont_diff_at_complex_linear_apply φ Z)) p :=
        h_arg_6218 (permute_configuration g Z) (cont_diff_at_complex_linear_apply φ Z) p hg fun β v => φ' v β
      rw [hComp, add_comm]
      exact h_arg_12723 _ _ _ _ _ h1 h2
    · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
            rw [mul_smul]; exact dist_triangle _ _ _
        _ = dist (g' • pt) pt + dist (g • pt) pt := by rw [_root_.dist_smul]
        _ ≤ δ + δ' := by linarith
  · rintro φ p δ exists_specialization_aeval_ne_zero ⟨g, hg, hd⟩
    refine ⟨g, hg, ?_⟩
    calc dist (g • exists_specialization_aeval_ne_zero) exists_specialization_aeval_ne_zero ≤ dist (g • exists_specialization_aeval_ne_zero) (g • pt) + (dist (g • pt) pt + dist pt exists_specialization_aeval_ne_zero) :=
          (dist_triangle _ _ _).trans (by gcongr; exact dist_triangle _ _ _)
      _ = dist exists_specialization_aeval_ne_zero pt + (dist (g • pt) pt + dist pt exists_specialization_aeval_ne_zero) := by rw [_root_.dist_smul]
      _ ≤ δ + 2 * dist pt exists_specialization_aeval_ne_zero := by rw [dist_comm exists_specialization_aeval_ne_zero pt]; linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.PrimeLocalAnalysis
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration)

namespace prime_exponent_bound

private theorem estimate_double_weights_zero {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    g_of_lefschetz_and_symmetric_operators S (sum_weights a a) 0 = √2 * g_of_lefschetz_and_symmetric_operators S a 0 := by
  unfold g_of_lefschetz_and_symmetric_operators map_111
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, sum_weights, sum_100]
  ring

end prime_exponent_bound

theorem core_bound_holds_1 : prime_exponent_bound_of_height_transfer := by
  intro arithmetic_bound_condition_2 transfer scale_condition_6 scale_condition_2 nnreal_estimate A n K hK 𝒜 σ _ _ _ _ Z z w a y e i c int_109 hy hc
  obtain ⟨h_loc_7261, hrep⟩ := hy
  obtain ⟨-, -, -, -, -, -, -, h_loc_531, h_arg_5258, -, -, -, h_arg_8435, -⟩ := w_arith.E.residue_measure_theorem
  choose I hI using int_109.1
  obtain ⟨V, I', hdisj, hV⟩ := h_loc_531 (Finset.univ.biUnion I) z
  have h_loc_16461 : CharZeroCoordinateData (Sum.elim Z V) (Sum.elim z z) 0 := by
    have h := h_arg_5258 Z z 0 0 V (fun _ _ => 0) z (fun _ => 0) (Finset.univ.biUnion I) I' hV hdisj
      (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _))
      (fun α => (hI α).mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem I (Finset.mem_univ α))))
      int_109 (fun _ => le_rfl) (by simp [thi_100])
    simpa using h
  have h_subset_77 : ∀ β, Loc (V β) := fun β => h_loc_16461.1 (.inr β)
  obtain ⟨g, hoff⟩ := h_arg_8435 Z V 0 int_109.1 h_subset_77 (by rw [hV.2]; exact int_109.2)
  have hQ : c ≤ K.Q ^ 200 := by
    have h_le_2297 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.hundred_le_Q]) (by norm_num)
    omega
  have exists_bihomogeneous_coordinates := nnreal_estimate K hK
  have h_loc_5326 : K.sequence_level_condition c (g • y) := (exists_bihomogeneous_coordinates.mv g y h_loc_7261.1).2.2.1 c h_loc_7261
  have ht := transfer K.S y (g • y) (exists_bihomogeneous_coordinates.low c y h_loc_7261 hQ) (exists_bihomogeneous_coordinates.low c (g • y) h_loc_5326 hQ)
  refine ⟨g, V, h_loc_16461, ⟨?_, ?_⟩, prime_exponent_bound.estimate_double_weights_zero K.S a⟩
  · have h := exists_bihomogeneous_coordinates.box c c y (g • y) h_loc_7261 h_loc_5326 (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (arithmetic_bound_condition_2 K.S).mono ((arithmetic_bound_condition_2 K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.prime_density_constant_le, hK.first_scale_nonneg]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hR' : K.S.weighted_realization_estimate P V w a (g • y) e (i * K.π) := by
        simpa using (scale_condition_6 K.S P Z w a y e (i * K.π) hP hR).carry V id w g 0 int_109.1 hoff
          ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
      have hb := scale_condition_2 K.S P Z V w w a a y (g • y) e e (i * K.π) K.S.trdeg_of_independent_coordinate_polynomials hP int_109.1 h_subset_77 hR hR' hd
      exact ⟨hb.1, fun E hE => (hb.2 E hE).trans (by linarith [hK.valuation_bound_le_one])⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι]
  {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem adapted_coordinate_false_index (hR : ScaledRoundingBounds K dep τ) (β : FilteredNilpotentGenerators dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = (i : ℕ) + 1 ∧
      exists_valuation_adapted_coordinates K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.generators_mem_ker_of_span_eq (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).2.1
  unfold commute_or_bounded_common_multiple at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [Fintype ι] in
private theorem transform_adapted_relation_coefficients (u : ℤ) (β : FilteredNilpotentGenerators dep) {i : Fin (K.Q ^ 13 + 1)}
    (h_loc_5812 : commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = (i : ℕ) + 1) (hb : exists_valuation_adapted_coordinates K dep τ (β, false) = .inl (β, i))
    (w : FiniteRelationWitnesses K dep → ℤ) :
    transform_relation_coeffs K dep τ u w (exists_valuation_adapted_coordinates K dep τ (β, false)) =
      (∑ k ∈ Finset.range ((i : ℕ) + 1),
        u ^ ((i : ℕ) + 1 - (k + 1)) * w (scaled_filtration_equivariant_le K dep β (k + 1))) +
        u ^ ((i : ℕ) + 1) * w (.inr (β, false)) := by
  simp only [hb, transform_relation_coeffs, h_loc_5812, le_refl, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl, Finset.sum_range_succ']
  simp only [scaled_filtration_equivariant_le, Nat.sub_zero]

section PlaceFamily
variable [DecidableEq ι]

private theorem relation_weight_inl (y : ι → K.C → ℤ) (v : FiniteRelationWitnesses K dep × K.C → ℤ) (x : prime_place_data K dep)
    (c : K.C) :
    relation_weight_transform K dep y v (.inl x, c) = v (.inl x, c) := by
  simp [relation_weight_transform, weighted_incidence_operator_1]

private theorem relation_generator_apply (y : ι → K.C → ℤ) (v : FiniteRelationWitnesses K dep × K.C → ℤ)
    (β : FilteredNilpotentGenerators dep) (c : K.C) :
    relation_weight_transform K dep y v (.inr (β, false), c) =
      v (.inr (β, false), c) + y (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) c * v (.inr (β, true), ∅) := by
  simp [relation_weight_transform, weighted_incidence_operator_1]

private theorem relation_transform_right_true (y : ι → K.C → ℤ) (v : FiniteRelationWitnesses K dep × K.C → ℤ)
    (β : FilteredNilpotentGenerators dep) (c : K.C) :
    relation_weight_transform K dep y v (.inr (β, true), c) = v (.inr (β, true), c) := by
  simp [relation_weight_transform, weighted_incidence_operator_1]

private theorem relation_generator_reindex (hR : ScaledRoundingBounds K dep τ) (z : ι → K.C → ℤ)
    (v : FiniteRelationWitnesses K dep × K.C → ℤ) :
    relation_shift_1 K dep τ z v ∘ Prod.map (exists_valuation_adapted_coordinates K dep τ) id =
      weight_coordinate_operator K dep z (v ∘ Prod.map (exists_valuation_adapted_coordinates K dep τ) id) := by
  funext ⟨α, c⟩
  simp only [Function.comp_apply, Prod.map, id, relation_shift_1, weight_coordinate_operator, weighted_incidence_operator_1, hR.zero_one_two_injective.eq_iff]
  rfl

private theorem relation_generator_scale (hR : ScaledRoundingBounds K dep τ) (u : ℤ) (y : ι → K.C → ℤ)
    (v : FiniteRelationWitnesses K dep × K.C → ℤ) :
    theta_addition_condition_of_plane_curve (transform_relation_coeffs K dep τ u) (relation_weight_transform K dep y v) ∘ Prod.map (exists_valuation_adapted_coordinates K dep τ) id =
      weight_coordinate_operator K dep (fun l I => y l I * u ^ commute_or_bounded_common_multiple K τ l)
        (theta_addition_condition_of_plane_curve (transform_relation_coeffs K dep τ u) v ∘ Prod.map (exists_valuation_adapted_coordinates K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    obtain ⟨i, h_loc_5812, hb⟩ := adapted_coordinate_false_index hR β
    have hsum : ∀ β' : FilteredNilpotentGenerators dep, ((β', false) : NormalizedWeightCoordinates dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, theta_addition_condition_of_plane_curve, weight_coordinate_operator, weighted_incidence_operator_1, hsum]
    rw [transform_adapted_relation_coefficients u β h_loc_5812 hb, transform_adapted_relation_coefficients u β h_loc_5812 hb]
    simp only [scaled_filtration_equivariant_le, relation_weight_inl, relation_generator_apply, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, h_loc_5812]
    simp only [exists_valuation_adapted_coordinates, transform_relation_coeffs]
    ring
  | true =>
    simp only [Function.comp_apply, Prod.map, id, theta_addition_condition_of_plane_curve, weight_coordinate_operator, weighted_incidence_operator_1, exists_valuation_adapted_coordinates, transform_relation_coeffs, relation_transform_right_true]
    simp

end PlaceFamily

private theorem eval_filtered_generator (hR : ScaledRoundingBounds K dep τ) (u : ℤ) (β : FilteredNilpotentGenerators dep) :
    ∃ f : (prime_place_data K dep → ℤ) → ℤ, ∀ v, transform_relation_coeffs K dep τ u v (exists_valuation_adapted_coordinates K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * v (.inr (β, false)) := by
  obtain ⟨i, h_loc_5812, hb⟩ := adapted_coordinate_false_index hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  rw [transform_adapted_relation_coefficients u β h_loc_5812 hb, h_loc_5812]
  rfl

theorem finite_family_theorem_2 : index_block_core_bound_condition := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : ScaledRoundingBounds K dep τ := hR K dep τ hN hS
  exact ⟨relation_generator_reindex h, fun y v x c => relation_weight_inl y v x c, relation_generator_scale h,
    eval_filtered_generator h⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end
