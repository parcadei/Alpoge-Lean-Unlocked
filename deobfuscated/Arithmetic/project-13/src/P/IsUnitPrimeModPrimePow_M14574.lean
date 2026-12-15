import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ResidueMeasureTheorem_M77512
import P.FiniteTypeOfPrimeResidue_M45569
import P.DistNormalizeLeOfZero_M88122
import P.PairingSingletonEqIntegral_M11882
import P.MatrixFamilyPairingComm_M10674

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

namespace finite_nilpotence_condition

theorem is_unit_prime_mod_prime_pow {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have eva_108 : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 eva_108)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

end finite_nilpotence_condition

theorem measure_prime_condition_holds : core_extension := by
  intro h_loc_21951 h_loc_20273 h_arg_3926 h_loc_11661 A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨h_arg_1469, -, -, -, h_arg_7301, -, -, -, -, -, -, -, -, -, -, -, -, h_arg_5194, h_arg_9680,
    -, -, -, -, h_arg_7936, -, h_arg_12273, -⟩ := residue_measure_theorem
  have h_loc_21436 : IntegralZeroSetBounds.exists_independent_modular_observables := IntegralZeroSetBounds.InseparableResidueComparison.prime_power_residue_family_condition.zmod_condition_of_residue_measure residue_measure_theorem
  have partial_derivative_relations := h_loc_20273 K dep τ hN hS
  have sl := h_arg_3926 K dep τ hN hS
  have hπ : 0 < K.π := hN.analytic_component_size.1
  let e₀ : NormalizedWeightCoordinates dep × K.C ↪ FiniteRelationWitnesses K dep × K.C :=
    Function.Embedding.inr.prodMap (Function.Embedding.refl _)
  have h_loc_16461 : CharZeroCoordinateData (R.Z ∘ e₀) (K.image_kernel_factorizations (hom_100 K dep ∘ Sum.inr)) 0 :=
    h_arg_1469 R.Z (K.image_kernel_factorizations (hom_100 K dep)) 0 R.finite_index_condition_3 e₀
  have extended_function_family := ((h_loc_11661 K hN).2 (R.Z ∘ e₀) (hom_100 K dep ∘ Sum.inr) h_loc_16461 partial_derivative_relations.card.2.2).1
    (fun α => (partial_derivative_relations.size (.inr α)).2) 1 le_rfl
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : NormalizedWeightCoordinates dep × K.C → augmented_index_sum := fun β ω => cont_diff_at_complex_linear_apply (theta_addition_condition_of_plane_curve (transform_relation_coeffs K dep τ u)) R.Z (exists_valuation_adapted_coordinates K dep τ β.1, β.2) ω
  have h_loc_3077 : uniform_polynomial_criterion L (permute_configuration g R.F) (K.π / 4) :=
    h_arg_7936 _ _ _ (h_arg_7301 _ _ _ hoff fun (β : NormalizedWeightCoordinates dep × K.C) v => v (exists_valuation_adapted_coordinates K dep τ β.1, β.2))
  change K.S.hol_101 1 _
  refine (h_loc_21951 K.S).mono ((h_loc_21951 K.S).ne q) le_rfl fun P hP h_loc_3991 => ?_
  obtain ⟨E₀, h_loc_16118⟩ := extended_function_family P hP
  obtain ⟨E, hE, hind⟩ :=
    h_loc_21436 _ (R.Z ∘ e₀) R.I R.I' E₀ _ (fun α => R.depends_on_right α.1 α.2) R.disjoint_span_image_1 h_loc_16118
  have hq : IsUnit (((q : ℕ) : ZMod ((P.1 : ℕ) ^ n))) :=
    finite_nilpotence_condition.is_unit_prime_mod_prime_pow h_loc_3991 n
  let U : (ZMod ((P.1 : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : FilteredNilpotentGenerators dep → (prime_place_data K dep → ℤ) → ℤ := fun β => (sl.exists_integer_function u β).choose
  let Y : PrimeLocalAnalysis.FiniteMeasureModels.finite_configuration_1 R.I → K.C → prime_place_data K dep → ℤ :=
    fun c I x => R.Z (.inl x, I) (exists_countable_compatible_extension R.I c)
  let w : NormalizedWeightCoordinates dep × K.C → (ZMod ((P.1 : ℕ) ^ n))ˣ := fun α =>
    if α.1.2 then 1 else U ^ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain α.1.1)
  let s : PrimeLocalAnalysis.FiniteMeasureModels.finite_configuration_1 R.I → NormalizedWeightCoordinates dep × K.C → ZMod ((P.1 : ℕ) ^ n) := fun c α =>
    if α.1.2 then 0 else ((fs α.1.1 (Y c α.2) : ℤ) : ZMod ((P.1 : ℕ) ^ n))
  let e : PrimeLocalAnalysis.FiniteMeasureModels.finite_configuration_1 R.I →
      (NormalizedWeightCoordinates dep × K.C → ZMod ((P.1 : ℕ) ^ n)) ≃ (NormalizedWeightCoordinates dep × K.C → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P.1 : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := PrimeLocalAnalysis.Indep.finite_polynomial_system_estimate hE.1 hind e
  let E₁ : NormalizedWeightCoordinates dep × K.C → characteristic_locus → ZMod ((P.1 : ℕ) ^ n) := fun α ω =>
    e (PrimeLocalAnalysis.fin_110 R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (e₀ α) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨⟨β, b⟩, I⟩ := β
    cases b
    · have hl := (sl.exists_integer_function u β).choose_spec (fun α => R.Z (α, I) ω)
      have hY : Y (PrimeLocalAnalysis.fin_110 R.I ω) I = (fun α => R.Z (α, I) ω) ∘ Sum.inl :=
        funext fun x => PrimeLocalAnalysis.FiniteMeasureModels.apply_extension_projection (R.left_depends_on_primes x I) ω
      have hw : ((w ((β, false), I) : (ZMod ((P.1 : ℕ) ^ n))ˣ) : ZMod ((P.1 : ℕ) ^ n)) =
          ((u ^ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [w, U, u, Bool.false_eq_true, ite_false, Units.val_pow_eq_pow_val,
          IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (PrimeLocalAnalysis.fin_110 R.I ω) ((β, false), I) =
          ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, ite_false, hY]
      calc E₁ ((β, false), I) ω = s (PrimeLocalAnalysis.fin_110 R.I ω) ((β, false), I) +
            (w ((β, false), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, false), I) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) +
            ((u ^ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          rw [hs, hw, h ((β, false), I)]
          rfl
        _ = ((L ((β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          change _ = ((transform_relation_coeffs K dep τ u (fun α => R.Z (α, I) ω) (exists_valuation_adapted_coordinates K dep τ (β, false)) : ℤ) :
            ZMod ((P.1 : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ ((β, true), I) ω = s (PrimeLocalAnalysis.fin_110 R.I ω) ((β, true), I) +
            (w ((β, true), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, true), I) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          simp only [s, w, ite_true, Units.val_one, one_mul, zero_add, h ((β, true), I)]
          rfl
        _ = _ := rfl
  have h_loc_9427 : modular_observable_condition ((P.1 : ℕ) ^ n) L E₁ ((1 : ℕ) * K.π) := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have h_loc_11752 : modular_observable_condition ((P.1 : ℕ) ^ n) (permute_configuration g R.F) E₁ ((1 : ℕ) * K.π + K.π / 4) :=
    h_arg_5194 _ _ _ E₁ _ (K.π / 4) h_loc_9427 h_loc_3077
  have hloc : ∀ β, Loc (permute_configuration g R.F β) := fun β => (R.finite_index_condition_3.1 (exists_valuation_adapted_coordinates K dep τ β.1, β.2)).prime_power_lift_condition_reindex g
  have h_loc_13482 := h_arg_9680 _ (permute_configuration g R.F) E₁ _ h_loc_11752 hloc g⁻¹
  have hlo_120 : permute_configuration g⁻¹ (permute_configuration g R.F) = R.F := by
    funext β
    change prime_power_lift_condition_reindex (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [hlo_120] at h_loc_13482
  refine ⟨fun α => prime_power_lift_condition_reindex g⁻¹ (E₁ α), h_arg_12273 _ _ _ _ _ h_loc_13482 (by push_cast; linarith), ?_⟩
  have hfix : (fun ω α => prime_power_lift_condition_reindex g ((fun α => prime_power_lift_condition_reindex g⁻¹ (E₁ α)) α) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change prime_power_lift_condition_reindex (g * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [mul_inv_cancel]
    rfl
  rw [hfix]
  exact hI

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100

namespace base_condition
variable {A : MaskedCoefficientBounds} {q : Nat.Primes}
theorem residue_invariant_midpoint_bound (midpoint : place_midpoint_bound) {c : ℝ} (exists_ring_maps_with_nilpotent_images : ResidueActionInvariance A c) {U T : A.M.F} {h : configuration_permutation_subgroup}
    {R N : ℕ} {μ : ℝ≥0}
    {B θ η ε : ℝ} (fin : A.type_a_weight_parity_condition U) (scaled_pair_sum : weighted_atlas_transform.is_bounded_integral_filtration U R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hN : (N : ℝ) * θ ^ 4 = 1)
    (hB : μ * isi_100 U.exists_maximal_ideal_of_valuation ≤ B) (hη : μ * η ≤ B ^ 2 * θ ^ 4 / 2)
    (c₁ : A.B.homogeneous_gradient_estimate q ((N : ℝ≥0) • U) (h • U) ≤ η)
    (c₂ : A.B.homogeneous_gradient_estimate q ((N : ℝ≥0) • h • U) U ≤ η) (hT : dist T (h • T) ≤ ε) :
    (A.exi_101 q).b T ((A.exi_101 q).exists_fixed_tripotent_of_idempotent (μ • U)) - ε * B - 2 * θ * B * isi_100 T.exists_maximal_ideal_of_valuation ≤
      (A.exi_101 q).b T ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((2⁻¹ * μ) • (U ⊞₂ h • U))) := by
  have is_compatible_lie_extension : 0 < N := Nat.pos_of_ne_zero fun e => by simp [e] at hN
  have s0 : 0 ≤ μ * isi_100 U.exists_maximal_ideal_of_valuation := mul_nonneg μ.2 (matrix_norm_nonneg _)
  have constantZero_1 : 0 ≤ B := s0.trans hB
  have exists_full_root_presentation : ∀ y z : A.M.F, (A.exi_101 q).exists_fixed_tripotent_of_idempotent (h • y) = h • (A.exi_101 q).exists_fixed_tripotent_of_idempotent y ∧
      (A.exi_101 q).b (h • z) (h • (A.exi_101 q).exists_fixed_tripotent_of_idempotent y) = (A.exi_101 q).b z ((A.exi_101 q).exists_fixed_tripotent_of_idempotent y) :=
          fun y z => A.action_equivariant_and_weight_invariant q h y z _
  have norm : isi_100 (h • U).exists_maximal_ideal_of_valuation = isi_100 U.exists_maximal_ideal_of_valuation := by
    rw [← (A.exi_101 q).dist_basepoint_eq_filtration_value, ← (A.exi_101 q).dist_basepoint_eq_filtration_value, (exists_full_root_presentation U U).1,
        ← _root_.dist_smul h ((A.exi_101 q).exists_fixed_tripotent_of_idempotent U),
      (A.density_smul q h ProjectiveKobayashiChain.o).2]
  have cross : ∀ w Θ : A.M.F, A.type_a_weight_parity_condition w → A.type_a_weight_parity_condition Θ → weighted_atlas_transform.is_bounded_integral_filtration w R → weighted_atlas_transform.is_bounded_integral_filtration Θ R → isi_100 Θ.exists_maximal_ideal_of_valuation =
      isi_100 U.exists_maximal_ideal_of_valuation →
      A.B.homogeneous_gradient_estimate q ((N : ℝ≥0) • w) Θ ≤ η → A.B.prime_place_weight q (μ • Θ) (μ • w) ≤ B ^ 2 * θ ^ 4 :=
          fun w Θ f f' l l' e hc => by
    refine (exists_ring_maps_with_nilpotent_images.cross q w Θ R N μ f f' l l' is_compatible_lie_extension).trans ?_
    have inv : (2 * N : ℝ)⁻¹ = θ ^ 4 / 2 := inv_eq_of_mul_eq_one_right (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hc μ.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 hB 2) (pow_pos hθ 4).le
    rw [e, div_eq_mul_inv, inv]
    linarith
  have main := midpoint (A.exi_101 q) (μ • U) (μ • h • U) T _
    (cross U (h • U) fin (fin.aeval_preserves_congruence h) scaled_pair_sum (RealScaleEstimates.bounded_filtration_permute scaled_pair_sum h) norm c₁)
    (cross (h • U) U (fin.aeval_preserves_congruence h) fin (RealScaleEstimates.bounded_filtration_permute scaled_pair_sum h) scaled_pair_sum rfl c₂)
  have err : √(2 * (B ^ 2 * θ ^ 4) + isi_100 (μ • U).exists_maximal_ideal_of_valuation * √(B ^ 2 * θ ^ 4)) ≤ 2 * θ * B := by
    rw [show B ^ 2 * θ ^ 4 = (B * θ ^ 2) ^ 2 by
        ring, Real.sqrt_sq (by positivity), Mri_100.filtration_value_smul, gauss_valuation_smul]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right hB (show 0 ≤ B * θ ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁ (n := 2))
        (show 0 ≤ (θ * B) ^ 2 by positivity)
    nlinarith [sq_nonneg (θ * B)]
  have swap : (μ • h • U : A.M.F) = h • μ • U := (A.toNormalizedMeasureAction.permutation_smul h μ U).symm
  have exists_eval_growth_lipschitz := (abs_le.1 (((A.exi_101 q).filtration_projection_properties T (h • T)).2.2.2.2 ((A.exi_101 q).exists_fixed_tripotent_of_idempotent (μ • h • U)) ProjectiveKobayashiChain.o
    ((A.exi_101 q).filtration_projection_properties _ T).2.1 (A.exi_101 q).map_origin_eq_zero)).1
  rw [(A.exi_101 q).base_value_eq_zero, (A.exi_101 q).base_value_eq_zero, (A.exi_101 q).dist_basepoint_eq_filtration_value, Mri_100.filtration_value_smul, gauss_valuation_smul, norm] at exists_eval_growth_lipschitz
  have sta_101 : (A.exi_101 q).b (h • T) ((A.exi_101 q).exists_fixed_tripotent_of_idempotent (μ • h • U)) =
      (A.exi_101 q).b T ((A.exi_101 q).exists_fixed_tripotent_of_idempotent (μ • U)) := by
    rw [swap, (exists_full_root_presentation (μ • U) T).1, (exists_full_root_presentation (μ • U) T).2]
  have prod := mul_le_mul ((Mri_100.dist_normalize_le_of_zero (L := A.M.Sub Unit) A.paired_integrals_eq_diagonal T (h • T)).trans hT) hB s0
      (dist_nonneg.trans hT)
  have e0 := mul_nonneg (dist_nonneg.trans hT) constantZero_1
  have := mul_le_mul_of_nonneg_left err (matrix_norm_nonneg T.exists_maximal_ideal_of_valuation)
  rw [mul_smul, smul_metric_cone_box μ]
  linarith
end base_condition

theorem prime_norm_estimate : base_condition_of_place_midpoint_bound := by
  intro midpoint gram A n ι _ _ K dep τ hN hS R q m hG T ε ε0 hT
  obtain ⟨u₀, succ, eventually_distance_bound_of_rationality⟩ := R.weighted_product_bound_2
  have all := (gram K dep τ hN hS).all
  have symmetric_shear_conjugation : 0 ≤ g_of_lefschetz_and_symmetric_operators K.S (exists_polynomial_circuit_coefficients K dep τ) 0 := Real.sqrt_nonneg _
  generalize g_of_lefschetz_and_symmetric_operators K.S (exists_polynomial_circuit_coefficients K dep τ) 0 = g at eventually_distance_bound_of_rationality all symmetric_shear_conjugation
  have entry_condition := hN.re_quadratic_form_pos
  have exists_add_hom_ne_zero_on_family := hN.eventually_lambda_pos
  have h_loc_5054 := hN.scale_function_pos 60
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hG.pos
  have hg : g ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine le_of_mul_le_mul_left (all.trans_eq ?_) hN.length_pos_1
    rw [← hN.pow_mul_length_eq_scale]
    ring
  have torsion_points_modular_matrix_property : 100 * K.eval_append_rename_right 60 ≤ K.lam := (hN.hundred_mul_later_le_earlier (by norm_num)).trans_eq BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1
  have h_le_5181 : K.lam ≤ (K.Q : ℝ) ^ 21 * K.lam := le_mul_of_one_le_left exists_add_hom_ne_zero_on_family.le (hN.one_le_relation_prime_pow 21)
  have root : ∀ l : ℕ, (1 : ℝ) ≤ √2 ^ l ∧ √2 ^ l * √2 ^ l = 2 ^ l := fun l =>
    ⟨one_le_pow₀ (Real.one_le_sqrt.2 one_le_two), by rw [← mul_pow, Real.mul_self_sqrt zero_le_two]⟩
  have size : ∀ l ≤ K.j₀, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * isi_100 (R.U l).exists_maximal_ideal_of_valuation ≤
      m * (g / √2 ^ l + 2 * K.eval_append_rename_right 60) := fun l hl => by
    have s0 := one_pos.trans_le (root l).1
    refine (mul_le_mul_of_nonneg_left (eventually_distance_bound_of_rationality l hl).2 (NNReal.coe_nonneg _)).trans_eq ?_
    push_cast
    rw [inv_pow, ← (root l).2]
    field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = m * ((K.Q : ℝ) ^ 21 * K.lam) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (K.Q : ℝ) ^ 25 := ⟨_, rfl⟩
  have exists_theta_ne_zero : 0 < θ := hθ ▸ by positivity
  have eta : ∀ l : ℕ, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * K.S.η ≤ B ^ 2 * θ ^ 4 / 2 := fun l => by
    have h₁ : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) ≤ m := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₂ : B ^ 2 * θ ^ 4 = (m * K.eval_append_rename_right 29) ^ 2 := by
      rw [hB, hθ, BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]
      field_simp
    have h₃ : 100 ≤ K.eval_append_rename_right 29 := le_trans (by linarith [hN.one_le_eval_append_rename_right_of_le_sixty (i := 30) (by norm_num)])
      (hN.hundred_mul_later_le_earlier (i := 29) (j := 30) (by norm_num))
    have h₄ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans m1)) 2
    have h₅ := mul_le_mul h₁ hN.eta_le_one K.S.inv_sq_pos.le (zero_le_one.trans m1)
    rw [h₂]
    nlinarith
  have steps : ∀ l ≤ K.j₀, (A.exi_101 q).b T (R.field_range_le_of_ratios_generate q m) - l * (ε * B + 2 * θ * B * isi_100 T.exists_maximal_ideal_of_valuation) ≤
      (A.exi_101 q).b T ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((2⁻¹ ^ l * m : ℝ≥0) • R.U l)) := fun l hl => by
    induction l with
    | zero => simp [u₀, finite_matrix_family_condition.field_range_le_of_ratios_generate]
    | succ l ih =>
      have lt : l < K.j₀ := hl
      have bound : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * isi_100 (R.U l).exists_maximal_ideal_of_valuation ≤ B := by
        refine (size l lt.le).trans (hB ▸ mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans m1))
        linarith [div_le_self symmetric_shear_conjugation (root l).1]
      have step := base_condition.residue_invariant_midpoint_bound midpoint K.S.exists_bihomogeneous_coordinates.twist (eventually_distance_bound_of_rationality l lt.le).1.1
          (eventually_distance_bound_of_rationality l lt.le).1.2.1 exists_theta_ne_zero
        (hθ ▸ (div_le_one (hN.prime_pow_pos 25)).2 (hN.one_le_relation_prime_pow 25)) (N := K.Q ^ 100)
        (by rw [hθ]; push_cast; field_simp) bound (eta l) (hG.merge l lt).1 (hG.merge l lt).2
            (hT l lt)
      rw [succ, pow_succ', mul_assoc (2⁻¹ : ℝ≥0), Nat.cast_succ]
      linarith [ih lt.le]
  have last := (abs_le.1 ((A.exi_101 q).abs_coordinate_le_mul_dist T ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((2⁻¹ ^ K.j₀ * m : ℝ≥0) • R.U K.j₀)))).2
  rw [(A.exi_101 q).dist_basepoint_eq_filtration_value, Mri_100.filtration_value_smul, gauss_valuation_smul] at last
  have deep : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := by
    refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 ?_
    rw [(root _).2, ← pow_add]
    exact_mod_cast hN.depth.1
  have small : g / √2 ^ K.j₀ + 2 * K.eval_append_rename_right 60 ≤ K.lam := by
    have : g / √2 ^ K.j₀ ≤ K.lam / 2 := by
      rw [div_le_iff₀ (one_pos.trans_le (root _).1)]
      nlinarith
    linarith
  have adjoint_relation_of_local_coordinates := matrix_norm_nonneg T.exists_maximal_ideal_of_valuation
  have eventually_eq_of_equal_invariants : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hN.depth.2.2
  have constantZero_1 : 0 ≤ B := hB ▸ by positivity
  have tot : (A.exi_101 q).b T (R.field_range_le_of_ratios_generate q m) ≤ m *
      ((K.lam + 2 * K.eval_append_rename_right 2) * isi_100 T.exists_maximal_ideal_of_valuation + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
    have h₁ := mul_le_mul_of_nonneg_left
        ((size _ le_rfl).trans (mul_le_mul_of_nonneg_left small (zero_le_one.trans m1))) adjoint_relation_of_local_coordinates
    have h₂ := mul_le_mul_of_nonneg_right eventually_eq_of_equal_invariants (show 0 ≤ ε * B + 2 * θ * B * isi_100 T.exists_maximal_ideal_of_valuation by positivity)
    have h₃ : (K.Q : ℝ) ^ 2 * (ε * B + 2 * θ * B * isi_100 T.exists_maximal_ideal_of_valuation) =
        m * (2 * K.eval_append_rename_right 2 * isi_100 T.exists_maximal_ideal_of_valuation + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
      rw [hB, hθ, BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]
      field_simp
      ring
    linarith [steps _ le_rfl]
  have scaled_det_eq_of_mem_span : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hN.bounded_complexity_polynomial_locus.1]
  have h_loc_2400 := hN.scale_function_pos 2
  have fst : K.L * (K.lam + 2 * K.eval_append_rename_right 2) ≤ K.eval_append_rename_right 11 * K.J := by
    have h₁ : K.L * K.lam = K.eval_append_rename_right 13 * K.J := by rw [← BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1, BlockMatrixModel.ScaleSeparationBounds_1.intertwine_shifted_evaluation]
    have h₂ : K.L * K.eval_append_rename_right 2 = K.eval_append_rename_right 15 * K.J := BlockMatrixModel.ScaleSeparationBounds_1.intertwine_shifted_evaluation 2
    have h₃ := mul_le_mul_of_nonneg_right
        (hN.hundred_mul_later_le_earlier (i := 11) (j := 13) (by norm_num)) hN.scale_j_pos.le
    have h₄ := mul_le_mul_of_nonneg_right
        (hN.hundred_mul_later_le_earlier (i := 11) (j := 15) (by norm_num)) hN.scale_j_pos.le
    have h₅ := mul_pos (hN.scale_function_pos 11) hN.scale_j_pos
    linarith
  calc _ ≤ Real.log (q : ℕ) * (m * ((K.lam + 2 * K.eval_append_rename_right 2) * isi_100 T.exists_maximal_ideal_of_valuation +
        (K.Q : ℝ) ^ 23 * K.lam * ε)) :=
        mul_le_mul_of_nonneg_left tot (Real.log_natCast_nonneg _)
    _ ≤ K.L * ((K.lam + 2 * K.eval_append_rename_right 2) * isi_100 T.exists_maximal_ideal_of_valuation + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
        rw [← mul_assoc, mul_comm _ (m : ℝ)]
        exact mul_le_mul_of_nonneg_right scaled_det_eq_of_mem_span (by positivity)
    _ = K.L * (K.lam + 2 * K.eval_append_rename_right 2) * isi_100 T.exists_maximal_ideal_of_valuation + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε := by
        rw [← hN.pow_mul_length_eq_scale]
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right fst adjoint_relation_of_local_coordinates) le_rfl

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.E (uniform_polynomial_criterion permute_configuration)

namespace finite_prime_condition_11

theorem mul_log_le_quadratic {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have exh_100 : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left exh_100 hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

end finite_prime_condition_11

theorem core_existence_holds_1 : disjoint_blocks_core_existence := by
  intro lattice base_condition_of_polynomial_relation A n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, -⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.exi_101 q).compact_chart_density_gluing (R.field_range_le_of_ratios_generate q m) = 0 := ((A.exi_101 q).filtration_projection_properties _ 0).2.1
  have exists_ring_maps_with_nilpotent_images := K.S.exists_bihomogeneous_coordinates.twist
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := exists_ring_maps_with_nilpotent_images.box q (R.field_range_le_of_ratios_generate q m) y z K.S.ThetaAdditionLaw hvol K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := finite_prime_condition_11.mul_log_le_quadratic K.S.exists_bihomogeneous_coordinates.nonneg K.S.one_le
    have exists_homogeneous_specialization := hK.scaled_observable_preserves_invariant_tensors
    simp only [SubobjectIntervalQuotient.scaled_observable_preserves_invariant_tensors] at exists_homogeneous_specialization
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, h_loc_25116⟩ := hg
    have int_109 : permute_configuration g (R.Z ∘ Prod.map Sum.inl id) = R.Z ∘ Prod.map Sum.inl id :=
      funext fun x => PrimeLocalAnalysis.Renaming.reindex_eq_self_of_depends_on h_loc_25116 hdisj.symm (R.left_depends_on_primes x.1 x.2)
    have h_le_267 : uniform_polynomial_criterion (permute_configuration g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π := by
      rw [int_109]
      have h0 : uniform_polynomial_criterion (R.Z ∘ Prod.map Sum.inl id) (R.Z ∘ Prod.map Sum.inl id) 0 := by
        simp [uniform_polynomial_criterion, PrimeLocalAnalysis.thi_100]
      exact h0.trans hK.analytic_component_size.1.le
    have hd := hfix g h_le_267
    have e1 := (exists_ring_maps_with_nilpotent_images.inv q g (g⁻¹ • R.field_range_le_of_ratios_generate q m)).2 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (exists_ring_maps_with_nilpotent_images.exists_eval_growth_lipschitz q (g⁻¹ • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) ((A.density_smul q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) = dist (g • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have h_loc_3603 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ isi_100 y.exists_maximal_ideal_of_valuation := dist_nonneg
    have torsion_points_modular_matrix_property : 0 ≤ K.eval_append_rename_right 60 := (hK.scale_function_pos 60).le
    have thr_100 : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
        simpa using hK.mul_pow_le_of_mul_le (i := 0) (j := 13) (by norm_num)
      have hL := hK.pow_mul_length_eq_scale
      have hLp := hK.length_pos_1
      have h_le_3397 : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.bounded_complexity_polynomial_locus.1]
    have exists_square_parameter_configuration : Real.log ((q : ℕ) : ℝ) * (isi_100 y.exists_maximal_ideal_of_valuation * dist (g⁻¹ • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m)) ≤
        K.eval_append_rename_right 60 * K.J * isi_100 y.exists_maximal_ideal_of_valuation := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (isi_100 y.exists_maximal_ideal_of_valuation * dist (g • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (isi_100 y.exists_maximal_ideal_of_valuation * (m * (3 * K.eval_append_rename_right 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) h_loc_3603
        _ = K.eval_append_rename_right 60 * isi_100 y.exists_maximal_ideal_of_valuation * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.eval_append_rename_right 60 * isi_100 y.exists_maximal_ideal_of_valuation * K.J := mul_le_mul_of_nonneg_left thr_100 (mul_nonneg torsion_points_modular_matrix_property hn)
        _ = K.eval_append_rename_right 60 * K.J * isi_100 y.exists_maximal_ideal_of_valuation := by ring
    rw [e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y ε hy hε hh
    have hb := base_condition_of_polynomial_relation K dep τ hK hS R q m hG y ε hε fun l hl => hh ⟨l, hl⟩
    have hD := A.degree_nonneg_of_rank_zero hy.1
    simp only [MaskedCoefficientBounds.prime_local_weight_1]
    linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

private theorem prime_test_weight_bound (hR : scaled_rounding_of_valuative_rank_one_bounds) (hG : finite_prime_family_condition_3) (hK' : prime_distribution_condition_13) (h_le_4187 : finite_prime_condition_6)
    (hB : separated_scale_invariance_and_permutation) (hD : lie_representation_approximation_bounds) {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : PrimeTestData K dep τ) (hK : K.Std)
    (hS : ValuativeRankOneBounds K dep τ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∃ y : A.M.F, A.type_a_weight_parity_condition y ∧ K.is_scale_bounded_sequence y ∧ K.LieRepresentationData a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) (G.wt dep s t) y (K.eval_append_rename_right 60) 100 1 ∧
      A.D y ≤ K.affineHeight_1 a.irreducibility_scalar (G.wt dep s t) + K.eval_append_rename_right 60 * K.lam * K.J ∧ isi_100 y.exists_maximal_ideal_of_valuation ≤ K.Q * K.lam ∧
      A.prime_local_weight_1 a.q a.Λ y ≤ 2 * K.eval_append_rename_right 9 * K.lam * K.J := by
  have hN := hK.num
  have h_loc_8440 := hR K dep τ hN hS
  have hw := (hG K dep τ hN hS).bounded_weight_comparison_1 1 s t hst
  have hsum : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    calc ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := hw.2
      _ ≤ 100 * (K.Q : ℝ) ^ 1 := by rw [pow_one]; linarith [hN.re_quadratic_form_pos]
      _ ≤ (K.Q : ℝ) ^ 28 := hN.mul_pow_le_of_mul_le (by norm_num)
  obtain ⟨y, h_loc_4630, hrp, h_le_1509⟩ := hK' K hK a.F a.irreducibility_scalar (G.wt dep s t) a.finite_index_condition_3
    (fun α => (a.size α).1) h_loc_8440.card.2.2 hsum
  have extended_function_family : K.S.Inv_100 a.F ((10 : ℕ) * K.π) :=
    ((hB K hN).2 a.F a.irreducibility_scalar a.finite_index_condition_3 h_loc_8440.card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
  have h_loc_6445 := (hD K hN a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) (G.wt dep s t) (G.wt dep s t) y y (K.eval_append_rename_right 60) (K.eval_append_rename_right 60)
    100 100 1 1 extended_function_family hrp hrp (by norm_num) (by norm_num)
    (le_trans (by norm_num) (hN.mul_pow_le_geometric_moment (i := 0) (j := 59) (by norm_num)))).2.2.1
  have hgd := hw.1
  simp only [Nat.cast_one, one_smul, one_mul] at hgd
  have h_loc_14881 : K.LieRepresentationData a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.eval_append_rename_right 50) 10
      (K.Q ^ 10) := by
    simp only [Nat.cast_one, one_smul, one_mul]
    exact (h_le_4187 K hN a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep))).mono _ y _ _ _ _ _ _ hrp (hN.weighted_valuation_bound (by norm_num))
      (by norm_num) (hN.one_le_q_pow 10)
  have h_loc_4271 := a.local_exponent_sum_sub_correction 1 s t y one_pos hst h_loc_14881
  simp only [Nat.cast_one, one_mul] at h_loc_4271
  have h_le_2297 : K.eval_append_rename_right 60 ≤ K.lam := (hN.weighted_valuation_bound (Nat.zero_le 60)).trans_eq BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1
  have homogeneous_pred : K.lam ≤ 1 / 10 * K.Q * K.lam := by nlinarith [hN.hundred_le_scale_1, hN.eventually_lambda_pos]
  have h_le_2450 : K.eval_append_rename_right 60 * K.lam * K.J ≤ K.eval_append_rename_right 9 * K.lam * K.J :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hN.weighted_valuation_bound (by norm_num)) hN.eventually_lambda_pos.le) hN.scale_j_pos.le
  refine ⟨y, hrp.1.1, h_loc_4630, hrp, h_le_1509, ?_, ?_⟩
  · have := (abs_le.1 h_loc_6445).2
    linarith
  · unfold MaskedCoefficientBounds.prime_local_weight_1
    linarith

theorem finite_family_weight_bound : core_reduction_3 := by
  intro hR hG hK' h_le_4187 hB hD h_arg_7523 hT A n ι _ _ K dep τ a hK hS
  have hN := hK.num
  have hx : ∀ s t : FilteredNilpotentGenerators dep → ℝ≥0, ∃ y : A.M.F, A.type_a_weight_parity_condition y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.is_scale_bounded_sequence y ∧ K.LieRepresentationData a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) (G.wt dep s t) y (K.eval_append_rename_right 60) 100 1 ∧
      A.D y ≤ K.affineHeight_1 a.irreducibility_scalar (G.wt dep s t) + K.eval_append_rename_right 60 * K.lam * K.J ∧ isi_100 y.exists_maximal_ideal_of_valuation ≤ K.Q * K.lam ∧
      A.prime_local_weight_1 a.q a.Λ y ≤ 2 * K.eval_append_rename_right 9 * K.lam * K.J) := by
    intro s t
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨y, hf, h⟩ := prime_test_weight_bound hR hG hK' h_le_4187 hB hD a hK hS s t hst
      exact ⟨y, hf, fun _ => h⟩
    · exact ⟨0, (h_arg_7523 K hN).zero.1, fun h => absurd h hst⟩
  choose x hxf hxr using hx
  have hl : ∀ (s t : FilteredNilpotentGenerators dep → ℝ≥0) (b : ℝ), ∃ l : ℤ, b * K.sig ≤ l ∧
      (l : ℝ) ≤ b * K.sig + 2 * K.eval_append_rename_right 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.eval_append_rename_right 4 * K.J) ≤ A.projective_residue_value a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hrp, -, hn, hd⟩ := hxr s t hst
      obtain ⟨l, h1, h2, h3⟩ := hT a hN hS (G.wt dep s t) (x s t) (b * K.sig) hrp hn hd
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨⌈b * K.sig⌉, Int.le_ceil _, ?_, fun h => absurd h hst⟩
      have h1 := Int.ceil_lt_add_one (b * K.sig)
      have h2 := hN.one_le_eval_append_rename_right_of_le_sixty (i := 4) (by norm_num)
      linarith
  choose norm_kronecker_eq_mul h_le_3453 h_arg_89 h_arg_6442 using hl
  exact ⟨⟨x, norm_kronecker_eq_mul, hxf, hxr, fun s t b => ⟨h_le_3453 s t b, h_arg_89 s t b⟩, h_arg_6442⟩⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end
