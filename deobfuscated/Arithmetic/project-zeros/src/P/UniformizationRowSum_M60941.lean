module

public import P.HypersurfacePresentationInr_M57269
public import P.ConfigurationMapNormalization_M39691
public import P.RationalScaleComparison_M97129
public import P.SquareCornerBounds_M08298
public import P.ExistsDerivationOverAlgebraicExtension_M42796

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace LocalMeasures_1

theorem integer_index_bound_apply {K s : ℕ} {ψ : ℕ → ℕ} {η β₀ t : ℝ} (hη : 0 < η)
    (hs : (s : ℝ) * η + β₀ ≤ K * η) (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) :
    distance_sq_extrapolation_bound η (fun j => (ψ j : ℝ)) s (((K : ℝ) - t) * η) = (integer_index_bound_3 K s ψ (⌈t⌉ - 1) : ℝ) := by
  have val_151 : ((⌈t⌉ - 1 : ℤ) : ℝ) < t := by
    have := Int.ceil_lt_add_one t
    push_cast
    linarith
  have valuation_condition_of_analytic_hypotheses : t ≤ ((⌈t⌉ - 1 : ℤ) : ℝ) + 1 := by
    have := Int.le_ceil t
    push_cast
    linarith
  set k : ℤ := ⌈t⌉ - 1 with hk
  have h_loc_9650 : (((K : ℝ) - t) * η - s * η) / η = (K : ℝ) - t - s := by
    rw [← sub_mul, mul_div_cancel_right₀ _ hη.ne']
  unfold distance_sq_extrapolation_bound integer_index_bound_3
  split_ifs with h1 h2 h2
  · rw [h_loc_9650]
    have hm0 : 0 ≤ (K : ℤ) - 1 - s - k := by omega
    have h_loc_23855 : ((((K : ℤ) - 1 - s - k).toNat : ℕ) : ℝ) = (K : ℝ) - 1 - s - k := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
      push_cast
      ring
    have hfl : ⌊(K : ℝ) - t - s⌋₊ = ((K : ℤ) - 1 - s - k).toNat := by
      have h_loc_24966 : (0 : ℝ) ≤ (K : ℝ) - 1 - s - k := by
        have := (Int.cast_le (R := ℝ)).mpr hm0
        push_cast at this
        linarith
      rw [Nat.floor_eq_iff (by linarith)]
      rw [h_loc_23855]
      constructor <;> linarith
    rw [hfl]
  · have polynomial_criterion_of_level_bounds : t ≤ (K : ℝ) - s := by
      have := (mul_le_mul_iff_of_pos_right hη).mp (by linarith [h1] : (s : ℝ) * η ≤ ((K : ℝ) - t) * η)
      linarith
    have h_loc_23798 : (k : ℝ) < (K : ℝ) - s := by linarith
    have h_loc_19227 : k < (K : ℤ) - s := by exact_mod_cast h_loc_23798
    have h_lt_950 : k < 0 := by omega
    have h_loc_11257 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    have hpos : 0 ≤ (K : ℝ) - t - s := by linarith
    have hψ : ψ ⌊(((K : ℝ) - t) * η - s * η) / η⌋₊ = 0 := by
      apply hz
      rw [h_loc_9650]
      have hlt := Nat.lt_floor_add_one ((K : ℝ) - t - s)
      have : ((K : ℝ) - s) * η < ((⌊(K : ℝ) - t - s⌋₊ : ℝ) + 1) * η :=
        (mul_lt_mul_iff_of_pos_right hη).mpr (by linarith)
      nlinarith
    simp [hψ]
  · exfalso
    apply h1
    have h_loc_19227 : k + 1 ≤ (K : ℤ) - s := by omega
    have h_loc_23798 : (k : ℝ) + 1 ≤ (K : ℝ) - s := by exact_mod_cast h_loc_19227
    nlinarith
  · simp

theorem root_enumeration_concatenation {K s : ℕ} {ψ : ℕ → ℕ} {h η x β₀ : ℝ} (hh : 0 < h) (hx : 0 < x) (hη : 0 < η)
    (hK : (K : ℝ) * η = Real.log x) (hs : (s : ℝ) * η + β₀ ≤ Real.log x)
    (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) :
    RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (integer_index_bound_3 K s ψ)) h η = nonnegative_profile_1 (h * x) (distance_sq_extrapolation_bound η (fun j => (ψ j : ℝ)) s) := by
  funext j μ
  unfold RootEnumerationCertificate.concatenate_intervals nonnegative_profile_1 RootEnumerationCertificate.exists_refined_invariant_approximation
  by_cases hμ : 0 < μ
  · have hu : Real.log (h * x / μ) = ((K : ℝ) - Real.log (μ / h) / η) * η := by
      have e : h * x / μ = x / (μ / h) := by field_simp
      rw [e, Real.log_div hx.ne' (div_pos hμ hh).ne', sub_mul, hK, div_mul_cancel₀ _ hη.ne']
    rw [hu, integer_index_bound_apply hη (by rw [hK]; exact hs) hz]
    simp only [hμ, true_and, if_true, Nat.cast_lt]
  · simp [hμ]

theorem coordinate_measure_cast {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {q : ℕ} [NeZero q]
    {a b : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (e : a = b) (J : w.scaled_measure_family sc q a) (X : characteristic_locus → mem_of_coordinate_extension w.D q) :
    w.coordinate_measure (e ▸ J : w.scaled_measure_family sc q b) X = w.coordinate_measure J X := by
  subst e
  rfl

theorem uniformization_row_sum {N D : Type} [Fintype N] [DecidableEq N] [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q]
    (X : N → characteristic_locus → mem_of_coordinate_extension D q) (hX : siegel_uniformization_1 fun o ν => X ν o) (ν : N) : siegel_uniformization_1 (X ν) := by
  have h₁ := ExtendedRiemannHypothesis_1.FiniteIndexData.uniformization_comp_1
    (ExtendedRiemannHypothesis_1.FiniteIndexData.uniform_fibers_of_equiv (Equiv.piSplitAt ν (fun _ => mem_of_coordinate_extension D q))) _ hX
  exact ExtendedRiemannHypothesis_1.FiniteIndexData.uniformization_comp_1 ExtendedRiemannHypothesis_1.FiniteIndexData.fst_satisfies_prime_condition _ h₁

theorem auxiliary_parameter_bound_of_galois (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    haveI := GeneratedFunctionAlgebra.modulus_ne_zero
    ∀ X : Fin GeneratedFunctionAlgebra.N → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q, siegel_uniformization_1 (fun o ν => X ν o) → ∀ ν : Fin GeneratedFunctionAlgebra.N,
      dist (GeneratedFunctionAlgebra.w.coordinate_measure (GeneratedFunctionAlgebra.J ν) (X ν)) (R.ℛ.pow_100 (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S (.inl ν))) GeneratedFunctionAlgebra.q (X ν)) ≤
        R.sc'.e * R.sc'.T ^ 2 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hF⟩ := AuxiliaryParameterBounds.configuration_map_normalization (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_arg_5990 hc eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hF h_arg_5990 hc eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max x₁ 3, fun GeneratedFunctionAlgebra R hx => ?_⟩
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  intro X hX ν
  obtain ⟨-, -, -, h_loc_14658, h_loc_5708, -⟩ := hx₁ GeneratedFunctionAlgebra R (le_trans (le_max_left _ _) hx)
  have hx3 : 3 ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have h_loc_22210 := GeneratedFunctionAlgebra.sc.hundred_le_thirtieth_power
  have hc1 : 1 ≤ c := le_trans R.one_le_height_constant R.height_constant_le
  have hme_102 : 1 ≤ GeneratedFunctionAlgebra.sc.T ^ c := one_le_pow₀ (by linarith)
  have h_le_3732 : 1 ≤ GeneratedFunctionAlgebra.h := le_trans hme_102 GeneratedFunctionAlgebra.exists_normal_closure_valuations.scale_pow_le_2
  have hη : 0 < GeneratedFunctionAlgebra.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) GeneratedFunctionAlgebra.log_bound_6
  have h_loc_1352 : (fun τ' => RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (integer_index_bound_3 GeneratedFunctionAlgebra.K (GeneratedFunctionAlgebra.start ν) (GeneratedFunctionAlgebra.ψ ν τ'))) GeneratedFunctionAlgebra.h GeneratedFunctionAlgebra.η) =
      galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S (.inl ν)) := by
    funext τ
    exact root_enumeration_concatenation (by linarith) hx0 hη GeneratedFunctionAlgebra.canonical_order_change_frame (GeneratedFunctionAlgebra.action_bound_le ν) (fun j hj => GeneratedFunctionAlgebra.ψ_zero ν τ j hj)
  have exh_100 : 1 ≤ Real.log GeneratedFunctionAlgebra.x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hm : GeneratedFunctionAlgebra.sc.n ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by
    rw [GeneratedFunctionAlgebra.exists_normal_closure_valuations.n_eq]
    unfold ArithmeticEstimateData.minpoly_eq_of_monic_irreducible
    exact Nat.ceil_mono (le_mul_of_one_le_right hx0.le (one_le_pow₀ exh_100))
  have hd : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) ≤ GeneratedFunctionAlgebra.sc.τ * R.sc'.lo := by
    rw [R.lower_scale_eq]
    have hD := GeneratedFunctionAlgebra.w.card_domain_le_bound
    have hD1 : (1 : ℝ) ≤ Fintype.card GeneratedFunctionAlgebra.w.D := by exact_mod_cast GeneratedFunctionAlgebra.w.basis_card_pos
    have extension_size_le : GeneratedFunctionAlgebra.w.extension_set_of_finset ≤ GeneratedFunctionAlgebra.w.extension_set_of_finset ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    have h_le_2154 := Real.log_le_sub_one_of_pos hx0
    have h_loc_6446 : GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.sc.T :=
      le_trans (le_self_pow₀ (by linarith) (by omega)) GeneratedFunctionAlgebra.exists_normal_closure_valuations.hundred_le_thirtieth_power
    have h_loc_16353 : 1 ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.sc.T := by nlinarith
    have hlo : GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.sc.T ≤ GeneratedFunctionAlgebra.sc.lo :=
      le_trans (le_self_pow₀ h_loc_16353 (by omega)) GeneratedFunctionAlgebra.exists_normal_closure_valuations.lower_scale_ge
    have hτ := GeneratedFunctionAlgebra.exists_normal_closure_valuations.galois_factor_ne_zero
    have height_bound_prod : 100 * GeneratedFunctionAlgebra.sc.T ^ 2 ≤ GeneratedFunctionAlgebra.sc.τ * GeneratedFunctionAlgebra.sc.lo := by
      have e : 100 * GeneratedFunctionAlgebra.sc.T ^ 2 = 100 * GeneratedFunctionAlgebra.sc.T * GeneratedFunctionAlgebra.h⁻¹ * (GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.sc.T) := by
        field_simp
      rw [e]
      exact mul_le_mul hτ hlo (by linarith) GeneratedFunctionAlgebra.sc.tau_pos.le
    nlinarith [GeneratedFunctionAlgebra.exists_normal_closure_valuations.extension_set_le]
  have key := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.rational_scale_comparison R.ℛ (rational_scale_1 := GeneratedFunctionAlgebra.sc) R.omega_eq_1.symm R.lower_scale_eq.symm R.Y'_eq.symm hm R.linear_count_le_log_cube hd
    (h_loc_1352 ▸ GeneratedFunctionAlgebra.J ν : GeneratedFunctionAlgebra.w.scaled_measure_family GeneratedFunctionAlgebra.sc GeneratedFunctionAlgebra.q (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S (.inl ν)))) (by have := R.four_le_parameter; omega)
    (h_loc_14658 (.inl ν)) h_loc_5708 (uniformization_row_sum X hX ν)
  rwa [coordinate_measure_cast] at key

end LocalMeasures_1

end ExtendedRiemannHypothesis_1
