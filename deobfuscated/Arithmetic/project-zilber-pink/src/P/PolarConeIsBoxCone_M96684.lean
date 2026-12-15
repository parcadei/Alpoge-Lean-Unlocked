module
public import P.GaloisNumberFieldCondition_M71675
public import P.ApproximationExponentLeInvPow_M00757
public import P.UltrafilterCoordinateApproximation_M09127
public import P.FinitePolynomialSystemEstimate_M46412
public import P.CharacteristicFamilyPostcomp_M47067
public import P.EquivariantPrimeFamilyBound_M93714
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.IterateSatisfiesMask_M21605
public import P.NonnegOfInvariantApproximation_M68529
public import P.EqZeroOfDerivationRelation_M34779
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.FinsetSumMem_M44888
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

namespace GaloisDescent

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem polar_cone_is_box_cone (h : MaskedCoefficientBounds L) : BoxCone {x : h.W.M.F | mem_polar_cone_1 x} where
  zero := by
    have h0 : mem_polar_cone_1 (witt_lift_matrix_condition h.W (fun _ : characteristic_locus => ())) := mem_polar_cone_of_local ⟨∅, fun _ _ _ => rfl⟩
    have := (h.toExt.polar_cone_smul_add).2.2 0 _ h0
    rwa [MetricCone.nnreal_zero_smul] at this
  smul c x hx := (h.toExt.polar_cone_smul_add).2.2 c x hx
  box x hx y hy := (h.toExt.polar_cone_smul_add).2.1 x y hx hy

def prod_fun_equiv {σ : Type} (Γ Δ : σ → Type) : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {h_loc_1304 : σ → Type}
  [∀ α, Fintype (h_loc_1304 α)]

def thr_101 (w : FlatUltrafilterModel L) (scaled_pair_sum : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (α : σ)
    (p : (∀ α, mem_of_coordinate_extension w.D (q α)) × (∀ α, h_loc_1304 α)) : (𝓞 L ⧸ 𝔫) × (w.D → ℕ) × h_loc_1304 α :=
  (Ideal.Quotient.mk 𝔫 (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (p.1 α)), optional_coordinate_row (Ω α) (p.1 α), p.2 α)

theorem threshold_joint_observable (w : FlatUltrafilterModel L) (scaled_pair_sum : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ)
    {E : characteristic_locus → (∀ α, mem_of_coordinate_extension w.D (q α)) × (∀ α, h_loc_1304 α)} (hE : siegel_uniformization_1 E) :
    joint_observable_condition fun α ω => thr_101 w scaled_pair_sum 𝔫 Ω α (E ω) := by
  have h1 : siegel_uniformization_1 fun ω α => ((E ω).1 α, (E ω).2 α) := FiniteMeasureModels.siegel_uniformization_comp_equiv hE (prod_fun_equiv _ _)
  have h2 : joint_observable_condition fun α ω => ((E ω).1 α, (E ω).2 α) :=
    ((joint_iff_marginals_and_independence (E := fun α ω => ((E ω).1 α, (E ω).2 α))).mp h1).2
  exact characteristic_family_postcomp h2 fun α (p : mem_of_coordinate_extension w.D (q α) × h_loc_1304 α) =>
    (Ideal.Quotient.mk 𝔫 (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) p.1), optional_coordinate_row (Ω α) p.1, p.2)

theorem threshold_iterate_bound (w : FlatUltrafilterModel L) (scaled_pair_sum : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (s : σ → ℝ≥0) :
    EquivariantFiltrationAssignment (fun E : characteristic_locus → (∀ α, mem_of_coordinate_extension w.D (q α)) × (∀ α, h_loc_1304 α) =>
      exists_iterate_close_to_constant w.W (fun α ω => thr_101 w scaled_pair_sum 𝔫 Ω α (E ω)) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · have hL : ∀ α, Loc fun ω => thr_101 w scaled_pair_sum 𝔫 Ω α (E ω) := fun α => hE.1.comp (thr_101 w scaled_pair_sum 𝔫 Ω α)
    unfold exists_iterate_close_to_constant
    rw [smul_finset_sum_character_1]
    congr 1
    funext α
    rw [smul_comm g (s α), smul_local_observable g (hL α)]
    rfl
  · exact (polar_cone_is_box_cone w.toMaskedCoefficientBounds).prime_power_fiber_scaling_finset_sum fun α _ =>
      (polar_cone_is_box_cone w.toMaskedCoefficientBounds).smul _ _ (mem_polar_cone_of_local (hE.1.comp (thr_101 w scaled_pair_sum 𝔫 Ω α)))

theorem threshold_iterate_comparison (w : FlatUltrafilterModel L) (scaled_pair_sum : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (s : σ → ℝ≥0)
    {E : characteristic_locus → (∀ α, mem_of_coordinate_extension w.D (q α)) × (∀ α, h_loc_1304 α)} (hE : siegel_uniformization_1 E) :
    satisfies_masked_bounds w.toMaskedCoefficientBounds (exists_iterate_close_to_constant w.W (fun α ω => thr_101 w scaled_pair_sum 𝔫 Ω α (E ω)) s) :=
  iterate_satisfies_mask _ (threshold_joint_observable w scaled_pair_sum 𝔫 Ω hE) s

theorem sum_character_reindex (w : FlatUltrafilterModel L) {ι : Type} [Fintype ι] [DecidableEq ι]
    {Γ : σ × ι → Type} {Z : ∀ k, characteristic_locus → Γ k} (int_109 : joint_observable_condition Z) (u : σ × ι → w.W.M.F)
    (hu : ∀ k, mem_polar_cone_1 (u k) ∧ bou_100 (Z k) (u k)) :
    prime_power_fiber_scaling_finset_sum Finset.univ u = prime_power_fiber_scaling_finset_sum Finset.univ fun i => prime_power_fiber_scaling_finset_sum Finset.univ fun α => u (α, i) := by
  haveI : w.W.IsDense := w.toExt.is_dense_of_hypotheses
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar int_109 (x := u) hu
  exact sum_character_prod_univ_right hK u hmem

theorem scaled_error_sum_le {N k A β T extension_set_of_finset ε valuation_weight_1 z δ ζ ϱ : ℝ}
    (hnum : N * k * β / (2 * T) + N * ((extension_set_of_finset + 1) * (ε * √k) + δ) * ϱ +
      (√N * (ζ + ((extension_set_of_finset + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * ϱ ≤ N * k * (β / T + 400 * extension_set_of_finset * ε * valuation_weight_1 * √z)) :
    N * (A - k * (β / T) - k * (400 * extension_set_of_finset * ε * valuation_weight_1 * √z)) ≤
      N * (A - k * (β / (2 * T)) - ((extension_set_of_finset + 1) * (ε * √k) + δ) * ϱ) -
        (√N * (ζ + ((extension_set_of_finset + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * ϱ := by
  linear_combination hnum

end GaloisDescent

theorem log_bound_of_galois_field_measure (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : galois_field_measure_condition L) :
    galois_measure_condition_2 L := by
  obtain ⟨c₀, h_le_822⟩ := galois_ball_scale_estimate L hH (finite_polynomial_system_estimate hH)
  refine ⟨max c₀ 12, ?_⟩
  intro w sc g h_loc_2028 scaled_pair_sum σ _ _ h_loc_23734 S h_finite_53 hi h_arg_7052 q _ z hq hqz h_loc_16434 J R D ε h_loc_21504 hR1 h_loc_22470 h_le_4780 hε0 congruent_one_pow Ω h_loc_5753
    h_loc_12415 Ps h_arg_14544 π 𝔫 hπ s valuation_weight_1 hs h_mem_1607 h_loc_15991 N h_loc_17465 h_loc_5238 h_loc_1304 _ _ _ h_le_1600 X Rx hU ν hνs h_loc_21403
  have hc0 : c₀ ≤ max c₀ 12 := le_max_left _ _
  have h_le_3098 : 12 ≤ max c₀ 12 := le_max_right _ _
  have h_loc_22210 : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : 1 ≤ sc.T := by linarith
  have adj_101 : 0 ≤ sc.T := by linarith
  have h_le_6305 : 1 ≤ sc.T ^ max c₀ 12 := one_le_pow₀ pol_110
  have h_loc_22088 : sc.T ^ max c₀ 12 ≤ g.β := h_loc_2028.1.2.2.2.1
  have h_le_1699 : 1 ≤ g.β := le_trans h_le_6305 h_loc_22088
  have h_loc_8098 : 1 ≤ g.β * sc.T := by nlinarith
  have hN1 : (1 : ℝ) ≤ N := le_trans h_le_6305 h_loc_17465
  have h_loc_1546 : 1 ≤ N := by exact_mod_cast hN1
  have h_loc_9117 : w.ball_scale_condition c₀ sc g := FlatUltrafilterModel.ball_scale_condition.mono w hc0 h_loc_2028
  have h_ne_85 : 1 ≤ w.extension_set_of_finset := by linarith [w.radial_contraction.hundred]
  have h_lt_1085 : w.extension_set_of_finset ≤ sc.T := le_trans (le_self_pow₀ h_ne_85 (by norm_num)) h_loc_2028.2.2.2
  have h_loc_1420 : sc.T ^ c₀ ≤ sc.T ^ max c₀ 12 := pow_le_pow_right₀ pol_110 hc0
  have h_loc_16438 : (g.β * sc.T) ^ c₀ ≤ (g.β * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ h_loc_8098 hc0
  have tan_101 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := by
    intro α
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left h_loc_16438 hY) (hq α)
    · have h0 : sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) _)
      exact le_trans h0 (Nat.cast_nonneg _)
  have h_loc_24535 : ∀ α, (Ω α : ℝ) * sc.T ^ c₀ ≤ q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left h_loc_1420 (Nat.cast_nonneg _)) (h_loc_12415 α)
  have h_le_2532 : 1 ≤ (N : ℝ) * R * sc.T := by
    have h1 : 1 ≤ (N : ℝ) * R := one_le_mul_of_one_le_of_one_le hN1 hR1
    exact one_le_mul_of_one_le_of_one_le h1 pol_110
  have h_mem_1191 : Real.exp 1 ≤ g.β * sc.G := by
    have hG : 100 ≤ sc.G := le_trans h_loc_22210 sc.cubic_splitting_bound
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith
  have coefficient_norm_4 : 1 ≤ Real.log (g.β * sc.G) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) h_mem_1191)]
    exact h_mem_1191
  have h_le_2921 : 1 ≤ (N : ℝ) * R * sc.T * Real.log (g.β * sc.G) := one_le_mul_of_one_le_of_one_le h_le_2532 coefficient_norm_4
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have hD : 0 ≤ D := uniform_pair_approximation.nonneg_of_invariant_approximation w h_loc_21504
    refine ⟨0, ?_, ?_, ?_⟩
    · exact (Ext.IsRat.exists_bounded_local_ideal_expansion).mono (pow_nonneg (by linarith) _)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _))
    · have h0 : w.invariant_approximation_element (fun k : σ × Fin N => J k.1) X = 0 := by
        unfold FlatUltrafilterModel.invariant_approximation_element
        rw [Finset.univ_eq_empty, sum_empty_eq_zero]
      rw [h0, dist_self]
      have h4 : 0 ≤ 4 * w.extension_set_of_finset * (ε + 1 / sc.T) := by
        have : 0 ≤ 1 / sc.T := by positivity
        have : 0 ≤ ε + 1 / sc.T := by linarith
        positivity
      exact mul_nonneg h4 (Real.sqrt_nonneg _)
    · rw [local_divisor_weight_zero w.toMaskedCoefficientBounds ν]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, sub_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _)
  set k : ℝ := (Fintype.card σ : ℝ) with hk
  have val_151 : 1 ≤ k := by
    rw [hk]
    exact_mod_cast Fintype.card_pos
  have h_loc_8439 : 0 ≤ z := by
    obtain ⟨α⟩ := hσ
    have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg tangent_size_one_of_height_axioms)) (hqz α)
  have h_le_461 : sc.T ^ 9 ≤ N := le_trans (pow_le_pow_right₀ pol_110 (by omega)) h_loc_17465
  set sM : PadicComplexValuation L → ℝ := fun p => min (valuation_weight_1 p) (g.β * sc.T) with h_arg_4635
  have h_le_6992 : ∀ p, 0 ≤ sM p := fun p => le_min (h_loc_15991 p) (by linarith)
  have h_le_2743 : ∀ p, sM p ≤ g.β * sc.T := fun p => min_le_right _ _
  have h_le_1364 : ∀ α p, s α p ≤ sM p := by
    intro α p
    refine le_min (h_mem_1607 α p) ?_
    rcases hs α p with h0 | h0
    · rw [h0]; linarith
    · exact h0.2
  let four_to_nine_index : (characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (q α)) → w.W.M.F := fun E => w.invariant_approximation_element J fun α ω => E ω α
  let tt : PadicComplexValuation L → (characteristic_locus → (∀ α, mem_of_coordinate_extension w.D (q α)) × (∀ α, h_loc_1304 α)) → w.W.M.F := fun p E =>
    exists_iterate_close_to_constant w.W (fun α ω => GaloisDescent.thr_101 w scaled_pair_sum (𝔫 p) Ω α (E ω)) fun α => (s α p).toNNReal
  let γ : PadicComplexValuation L → ℝ := fun p => ∑ α, ((S α).local_exponent_sum_sub_correction (hi α) (s α p) (p.1.P : ℕ) - g.β / (2 * sc.T))
  let ϱ : PadicComplexValuation L → ℝ := fun p => 10 * sM p * Real.sqrt (k * z)
  have hlo_102 : ∀ p : PadicComplexValuation L, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (characteristic_locus → Θ) → w.W.M.F),
      Eqv r ∧ (∀ G, siegel_uniformization_1 G → mem_polar_cone_1 (r G)) ∧ (p ∈ Ps → ∀ (E : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (q α))
        (E' : characteristic_locus → ∀ α, h_loc_1304 α) (G : characteristic_locus → Θ), siegel_uniformization_1 (exi_114 (exi_114 E E') G) →
        γ p ≤ (w.exists_alg_closed_valuation_extension p).b (four_to_nine_index E) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (tt p (exi_114 E E') ⊞₂ r G)) ∧
        isi_100 (tt p (exi_114 E E') ⊞₂ r G) ≤ ϱ p ∧ isi_100 (r G) ≤ ϱ p) := by
    intro p
    by_cases hp : p ∈ Ps
    · obtain ⟨hι, uniformizer_ne_zero_1, h_le_3732, h_loc_110, h_loc_14661, h_arg_11354, hnorm⟩ := hπ p hp
      have hA1 : (1 : ℝ) ≤ (Ideal.absNorm (𝔫 p) : ℝ) := by
        have eva_108 : Ideal.absNorm (𝔫 p) ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr eva_108
      have hrp : (1 : ℝ) ≤ (Ideal.absNorm (𝔫 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) :=
        Real.one_le_rpow hA1 (by positivity)
      have h_loc_12976 : ∀ α, sc.T ^ c₀ * (Ideal.absNorm (𝔫 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α :=
        fun α => le_trans (mul_le_mul_of_nonneg_right h_loc_1420 (by positivity)) (hnorm α)
      have h_le_7696 : ∀ α, sc.T ^ c₀ ≤ Ω α := fun α =>
        le_trans (le_mul_of_one_le_right (pow_nonneg adj_101 _) hrp) (h_loc_12976 α)
      obtain ⟨Θ, ist_101, ite_101, r, hr, hr0, hm⟩ := h_le_822 w sc g h_loc_9117 scaled_pair_sum σ h_loc_23734 S h_finite_53 hi h_arg_7052 q z tan_101 hqz h_loc_16434 J Ω
        h_loc_5753 h_le_7696 h_loc_24535 p (h_arg_14544 p hp) (π p) hι uniformizer_ne_zero_1 h_le_3732 h_loc_110 (𝔫 p) h_loc_14661 h_arg_11354 h_loc_12976 (fun α => s α p) (sM p)
        (fun α => hs α p) (fun α => h_le_1364 α p) (h_le_6992 p) (h_le_2743 p) h_loc_1304 h_le_1600
      exact ⟨Θ, ist_101, ite_101, r, hr, hr0, fun _ E E' G hG => hm (fun α ω => E ω α) (fun α ω => E' ω α) G hG⟩
    · exact ⟨PUnit, inferInstance, inferInstance, fun _ => 0, fun g' _ _ => pri_109 g',
        fun _ _ => (GaloisDescent.polar_cone_is_box_cone w.toMaskedCoefficientBounds).zero, fun h => absurd h hp⟩
  choose Θ h_loc_19442 iN r hr hr0 hm using hlo_102
  let _ : ∀ p, Fintype (Θ p) := h_loc_19442
  have _ : ∀ p, Nonempty (Θ p) := iN
  let sequence_index_bound : Fin N → characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (q α) := fun i ω α => X (α, i) ω
  let h_loc_7291 : Fin N → characteristic_locus → ∀ α, h_loc_1304 α := fun i ω α => Rx (α, i) ω
  let lie_adjoint_matrix : (∀ k : σ × Fin N, mem_of_coordinate_extension w.D (q k.1) × h_loc_1304 k.1) ≃
      (Fin N → (∀ α, mem_of_coordinate_extension w.D (q α)) × (∀ α, h_loc_1304 α)) :=
    { toFun := fun f i => (fun α => (f (α, i)).1, fun α => (f (α, i)).2)
      invFun := fun f k => ((f k.2).1 k.1, (f k.2).2 k.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUs : siegel_uniformization_1 fun ω i => (sequence_index_bound i ω, h_loc_7291 i ω) := FiniteMeasureModels.siegel_uniformization_comp_equiv hU lie_adjoint_matrix
  have h_loc_10156 := (joint_iff_marginals_and_independence (E := fun k ω => (X k ω, Rx k ω))).mp hU
  have h_loc_3096 : ∀ k, siegel_uniformization_1 (X k) := fun k => ((uniform_pair_iff (E := X k) (E' := Rx k)).1 (h_loc_10156.1 k)).1
  have h_loc_6260 : ∀ p ∈ Ps, ν.n p = (w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ fun i => tt p (exi_114 (sequence_index_bound i) (h_loc_7291 i))) := by
    intro p hp
    rw [h_loc_21403 p hp]
    congr 1
    refine GaloisDescent.sum_character_reindex w h_loc_10156.2 _ fun k => ⟨?_, ?_⟩
    · exact (GaloisDescent.polar_cone_is_box_cone w.toMaskedCoefficientBounds).smul _ _ (mem_polar_cone_of_local ((h_loc_10156.1 k).1.comp
        fun pr : mem_of_coordinate_extension w.D (q k.1) × h_loc_1304 k.1 =>
          (Ideal.Quotient.mk (𝔫 p) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) pr.1), optional_coordinate_row (Ω k.1) pr.1, pr.2)))
    · refine (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ ((bounded_parameter_set_of_loc ((h_loc_10156.1 k).1.comp
        fun pr : mem_of_coordinate_extension w.D (q k.1) × h_loc_1304 k.1 =>
          (Ideal.Quotient.mk (𝔫 p) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) pr.1), optional_coordinate_row (Ω k.1) pr.1, pr.2))).mono ?_)
      intro ω ω' e
      simp only [Function.comp, Prod.mk.injEq] at e ⊢
      rw [e.1, e.2]
      exact ⟨rfl, rfl, rfl⟩
  have h_loc_9239 : w.invariant_approximation_element (fun k : σ × Fin N => J k.1) X = prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i) := by
    refine GaloisDescent.sum_character_reindex w h_loc_10156.2 _ fun k => ⟨(J k.1).preserved_under_nonneg_shift (X k) (h_loc_3096 k), ?_⟩
    exact ((J k.1).fix (X k) (h_loc_3096 k)).mono fun ω ω' e => congrArg Prod.fst e
  have h_loc_23063 : Eqv four_to_nine_index := by
    intro g' E hE
    show g' • prime_power_fiber_scaling_finset_sum Finset.univ _ = prime_power_fiber_scaling_finset_sum Finset.univ _
    rw [smul_finset_sum_character_1]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) ((joint_iff_marginals_and_independence (E := fun α ω => E ω α)).mp hE |>.1 α)]
    rfl
  have h_ne_zero_772 : ∀ E, siegel_uniformization_1 E → mem_polar_cone_1 (four_to_nine_index E) := fun E hE =>
    (GaloisDescent.polar_cone_is_box_cone w.toMaskedCoefficientBounds).prime_power_fiber_scaling_finset_sum fun α _ =>
      (J α).preserved_under_nonneg_shift _ ((joint_iff_marginals_and_independence (E := fun α ω => E ω α)).mp hE |>.1 α)
  have hδ : (0 : ℝ) < 1 / (N * sc.T ^ 5) := by
    have : (0 : ℝ) < N * sc.T ^ 5 := mul_pos (by linarith) (pow_pos (by linarith) _)
    positivity
  have hδ1 : 1 / ((N : ℝ) * sc.T ^ 5) ≤ 1 := by
    rw [div_le_one (mul_pos (by linarith) (pow_pos (by linarith) _))]
    have : (1 : ℝ) ≤ sc.T ^ 5 := one_le_pow₀ pol_110
    nlinarith
  have prime_measure_eq_1 : 0 ≤ 2 * √sc.T * k := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)
  obtain ⟨y, hy1, hy2, h_loc_18248⟩ := equivariant_prime_family_bound w (masked_coefficient_condition_of_bounds w.toMaskedCoefficientBounds) Θ Ps four_to_nine_index h_loc_23063 h_ne_zero_772 (R := R) (D := D)
    (ε' := ε * √k) (ζ := 2 * √sc.T * k) (δ := 1 / (N * sc.T ^ 5)) hR1 hδ hδ1
    (fun E hE => h_loc_21504 (fun α ω => E ω α) hE) (fun E hE => ultrafilter_coordinate_approximation w sc scaled_pair_sum J (fun α ω => E ω α) hE) tt
    (fun p => GaloisDescent.threshold_iterate_bound w scaled_pair_sum (𝔫 p) Ω _) (fun p E hE => GaloisDescent.threshold_iterate_comparison w scaled_pair_sum (𝔫 p) Ω _ hE)
    r hr hr0 γ ϱ (fun p hp E E' G hG => (hm p hp E E' G hG).1) (fun p hp E E' G hG => (hm p hp E E' G hG).2)
    h_loc_1546 sequence_index_bound h_loc_7291 hUs ν hνs h_loc_6260
  obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := extension_set_product_bound (N := N) (R := R) (T := sc.T) (β := g.β) (G := sc.G) (k := k)
    (ε := ε) (δ := 1 / (N * sc.T ^ 5)) (extension_set_of_finset := w.extension_set_of_finset) hN1 hR1 h_loc_22210 h_ne_85 h_lt_1085 h_mem_1191 val_151 hε0 rfl
  have h_loc_4964 : ((N : ℝ) * R * sc.T) ^ 12 ≤ ((N : ℝ) * R * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ h_le_2532 h_le_3098
  have hpow2 : ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ 12 ≤
      ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ max c₀ 12 := pow_le_pow_right₀ h_le_2921 h_le_3098
  have hper : ∀ p ∈ Ps, w.log_place_weight p * ((N : ℝ) * ∑ α, ((S α).local_exponent_sum_sub_correction (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
      400 * w.extension_set_of_finset * ε * valuation_weight_1 p * Real.sqrt z)) ≤ w.log_place_weight p * (N * (γ p - ((w.extension_set_of_finset + 1) * (ε * √k) +
        1 / (N * sc.T ^ 5)) * ϱ p) - (√N * (2 * √sc.T * k + ((w.extension_set_of_finset + 1) * (ε * √k) + 1 / (N * sc.T ^ 5))) +
          32 * N ^ 2 * (1 / (N * sc.T ^ 5))) * ϱ p) := by
    intro p _
    have hwt : 0 ≤ w.log_place_weight p :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
    have hnum := large_scale_perturbation_bound (T := sc.T) (N := N) (k := k) (z := z) (ε := ε) (β := g.β)
      (ζ := 2 * √sc.T * k) (valuation_weight_1 := valuation_weight_1 p) (δ := 1 / (N * sc.T ^ 5)) (extension_set_of_finset := w.extension_set_of_finset) h_loc_22210 h_ne_85 h_lt_1085 val_151 h_loc_23734
      h_loc_8439 h_loc_16434 hε0 congruent_one_pow h_le_461 h_loc_5238 prime_measure_eq_1 le_rfl (h_loc_15991 p) rfl
    have e1 : ∑ α, ((S α).local_exponent_sum_sub_correction (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T - 400 * w.extension_set_of_finset * ε * valuation_weight_1 p * Real.sqrt z) =
        ∑ α, (S α).local_exponent_sum_sub_correction (hi α) (s α p) (p.1.P : ℕ) - k * (g.β / sc.T) -
          k * (400 * w.extension_set_of_finset * ε * valuation_weight_1 p * Real.sqrt z) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have e2 : γ p = ∑ α, (S α).local_exponent_sum_sub_correction (hi α) (s α p) (p.1.P : ℕ) - k * (g.β / (2 * sc.T)) := by
      simp only [γ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have spe_100 : ϱ p = 10 * min (valuation_weight_1 p) (g.β * sc.T) * √(k * z) := rfl
    rw [e1, e2, spe_100]
    exact mul_le_mul_of_nonneg_left (GaloisDescent.scaled_error_sum_le hnum) hwt
  have hsum := Finset.sum_le_sum hper
  refine ⟨y, hy1.mono (m1.trans h_loc_4964) (by linarith), ?_, ?_⟩
  · rw [h_loc_9239]
    exact hy2.trans number_field_polynomial_data_2
  · have h_loc_14860 : (N : ℝ) * (D - ∑ p ∈ Ps, w.log_place_weight p * ∑ α, ((S α).local_exponent_sum_sub_correction (hi α) (s α p) (p.1.P : ℕ) -
        g.β / sc.T - 400 * w.extension_set_of_finset * ε * valuation_weight_1 p * Real.sqrt z)) = N * D - ∑ p ∈ Ps, w.log_place_weight p *
          ((N : ℝ) * ∑ α, ((S α).local_exponent_sum_sub_correction (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
            400 * w.extension_set_of_finset * ε * valuation_weight_1 p * Real.sqrt z)) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [h_loc_14860]
    linarith

end com_125.Field.Quantitative_1
