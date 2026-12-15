module
public import P.ExistsRelationWithNonzeroConstant_M11504
public import P.SmallRangeSequence_M63347
public import P.NormalizedMomentSumBound_M22662
public import P.SiegelFamilyUniformBound_M38226
public import P.FinitePolynomialSystemEstimate_M61676
import P.ExistsCommonNumberField_M36861
import P.WeightIntegralEqDoubleSum_M95714
import P.AbsEntryListProdLe_M06879

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open number_field_zeta_condition number_field_zeta_condition.scale_lift_block_sum_laws

theorem residue_derivation_independent_sum {R : UltrafilterScale} (S : ResidueDerivationData R) (valuation_specialization_of_integral_generator residue_eq_3 : ℕ → ℝ)
    (ζ : ∀ p : ℕ × Nat.Primes, IndependentSum (p := p.2) (S.A.res p.2) R.n)
    (lim : Tendsto (fun i => valuation_specialization_of_integral_generator i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (h_loc_14690 : Tendsto (fun i => residue_eq_3 i / S.lam i) (R.U : Filter ℕ) (𝓝 S.κ₁))
    (zeta : ∀ᶠ p in R.prime_scale_filter, IndependentSumAdditivity (ζ p) (valuation_specialization_of_integral_generator p.1) (residue_eq_3 p.1) (S.lam p.1))
    (mab_100 : ∀ ε > 0, ∀ᶠ p in R.prime_scale_filter, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), siegel_uniformization_1 (fun ω α => E α ω) →
      dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1) :
    ∃ S' : ResidueDerivationData R, S'.κ = S.κ ∧ S'.κ₁ = S.κ₁ ∧ S'.valuation_specialization_of_integral_generator = valuation_specialization_of_integral_generator ∧
      ∀ q : ∀ p : ℕ × Nat.Primes, ∀ W : PrimeLocalAnalysis.prime_measure_space_2 p.2, IndependentSum (p := p.2) W R.n → Prop,
        (∀ᶠ p in R.prime_scale_filter, q p _ (ζ p)) → ∀ᶠ p in R.prime_scale_filter, q p _ (S'.ζ p) := by
  refine ⟨{ S with
      valuation_specialization_of_integral_generator := valuation_specialization_of_integral_generator, residue_eq_3 := residue_eq_3, limit_value := lim, prime_residue_compatibility_4 := h_loc_14690, ζ := ζ, moment_bounds_of_normalization := zeta,
      stable_lift_of_fibre_and_high := fun α γ a k ε eva_108 ha hε => PrimeResidues_6.prime_scale_weight_estimate lim mab_100 k eva_108 ha hε,
      lift := fun z hz j => ?_ }, rfl, rfl, rfl, fun q h => h⟩
  obtain ⟨L, y, E, hL, hy, hD, hE, red⟩ := S.lift z hz j
  exact ⟨L, y, E, hL, hy, hD, hE, PrimeResidues_6.residue_character_reduction mab_100 hE.1 red⟩

theorem exists_residue_data_block_normal {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {C} (hA : d.UniformBoxBounds C) {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1)
    (R : UltrafilterScale) : ∃ S : ResidueDerivationData R, S.κ = (1 - θ ^ 2) / 2 ∧ S.κ₁ = 1 - θ ∧
      ∀ᶠ p in R.prime_scale_filter, BlockNormalForm (S.ζ p) (S.valuation_specialization_of_integral_generator p.1) := by
  obtain ⟨b, C', Λ, ζ, ζ', hb, hT, hκ, hκ₁⟩ := PrimeResidues_6.moment_admissibility_bound (moment_condition_of_uniform_bounds d hA) R.n h0 h1
  have h_le_664 : Tendsto R.J (R.U : Filter ℕ) atTop := R.blo_104.mono_left R.hU
  have fil_101 : ∀ᶠ i in atTop, 3 ≤ Real.log (R.J i) := R.blo_104.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  have hT₁ := hT.mono fun _ h => h.1
  let S : ResidueDerivationData R :=
    { A := A, d := d, c₀ := C, hA := hA, lam := fun i => scale_index_1 b (R.J i)
      tendsto_lambda_at_top_1 := tendsto_nat_ceil_atTop.comp ((tendsto_log_prime_ratio_zero (by omega)).comp R.blo_104)
      scale_product_le_lambda := fil_101.mono fun i h => (le_self_pow₀ (by linarith) (by omega)).trans pow_le_majorant
      bounded_basis_of_large_gap := by
        filter_upwards [fil_101, R.blo_104.eventually (eventually_log_pow_le_rpow_1 (b + 1) (s := 1 / 20) (by norm_num))]
          with i h h'
        exact (scale_index_le_log_pow h).trans h'
      κ := (1 - θ ^ 2) / 2, κ₁ := 1 - θ, quadratic_bound := by nlinarith
      valuation_specialization_of_integral_generator := fun i => exists_integral_lift_of_integer (R.J i) (Λ (R.J i)), residue_eq_3 := fun i => frequency_weight_1 (R.J i) (Λ (R.J i))
      limit_value := hκ.comp h_le_664, prime_residue_compatibility_4 := hκ₁.comp h_le_664
      ζ := fun p => ζ (R.J p.1) p.2
      moment_bounds_of_normalization := frequency_scale_bound hT₁
      stable_lift_of_fibre_and_high := fun α γ a k ε eva_108 ha hε => frequency_weight_estimate hT₁ hκ k eva_108 ha hε
      lift := fun z hz j => exists_common_number_field hA hb hT₁ hκ hz j }
  have extend_valuation_transfer : ∀ᶠ p in R.prime_scale_filter, PrimeResidues_6.IndependentSumNormalForm (scale_lift_block_sum_laws.weight_pairing_of_twisted_conjugacy (R.J p.1)) (Λ (R.J p.1)) (scale_index_1 b (R.J p.1))
      (ζ' (R.J p.1) p.2) (ζ (R.J p.1) p.2) := by
    filter_upwards [R.tendsto_fst_ultrafilter.eventually (map_of_equiv_add_smul (R := R) hT), eventually_prime_scale_bounds (R := R)] with p h hw
    exact h.2 p.2 hw.1 hw.2
  have absolute_value_extension_estimate : ∀ᶠ J in atTop, 0 < scale_lift_block_sum_laws.weight_pairing_of_twisted_conjugacy J ∧ scale_lift_block_sum_laws.weight_pairing_of_twisted_conjugacy J < 1 / 4 ∧ ∀ l ∈ Λ J, 0 < l :=
    hT₁.mono fun J h => ⟨(weight_pairing_bounds h.fil_101).1, (weight_pairing_bounds h.fil_101).2, fun l hl => (h.mem l hl).1⟩
  have lim : Tendsto (fun i => finite_spectrum_bound (scale_lift_block_sum_laws.weight_pairing_of_twisted_conjugacy (R.J i)) (Λ (R.J i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 S.κ) := by
    refine (PrimeResidues_6.tendsto_ratio_of_twisted_power (f := fun J => exists_integral_lift_of_integer J (Λ J)) (l := fun J => (scale_index_1 b J : ℝ) ^ 2)
      (g := fun J => finite_spectrum_bound (scale_lift_block_sum_laws.weight_pairing_of_twisted_conjugacy J) (Λ J)) 2 (fun _ => by positivity) hκ ?_).comp h_le_664
    exact absolute_value_extension_estimate.mono fun J h => PrimeResidues_6.finite_spectrum_bounds h.1 h.2.1 h.2.2
  have h_loc_14690 : Tendsto (fun i => finite_set_scale (scale_lift_block_sum_laws.weight_pairing_of_twisted_conjugacy (R.J i)) (Λ (R.J i)) / (S.lam i : ℝ)) (R.U : Filter ℕ)
      (𝓝 S.κ₁) := by
    refine (PrimeResidues_6.tendsto_ratio_of_twisted_power (f := fun J => frequency_weight_1 J (Λ J)) (l := fun J => (scale_index_1 b J : ℝ))
      (g := fun J => finite_set_scale (scale_lift_block_sum_laws.weight_pairing_of_twisted_conjugacy J) (Λ J)) 1 (fun _ => by positivity) hκ₁ ?_).comp h_le_664
    refine absolute_value_extension_estimate.mono fun J h => ?_
    obtain ⟨lo, hi⟩ := PrimeResidues_6.weighted_sum_two_sided_bound h.1 h.2.1 h.2.2
    exact ⟨lo, by rwa [pow_one]⟩
  have mab_100 : ∀ ε > 0, ∀ᶠ p in R.prime_scale_filter, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), siegel_uniformization_1 (fun ω α => E α ω) →
      dist (ζ' (R.J p.1) p.2 E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1 := by
    intro ε hε
    have small : ∀ᶠ J in atTop, √(2 * R.n) * scale_lift_block_sum_laws.weight_pairing_of_twisted_conjugacy J ≤ ε :=
      ((weight_pairing_tendsto_zero.const_mul _).eventually (gt_mem_nhds (by rwa [mul_zero]))).mono fun _ h => h.le
    filter_upwards [extend_valuation_transfer, R.tendsto_fst_ultrafilter.eventually (map_of_equiv_add_smul (R := R) small)] with p h hs σ _ _ E a hE
    refine (h.mab_100 E a hE).trans ?_
    rw [NNReal.coe_natCast]
    gcongr
  obtain ⟨S', e, e₁, hkp, hq⟩ := residue_derivation_independent_sum S _ _ (fun p => ζ' (R.J p.1) p.2) lim h_loc_14690
    (extend_valuation_transfer.mono fun _ h => h.moment_bounds_of_normalization) mab_100
  refine ⟨S', e, e₁, ?_⟩
  rw [hkp]
  exact hq (fun p _ c => BlockNormalForm c (finite_spectrum_bound (scale_lift_block_sum_laws.weight_pairing_of_twisted_conjugacy (R.J p.1)) (Λ (R.J p.1)))) (extend_valuation_transfer.mono fun _ h => h.exact)

end Ari_102.Pri_101
