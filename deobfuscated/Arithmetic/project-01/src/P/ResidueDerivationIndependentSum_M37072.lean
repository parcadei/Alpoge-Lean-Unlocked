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
        (∀ᶠ p in R.prime_scale_filter, q p _ (ζ p)) → ∀ᶠ p in R.prime_scale_filter, q p _ (S'.ζ p) :=
  ⟨{ S with
      valuation_specialization_of_integral_generator := valuation_specialization_of_integral_generator
      residue_eq_3 := residue_eq_3
      limit_value := lim
      prime_residue_compatibility_4 := h_loc_14690
      ζ := ζ
      moment_bounds_of_normalization := zeta
      stable_lift_of_fibre_and_high := fun _ _ _ k _ eva_108 ha hε => PrimeResidues_6.prime_scale_weight_estimate lim mab_100 k eva_108 ha hε
      lift := fun z hz j => by
        obtain ⟨L, y, E, size, adm, height, hat, red⟩ := S.lift z hz j
        exact ⟨L, y, E, size, adm, height, hat, PrimeResidues_6.residue_character_reduction mab_100 hat.1 red⟩ },
    rfl, rfl, rfl, fun _ h => h⟩

theorem exists_residue_data_block_normal {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {C} (hA : d.UniformBoxBounds C) {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1)
    (R : UltrafilterScale) : ∃ S : ResidueDerivationData R, S.κ = (1 - θ ^ 2) / 2 ∧ S.κ₁ = 1 - θ ∧
      ∀ᶠ p in R.prime_scale_filter, BlockNormalForm (S.ζ p) (S.valuation_specialization_of_integral_generator p.1) := by
  obtain ⟨b, C', Λ, ζ, ζ', hb, both, hκ, hκ₁⟩ := PrimeResidues_6.moment_admissibility_bound (moment_condition_of_uniform_bounds d hA) R.n h0 h1
  have hT := both.mono fun _ h => h.1
  have fil_101 := R.blo_104.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  let S : ResidueDerivationData R := {
    A := A
    d := d
    c₀ := C
    hA := hA
    lam := fun i => scale_index_1 b (R.J i)
    tendsto_lambda_at_top_1 := tendsto_nat_ceil_atTop.comp ((tendsto_log_prime_ratio_zero (by omega)).comp R.blo_104)
    scale_product_le_lambda := fil_101.mono fun i ht => (le_self_pow₀ (by linarith) (by omega)).trans pow_le_majorant
    bounded_basis_of_large_gap := by
      filter_upwards [fil_101, R.blo_104.eventually (eventually_log_pow_le_rpow_1 (b + 1) (by norm_num : (0 : ℝ) < 1 / 20))]
        with i ht le using (scale_index_le_log_pow ht).trans le
    κ := (1 - θ ^ 2) / 2
    κ₁ := 1 - θ
    quadratic_bound := by nlinarith
    valuation_specialization_of_integral_generator := fun i => exists_integral_lift_of_integer (R.J i) (Λ (R.J i))
    residue_eq_3 := fun i => frequency_weight_1 (R.J i) (Λ (R.J i))
    limit_value := hκ.comp R.index_tendsto_at_top
    prime_residue_compatibility_4 := hκ₁.comp R.index_tendsto_at_top
    ζ := fun p => ζ (R.J p.1) p.2
    moment_bounds_of_normalization := frequency_scale_bound hT
    stable_lift_of_fibre_and_high := fun _ _ _ k _ eva_108 ha hε => frequency_weight_estimate hT hκ k eva_108 ha hε
    lift := fun _ hz j => exists_common_number_field hA hb hT hκ hz j }
  have lim := PrimeResidues_6.tendsto_ratio_of_twisted_power (g := fun J => finite_spectrum_bound (weight_pairing_of_twisted_conjugacy J) (Λ J)) 2 (fun _ => sq_nonneg _) hκ
    (hT.mono fun _ h => PrimeResidues_6.finite_spectrum_bounds (weight_pairing_bounds h.fil_101).1 (weight_pairing_bounds h.fil_101).2 fun l hl => (h.mem l hl).1)
  have h_loc_14690 := PrimeResidues_6.tendsto_ratio_of_twisted_power (g := fun J => finite_set_scale (weight_pairing_of_twisted_conjugacy J) (Λ J)) 1 (fun _ => Nat.cast_nonneg _) hκ₁
    (hT.mono fun _ h => by
      simpa only [pow_one] using
        PrimeResidues_6.weighted_sum_two_sided_bound (weight_pairing_bounds h.fil_101).1 (weight_pairing_bounds h.fil_101).2 fun l hl => (h.mem l hl).1)
  have extend_valuation_transfer : ∀ᶠ p in R.prime_scale_filter, PrimeResidues_6.IndependentSumNormalForm (weight_pairing_of_twisted_conjugacy (R.J p.1)) (Λ (R.J p.1)) (scale_index_1 b (R.J p.1))
      (ζ' (R.J p.1) p.2) (ζ (R.J p.1) p.2) := by
    filter_upwards [eventually_prime_scale_bounds, R.tendsto_fst_ultrafilter.eventually (map_of_equiv_add_smul both)] with p exists_group_factorization h using h.2 p.2 exists_group_factorization.1 exists_group_factorization.2
  have small := (weight_pairing_tendsto_zero.const_mul √(2 * R.n)).comp (R.index_tendsto_at_top.comp R.tendsto_fst_ultrafilter)
  rw [mul_zero] at small
  obtain ⟨S', e, e₁, valuation_specialization_of_integral_generator, keep⟩ := residue_derivation_independent_sum S (fun i => finite_spectrum_bound (weight_pairing_of_twisted_conjugacy (R.J i)) (Λ (R.J i)))
    (fun i => finite_set_scale (weight_pairing_of_twisted_conjugacy (R.J i)) (Λ (R.J i))) (fun p => ζ' (R.J p.1) p.2) (lim.comp R.index_tendsto_at_top)
    (h_loc_14690.comp R.index_tendsto_at_top) (extend_valuation_transfer.mono fun _ h => h.moment_bounds_of_normalization) fun ε hε => by
      filter_upwards [extend_valuation_transfer, small.eventually_le_const hε] with p h le σ _ _ E a hE
      exact (h.mab_100 E a hE).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right le (by positivity)) (Nat.cast_nonneg _))
  refine ⟨S', e, e₁, ?_⟩
  rw [valuation_specialization_of_integral_generator]
  exact keep (fun p _ ξ => BlockNormalForm ξ (finite_spectrum_bound (weight_pairing_of_twisted_conjugacy (R.J p.1)) (Λ (R.J p.1)))) (extend_valuation_transfer.mono fun _ h => h.exact)

end Ari_102.Pri_101
