module
public import P.ResidueFamilyCompatibility_M83297
public import P.BoundedFamilyComparison_M02106

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {scaled_pair_sum : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → ValuativeRankOneBounds g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.InvariantPairApproximation sc scaled_pair_sum (q α) (S α).concatenate_intervals}
  {p : PadicComplexValuation L} {s : σ → ℝ} {cS : ℕ}

theorem galois_approximation_scale_bound (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) {z : ℝ} (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (Y' : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (ST.D α * ST.h ^ 2)) (hY' : ∀ α, siegel_uniformization_1 (Y' α))
    (W : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (ST.h * ST.D α)) (B : FilteredNilpotentGenerators) (hB : B.Is W) :
    -(∑ α, s α * weight_family_integral sc.n (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) +
        Fintype.card σ * s₀ * (400 * ST.ultrascale.e * sc.T ^ 2)) ≤
      matrix_family_bilinear_form (w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal) Y') (B.exi_106 w.W) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hs0 : ∀ α, 0 ≤ s α := fun α => (hs α).elim (fun h => h.ge)
    (fun h => le_trans (div_nonneg g.beta_condition.le (by linarith)) h.1)
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hc : w.extension_set_of_finset ≤ ST.ultrascale.T := by
    have hlo_156 : w.extension_set_of_finset ^ 10 ≤ sc.T ^ 3 := ST.cubed_scale_parameters.2.2.2.2 ▸ ST.galois_measure_condition_3.2.2.2
    rw [ST.doubled_scale_spec.2.2.2.2]
    by_contra hlt
    push_neg at hlt
    have h_loc_20011 : (0 : ℝ) ≤ 2 * sc.T := by linarith
    have hlt' : (2 * sc.T) ^ 10 < w.extension_set_of_finset ^ 10 := pow_lt_pow_left₀ hlt h_loc_20011 (by norm_num)
    have h1 : sc.T ^ 3 ≤ sc.T ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : sc.T ^ 10 ≤ (2 * sc.T) ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
    linarith
  have hk : Setoid.ker W = B.exists_complex_lattice_realization := hB
  have htop : B.top w.W = witt_lift_matrix_condition w.W W := by
    rw [FilteredNilpotentGenerators.top, witt_lift_matrix_condition, hk]
  have pol_110 : (1 : ℝ) ≤ sc.T ^ 3 * sc.T ^ 41 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
  have hfac : ∀ α, (Fintype.card w.D : ℝ) * Real.log ((ST.h : ℝ) * ST.D α) ≤ sc.T := by
    intro α
    have hpos : (0 : ℝ) < (ST.h : ℝ) * ST.D α := by
      have h1 : (0 : ℝ) < ST.h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ST.h)
      have h2 : (0 : ℝ) < ST.D α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.D α))
      positivity
    have hle : (ST.h : ℝ) * ST.D α ≤ q α :=
      calc (ST.h : ℝ) * ST.D α = (ST.h * ST.D α) * 1 := by ring
        _ ≤ (ST.h * ST.D α) * (sc.T ^ 3 * sc.T ^ 41) := by gcongr
        _ = sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.scale_mul_degree_le α
    have exh_100 := Real.log_le_log hpos hle
    have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_left exh_100 hd).trans ((hq α).trans hz)
  have hcard : Real.log (Fintype.card (∀ α, mem_of_coordinate_extension w.D (ST.h * ST.D α))) ≤ Fintype.card σ * sc.T := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_prod, Nat.cast_pow, Nat.cast_mul]
    rw [Real.log_prod]
    · calc ∑ α, Real.log (((ST.h : ℝ) * ST.D α) ^ Fintype.card w.D)
            = ∑ α, (Fintype.card w.D : ℝ) * Real.log ((ST.h : ℝ) * ST.D α) := by
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [Real.log_pow]
        _ ≤ ∑ _α : σ, sc.T := Finset.sum_le_sum fun α _ => hfac α
        _ = Fintype.card σ * sc.T := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · intro α _
      exact pow_ne_zero _ (mul_ne_zero (by exact_mod_cast NeZero.ne ST.h) (by exact_mod_cast NeZero.ne (ST.D α)))
  have h_ne_57 : isi_100 (B.top w.W) ^ 2 ≤ ST.ultrascale.T ^ 2 := by
    rw [htop, local_value_sq_eq hB.exists_column_choice_for_det_product, ST.doubled_scale_spec.2.2.2.2]
    calc _ ≤ Real.log (Fintype.card (∀ α, mem_of_coordinate_extension w.D (ST.h * ST.D α))) := entropy_le_log_card_of_loc hB.exists_column_choice_for_det_product
      _ ≤ Fintype.card σ * sc.T := hcard
      _ ≤ sc.T * sc.T := by gcongr
      _ ≤ (2 * sc.T) ^ 2 := by nlinarith
  have key := w.siegel_filtered_generator_bound ST.local_section_transform hc hs' Y' hY' B h_ne_57
  have hsum : ∑ α, (((s α).toNNReal : ℝ≥0) : ℝ) * weight_family_integral ST.ultrascale.n
        (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) =
      ∑ α, s α * weight_family_integral sc.n (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Real.coe_toNNReal _ (hs0 α), ST.doubled_scale_spec.2.1]
  have finite_prime_condition_of_max_valuation_diff : (Fintype.card σ : ℝ) * s₀ * (100 * ST.ultrascale.e * ST.ultrascale.T ^ 2) =
      Fintype.card σ * s₀ * (400 * ST.ultrascale.e * sc.T ^ 2) := by
    rw [ST.doubled_scale_spec.2.2.2.2]; ring
  rw [hsum, finite_prime_condition_of_max_valuation_diff] at key
  linarith

end com_125.Field.Quantitative_1
