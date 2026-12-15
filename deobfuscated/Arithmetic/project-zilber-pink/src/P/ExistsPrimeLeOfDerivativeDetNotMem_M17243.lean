module
public import P.ExtendCoordinateFamily_M91243
public import P.RelativeDifferentialPointData_M26888
public import P.GaloisNumberFieldCondition_M71675
public import P.ExistsCoordinateFamily_M91323
public import P.UltrascaleSqrtBound_M18490
public import P.InvariantSiegelFamilyComparison_M07382
public import P.DistSumLeSumDist_M63940
public import P.ResidueCoordinatesCongr_M46353
public import P.UniformCoordinateSelection_M73495
public import P.UniformPairOfNe_M85602
public import P.LogOneAddLeSq_M59935
public import P.DistFixedTripotentLe_M14136
public import P.GaloisFamilySizeEstimate_M20245
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.NonnegOfInvariantApproximation_M68529
public import P.ExistsCommonExceptionalInteger_M61145
public import P.EventFunctionalMono_M01722
public import P.ExistsUniformValuationBoundOfIsAlgebra_M38995
public import P.ExistsUniformTraceBound_M17797

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldWeight

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c c' : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
  {N : ℕ} [NeZero N] {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)]

def mono (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100) (h : c' ≤ c) (h_mem_2083 : 1 ≤ g.β * sc.T) :
    NumberFieldScaleData w sc g c' σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100 :=
  { integer_index_set with
    uniform_power_bounds := fun γ => ⟨by
        have h1 : (g.β * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_mem_2083 h
        have h2 := (integer_index_set.uniform_power_bounds γ).1
        rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
        · exact (mul_le_mul_of_nonneg_left h1 hY).trans h2
        · nlinarith [Nat.cast_nonneg (α := ℝ) (Alg_100 γ), pow_nonneg (zero_le_one.trans h_mem_2083) c'], (integer_index_set.uniform_power_bounds γ).2⟩
    index_bounds := ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.hundred_le_thirtieth_power]) h)
        (Nat.cast_nonneg _)).trans integer_index_set.index_bounds.1, integer_index_set.index_bounds.2⟩ }

def extend_paired_ultrafilter_data (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100) (h : c' ≤ c) (h_mem_2083 : 1 ≤ g.β * sc.T)
    {F : Finset (𝓞 L)} (scalar_extension_condition_1 : PairedUltrafilterData (mono integer_index_set h h_mem_2083) F) : PairedUltrafilterData integer_index_set F :=
  { scalar_extension_condition_1 with }

theorem gauss_valuation_smul (W : NormalizedMeasureAction L) (g : residue_coordinate_space) (y : W.M.F) : isi_100 (g • y) = isi_100 y := by
  have h := NormalizedMeasureAction.pairing_permutation_invariant (A := W) g y y
  rw [MetricCone.pairing_self_eq_norm_sq, MetricCone.pairing_self_eq_norm_sq, ← NormalizedMeasureAction.smul_eq_left_mul_matrix] at h
  exact (pow_left_inj₀ (MetricCone.matrix_norm_nonneg _) (MetricCone.matrix_norm_nonneg _) two_ne_zero).1 h

theorem galois_interval_comparison_bound {g : FiniteSetWithZeroAndFinset} {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {x y : ν} {τ : L ≃ₐ[ℚ] L}
    {lo hi hi' : ℝ} (h : galois_interval_comparison (g := g) a x y τ lo hi) (hh : hi ≤ hi') : galois_interval_comparison (g := g) a x y τ lo hi' := by
  obtain ⟨A, B, h1, h2, h3, h4, hD⟩ := h
  exact ⟨A, B, h1, h2, h3, h4, fun i => ⟨(hD i).1, (hD i).2.1, (hD i).2.2.1, fun eva_108 =>
    ⟨((hD i).2.2.2 eva_108).1, ((hD i).2.2.2 eva_108).2.trans hh⟩⟩⟩

end NumberFieldWeight

set_option maxHeartbeats 800000 in
theorem exists_prime_le_of_derivative_det_not_mem (hH : galois_field_measure_condition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (uniform_polynomial_criterion_bind : ℝ) (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind), uniform_polynomial_criterion_bind ≤ (sc.T ^ 5)⁻¹ →
      K.galois_profile_condition Alg_100 a → (Fintype.card ν : ℝ) ≤ measure_eq_2 ^ 4 →
    ∀ X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ), siegel_uniformization_1 (fun o γ => X γ o) → isi_100 (Λ.field_range_le_of_ratios_generate X) ^ 2 ≤ measure_eq_2 ^ 6 →
    ∀ (x y : ν) (lo hi lam : ℝ), x ≠ y → σ ≠ 1 → measure_eq_2 ^ 39 ≤ g.β → galois_interval_comparison (g := g) a x y σ lo hi → g.β ≤ lo →
      hi ≤ lam → 0 ≤ lam → K.RelativeDifferentialPointData (Alg_100 y) → (Alg_100 y : ℝ) * K.Γ ≤ Alg_100 x → (Fintype.card w.D : ℝ) * Real.log (Alg_100 x) ≤ measure_eq_2 →
    ∀ (pos : κ → ν), Function.Injective pos → ∀ α₀ : κ, pos α₀ = x → y ∉ Set.range pos →
    ∀ s : κ → ℝ≥0, (∀ α, (s α : ℝ) ≤ g.β * measure_eq_2) →
      (w.exists_alg_closed_valuation_extension p).b (Λ.field_range_le_of_ratios_generate X) (valuation_extension_point w p X pos s) ≤
        (w.exists_alg_closed_valuation_extension p).b (Λ.field_range_le_of_ratios_generate X) (valuation_extension_point w p X (Function.update pos α₀ y) s) +
          16 * Real.log (g.β * measure_eq_2 ^ 61) * lam + g.β * measure_eq_2 ^ (-50 : ℤ) := by

  obtain ⟨cs, hcs⟩ := galois_family_size_estimate hH
  refine ⟨max 1000 cs, le_max_left _ _, ?_⟩
  intro c hc cF hcF w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ h_le_5231 hK hν X hX hΦ x y lo hi lam hxy hσ hβ h_mem_533
    hlo hhi homogeneous_pred h_le_8100 hQ h_loc_2990 pos hpos α₀ hα₀ hy s hs
  classical
  have h_le_4651 : 1000 ≤ c := le_trans (le_max_left _ _) hc
  have h_le_5278 : cs ≤ c := le_trans (le_max_right _ _) hc
  have log_terms_le_fractional_powers := K.log_terms_le_fractional_powers
  have h_loc_13560 := K.hundred_le_parameter
  have h_loc_25060 : (1 : ℝ) ≤ measure_eq_2 := by linarith
  have h_loc_10516 := K.T_eq
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_loc_22088 : sc.T ^ c ≤ g.β := log_terms_le_fractional_powers.1.2.2.2.1
  have h_loc_15369 : g.β⁻¹ ≤ sc.τ := log_terms_le_fractional_powers.1.1.2
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_loc_8098 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_loc_20584 : ∀ γ, siegel_uniformization_1 (X γ) := (joint_iff_marginals_and_independence.1 hX).1
  have hXY : siegel_uniformization_1 (exi_114 (X x) (X y)) := FiniteFieldMeasure.uniform_pair_of_ne X hX hxy
  have exists_normalized_moment_derivative : 1 ≤ Fintype.card w.D := by
    haveI : Nonempty w.D := (w.is_transcendence_basis_sum_elim 1).index_nonempty
    exact Fintype.card_pos
  have hP2 : 2 ≤ place_index p := p.1.P.2.two_le
  have hP1 : (1 : ℝ) ≤ place_index p := by exact_mod_cast (by omega : 1 ≤ place_index p)
  have h_loc_13041 : (place_index p : ℝ) ^ Fintype.card w.D ≤ measure_eq_2 := K.sum_compl_coordinates_pow_nonneg
  have h_le_7061 : (place_index p : ℝ) ≤ measure_eq_2 := (le_self_pow₀ hP1 (by omega)).trans h_loc_13041
  have h_loc_24193 : (Fintype.card w.D : ℝ) ≤ measure_eq_2 := by
    have h1 : (Fintype.card w.D : ℝ) ≤ 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self.le
    have h2 : (2 : ℝ) ^ Fintype.card w.D ≤ (place_index p : ℝ) ^ Fintype.card w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
    linarith
  have h_le_6858 : (g.β * measure_eq_2) ^ 3 ≤ (K.Γ : ℝ) := K.scaled_beta_cube_le_gamma
  obtain ⟨h_loc_21860, h_arg_10962, -, h_arg_11796⟩ := h_le_8100
  have h_loc_18203 : (K.Γ : ℝ) ^ 2 ≤ Alg_100 y := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h_loc_21860) h_arg_10962
  have h_le_8560 : g.β ≤ K.Γ := by
    have h1 : g.β ≤ g.β * measure_eq_2 := le_mul_of_one_le_right (by linarith) h_loc_25060
    have h2 : g.β * measure_eq_2 ≤ (g.β * measure_eq_2) ^ 3 := le_self_pow₀ (by nlinarith) (by norm_num)
    linarith
  have h_le_296 : (1 : ℝ) ≤ K.Γ := h_le_1699.trans h_le_8560
  have h_loc_4637 : (K.Γ : ℝ) ≤ (K.Γ : ℝ) ^ 2 := le_self_pow₀ h_le_296 (by norm_num)
  have h_le_2928 : Real.log g.β ≤ sc.T := by
    have hy1 : (1 : ℝ) ≤ Alg_100 y := by linarith
    have h1 : Real.log g.β ≤ Real.log (Alg_100 y) := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (Alg_100 y) ≤ (Fintype.card w.D : ℝ) * Real.log (Alg_100 y) :=
      le_mul_of_one_le_left (Real.log_nonneg hy1) (by exact_mod_cast exists_normalized_moment_derivative)
    have h3 : measure_eq_2 ≤ sc.T := by rw [h_loc_10516]; exact le_self_pow₀ h_loc_25060 (by norm_num)
    linarith
  have one_sub_commutes_ad : (Alg_100 y : ℝ) * sc.T ^ c ≤ Alg_100 x := by
    have : (Alg_100 y : ℝ) * sc.T ^ c ≤ Alg_100 y * K.Γ := mul_le_mul_of_nonneg_left (h_loc_22088.trans h_le_8560) (Nat.cast_nonneg _)
    linarith
  have h_loc_15097 : place_index p ∣ Alg_100 y := by
    obtain ⟨k, hk⟩ := K.exists_place_index_pow
    have matrix_comparison_of_local_data : k ≠ 0 := by
      rintro rfl
      have h1 : (K.Γ : ℝ) = 1 := by rw [hk]; simp
      have h2 : (100 : ℝ) ≤ g.β * measure_eq_2 := by nlinarith
      have h3 := pow_le_pow_left₀ (by norm_num) h2 3
      norm_num at h3
      linarith
    exact ((dvd_pow_self _ matrix_comparison_of_local_data).trans (hk ▸ dvd_pow_self _ two_ne_zero)).trans h_arg_10962
  have h_loc_14421 : g.β ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ pol_110)
  obtain ⟨integer_index_set, h_loc_22387⟩ := NumberFieldDistribution_2.exists_coordinate_family K hcF (by omega) hK (by linarith) hX hxy one_sub_commutes_ad σ le_rfl h_loc_14421
    (NumberFieldDistribution_2.galois_interval_comparison_left h_mem_533) (NumberFieldDistribution_2.galois_interval_bound h_mem_533 pol_110 hlo le_rfl (Or.inr rfl)) (NumberFieldDistribution_2.galois_interval_comparison_right h_mem_533)
  have h_loc_15305 := h_loc_22387
  obtain ⟨h_mem_2110, h_arg_6958, h_loc_17227, -, -, hSU, -, -⟩ := h_loc_15305
  let scalar_extension_condition_1 : PairedUltrafilterData integer_index_set ∅ := NumberFieldWeight.extend_paired_ultrafilter_data integer_index_set h_le_5278 h_loc_8098
    (hcs w sc g (FlatUltrafilterModel.ball_scale_condition.mono w h_le_5278 log_terms_le_fractional_powers) _ Unit _ _ _ _ (NumberFieldWeight.mono integer_index_set h_le_5278 h_loc_8098) ∅ (by simp)).some
  choose G continuous_matrix_eq differential_eq lift_compatibility_1 using fun u : ℤ => AdelicIntegration_4.exists_uniform_pair_shift w X hX hxy u
  let sh : ℤ → characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 x) := fun u => w.galois_translate 1 (X x) (fun o => (u : 𝓞 L) * w.conjugate_integer_family 1 (X y) o)
  let h_loc_6265 : ℤ → ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ) := fun u => Function.update X x (sh u)
  have hGX : ∀ u γ, prime_power_lift_condition_reindex (G u) (X γ) = h_loc_6265 u γ := by
    intro u γ
    by_cases h : γ = x
    · cases h; simp [h_loc_6265, sh, continuous_matrix_eq u]
    · simp [h_loc_6265, Function.update_of_ne h, (lift_compatibility_1 u γ h).1]
  have hxs : ∀ u, G u • Λ.field_range_le_of_ratios_generate X = Λ.field_range_le_of_ratios_generate (h_loc_6265 u) := fun u => AdelicIntegration_4.invariant_siegel_family_comparison_2 Λ X (h_loc_6265 u) h_loc_20584 (G u) (hGX u)
  let xs : ℕ → w.W.M.F := fun u => Λ.field_range_le_of_ratios_generate (h_loc_6265 u)
  have h_loc_22581 : isi_100 (Λ.field_range_le_of_ratios_generate X) ≤ measure_eq_2 ^ 3 := by
    have abv_100 : isi_100 (Λ.field_range_le_of_ratios_generate X) ^ 2 ≤ (measure_eq_2 ^ 3) ^ 2 := by rw [← pow_mul]; exact hΦ
    exact (pow_le_pow_iff_left₀ (MetricCone.matrix_norm_nonneg _) (by positivity) two_ne_zero).1 abv_100
  have hxn : ∀ u, isi_100 (xs u) ≤ measure_eq_2 ^ 3 := fun u => by
    show isi_100 (Λ.field_range_le_of_ratios_generate (h_loc_6265 u)) ≤ _
    rw [← hxs u, NumberFieldWeight.gauss_valuation_smul]; exact h_loc_22581
  have hunif : ∀ u, siegel_uniformization_1 (sh u) := fun u => by show siegel_uniformization_1 (w.galois_translate 1 (X x) _); rw [← continuous_matrix_eq u]; exact (h_loc_20584 x).prime_power_lift_condition_reindex _
  have h_loc_5363 : ∀ u : ℕ, integer_index_set.τ • ((u : ℤ) : 𝓞 L) = ((u : ℤ) : 𝓞 L) := fun u =>
    map_intCast (MulSemiringAction.toRingHom _ (𝓞 L) integer_index_set.τ) (u : ℤ)
  have hlo_133 : ∀ u : ℕ, (u : ℝ) ≤ 8 * place_index p * g.β * sc.T ^ 2 →
      dist (((scalar_extension_condition_1.k : ℝ≥0))⁻¹ • (scalar_extension_condition_1.D.exi_107.exi_113 (((u : 𝓞 L) : L), 1)).exists_maximal_ideal_of_valuation) (integer_index_set.fin_100.toNNReal • xs u) ≤
        g.β / sc.T ^ 9 := by
    intro u hu
    have hoff : ∀ v, integer_index_set.τ • ((u : ℤ) : 𝓞 L) ≠ ((scalar_extension_condition_1.cN v : ℤ) : 𝓞 L) := by
      intro v; rw [h_loc_5363]; intro h
      have h1 := (scalar_extension_condition_1.place_bounds v).2
      have h' : (u : ℤ) = scalar_extension_condition_1.cN v := by exact_mod_cast h
      omega
    have hh : Real.log (1 + NumberField.house ((((u : ℤ) : 𝓞 L)) : L)) ≤ sc.T ^ 2 := by
      have e : ((((u : ℤ) : 𝓞 L)) : L) = ((u : ℤ) : L) := by simp
      rw [e, NumberField.house_intCast]
      simpa using RealLogBounds.log_one_add_le_sq_3 h_loc_13560 h_loc_10516 h_le_1699 h_le_2928 hP1 h_le_7061 (Nat.cast_nonneg u) hu
    have hpr : thi_100 (fun o => w.conjugate_integer_family 1 (sh u) o ≠ integer_index_set.V none o + ((u : ℤ) : 𝓞 L) * integer_index_set.V (some (.inr integer_index_set.j)) o) ≤
        sc.τ / 4 := by
      have e : (fun o => w.conjugate_integer_family 1 (sh u) o ≠ integer_index_set.V none o + ((u : ℤ) : 𝓞 L) * integer_index_set.V (some (.inr integer_index_set.j)) o) =
          (fun o => w.conjugate_integer_family 1 (sh u) o ≠ w.conjugate_integer_family 1 (X x) o + ((u : ℤ) : 𝓞 L) * w.conjugate_integer_family 1 (X y) o) := by
        have h_loc_14334 : integer_index_set.V none = w.conjugate_integer_family 1 (X x) := by rw [← h_loc_17227]; rfl
        have h_loc_8410 : integer_index_set.V (some (.inr integer_index_set.j)) = w.conjugate_integer_family 1 (X y) := by rw [← hSU]; rfl
        rw [h_loc_14334, h_loc_8410]
      rw [e]
      refine (AdelicIntegration_4.conjugate_integer_matrix_product w hXY (u : ℤ)).trans ?_
      have := (RealLogBounds.log_parameter_bound h_loc_13560 h_loc_10516 h_le_4651 h_loc_22088 h_loc_15369 (by positivity) h_loc_24193 hP1 h_le_7061 (Nat.cast_nonneg u) hu h_le_6858
        (Nat.cast_nonneg _) hQ).1
      simpa using this
    have h := scalar_extension_condition_1.fixed_point_eq ((u : ℤ) : 𝓞 L) hoff hh (w.conjugate_integer_family 1 (sh u)) ((hunif u).1.comp (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1))) hpr (xs u)
      (NumberFieldDistribution_2.exists_coordinate_extension K hK hX h_loc_22387 Λ (sh u) (hunif u))
    have e2 : (((integer_index_set.τ • ((u : ℤ) : 𝓞 L) : 𝓞 L)) : L) = ((u : 𝓞 L) : L) := by rw [h_loc_5363]; simp
    rw [e2] at h
    exact h
  have hN1 : 1 ≤ place_index p ^ Fintype.card w.D := Nat.one_le_pow _ _ (by omega)
  have hrange : ∀ f : characteristic_locus → prime_field_alg_closure p.1.P, (∀ o, f o ∈ Set.range p.1.ι) →
      (Set.range f).ncard ≤ place_index p ^ Fintype.card w.D := AdelicIntegration_4.ncard_range_le_place_index_pow w p
  have h_le_5243 : Real.log ((place_index p ^ Fintype.card w.D : ℕ) : ℝ) ≤ measure_eq_2 := by
    have h1 : Real.log ((place_index p ^ Fintype.card w.D : ℕ) : ℝ) ≤ Real.log measure_eq_2 :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < place_index p ^ Fintype.card w.D)) (by push_cast; exact h_loc_13041)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < measure_eq_2 by linarith)
    linarith
  set z := exists_iterate_close_to_constant w.W (fun α => residue_coordinates p (X (pos α))) s with h_arg_4264
  have h_loc_3506 : satisfies_masked_bounds w.toMaskedCoefficientBounds z := PrimeIdealMeasure.uniform_coordinate_selection w p X hX pos hpos s
  have hme_111 : isi_100 z ≤ g.β * measure_eq_2 ^ 3 := by
    have h := ArithmeticMeasure_13.norm_iterate_le_sum (h := w.toMaskedCoefficientBounds) (fun α => residue_coordinates p (X (pos α)))
      (fun α => (h_loc_20584 _).1.comp (fun v => p.1.ι (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) v))) hN1 (fun α => hrange _ fun o => ⟨_, rfl⟩) s
    have hsq : Real.sqrt (Real.log ((place_index p ^ Fintype.card w.D : ℕ) : ℝ)) ≤ measure_eq_2 := by
      have h1 : Real.log ((place_index p ^ Fintype.card w.D : ℕ) : ℝ) ≤ measure_eq_2 ^ 2 := h_le_5243.trans (by nlinarith)
      calc Real.sqrt _ ≤ Real.sqrt (measure_eq_2 ^ 2) := Real.sqrt_le_sqrt h1
        _ = measure_eq_2 := Real.sqrt_sq (by linarith)
    have hsum : ∑ α, (s α : ℝ) * Real.sqrt (Real.log ((place_index p ^ Fintype.card w.D : ℕ) : ℝ)) ≤
        ∑ _α : κ, g.β * measure_eq_2 * measure_eq_2 :=
      Finset.sum_le_sum fun α _ => mul_le_mul (hs α) hsq (Real.sqrt_nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hκ : (Fintype.card κ : ℝ) ≤ measure_eq_2 := K.card
    calc isi_100 z ≤ _ := h
      _ ≤ _ := hsum
      _ ≤ measure_eq_2 * (g.β * measure_eq_2 * measure_eq_2) := mul_le_mul_of_nonneg_right hκ (by positivity)
      _ = g.β * measure_eq_2 ^ 3 := by ring
  obtain ⟨u₀, u₁, h_arg_7374, h_arg_536, h_mem_1062, hu₁, h_loc_16055⟩ :=
    FieldVolume.finite_ball_family_estimate integer_index_set scalar_extension_condition_1 log_terms_le_fractional_powers h_le_4651 measure_eq_2 h_loc_10516 h_loc_13560 hβ h_le_2928 p h_le_7061 h_arg_6958 z h_loc_3506 hme_111 xs hlo_133 hxn
  have h_loc_5657 : ∀ (γ : residue_coordinate_space) (u t : w.W.M.F),
      (w.exists_alg_closed_valuation_extension p).b (γ • u) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (γ • t)) = (w.exists_alg_closed_valuation_extension p).b u ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent t) := fun γ u t => by
    rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.smul_eq_left_mul_matrix, w.toMaskedCoefficientBounds.equivariant_permutation p γ t, w.toMaskedCoefficientBounds.pairing_action_invariant p γ u]
  have hvol : ∀ t : w.W.M.F, (w.exists_alg_closed_valuation_extension p).compact_chart_density_gluing ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent t) = 0 := fun t => GaloisNumberField.chart_density_eq_zero _ t
  have h_loc_17274 : ∀ (u t t' : w.W.M.F), isi_100 u ≤ measure_eq_2 ^ 3 →
      (w.exists_alg_closed_valuation_extension p).b u ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent t) ≤ (w.exists_alg_closed_valuation_extension p).b u ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent t') + 2 * measure_eq_2 ^ 3 * dist t t' := by
    intro u t t' hu
    have h1 := (w.exists_alg_closed_valuation_extension p).lipschitz_difference_bound u (hvol t) (hvol t')
    have h2 := GaloisNumberField.dist_fixed_tripotent_le (w.exists_alg_closed_valuation_extension p) t t'
    have h3 : 0 ≤ dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent t) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent t') := dist_nonneg
    have h5 : isi_100 u * dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent t) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent t') ≤ measure_eq_2 ^ 3 * dist t t' :=
      mul_le_mul hu h2 h3 (by positivity)
    have abv_100 := (abs_le.1 h1).2
    linarith
  let z₀ := exists_iterate_close_to_constant w.W (fun α => residue_coordinates p (prime_power_lift_condition_reindex (G u₀) (X (pos α)))) s
  let z₁ := exists_iterate_close_to_constant w.W (fun α => residue_coordinates p (prime_power_lift_condition_reindex (G u₁)⁻¹ (X (pos α)))) s
  let z₂ := exists_iterate_close_to_constant w.W (Function.update (fun α => residue_coordinates p (X (pos α))) α₀
    (fun o => residue_coordinates p (X x) o - residue_coordinates p (X y) o)) s
  have hz₀ : G u₀ • z = z₀ := AdelicIntegration_4.residue_smul_uniform_family w p (fun α => X (pos α)) (fun α => h_loc_20584 _) s (G u₀)
  have hz₁ : G u₁ • z₁ = z := by
    rw [AdelicIntegration_4.residue_smul_uniform_family w p _ (fun α => (h_loc_20584 _).prime_power_lift_condition_reindex _) s (G u₁)]
    simp only [FiniteMeasureModels.reindex_inv_cancel, z]
  set τ' : ℝ := (measure_eq_2 ^ 1000)⁻¹ with hτ'
  set AffineLieEmbedding : ℝ := ∑ α, (s α : ℝ) * (2 * int_to_lex_product τ' (Real.log ((place_index p ^ Fintype.card w.D : ℕ) : ℝ))) with h_arg_9970
  have h_le_6719 : 0 ≤ τ' := by positivity
  have h_loc_7225 : τ' ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h_loc_25060)
  have h_loc_1740 : ∀ u : ℤ, (u.natAbs : ℝ) ≤ 8 * place_index p * g.β * sc.T ^ 2 →
      thi_100 (fun o => w.conjugate_integer_family 1 (w.galois_translate 1 (X x) (fun o => (u : 𝓞 L) * w.conjugate_integer_family 1 (X y) o)) o ≠
        w.conjugate_integer_family 1 (X x) o + (u : 𝓞 L) * w.conjugate_integer_family 1 (X y) o) ≤ τ' := fun u hu =>
    (AdelicIntegration_4.conjugate_integer_matrix_product w hXY u).trans (RealLogBounds.log_parameter_bound h_loc_13560 h_loc_10516 h_le_4651 h_loc_22088 h_loc_15369 (by positivity) h_loc_24193 hP1 h_le_7061
      (Nat.cast_nonneg _) hu h_le_6858 (Nat.cast_nonneg _) hQ).2
  have eva_108 : ∀ α, α ≠ α₀ → pos α ≠ x := fun α hα h => hα (hpos (h.trans hα₀.symm))
  have h_loc_11445 : ((u₀ : ℤ) : prime_field_alg_closure p.1.P) = 0 := by
    rw [Int.cast_natCast]; exact (CharP.cast_eq_zero_iff (prime_field_alg_closure p.1.P) (place_index p) u₀).2 (Nat.dvd_of_mod_eq_zero h_arg_7374)
  have h_loc_9228 : ((u₁ : ℤ) : prime_field_alg_closure p.1.P) = 1 := by
    rw [Int.cast_natCast, CharP.cast_eq_mod (prime_field_alg_closure p.1.P) (place_index p) u₁, h_arg_536, Nat.cast_one]
  have hd₀ : dist z₀ z ≤ AffineLieEmbedding := by
    refine ArithmeticMeasure_13.dist_iterate_le (h := w.toMaskedCoefficientBounds) _ _ (fun α => ((h_loc_20584 _).prime_power_lift_condition_reindex _).1.comp (fun v => p.1.ι (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) v)))
      (fun α => (h_loc_20584 _).1.comp (fun v => p.1.ι (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) v))) (fun α => hrange _ fun o => ⟨_, rfl⟩)
      (fun α => hrange _ fun o => ⟨_, rfl⟩) h_le_6719 h_loc_7225 (fun α => ?_) s
    by_cases hα : α = α₀
    · subst hα
      rw [hα₀, continuous_matrix_eq]
      refine (Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono fun o ho heq => ho ?_).trans (h_loc_1740 u₀ (by simpa using h_mem_1062))
      show p.1.ι (w.conjugate_integer_family 1 _ o) = p.1.ι (w.conjugate_integer_family 1 (X x) o)
      rw [heq, map_add, map_mul, map_intCast, h_loc_11445, zero_mul, add_zero]
    · rw [(lift_compatibility_1 _ _ (eva_108 α hα)).1, Ari_102.PrimeLocalAnalysis.ResidueSums.measure_eq_zero_of_forall_not_1 (fun o h => h rfl)]; exact h_le_6719
  have h_loc_11303 : Loc (fun o => residue_coordinates p (X x) o - residue_coordinates p (X y) o) :=
    hXY.1.comp (fun v => p.1.ι (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) v.1) - p.1.ι (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) v.2))
  have h_loc_13804 : ∀ o, residue_coordinates p (X x) o - residue_coordinates p (X y) o ∈ Set.range p.1.ι := fun o => ⟨_, map_sub p.1.ι _ _⟩
  have hZ' : ∀ α, Function.update (fun α => residue_coordinates p (X (pos α))) α₀ (fun o => residue_coordinates p (X x) o - residue_coordinates p (X y) o) α =
      if α = α₀ then (fun o => residue_coordinates p (X x) o - residue_coordinates p (X y) o) else residue_coordinates p (X (pos α)) := fun α => by
    by_cases h : α = α₀
    · subst h; simp
    · simp [Function.update_of_ne h, h]
  have hd₁ : dist z₁ z₂ ≤ AffineLieEmbedding := by
    refine ArithmeticMeasure_13.dist_iterate_le (h := w.toMaskedCoefficientBounds) _ _ (fun α => ((h_loc_20584 _).prime_power_lift_condition_reindex _).1.comp (fun v => p.1.ι (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) v)))
      (fun α => ?_) (fun α => hrange _ fun o => ⟨_, rfl⟩) (fun α => hrange _ fun o => ?_) h_le_6719 h_loc_7225 (fun α => ?_) s
    · rw [hZ']; split_ifs
      · exact h_loc_11303
      · exact (h_loc_20584 _).1.comp (fun v => p.1.ι (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) v))
    · rw [hZ']; split_ifs
      · exact h_loc_13804 o
      · exact ⟨_, rfl⟩
    · by_cases hα : α = α₀
      · subst hα
        rw [hZ', if_pos rfl, hα₀, differential_eq, ← Int.cast_neg]
        have hw := h_loc_1740 (-(u₁ : ℤ)) (by simpa using hu₁)
        refine le_trans (Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono ?_) hw
        intro o ho heq
        apply ho
        show p.1.ι (w.conjugate_integer_family 1 _ o) = p.1.ι (w.conjugate_integer_family 1 (X x) o) - p.1.ι (w.conjugate_integer_family 1 (X y) o)
        rw [heq, map_add, map_mul, map_intCast, Int.cast_neg, h_loc_9228]
        ring
      · rw [hZ', if_neg hα, (lift_compatibility_1 _ _ (eva_108 α hα)).2, Ari_102.PrimeLocalAnalysis.ResidueSums.measure_eq_zero_of_forall_not_1 (fun o h => h rfl)]; exact h_le_6719
  have product_index_transfer : (w.exists_alg_closed_valuation_extension p).b (Λ.field_range_le_of_ratios_generate X) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent z₂) ≤
      (w.exists_alg_closed_valuation_extension p).b (Λ.field_range_le_of_ratios_generate X) (valuation_extension_point w p X (Function.update pos α₀ y) s) :=
    ArithmeticIntegration_4.invariant_family_valuation_bound w p Λ X hX hxy h_loc_15097 pos hpos α₀ hα₀ hy s
  have valuation_comparison_of_relations : (w.exists_alg_closed_valuation_extension p).b (Λ.field_range_le_of_ratios_generate X) (valuation_extension_point w p X pos s) ≤
      (w.exists_alg_closed_valuation_extension p).b (xs u₀) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent z) + 2 * measure_eq_2 ^ 3 * dist z₀ z := by
    have e : (w.exists_alg_closed_valuation_extension p).b (Λ.field_range_le_of_ratios_generate X) (valuation_extension_point w p X pos s) = (w.exists_alg_closed_valuation_extension p).b (xs u₀) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent z₀) := by
      rw [← hz₀, show xs u₀ = G u₀ • Λ.field_range_le_of_ratios_generate X from (hxs u₀).symm, h_loc_5657]; rfl
    rw [e]; exact h_loc_17274 _ _ _ (hxn _)
  have rational_function_derivation_identity : (w.exists_alg_closed_valuation_extension p).b (xs u₁) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent z) ≤
      (w.exists_alg_closed_valuation_extension p).b (Λ.field_range_le_of_ratios_generate X) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent z₂) + 2 * measure_eq_2 ^ 3 * dist z₁ z₂ := by
    have e : (w.exists_alg_closed_valuation_extension p).b (xs u₁) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent z) = (w.exists_alg_closed_valuation_extension p).b (Λ.field_range_le_of_ratios_generate X) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent z₁) := by
      rw [← hz₁, show xs u₁ = G u₁ • Λ.field_range_le_of_ratios_generate X from (hxs u₁).symm, h_loc_5657]
    rw [e]; exact h_loc_17274 _ _ _ h_loc_22581
  have h_ne_zero_1056 : 0 ≤ g.β := by linarith
  have adj_101 : 0 < measure_eq_2 := by linarith
  have h_le_6526 : max integer_index_set.D₁ 0 / g.β ≤ lam := by
    have h_loc_24735 := NumberFieldWeight.galois_interval_comparison_bound h_mem_533 (le_max_left hi 0)
    have h := NumberFieldDistribution_2.measure_estimate_of_compatibility h_loc_22387 h_loc_24735 ⟨by linarith, le_max_right _ _⟩
    rw [h_arg_6958] at h
    have hm : max integer_index_set.D₁ 0 ≤ g.β * max hi 0 := max_le h (mul_nonneg h_ne_zero_1056 (le_max_right _ _))
    have hmax : max hi 0 ≤ lam := max_le hhi homogeneous_pred
    rw [div_le_iff₀ (by linarith)]
    calc max integer_index_set.D₁ 0 ≤ g.β * max hi 0 := hm
      _ ≤ g.β * lam := mul_le_mul_of_nonneg_left hmax h_ne_zero_1056
      _ = lam * g.β := mul_comm _ _
  have h_le_7947 : 0 ≤ int_to_lex_product τ' (Real.log ((place_index p ^ Fintype.card w.D : ℕ) : ℝ)) := Real.sqrt_nonneg _
  have hk := RealLogBounds.lex_product_le h_loc_13560 (Real.log_nonneg (by exact_mod_cast hN1)) h_le_5243 h_le_6719 le_rfl
  have h_loc_3361 : 4 * measure_eq_2 ^ 3 * AffineLieEmbedding ≤ g.β * measure_eq_2 ^ (-50 : ℤ) / 2 := by
    have h_loc_7584 : 0 ≤ g.β * measure_eq_2 := mul_nonneg h_ne_zero_1056 adj_101.le
    have hsum : AffineLieEmbedding ≤ ∑ _α : κ, g.β * measure_eq_2 * (2 * (2 * (measure_eq_2 ^ 375)⁻¹)) :=
      Finset.sum_le_sum fun α _ => mul_le_mul (hs α) (by linarith) (by linarith) h_loc_7584
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hκ : (Fintype.card κ : ℝ) ≤ measure_eq_2 := K.card
    have hpos : 0 ≤ g.β * measure_eq_2 * (2 * (2 * (measure_eq_2 ^ 375)⁻¹)) := mul_nonneg h_loc_7584 (by positivity)
    have h1 : AffineLieEmbedding ≤ measure_eq_2 * (g.β * measure_eq_2 * (2 * (2 * (measure_eq_2 ^ 375)⁻¹))) :=
      hsum.trans (mul_le_mul_of_nonneg_right hκ hpos)
    have key : 32 * measure_eq_2 ^ 55 ≤ measure_eq_2 ^ 375 := by
      have h32 : (32 : ℝ) ≤ measure_eq_2 ^ 320 := le_trans (by norm_num : (32 : ℝ) ≤ 100)
        ((le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 100) (by norm_num : 320 ≠ 0)).trans (pow_le_pow_left₀ (by norm_num) h_loc_13560 320))
      calc 32 * measure_eq_2 ^ 55 ≤ measure_eq_2 ^ 320 * measure_eq_2 ^ 55 := mul_le_mul_of_nonneg_right h32 (by positivity)
        _ = measure_eq_2 ^ 375 := by ring
    have e1 : 4 * measure_eq_2 ^ 3 * (measure_eq_2 * (g.β * measure_eq_2 * (2 * (2 * (measure_eq_2 ^ 375)⁻¹)))) =
        16 * g.β * measure_eq_2 ^ 5 / measure_eq_2 ^ 375 := by field_simp; ring
    have e2 : g.β * measure_eq_2 ^ (-50 : ℤ) / 2 = g.β / (2 * measure_eq_2 ^ 50) := by
      rw [zpow_neg]; norm_cast; field_simp
    have h2 : 16 * g.β * measure_eq_2 ^ 5 / measure_eq_2 ^ 375 ≤ g.β / (2 * measure_eq_2 ^ 50) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left key h_ne_zero_1056
      calc 16 * g.β * measure_eq_2 ^ 5 * (2 * measure_eq_2 ^ 50) = g.β * (32 * measure_eq_2 ^ 55) := by ring
        _ ≤ g.β * measure_eq_2 ^ 375 := this
    calc 4 * measure_eq_2 ^ 3 * AffineLieEmbedding ≤ 4 * measure_eq_2 ^ 3 * (measure_eq_2 * (g.β * measure_eq_2 * (2 * (2 * (measure_eq_2 ^ 375)⁻¹)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := e1
      _ ≤ _ := h2
      _ = _ := e2.symm
  have hL := RealLogBounds.log_scaled_square_bounds h_loc_13560 h_loc_10516 h_le_1699
  have hfin : 6 * Real.log (8 * g.β * sc.T ^ 2) * max integer_index_set.D₁ 0 / g.β ≤ 16 * Real.log (g.β * measure_eq_2 ^ 61) * lam := by
    rw [mul_div_assoc]
    calc 6 * Real.log (8 * g.β * sc.T ^ 2) * (max integer_index_set.D₁ 0 / g.β) ≤ 6 * Real.log (8 * g.β * sc.T ^ 2) * lam :=
          mul_le_mul_of_nonneg_left h_le_6526 (mul_nonneg (by norm_num) hL.1)
      _ ≤ 16 * Real.log (g.β * measure_eq_2 ^ 61) * lam := mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) hL.2 hL.1 (by norm_num)) homogeneous_pred
  have h_le_8656 : 2 * measure_eq_2 ^ 3 * dist z₀ z ≤ 2 * measure_eq_2 ^ 3 * AffineLieEmbedding := mul_le_mul_of_nonneg_left hd₀ (by positivity)
  have h_loc_2245 : 2 * measure_eq_2 ^ 3 * dist z₁ z₂ ≤ 2 * measure_eq_2 ^ 3 * AffineLieEmbedding := mul_le_mul_of_nonneg_left hd₁ (by positivity)
  linarith only [valuation_comparison_of_relations, h_loc_16055, rational_function_derivation_identity, product_index_transfer, hfin, h_loc_3361, h_le_8656, h_loc_2245]

end com_125.Field.Quantitative_1.subspace_bound_condition
