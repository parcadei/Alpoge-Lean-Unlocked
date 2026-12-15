module
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.InvariantPairApproximation_M30483
public import P.WeightedFiberComparison_M05796
public import P.FiniteWeightedFiberBound_M12591
public import P.ProjectionSumEqZero_M98436
public import P.FiniteUnionLeSum_M19182

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L) {sc : RationalUltrascale}

private theorem composition_error_le_add {β γ : Type} (E : characteristic_locus → β) (f : γ → β) (V V' : characteristic_locus → γ) :
    thi_100 (fun o => E o ≠ f (V' o)) ≤ thi_100 (fun o => E o ≠ f (V o)) + thi_100 (fun o => V o ≠ V' o) := by
  unfold thi_100
  calc IntegralFieldRealization.real {o | E o ≠ f (V' o)} ≤ IntegralFieldRealization.real ({o | E o ≠ f (V o)} ∪ {o | V o ≠ V' o}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro o ho
        by_contra hc
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc ho
        exact ho (by rw [hc.1, hc.2])
    _ ≤ IntegralFieldRealization.real {o | E o ≠ f (V o)} + IntegralFieldRealization.real {o | V o ≠ V' o} := measureReal_union_le _ _

open Classical in
private theorem FlatUltrafilterModel.prime_power_approximation_uniform {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)} {V : ν → characteristic_locus → 𝓞 L} (h : w.prime_power_approximation_1 P n ε E V)
    (i : ν × (L ≃ₐ[ℚ] L)) : siegel_uniformization_1 (E i) :=
  com_125.uniformization_coord h.1 i

open Classical in
private theorem FlatUltrafilterModel.uniformization_reindex_inv {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)} {V : ν → characteristic_locus → 𝓞 L} (h : w.prime_power_approximation_1 P n ε E V) (g : residue_coordinate_space) :
    siegel_uniformization_1 fun o i => prime_power_lift_condition_reindex g⁻¹ (E i) o :=
  h.1.prime_power_lift_condition_reindex g⁻¹

theorem FlatUltrafilterModel.injective_profile_estimate {ν : Type} [Fintype ν] [DecidableEq ν] {ι : Type} (s : Finset ι) {N : ℕ}
    (hs : s.card ≤ N) (hN : 1 ≤ N) (e : ι → ν × (L ≃ₐ[ℚ] L)) (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0)
    (ha : ∀ α, nonnegative_function_family_bound sc.n (a α)) {q : ι → ℕ} [∀ i, NeZero (q i)] {G₀ e₀ ε₀ : ℝ}
    (J : ∀ i, w.EquivariantApproximation sc.ω (e i).2 (q i) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀) (hω : w.GeneratedFunctionAlgebra sc.ω)
    (hε₀ : 0 ≤ ε₀) (Z : ∀ i, characteristic_locus → mem_of_coordinate_extension w.D (q i)) (int_109 : ∀ i ∈ s, siegel_uniformization_1 (Z i)) (V : ν → characteristic_locus → 𝓞 L)
    (hV : ∀ i ∈ s, V (e i).1 = w.conjugate_integer_family 1 (Z i)) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10)
    (lie_bracket_eq_zero_of_ne : 60 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀) (h_arg_3695 : Real.log (G₀ / e₀) ≤ sc.T)
    (hN' : (N : ℝ) ≤ Real.exp sc.T) (hG : 50 * w.extension_set_of_finset * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.galois_approximation_condition sc a V (prime_power_fiber_scaling_finset_sum s fun i => (J i).Y (Z i)) := by
  rename_i h_mem_1416 _
  clear h_mem_1416
  classical
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have hep := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 / 100 := sc.linear_count_le_log_cube.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hc1 : (1 : ℝ) ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans hdc
  have log_size_le : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_le_1119 : (0 : ℝ) < N := by linarith
  have h_loc_5520 : (0 : ℝ) < G₀ := by linarith
  have hNe : (0 : ℝ) ≤ N * e₀ := by positivity
  have h_le_3575 : e₀ ≤ N * e₀ := le_mul_of_one_le_left he₀.le log_size_le
  have h_le_2209 : e₀ ≤ 1 := by linarith
  obtain ⟨S, h_loc_17124⟩ : ∃ S : ℝ, S = N * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [h_loc_17124]; positivity
  have root_relations : S ≤ 3 * N * G₀ := by
    have h := mul_le_mul_of_nonneg_left hG₀ (by positivity : (0 : ℝ) ≤ 2 * N)
    rw [h_loc_17124]
    linarith
  have h_le_950 : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
    rw [show 6 * (N : ℝ) * (G₀ / e₀) = 6 * N * G₀ / e₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hpos : 0 < 2 * S / e₀ := by rw [h_loc_17124]; positivity
  have h_lt_325 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by
    rw [le_div_iff₀ he₀, h_loc_17124]
    have h := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ G₀ + 2) (by positivity : (0 : ℝ) ≤ N)
    linarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have h_ne_zero_180 : Real.log N ≤ sc.T := by
      calc Real.log N ≤ Real.log (Real.exp sc.T) := Real.log_le_log h_le_1119 hN'
        _ = sc.T := Real.log_exp _
    have abv_100 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos h_le_950
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (mul_pos (by norm_num) h_le_1119).ne' (div_pos h_loc_5520 he₀).ne',
            Real.log_mul (by norm_num) h_le_1119.ne']
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨RationalMatrixFamilyBounds, h_loc_21268⟩ : ∃ RationalMatrixFamilyBounds : ℝ, RationalMatrixFamilyBounds = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← h_loc_21268] at h_lt_325 hL
  obtain ⟨HeightAxioms, h_arg_4521⟩ : ∃ HeightAxioms : ℝ, HeightAxioms = N * G₀ + w.extension_set_of_finset * N * S * RationalMatrixFamilyBounds := ⟨_, rfl⟩
  have special_linear : S * RationalMatrixFamilyBounds ≤ (3 * N * G₀) * (3 * sc.T) := mul_le_mul root_relations hL h_lt_325 (by positivity)
  have hc0 : 0 ≤ w.extension_set_of_finset := by linarith
  have h_le_3381 : 0 ≤ HeightAxioms := by
    rw [h_arg_4521]
    have h1 : 0 ≤ (N : ℝ) * G₀ := by positivity
    have h2 : 0 ≤ w.extension_set_of_finset * (N : ℝ) * (S * RationalMatrixFamilyBounds) := mul_nonneg (by positivity) (mul_nonneg hS0 h_lt_325)
    nlinarith
  have h_loc_17465 : (1 : ℝ) ≤ N * sc.T := one_le_mul_of_one_le_of_one_le log_size_le (by linarith)
  have h_loc_24386 : (0 : ℝ) ≤ N ^ 2 * sc.T * G₀ := by positivity
  have hA : (N : ℝ) * G₀ ≤ N ^ 2 * sc.T * G₀ := by
    have h := mul_le_mul_of_nonneg_left h_loc_17465 (by positivity : (0 : ℝ) ≤ N * G₀)
    calc (N : ℝ) * G₀ = N * G₀ * 1 := by ring
      _ ≤ N * G₀ * (N * sc.T) := h
      _ = N ^ 2 * sc.T * G₀ := by ring
  have hB : (1 : ℝ) ≤ N ^ 2 * sc.T * G₀ := le_trans (one_le_mul_of_one_le_of_one_le log_size_le hG₀) hA
  have h_subset_83 : N ^ 2 * sc.T * G₀ ≤ w.extension_set_of_finset * (N ^ 2 * sc.T * G₀) := le_mul_of_one_le_left h_loc_24386 hc1
  have hco_100 : 50 * (w.extension_set_of_finset * (N ^ 2 * sc.T * G₀)) ≤ sc.G := by
    have e : 50 * (w.extension_set_of_finset * (N ^ 2 * sc.T * G₀)) = 50 * w.extension_set_of_finset * (N : ℝ) ^ 2 * sc.T * G₀ := by ring
    rw [e]; exact hG
  have h_loc_19150 : HeightAxioms ≤ sc.G := by
    have h1 : w.extension_set_of_finset * (N : ℝ) * (S * RationalMatrixFamilyBounds) ≤ w.extension_set_of_finset * N * ((3 * N * G₀) * (3 * sc.T)) :=
      mul_le_mul_of_nonneg_left special_linear (by positivity)
    have h2 : (N : ℝ) * G₀ ≤ w.extension_set_of_finset * (N ^ 2 * sc.T * G₀) := hA.trans h_subset_83
    have h5 : w.extension_set_of_finset * N * ((3 * N * G₀) * (3 * sc.T)) = 9 * (w.extension_set_of_finset * (N ^ 2 * sc.T * G₀)) := by ring
    have abv_100 : w.extension_set_of_finset * N * S * RationalMatrixFamilyBounds = w.extension_set_of_finset * N * (S * RationalMatrixFamilyBounds) := by ring
    rw [h_arg_4521, abv_100]
    linarith
  have h_loc_22808 : 2 * S ≤ sc.G := by linarith
  have h_loc_2241 : (1 : ℝ) ≤ N * sc.T * G₀ := one_le_mul_of_one_le_of_one_le h_loc_17465 hG₀
  have hNX : (N : ℝ) ≤ N ^ 2 * sc.T * G₀ := by
    have h := mul_le_mul_of_nonneg_left h_loc_2241 (by positivity : (0 : ℝ) ≤ N)
    calc (N : ℝ) = N * 1 := by ring
      _ ≤ N * (N * sc.T * G₀) := h
      _ = N ^ 2 * sc.T * G₀ := by ring
  have h_loc_18399 : (N : ℝ) ≤ sc.G := by linarith
  have combine_polynomial_atlases : w.extension_set_of_finset ≤ w.extension_set_of_finset * (N ^ 2 * sc.T * G₀) := le_mul_of_one_le_right hc0 hB
  have h_le_3399 : (Fintype.card w.D : ℝ) ≤ sc.G := by linarith
  have hG : (100 : ℝ) ≤ sc.G := hT.trans hle_120
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * HeightAxioms) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.bound_trans_eq
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 2 ^ 3) = sc.G ^ 20 / (8 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have h_le_3279 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have h_le_4985 : (64 : ℝ) ≤ sc.G ^ 14 :=
      calc (64 : ℝ) ≤ 100 ^ 14 := by norm_num
        _ ≤ sc.G ^ 14 := pow_le_pow_left₀ (by norm_num) hG 14
    have size_le_theta_pow : (N : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by positivity) h_loc_18399 3
    have h_le_5200 : S ≤ sc.G := by linarith
    have h_le_2008 : S * N ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul h_le_5200 size_le_theta_pow (by positivity) (by linarith)
    have h_loc_15685 : S * N ^ 3 * HeightAxioms ≤ sc.G * sc.G ^ 3 * sc.G := mul_le_mul h_le_2008 h_loc_19150 h_le_3381 (by positivity)
    have hX : 0 ≤ S * N ^ 3 * HeightAxioms := mul_nonneg (mul_nonneg hS0 (by positivity)) h_le_3381
    have h_loc_10310 : (Fintype.card w.D : ℝ) * (S * N ^ 3 * HeightAxioms) ≤ sc.G * (sc.G * sc.G ^ 3 * sc.G) :=
      mul_le_mul h_le_3399 h_loc_15685 hX (by linarith)
    have hX' : 0 ≤ (Fintype.card w.D : ℝ) * (S * N ^ 3 * HeightAxioms) := mul_nonneg (by positivity) hX
    have h_loc_9582 : (Fintype.card w.D : ℝ) * (S * N ^ 3 * HeightAxioms) * sc.e ^ 17 ≤ sc.G * (sc.G * sc.G ^ 3 * sc.G) * 1 :=
      mul_le_mul h_loc_10310 h_le_3279 (by positivity) (by positivity)
    have intermediate_field_integrality_33 : 0 ≤ sc.G ^ 6 := by positivity
    have h_le_83 := mul_le_mul_of_nonneg_right h_le_4985 intermediate_field_integrality_33
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * HeightAxioms) * (8 * sc.e ^ 17) =
        64 * ((Fintype.card w.D : ℝ) * (S * N ^ 3 * HeightAxioms) * sc.e ^ 17) := by ring
    have e2 : sc.G * (sc.G * sc.G ^ 3 * sc.G) * 1 = sc.G ^ 6 := by ring
    have spe_100 : sc.G ^ 14 * sc.G ^ 6 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at h_loc_9582
    rw [spe_100] at h_le_83
    linarith
  have h_loc_20888 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * G₀ + w.extension_set_of_finset * N * S * Real.log (2 * S / e₀))) /
      (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    rw [← h_loc_21268, ← h_arg_4521]; exact hΛ
  obtain ⟨h_loc_15843, h_loc_189⟩ := w.finite_weighted_fiber_bound s hs hN (fun i => (J i).Y (Z i)) (fun _ => 1) sc.ω hω
    (fun i hi => ((J i).preserved_under_nonneg_shift _ (int_109 i hi)).mul_volume_ball_le_lintegral_of_circle_average) (fun i hi => (J i).approx _ (int_109 i hi)) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ h_le_2209 (by positivity) h_loc_17124 h_loc_20888
  simp only [one_smul] at h_loc_15843 h_loc_189
  rw [← h_loc_21268, ← h_arg_4521] at h_loc_15843
  refine ⟨w.projection_sum_eq_zero_1 s _ fun i hi => ((J i).preserved_under_nonneg_shift _ (int_109 i hi)).mul_volume_ball_le_lintegral_of_circle_average,
    FlatUltrafilterModel.WeightedFiberEstimate.mono w h_loc_15843 h_loc_22808 h_loc_19150 (by linarith), ?_⟩
  have h_loc_15201 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset (ω := sc.ω) s (fun _ => ε₀)
    (fun i P => ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), w.prime_power_lift_condition_1 P sc.n sc.τ E (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim (e i).2) (Z i o)) →
      dist (w.dist_le_of_rare_residue_error P ((J i).Y (Z i))) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (e i)) E) ≤ e₀)
    fun i hi => (J i).names (Z i) (int_109 i hi)
  simp only [Finset.sum_const, nsmul_eq_mul] at h_loc_15201
  have hsN : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have h_lt_263 : (s.card : ℝ) * ε₀ ≤ N * ε₀ := mul_le_mul_of_nonneg_right hsN hε₀
  have h_loc_13512 : (s.card : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by linarith
  refine indexed_polynomial_family_parameter_condition.hol_101.mono (ω := sc.ω) (indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := sc.ω) h_loc_15201 h_loc_189) h_loc_13512 ?_
  rintro P _ ⟨hn, hm⟩ E hE
  have h_loc_10509 := w.prime_power_approximation_uniform hE
  have hci := w.uniformization_of_coordinate_family P sc.n a ha E hE.1 s e he ha0
  have h_loc_11213 : ∀ i ∈ s, thi_100 (fun o => E (e i) o ≠ w.pow_100 P sc.n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim (e i).2) (Z i o))) ≤ sc.τ := by
    intro i hi
    have h1 := hE.2 (e i).1 (e i).2
    rw [hV i hi] at h1
    convert h1 using 4 with o
    exact congrArg (w.pow_100 P sc.n) (w.conjugate_integer_family_eq_smul (e i).2 (Z i) o)
  calc dist (w.dist_le_of_rare_residue_error P (prime_power_fiber_scaling_finset_sum s fun i => (J i).Y (Z i))) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a i) (E i))
      = dist (w.dist_le_of_rare_residue_error P (prime_power_fiber_scaling_finset_sum s fun i => (J i).Y (Z i)))
          (prime_power_fiber_scaling_finset_sum s fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (e i)) (E (e i))) :=
        congrArg (fun z => dist (w.dist_le_of_rare_residue_error P (prime_power_fiber_scaling_finset_sum s fun i => (J i).Y (Z i))) z) hci.symm
    _ ≤ dist (w.dist_le_of_rare_residue_error P (prime_power_fiber_scaling_finset_sum s fun i => (J i).Y (Z i))) (prime_power_fiber_scaling_finset_sum s fun i => w.dist_le_of_rare_residue_error P ((J i).Y (Z i))) +
          dist (prime_power_fiber_scaling_finset_sum s fun i => w.dist_le_of_rare_residue_error P ((J i).Y (Z i)))
            (prime_power_fiber_scaling_finset_sum s fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (e i)) (E (e i))) := dist_triangle _ _ _
    _ ≤ (20 * N * e₀ + sc.e / 2) +
          ∑ i ∈ s, dist (w.dist_le_of_rare_residue_error P ((J i).Y (Z i))) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (e i)) (E (e i))) :=
        add_le_add hm (dist_finset_sum_le_sum_dist_1 _ _ _)
    _ ≤ (20 * N * e₀ + sc.e / 2) + ∑ i ∈ s, e₀ := by
        gcongr with i hi
        exact hn i hi (E (e i)) ⟨h_loc_10509 (e i), h_loc_11213 i hi⟩
    _ ≤ sc.e := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have lie_weight_generator : (s.card : ℝ) * e₀ ≤ N * e₀ := mul_le_mul_of_nonneg_right hsN he₀.le
        linarith

theorem FlatUltrafilterModel.galois_approximation_condition.g {ν : Type} [Fintype ν] [DecidableEq ν] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → characteristic_locus → 𝓞 L} {x : w.W.M.F} (h : w.galois_approximation_condition sc a V x) (hω : w.GeneratedFunctionAlgebra sc.ω)
    (ha : ∀ i, nonnegative_function_family_bound sc.n (a i)) (hV : ∀ α, Loc (V α)) (g : residue_coordinate_space) :
    w.galois_approximation_condition sc a (fun α => prime_power_lift_condition_reindex g (V α)) (g • x) := by
  rename_i h_mem_1416
  clear h_mem_1416
  classical
  obtain ⟨hm, ⟨y, hy, hd⟩, hM⟩ := h
  refine ⟨?_, ⟨g • y, FlatUltrafilterModel.IsRat.g w hy g, ?_⟩, ?_⟩
  · rw [(smul_preserves_invariants g x).2]; exact hm
  · rw [_root_.dist_smul]; exact hd
  · refine indexed_polynomial_family_parameter_condition.hol_101.mono (ω := sc.ω) hM le_rfl ?_
    intro P h_loc_14536 hQ E hE
    have hP : P ∈ w.GermExpressionBound := hω h_loc_14536
    have h_loc_10509 : ∀ i, siegel_uniformization_1 (E i) := w.prime_power_approximation_uniform hE
    set E' : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n) := fun i => prime_power_lift_condition_reindex g⁻¹ (E i) with h_arg_9805
    have h_loc_2252 : ∀ i, prime_power_lift_condition_reindex g (E' i) = E i := fun i => FiniteMeasureModels.reindex_inv_cancel g (E i)
    have h_loc_15334 : w.prime_power_approximation_1 P sc.n sc.τ E' V := by
      refine ⟨w.uniformization_reindex_inv hE g, fun α τ' => ?_⟩
      have hloc : Loc (fun o => E' (α, τ') o ≠ w.pow_100 P sc.n (τ' • V α o)) :=
        (Loc.exi_114 ((h_loc_10509 (α, τ')).1.prime_power_lift_condition_reindex g⁻¹) ((hV α).comp fun v : 𝓞 L => w.pow_100 P sc.n (τ' • v))).comp
          fun p => p.1 ≠ p.2
      rw [← frame_matrix_reindex_eq g hloc]
      have e1 : prime_power_lift_condition_reindex g (fun o => E' (α, τ') o ≠ w.pow_100 P sc.n (τ' • V α o)) =
          fun o => prime_power_lift_condition_reindex g (E' (α, τ')) o ≠ w.pow_100 P sc.n (τ' • prime_power_lift_condition_reindex g (V α) o) := rfl
      rw [e1, h_loc_2252 (α, τ')]
      exact hE.2 α τ'
    have h1 := hQ E' h_loc_15334
    have hcone : ∀ i, w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a i) (E i) = g • w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a i) (E' i) := by
      intro i
      simp only [com_125.FlatUltrafilterModel.con_100]
      split_ifs with h7
      · rw [← (w.exists_derivation_over_algebraic_extension.core P).map_smul_residue g,
          (com_125.Cone.equivariant_sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P h7) (ha i)).eqv g (E' i) ((h_loc_10509 i).prime_power_lift_condition_reindex g⁻¹), h_loc_2252 i]
      · exact (pri_109 g).symm
    have height_bound_scaled_monomial : (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a i) (E i)) =
        g • prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a i) (E' i) := by
      rw [smul_finset_sum_character_1]; simp only [hcone]
    rw [w.residue_projection_smul_1 hP g x]
    calc dist (g • w.dist_le_of_rare_residue_error P x) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a i) (E i))
        = dist (g • w.dist_le_of_rare_residue_error P x) (g • prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a i) (E' i)) :=
          congrArg (fun z => dist (g • w.dist_le_of_rare_residue_error P x) z) height_bound_scaled_monomial
      _ = dist (w.dist_le_of_rare_residue_error P x) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a i) (E' i)) :=
          _root_.dist_smul g _ _
      _ ≤ sc.e := h1

theorem FlatUltrafilterModel.galois_approximation_condition.dist_le_of_approx_minimizers {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {V V' : ν → characteristic_locus → 𝓞 L} {x x' : w.W.M.F}
    (h : w.galois_approximation_condition sc a V x) (h' : w.galois_approximation_condition sc a V' x') (hω : w.GeneratedFunctionAlgebra sc.ω) (hc : w.extension_set_of_finset ≤ sc.T)
    (h_le_4700 : ∀ α, thi_100 (fun o => V α o ≠ V' α o) ≤ sc.τ / 2)
    (exists_uniform_witt_lifts : ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), w.prime_power_approximation_1 P sc.n (sc.τ / 4) E V) :
    dist x x' ≤ 20 * sc.e := by
  rename_i h_mem_1416
  clear h_mem_1416
  classical
  obtain ⟨-, hA, hM⟩ := h
  obtain ⟨-, hA', hM'⟩ := h'
  have hτ := sc.tau_pos
  have he := sc.ramification_index_pos
  have key : sc.ω.hol_101 (1 / 10 + 1 / 10) fun P => dist (w.dist_le_of_rare_residue_error P x) (w.dist_le_of_rare_residue_error P x') ≤ 2 * sc.e := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono (ω := sc.ω) (indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := sc.ω) hM hM') le_rfl ?_
    rintro P hP ⟨hx, hx'⟩
    obtain ⟨E, h_loc_22855, h_le_6567⟩ := exists_uniform_witt_lifts P hP
    have h1 := hx E ⟨h_loc_22855, fun α τ' => (h_le_6567 α τ').trans (by linarith)⟩
    have h2 := hx' E ⟨h_loc_22855, fun α τ' =>
      (composition_error_le_add (E (α, τ')) (fun v => w.pow_100 P sc.n (τ' • v)) (V α) (V' α)).trans
        (by linarith [h_le_6567 α τ', h_le_4700 α])⟩
    calc dist (w.dist_le_of_rare_residue_error P x) (w.dist_le_of_rare_residue_error P x')
        ≤ dist (w.dist_le_of_rare_residue_error P x) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a i) (E i)) +
            dist (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a i) (E i)) (w.dist_le_of_rare_residue_error P x') :=
          dist_triangle _ _ _
      _ ≤ sc.e + sc.e := add_le_add h1 ((dist_comm _ _).trans_le h2)
      _ = 2 * sc.e := by ring
  have hS : sc.G + 2 * (sc.e / 4) ≤ sc.G + sc.e / 2 := by linarith
  have hS0 : 0 < sc.G + sc.e / 2 := by have := sc.hundred_le_thirtieth_power; have := sc.cubic_splitting_bound; linarith
  have hK : 0 < 18 * sc.e ^ 2 / (sc.G + sc.e / 2) := div_pos (by positivity) hS0
  have hd := w.weighted_fiber_comparison hA hA' (by positivity : (0 : ℝ) < sc.e / 4) hS hS hK sc.ω hω key
    (by have := ultrascale_ratio_lt_four_fifths w sc hc; linarith)
  have hsq : Real.sqrt (8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2))) = 12 * sc.e := by
    rw [show 8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2)) = (12 * sc.e) ^ 2 by
      rw [mul_div_assoc', div_eq_iff hS0.ne']; ring]
    exact Real.sqrt_sq (by linarith)
  rw [hsq] at hd
  linarith

end com_125.Field.Quantitative_1
