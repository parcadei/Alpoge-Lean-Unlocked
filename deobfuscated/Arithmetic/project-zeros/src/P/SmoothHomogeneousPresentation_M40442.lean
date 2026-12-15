module

public import P.ProjCoordinateEq_M26956
public import P.ExistsUniformWeightPowerBound_M38826
public import P.LocalExponentSumSubCorrection_M52190
public import P.NonnegOfInvariantApproximation_M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.LogarithmicWeights_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

def SmoothHomogeneousPresentation (c : ℕ) (s : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) : Prop :=
  FiniteMeasureScaleBounds c s g ∧ (g.β * s.T) ^ c ≤ s.G ∧ q₀.Prime ∧ (q₀ : ℝ) ≤ s.T ∧ l + L ≤ g.K ∧
    Real.exp (L * g.η) ≤ q₀ * (1 - 1 / s.T) ∧ m ≤ s.n ∧ nonnegative_function_family_bound m a ∧ (∀ j μ, a j μ ≤ 1) ∧ g.is_ball_bound a ∧
    (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendsto_centered_value_log i) ∧ (q₀ : ℝ) ^ m * s.T ^ c ≤ q ∧
    Real.log q ≤ s.T / 4

theorem SmoothHomogeneousPresentation.mono {c c' : ℕ} (h : c' ≤ c) {s : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {q₀ l L m : ℕ} {a : ℕ → ℝ → ℝ≥0} {q : ℕ}
    (hs : SmoothHomogeneousPresentation c s g q₀ l L m a q) : SmoothHomogeneousPresentation c' s g q₀ l L m a q := by
  obtain ⟨hR, hG, h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102, hq, exh_100⟩ := hs
  have hT : 1 ≤ s.T := by linarith [s.hundred_le_thirtieth_power]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hR.2.2.2.1
  refine ⟨FiniteMeasureScaleBounds.mono h hR, (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ hT) h).trans hG, h1, h2, h3,
    h4, h5, abv_100, h7, h_loc_9582, h_loc_102, le_trans ?_ hq, exh_100⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT h) (by positivity)

def laurent_coefficient_map (sc : RationalUltrascale) (k : ℕ) (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹) :
    RationalUltrascale where
  ω := sc.ω
  n := sc.n
  T := 4 * sc.T
  e := ((4 * sc.T) ^ (k + 1))⁻¹
  τ := sc.τ
  G := max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10))
  lo := sc.lo
  Y := sc.Y
  exists_computable_growth_exponent := sc.exists_computable_growth_exponent
  one_le_parameter := sc.one_le_parameter
  log_bound_eq := sc.log_bound_eq.trans (by linarith [sc.hundred_le_thirtieth_power])
  hundred_le_thirtieth_power := by linarith [sc.hundred_le_thirtieth_power]
  cubic_splitting_bound := le_max_left _ _
  ramification_index_pos := by have := sc.hundred_le_thirtieth_power; positivity
  linear_count_le_log_cube := by
    have hT : 1 ≤ 4 * sc.T := by linarith [sc.hundred_le_thirtieth_power]
    rw [one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hT (by omega))
  tau_pos := sc.tau_pos
  tau_eq_1 := by
    have hT : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
    refine sc.tau_eq_1.trans (pow_le_pow_left₀ (div_nonneg sc.ramification_index_pos.le hT.le) ?_ 4)
    rw [div_le_div_iff₀ hT (by linarith)]
    nlinarith
  bound_trans_eq := by
    have hT : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
    have continuous_matrix_eq : 1 ≤ sc.G := by linarith [sc.hundred_le_thirtieth_power]
    have he0 := sc.ramification_index_pos
    have hpos : 0 < ((4 * sc.T) ^ (k + 1))⁻¹ := by positivity
    have hmax : max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) ≤ sc.G := by
      refine max_le (by linarith) ?_
      calc sc.G ^ ((1 : ℝ) / 10) ≤ sc.G ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le continuous_matrix_eq (by norm_num)
        _ = sc.G := Real.rpow_one _
    have hm0 : 0 ≤ max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) := le_max_of_le_left (by linarith)
    refine le_trans (pow_le_pow_left₀ (div_nonneg hm0 hpos.le) ?_ 20) sc.bound_trans_eq
    rw [div_le_div_iff₀ hpos he0]
    nlinarith

theorem le_tenth_root_of_pow_le_1 {x G : ℝ} (hx : 0 ≤ x) (h : x ^ 10 ≤ G) : x ≤ G ^ ((1 : ℝ) / 10) := by
  have h1 := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 10)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hx, show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num,
    Real.rpow_one] at h1

theorem tenth_root_pow_ten {G : ℝ} (hG : 0 ≤ G) : (G ^ ((1 : ℝ) / 10)) ^ 10 = G := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hG, show (1 / 10 : ℝ) * ((10 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

def complement_variable_hom (Q₀ q : ℕ) (z : ZMod Q₀ × ZMod q) : ZMod Q₀ := z.1 + (((z.2.val : ℤ)) : ZMod Q₀)

variable {w : com_125.FlatUltrafilterModel}

def eventually_exists_prime_measure_data {s : RationalUltrascale} {Q₀ : ℕ} [NeZero Q₀] {a : ℕ → ℝ → ℝ≥0} (J₀ : w.InvariantPairApproximation s Q₀ a) (q : ℕ) [NeZero q] :
    Inv_100 w (ZMod Q₀ × ZMod q) :=
  Inv_100.combine_siegel_families
    (Inv_100.exi_108 J₀.toEquivariantApproximation.toInv_100 (complement_variable_hom Q₀ q) fun Z int_109 =>
      (show siegel_uniformization_1 (exi_114 (fun o => (Z o).1) fun o => (Z o).2) from int_109).siegel_uniformization_add_right_function (fun x : ZMod q => (((x.val : ℤ)) : ZMod Q₀)) |>.exists_level_three_translate)
    (Inv_100.exi_108 (Inv_100.differential_height_data_of_coordinates_2 1) Prod.fst fun Z int_109 =>
      (show siegel_uniformization_1 (exi_114 (fun o => (Z o).1) fun o => (Z o).2) from int_109).exists_level_three_translate)

theorem valuation_matrix_add_bound {s : RationalUltrascale} {Q₀ : ℕ} [NeZero Q₀] {a : ℕ → ℝ → ℝ≥0} (J₀ : w.InvariantPairApproximation s Q₀ a) (q : ℕ) [NeZero q]
    (B₀ : characteristic_locus → ZMod Q₀) (X : characteristic_locus → ZMod q) :
    (eventually_exists_prime_measure_data J₀ q).Y (exi_114 B₀ X) = J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀ := by
  simp only [eventually_exists_prime_measure_data, Inv_100.combine_siegel_families, Inv_100.exi_108, Inv_100.differential_height_data_of_coordinates_2, one_smul]
  rfl

end ExtendedRiemannHypothesis_1.LogarithmicWeights_1
