module

public import P.EqZeroOfGridVanishing_M91130
public import P.SiegelScaleEstimate_M48164
public import P.MemBallIntervalIff_M72078

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.FiniteMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open Classical in
def approximation_indices (η : ℝ) (i₀ linear_approximation_filter : ℕ) : Finset ℕ :=
  (Finset.range (i₀ + linear_approximation_filter)).filter fun i => admissible_scale_index η ((i : ℤ) - i₀)

theorem concatenate_eq_finite_ball_profile {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 50) {m : ℕ} (hm : 1 ≤ m) (i₀ linear_approximation_filter : ℕ)
    (h_loc_10353 : linear_approximation_filter = ⌈Real.log 2 / η⌉₊) (i : ℕ) :
    (root_enumeration_certificate_at_scale η m i).concatenate_intervals h η = Full_1.finite_ball_weight_1 (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter) (approximation_indices η i₀ linear_approximation_filter) m i := by
  rw [concatenate_filter_profile hh hη complex_coordinates i₀ linear_approximation_filter]
  congr 1
  funext j k
  by_cases hb : admissible_scale_index η k
  · have matrix_comparison_of_local_data : 0 ≤ k := by
      by_contra hneg
      have hk : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp hneg))
      have h_loc_9441 : (k : ℝ) * η ≤ 0 := by nlinarith
      have := Real.exp_le_one_iff.mpr h_loc_9441
      linarith [hb.1]
    have val_151 : k < linear_approximation_filter := by
      have hl := Real.log_le_log (Real.exp_pos _) hb.2
      rw [Real.log_exp] at hl
      have h2 : Real.log (8 / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
      have h3 : (k : ℝ) + 1 < Real.log 2 / η := by
        rw [lt_div_iff₀ hη]; linarith
      have h4 : Real.log 2 / η ≤ (linear_approximation_filter : ℝ) := by
        rw [h_loc_10353]; exact Nat.le_ceil _
      have h5 : ((k + 1 : ℤ) : ℝ) < ((linear_approximation_filter : ℤ) : ℝ) := by push_cast; linarith
      have abv_100 : k + 1 < (linear_approximation_filter : ℤ) := by exact_mod_cast h5
      omega
    have hU : (k + (i₀ : ℤ)).toNat ∈ approximation_indices η i₀ linear_approximation_filter := by
      simp only [approximation_indices, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have e : (((k + (i₀ : ℤ)).toNat : ℕ) : ℤ) - i₀ = k := by omega
      rw [e]; exact hb
    unfold root_enumeration_certificate_at_scale root_certificate_of_finset
    rw [if_pos hb, if_pos ⟨by omega, by omega, hU⟩]
    exact (remaining_ratio_eq_separator hm i j k).symm
  · unfold root_enumeration_certificate_at_scale root_certificate_of_finset
    rw [if_neg hb, if_neg]
    rintro ⟨h0, -, hU⟩
    simp only [approximation_indices, Finset.mem_filter, Finset.mem_range] at hU
    apply hb
    have e : (((k + (i₀ : ℤ)).toNat : ℕ) : ℤ) - i₀ = k := by omega
    have h3 := hU.2
    rw [e] at h3
    exact h3

end ExtendedRiemannHypothesis_1.Base.FiniteMeasure_2
