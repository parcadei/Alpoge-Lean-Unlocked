module
public import P.FiniteWeightedFiberBound_M01786
public import P.UniformizationCoord_M01095

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable (w : FlatUltrafilterModel) {sc : RationalUltrascale}

theorem FlatUltrafilterModel.injective_profile_estimate {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} (s : Finset ι) {N : ℕ}
    (hs : s.card ≤ N) (hN : 1 ≤ N) (e : ι → σ) (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (a : σ → ℕ → ℝ → ℝ≥0) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0) (ha : ∀ α, nonnegative_function_family_bound sc.n (a α))
    {q : ι → ℕ} [∀ i, NeZero (q i)] {G₀ e₀ ε₀ : ℝ} (J : ∀ i, w.EquivariantApproximation sc.ω (q i) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀)
    (hε₀ : 0 ≤ ε₀) (Z : ∀ i, characteristic_locus → ZMod (q i)) (int_109 : ∀ i ∈ s, siegel_uniformization_1 (Z i)) (V : σ → characteristic_locus → ℤ)
    (hV : ∀ i ∈ s, V (e i) = exists_uniform_adjoint_residual_bound (Z i)) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10) (lie_bracket_eq_zero_of_ne : 60 * N * e₀ ≤ sc.e)
    (hG₀ : 1 ≤ G₀) (h_arg_3695 : Real.log (G₀ / e₀) ≤ sc.T) (hN' : (N : ℝ) ≤ Real.exp sc.T)
    (hG : 10 ^ 5 * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.galois_approximation_condition sc a V (prime_power_fiber_scaling_finset_sum s fun i => (J i).Y (Z i)) := by
  classical
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have hep := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 / 100 := sc.linear_count_le_log_cube.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have log_size_le : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_le_1119 : (0 : ℝ) < N := by linarith
  have h_loc_5520 : (0 : ℝ) < G₀ := by linarith
  have h_le_2209 : e₀ ≤ 1 := by nlinarith
  obtain ⟨S, h_loc_17124⟩ : ∃ S : ℝ, S = N * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [h_loc_17124]; positivity
  have root_relations : S ≤ 3 * N * G₀ := by rw [h_loc_17124]; nlinarith
  have h_le_950 : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
    rw [show 6 * (N : ℝ) * (G₀ / e₀) = 6 * N * G₀ / e₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hpos : 0 < 2 * S / e₀ := by rw [h_loc_17124]; positivity
  have h_lt_325 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by rw [le_div_iff₀ he₀, h_loc_17124]; nlinarith)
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
  obtain ⟨L, h_loc_21268⟩ : ∃ L : ℝ, L = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← h_loc_21268] at h_lt_325 hL
  obtain ⟨HeightAxioms, h_arg_4521⟩ : ∃ HeightAxioms : ℝ, HeightAxioms = N * G₀ + 2000 * N * S * L := ⟨_, rfl⟩
  have special_linear : S * L ≤ (3 * N * G₀) * (3 * sc.T) := mul_le_mul root_relations hL h_lt_325 (by positivity)
  have h_le_3381 : 0 ≤ HeightAxioms := by
    rw [h_arg_4521]
    have h1 : 0 ≤ (N : ℝ) * G₀ := by positivity
    have h2 : 0 ≤ 2000 * (N : ℝ) * (S * L) := mul_nonneg (by positivity) (mul_nonneg hS0 h_lt_325)
    linarith
  have h_loc_17465 : (1 : ℝ) ≤ N * sc.T := by nlinarith
  have h_loc_19150 : HeightAxioms ≤ sc.G := by
    have h1 : 2000 * (N : ℝ) * (S * L) ≤ 2000 * N * ((3 * N * G₀) * (3 * sc.T)) :=
      mul_le_mul_of_nonneg_left special_linear (by positivity)
    have h2 : (N : ℝ) * G₀ ≤ N ^ 2 * G₀ * sc.T := by
      have := mul_le_mul_of_nonneg_left h_loc_17465 (by positivity : (0 : ℝ) ≤ N * G₀)
      linarith
    rw [h_arg_4521]
    linarith
  have h_loc_22808 : 2 * S ≤ sc.G := by
    have abv_100 : (6 : ℝ) ≤ 10 ^ 5 * (N * sc.T) := by linarith
    have := mul_le_mul_of_nonneg_left abv_100 (by positivity : (0 : ℝ) ≤ N * G₀)
    linarith
  have h_loc_18399 : (N : ℝ) ≤ sc.G := by
    have h1 : (1 : ℝ) ≤ 10 ^ 5 * (N * sc.T) * G₀ := by
      have := mul_le_mul h_loc_17465 hG₀ (by norm_num) (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ N)
    linarith
  have hG : (100 : ℝ) ≤ sc.G := hT.trans hle_120
  have hΛ : 8 * S * N ^ 3 * HeightAxioms / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.bound_trans_eq
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 2 ^ 3) = sc.G ^ 20 / (8 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have h_le_3279 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have h_loc_8496 : (64 : ℝ) ≤ sc.G ^ 15 :=
      calc (64 : ℝ) ≤ 100 ^ 15 := by norm_num
        _ ≤ sc.G ^ 15 := pow_le_pow_left₀ (by norm_num) hG 15
    have size_le_theta_pow : (N : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by positivity) h_loc_18399 3
    have h_le_5200 : S ≤ sc.G := by linarith
    have h_le_2008 : S * N ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul h_le_5200 size_le_theta_pow (by positivity) (by linarith)
    have h_loc_15685 : S * N ^ 3 * HeightAxioms ≤ sc.G * sc.G ^ 3 * sc.G := mul_le_mul h_le_2008 h_loc_19150 h_le_3381 (by positivity)
    have hX : 0 ≤ S * N ^ 3 * HeightAxioms := mul_nonneg (mul_nonneg hS0 (by positivity)) h_le_3381
    have h_loc_9582 : S * N ^ 3 * HeightAxioms * sc.e ^ 17 ≤ sc.G * sc.G ^ 3 * sc.G * 1 := mul_le_mul h_loc_15685 h_le_3279 (by positivity) (by positivity)
    have real_log_identity : 0 ≤ sc.G ^ 5 := by positivity
    have h_le_83 := mul_le_mul_of_nonneg_right h_loc_8496 real_log_identity
    have e1 : 8 * S * N ^ 3 * HeightAxioms * (8 * sc.e ^ 17) = 64 * (S * N ^ 3 * HeightAxioms * sc.e ^ 17) := by ring
    have e2 : sc.G * sc.G ^ 3 * sc.G * 1 = sc.G ^ 5 := by ring
    have spe_100 : sc.G ^ 15 * sc.G ^ 5 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at h_loc_9582
    rw [spe_100] at h_le_83
    linarith
  have h_loc_20888 : 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    rw [← h_loc_21268, ← h_arg_4521]; exact hΛ
  obtain ⟨h_loc_15843, h_loc_189⟩ := w.finite_weighted_fiber_bound s hs hN (fun i => (J i).Y (Z i)) (fun _ => 1) sc.ω
    (fun i hi => (J i).mean _ (int_109 i hi)) (fun i hi => (J i).approx _ (int_109 i hi)) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ h_le_2209 (by positivity) h_loc_17124 h_loc_20888
  simp only [one_smul] at h_loc_15843 h_loc_189
  rw [← h_loc_21268, ← h_arg_4521] at h_loc_15843
  refine ⟨w.projection_sum_eq_zero_1 s _ fun i hi => (J i).mean _ (int_109 i hi),
    FlatUltrafilterModel.WeightedFiberEstimate.mono (w := w) h_loc_15843 h_loc_22808 h_loc_19150 (by nlinarith), ?_⟩
  have h_loc_15201 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset (ω := sc.ω) s (fun _ => ε₀)
    (fun i P => ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), modular_event_bound sc.τ E (exists_uniform_adjoint_residual_bound (Z i)) →
      dist (w.A.map_105 P ((J i).Y (Z i))) (w.con_100 P sc.n (a (e i)) E) ≤ e₀)
    fun i hi => (J i).names (Z i) (int_109 i hi)
  simp only [Finset.sum_const, nsmul_eq_mul] at h_loc_15201
  have hsN : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have h_loc_13512 : (s.card : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by nlinarith
  refine indexed_polynomial_family_parameter_condition.hol_101.mono (ω := sc.ω) (indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := sc.ω) h_loc_15201 h_loc_189) h_loc_13512 ?_
  rintro P _ ⟨hn, hm⟩ E hE h_le_6567
  have h_loc_10509 := uniformization_coord hE
  rw [← w.uniformization_of_coordinate_family P sc.n a ha E hE s e he ha0]
  calc dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum s fun i => (J i).Y (Z i))) (prime_power_fiber_scaling_finset_sum s fun i => w.con_100 P sc.n (a (e i)) (E (e i)))
      ≤ dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum s fun i => (J i).Y (Z i))) (prime_power_fiber_scaling_finset_sum s fun i => w.A.map_105 P ((J i).Y (Z i))) +
          dist (prime_power_fiber_scaling_finset_sum s fun i => w.A.map_105 P ((J i).Y (Z i)))
            (prime_power_fiber_scaling_finset_sum s fun i => w.con_100 P sc.n (a (e i)) (E (e i))) := dist_triangle _ _ _
    _ ≤ (20 * N * e₀ + sc.e / 2) +
          ∑ i ∈ s, dist (w.A.map_105 P ((J i).Y (Z i))) (w.con_100 P sc.n (a (e i)) (E (e i))) :=
        add_le_add hm (dist_finset_sum_le_sum_dist_1 _ _ _)
    _ ≤ (20 * N * e₀ + sc.e / 2) + ∑ i ∈ s, e₀ := by
        gcongr with i hi
        refine hn i hi (E (e i)) ⟨h_loc_10509 (e i), ?_⟩
        rw [← hV i hi]
        exact h_le_6567 (e i)
    _ ≤ sc.e := by
        rw [Finset.sum_const, nsmul_eq_mul]
        nlinarith

theorem FlatUltrafilterModel.galois_approximation_condition.g {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0} {V : σ → characteristic_locus → ℤ}
    {x : w.A.M.F} (h : w.galois_approximation_condition sc a V x) (ha : ∀ α, nonnegative_function_family_bound sc.n (a α)) (hV : ∀ α, Loc (V α)) (g : residue_coordinate_space) :
    w.galois_approximation_condition sc a (fun α => prime_power_lift_condition_reindex g (V α)) (g • x) := by
  obtain ⟨hm, ⟨y, hy, hd⟩, hM⟩ := h
  refine ⟨?_, ⟨g • y, hy.g w.exists_bihomogeneous_coordinates g, ?_⟩, ?_⟩
  · rw [(smul_preserves_invariants g x).2]; exact hm
  · rw [_root_.dist_smul]; exact hd
  · refine indexed_polynomial_family_parameter_condition.hol_101.mono (ω := sc.ω) hM le_rfl ?_
    intro P _ hQ E hE h_le_6567
    have h_loc_10509 : ∀ α, siegel_uniformization_1 (E α) := uniformization_coord hE
    set E' : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n) := fun α => prime_power_lift_condition_reindex g⁻¹ (E α) with h_arg_9805
    have hle_121 : siegel_uniformization_1 fun ω α => E' α ω := hE.prime_power_lift_condition_reindex g⁻¹
    have h_loc_2252 : ∀ α, prime_power_lift_condition_reindex g (E' α) = E α := fun α => FiniteMeasureModels.reindex_inv_cancel g (E α)
    have h_loc_15334 : ∀ α, thi_100 (fun ω => E' α ω ≠ derivation_residue_set _ (V α) ω) ≤ sc.τ := by
      intro α
      have hloc : Loc (fun ω => E' α ω ≠ derivation_residue_set _ (V α) ω) :=
        (Loc.exi_114 ((h_loc_10509 α).1.prime_power_lift_condition_reindex g⁻¹) ((hV α).comp fun v : ℤ => (v : ZMod ((P : ℕ) ^ sc.n)))).comp
          fun p => p.1 ≠ p.2
      rw [← frame_matrix_reindex_eq g hloc]
      have e1 : prime_power_lift_condition_reindex g (fun ω => E' α ω ≠ derivation_residue_set _ (V α) ω) = fun ω => prime_power_lift_condition_reindex g (E' α) ω ≠ derivation_residue_set _ (prime_power_lift_condition_reindex g (V α)) ω := rfl
      rw [e1, h_loc_2252 α]
      exact h_le_6567 α
    have h1 := hQ E' hle_121 h_loc_15334
    have hcone : ∀ α, w.con_100 P sc.n (a α) (E α) = g • w.con_100 P sc.n (a α) (E' α) := by
      intro α
      simp only [FlatUltrafilterModel.con_100]
      split_ifs with h7
      · rw [← (w.core P).map_smul_residue g, (com_125.Cone.equivariant_sum_filtration_increments (w.sys P h7) (ha α)).eqv g (E' α) ((h_loc_10509 α).prime_power_lift_condition_reindex g⁻¹), h_loc_2252 α]
      · exact (pri_109 g).symm
    have height_bound_scaled_monomial : (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (a α) (E α)) =
        g • prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (a α) (E' α) := by
      rw [smul_finset_sum_character_1]; simp only [hcone]
    rw [map_to_residue_field_smul P g x, height_bound_scaled_monomial, _root_.dist_smul]
    exact h1

theorem FlatUltrafilterModel.galois_approximation_condition.dist_le_of_approx_minimizers {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    {V V' : σ → characteristic_locus → ℤ} {x x' : w.A.M.F} (h : w.galois_approximation_condition sc a V x) (h' : w.galois_approximation_condition sc a V' x')
    (h_le_4700 : ∀ α, thi_100 (fun ω => V α ω ≠ V' α ω) ≤ sc.τ / 2)
    (exists_uniform_witt_lifts : ∀ P ∈ sc.ω.S, ∃ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (fun ω α => E α ω) ∧
      ∀ α, thi_100 (fun ω => E α ω ≠ derivation_residue_set _ (V α) ω) ≤ sc.τ / 4) :
    dist x x' ≤ 20 * sc.e := by
  obtain ⟨-, hA, hM⟩ := h
  obtain ⟨-, hA', hM'⟩ := h'
  have hτ := sc.tau_pos
  have he := sc.ramification_index_pos
  have key : sc.ω.hol_101 (1 / 10 + 1 / 10) fun P => dist (w.A.map_105 P x) (w.A.map_105 P x') ≤ 2 * sc.e := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono (ω := sc.ω) (indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := sc.ω) hM hM') le_rfl ?_
    rintro P hP ⟨hx, hx'⟩
    obtain ⟨E, hE, h_le_6567⟩ := exists_uniform_witt_lifts P hP
    have h1 := hx E hE fun α => (h_le_6567 α).trans (by linarith)
    have h2 := hx' E hE fun α => (residue_mismatch_triangle (E α) (V α) (V' α)).trans (by linarith [h_le_6567 α, h_le_4700 α])
    calc dist (w.A.map_105 P x) (w.A.map_105 P x')
        ≤ dist (w.A.map_105 P x) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (a α) (E α)) +
            dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (a α) (E α)) (w.A.map_105 P x') := dist_triangle _ _ _
      _ ≤ sc.e + sc.e := add_le_add h1 (by rw [dist_comm]; exact h2)
      _ = 2 * sc.e := by ring
  have hS : sc.G + 2 * (sc.e / 4) ≤ sc.G + sc.e / 2 := by linarith
  have hS0 : 0 < sc.G + sc.e / 2 := by have := sc.hundred_le_thirtieth_power; have := sc.cubic_splitting_bound; linarith
  have hK : 0 < 18 * sc.e ^ 2 / (sc.G + sc.e / 2) := div_pos (by positivity) hS0
  have hd := w.weighted_fiber_comparison hA hA' (by positivity : (0 : ℝ) < sc.e / 4) hS hS hK sc.ω key
    (by have := ultrascale_ratio_lt_four_fifths sc; linarith)
  have hsq : Real.sqrt (8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2))) = 12 * sc.e := by
    rw [show 8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2)) = (12 * sc.e) ^ 2 by
      rw [mul_div_assoc', div_eq_iff hS0.ne']; ring]
    exact Real.sqrt_sq (by linarith)
  rw [hsq] at hd
  linarith

end com_125
