module
public import P.SiegelScaleEstimate_M48164
public import P.WeightedExceptionBound_M46911
public import P.DistResidueMapLe_M30227
public import P.PairingSingletonEqIntegral_M94734
public import P.MatrixBoundsOfEntrywiseApprox_M14974
public import P.EventuallyFiltrationDistLe_M15416
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.ExistsUniformWeightPowerBound_M00188
public import P.FiltrationSumProjection_M65838
public import P.SubgradientEstimateOfAntitone_M16153

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.LocalCounting
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}

private theorem cone_norm_le_add_dist {X : Type} [MetricSpace X] [MetricCone X] (a b : X) : isi_100 a ≤ isi_100 b + dist a b := by
  unfold isi_100
  linarith [dist_triangle a b 0]

private theorem sum_step_eq_finset_sup (w : com_125.FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) {p u : w.A.M.F} {R R' B B' δ S : ℝ}
    (hp : IsRat w.d p R B) (hu : IsRat w.d u R' B') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ v, IsRat w.d v (R + R' + 8 * δ) (B + B' + 2000 * S * (2 * S / δ)) ∧ dist v (p ⊞₂ u) ≤ 8 * δ ∧
      ω.hol_101 ((B + B' + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ)) fun P =>
        dist (w.A.map_105 P v) (w.A.map_105 P p ⊞₂ w.A.map_105 P u) ≤ 9 * δ := by
  have hm := paired_integrals_unit w.A
  have hlo_118 : 0 ≤ R := hp.range.nonneg_of_filtration_level hm
  have hS0 : 0 < S := by linarith
  obtain ⟨y', z', hy', hz', hfin, hrange, hD, h_loc_22551⟩ :=
    w.exists_nearby_pair (x := p) (x' := u) ⟨p, hp, (dist_self p).le⟩ ⟨u, hu, (dist_self u).le⟩ hδ hS hS'
  have h_loc_12911 := Mri_100.abs_sub_le_dist_of_normalized hm y' p
  have h_le_8158 := Mri_100.abs_sub_le_dist_of_normalized hm z' u
  rw [hp.mean, sub_zero] at h_loc_12911
  rw [hu.mean, sub_zero] at h_le_8158
  have h_loc_21451 : |(y' ⊞₂ z').mul_volume_ball_le_lintegral_of_circle_average| ≤ 4 * δ := by
    rw [Mri_100.filtration_sum_projection]
    have := abs_add_le y'.mul_volume_ball_le_lintegral_of_circle_average z'.mul_volume_ball_le_lintegral_of_circle_average
    linarith
  have hc := SiegelGeneratorStep.dist_normalized_eq_abs_shift (y' ⊞₂ z')
  have h_ne_zero_1195 := MetricCone.dist_translate_scaled_sum y' z' p u
  refine ⟨(y' ⊞₂ z').exists_maximal_ideal_of_valuation, ?_, ?_, ?_⟩
  · refine (IsRat.exists_maximal_ideal_of_valuation w.exists_bihomogeneous_coordinates hfin hrange).mono ?_ hD
    linarith
  · linarith [dist_triangle (y' ⊞₂ z').exists_maximal_ideal_of_valuation (y' ⊞₂ z') (p ⊞₂ u)]
  · have hK : 0 < δ ^ 2 / (8 * S) := by positivity
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (h_loc_22551 ω _ hK) le_rfl ?_
    rintro P - ⟨h1, -⟩
    have hsq : 8 * S * (δ ^ 2 / (8 * S)) = δ ^ 2 := by field_simp
    rw [hsq] at h1
    have h_loc_21736 : dist (w.A.map_105 P (y' ⊞₂ z')) (w.A.map_105 P y' ⊞₂ w.A.map_105 P z') ≤ δ := by
      nlinarith [dist_nonneg (x := w.A.map_105 P (y' ⊞₂ z')) (y := w.A.map_105 P y' ⊞₂ w.A.map_105 P z')]
    have r1 := dist_map_to_residue_field_le P (y' ⊞₂ z').exists_maximal_ideal_of_valuation (y' ⊞₂ z')
    have r2 := dist_map_to_residue_field_le P y' p
    have add_le_mul_add_div := dist_map_to_residue_field_le P z' u
    have mul_pow_add_sq_le := MetricCone.dist_translate_scaled_sum (w.A.map_105 P y') (w.A.map_105 P z') (w.A.map_105 P p) (w.A.map_105 P u)
    linarith [dist_triangle4 (w.A.map_105 P (y' ⊞₂ z').exists_maximal_ideal_of_valuation) (w.A.map_105 P (y' ⊞₂ z'))
      (w.A.map_105 P y' ⊞₂ w.A.map_105 P z') (w.A.map_105 P p ⊞₂ w.A.map_105 P u)]

private theorem exists_rational_prefix_approximation (w : com_125.FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) {N : ℕ} {u : ℕ → w.A.M.F} {R δ S : ℝ}
    (hu : ∀ i < N, IsRat w.d (u i) R R) (hδ : 0 < δ) (hS : N * (R + 8 * δ) + R + 2 * δ ≤ S) :
    ∀ j ≤ N, ∃ p, IsRat w.d p (j * (R + 8 * δ)) (j * (R + 2000 * S * (2 * S / δ))) ∧
      dist p (PrimeLocalAnalysis.large_parameter_bound_add u j) ≤ j * (8 * δ) ∧
      ω.hol_101 (j * (N * (R + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ))) fun P =>
        dist (w.A.map_105 P p) (PrimeLocalAnalysis.large_parameter_bound_add (fun i => w.A.map_105 P (u i)) j) ≤ j * (9 * δ) := by
  have hm := paired_integrals_unit w.A
  have prime_bound_le : 0 ≤ δ := hδ.le
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using IsRat.exists_bounded_local_ideal_expansion w.exists_bihomogeneous_coordinates
    · simp [PrimeLocalAnalysis.large_parameter_bound_add]
    · simpa [PrimeLocalAnalysis.large_parameter_bound_add] using
        indexed_polynomial_family_parameter_condition.holds_outside_small_exception_of_forall ω (Q := fun P => dist (w.A.map_105 P 0) 0 ≤ 0) fun P _ => dist_reduction_zero_le_zero P
  | succ j ih =>
    intro hj
    obtain ⟨p, hp, hd, hmo⟩ := ih (by omega)
    have h_le_4657 : j < N := by omega
    have hlo_118 : 0 ≤ R := (hu j h_le_4657).range.nonneg_of_filtration_level hm
    have h_loc_21189 : ((j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast h_le_4657
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hS1 : j * (R + 8 * δ) + 2 * δ ≤ S := by nlinarith
    have hS2 : R + 2 * δ ≤ S := by nlinarith
    have hS0 : 0 < S := by linarith
    obtain ⟨v, wed_100, h_loc_15804, hvm⟩ := sum_step_eq_finset_sup w ω hp (hu j h_le_4657) hδ hS1 hS2
    set H := R + 2000 * S * (2 * S / δ) with hH
    have h_ne_zero_173 : 0 ≤ H := by positivity
    have h_le_72 : 0 < δ ^ 2 / (8 * S) * ω.Λ := mul_pos (by positivity) ω.lambda_pos
    refine ⟨v, wed_100.mono (by push_cast; nlinarith) (by push_cast; nlinarith), ?_, ?_⟩
    · have e : PrimeLocalAnalysis.large_parameter_bound_add u (j + 1) = PrimeLocalAnalysis.large_parameter_bound_add u j ⊞₂ u j := rfl
      rw [e]
      have := MetricCone.dist_translate_scaled_sum p (u j) (PrimeLocalAnalysis.large_parameter_bound_add u j) (u j)
      rw [dist_self] at this
      push_cast
      linarith [dist_triangle v (p ⊞₂ u j) (PrimeLocalAnalysis.large_parameter_bound_add u j ⊞₂ u j)]
    · have h_loc_20222 : j * H + R + 2000 * S * (2 * S / δ) ≤ N * H := by nlinarith
      have h_loc_20991 : (j * H + R + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ) ≤
          N * H / (δ ^ 2 / (8 * S) * ω.Λ) := div_le_div_of_nonneg_right h_loc_20222 h_le_72.le
      refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω hmo hvm) (by push_cast; nlinarith) ?_
      rintro P - ⟨h1, h2⟩
      have e : PrimeLocalAnalysis.large_parameter_bound_add (fun i => w.A.map_105 P (u i)) (j + 1)  =
          PrimeLocalAnalysis.large_parameter_bound_add (fun i => w.A.map_105 P (u i)) j ⊞₂ w.A.map_105 P (u j) := rfl
      rw [e]
      have := MetricCone.dist_translate_scaled_sum (w.A.map_105 P p) (w.A.map_105 P (u j)) (PrimeLocalAnalysis.large_parameter_bound_add (fun i => w.A.map_105 P (u i)) j)
        (w.A.map_105 P (u j))
      rw [dist_self] at this
      push_cast
      linarith [dist_triangle (w.A.map_105 P v) (w.A.map_105 P p ⊞₂ w.A.map_105 P (u j))
        (PrimeLocalAnalysis.large_parameter_bound_add (fun i => w.A.map_105 P (u i)) j ⊞₂ w.A.map_105 P (u j))]

private theorem rational_family_small_exception (w : com_125.FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) {N : ℕ} (hN : 0 < N) {u : ℕ → w.A.M.F} {R δ S : ℝ}
    (hu : ∀ i < N, IsRat w.d (u i) R R) (hδ : 0 < δ) (hS : N * (R + 8 * δ) + R + 2 * δ ≤ S) :
    ω.hol_101 (N * (N * (R + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ))) fun P =>
      isi_100 (finite_sequence_average (fun i => w.A.map_105 P (u i)) N) ≤ isi_100 (finite_sequence_average u N) + 17 * δ := by
  obtain ⟨p, -, hpd, projection_intertwines_matrix⟩ := exists_rational_prefix_approximation w ω hu hδ hS N le_rfl
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω projection_intertwines_matrix le_rfl ?_
  rintro P - h
  have log_size_le : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : isi_100 (finite_sequence_average (fun i => w.A.map_105 P (u i)) N) =
      (N : ℝ)⁻¹ * isi_100 (PrimeLocalAnalysis.large_parameter_bound_add (fun i => w.A.map_105 P (u i)) N) := by
    unfold finite_sequence_average; rw [gauss_valuation_smul]; simp
  have e2 : isi_100 (finite_sequence_average u N) = (N : ℝ)⁻¹ * isi_100 (PrimeLocalAnalysis.large_parameter_bound_add u N) := by
    unfold finite_sequence_average; rw [gauss_valuation_smul]; simp
  have a1 := cone_norm_le_add_dist (PrimeLocalAnalysis.large_parameter_bound_add (fun i => w.A.map_105 P (u i)) N) (w.A.map_105 P p)
  have a2 := cone_norm_le_add_dist p (PrimeLocalAnalysis.large_parameter_bound_add u N)
  rw [(residue_map_preserves_invariants P p).2] at a1
  rw [dist_comm] at a1
  have hb : isi_100 (PrimeLocalAnalysis.large_parameter_bound_add (fun i => w.A.map_105 P (u i)) N) ≤ isi_100 (PrimeLocalAnalysis.large_parameter_bound_add u N) + N * (17 * δ) := by
    linarith
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left hb (inv_nonneg.2 log_size_le.le)
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ log_size_le.ne', one_mul] at this
  exact this

private theorem exists_flat_measure_of_even_prime_power (w : com_125.FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) {v : w.A.M.F} {R B : ℝ} (wed_100 : IsRat w.d v R B)
    {N : ℕ} (hN : 0 < N) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ u : ℕ → w.A.M.F, (∀ i < N, IsRat w.d (u i) R B) ∧ dist (finite_sequence_average u N) (exi_148 v) ≤ ε + 2 * R / Real.sqrt N ∧
      ω.hol_101 σ fun P => dist (finite_sequence_average (fun i => w.A.map_105 P (u i)) N) (exi_148 (w.A.map_105 P v)) ≤
        ε + 2 * R / Real.sqrt (N * σ) := by
  classical
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by nlinarith
  set Z : characteristic_locus → ℕ := fun _ => 0 with h_diff_52
  have int_109 : Loc Z := ⟨∅, by intro x y _; rfl⟩
  have h_loc_21909 : isi_100 v ≤ R := (wed_100.range.exists_uniform_weight_power_bound (paired_integrals_unit _)).1
  have hlo_118 : 0 ≤ R := wed_100.range.nonneg_of_filtration_level (paired_integrals_unit _)
  have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast hN
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨I, hI₀, hIP⟩ := ((Lift.eventually_filtration_dist_le_1 int_109 v hε2).and
    ((Filter.eventually_all_finset ω.S).2 fun P _ => Lift.eventually_filtration_dist_le_1 int_109 (w.A.map_105 P v) hε2)).exists
  have : Finite (Lift.finite_coordinate_stabilizer Z I) := Lift.finite_coordinate_stabilizer_finite Z I
  let : Fintype (Lift.finite_coordinate_stabilizer Z I) := Fintype.ofFinite _
  let f₀ : (Fin N → Lift.finite_coordinate_stabilizer Z I) → ℝ := fun θ =>
    dist (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ v) N) (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) v) ^ 2
  let f : Nat.Primes → (Fin N → Lift.finite_coordinate_stabilizer Z I) → ℝ := fun P θ =>
    dist (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ (w.A.map_105 P v)) N) (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) (w.A.map_105 P v)) ^ 2
  have e₀ : (𝔼 θ, f₀ θ) ≤ R ^ 2 / N := Lift.expected_sq_dist_average_le _ h_loc_21909 hN
  have component_mul_projection_apply : ∀ P, (𝔼 θ, f P θ) ≤ R ^ 2 / N := fun P =>
    Lift.expected_sq_dist_average_le _ (by rw [(residue_map_preserves_invariants P v).2]; exact h_loc_21909) hN
  have hE : (𝔼 θ, (f₀ θ + ∑ P ∈ ω.S, ω.w P * f P θ)) ≤ 2 * (R ^ 2 / N) := by
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    have h : ∑ P ∈ ω.S, (𝔼 θ, ω.w P * f P θ) ≤ ∑ P ∈ ω.S, ω.w P * (R ^ 2 / N) := by
      refine Finset.sum_le_sum fun P _ => ?_
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (component_mul_projection_apply P) (ω.nonneg P)
    rw [← Finset.sum_mul, ω.sum_fiber_eq_sum_sigma, one_mul] at h
    linarith
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hE
  have hf₀ : f₀ θ ≤ 2 * (R ^ 2 / N) :=
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (sq_nonneg _))) hθ
  have hfP : ∑ P ∈ ω.S, ω.w P * f P θ ≤ 2 * (R ^ 2 / N) := le_trans (le_add_of_nonneg_left (sq_nonneg _)) hθ
  have h_mem_710 : 0 ≤ R ^ 2 / N := by positivity
  have hu : ∀ i < N, IsRat w.d (Lift.residue_orbit_step θ v i) R B := fun i hi => by
    unfold Lift.residue_orbit_step
    simp only [hi, ↓reduceDIte]
    exact wed_100.g w.exists_bihomogeneous_coordinates _
  have hpr : ∀ u : w.A.M.F, filtration_level_condition_bounded_filtration_map Z u = exi_148 u := fun u => bounded_filtration_map_const 0 u
  have h_loc_18042 : ∀ P : Nat.Primes, ∀ u : (w.A.res P).M.F, filtration_level_condition_bounded_filtration_map Z u = exi_148 u := fun P u => bounded_filtration_map_const 0 u
  refine ⟨Lift.residue_orbit_step θ v, hu, ?_, ?_⟩
  · have hsq : (2 * R / Real.sqrt N) ^ 2 = 4 * (R ^ 2 / N) := by rw [div_pow, Real.sq_sqrt h_le_1119.le]; ring
    have h₁ : dist (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ v) N) (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) v) ≤ 2 * R / Real.sqrt N :=
      key _ _ dist_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by rw [hsq]; show f₀ θ ≤ _; linarith)
    have h₂ := hI₀
    rw [hpr] at h₂
    linarith [dist_triangle (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ v) N) (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) v) (exi_148 v)]
  · set t : ℝ := 2 * (R ^ 2 / N) / σ + (ε / 2) ^ 2 with h_arg_6956
    have h_le_764 : 0 ≤ 2 * (R ^ 2 / N) / σ := div_nonneg (by positivity) hσ.le
    have ht : 0 < t := add_pos_of_nonneg_of_pos h_le_764 (by positivity)
    have hMk := weighted_exception_bound ω (f := fun P => f P θ) (fun P => sq_nonneg _) ht hfP
    have h_loc_20095 : 2 * (R ^ 2 / N) / t ≤ σ := by
      rw [div_le_iff₀ ht, h_arg_6956, mul_add, mul_comm σ (2 * (R ^ 2 / N) / σ), div_mul_cancel₀ _ hσ.ne']
      have : 0 ≤ (ε / 2) ^ 2 * σ := by positivity
      linarith
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hMk h_loc_20095 fun P hP hQ => ?_
    have e : (fun i => w.A.map_105 P (Lift.residue_orbit_step θ v i)) = Lift.residue_orbit_step θ (w.A.map_105 P v) :=
      funext fun i => Lift.residue_map_orbit_step P θ v i
    rw [e]
    have h_le_5838 : 0 ≤ (N : ℝ) * σ := mul_nonneg h_le_1119.le hσ.le
    have hx : (2 * R / Real.sqrt (N * σ)) ^ 2 = 4 * (R ^ 2 / N) / σ := by
      rw [div_pow, Real.sq_sqrt h_le_5838]; ring
    have hx0 : 0 ≤ 2 * R / Real.sqrt (N * σ) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h₄ : dist (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ (w.A.map_105 P v)) N)
        (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) (w.A.map_105 P v)) ≤ 2 * R / Real.sqrt (N * σ) + ε / 2 := by
      refine key _ _ dist_nonneg (by positivity) ?_
      have h₅ : f P θ ≤ t := hQ
      have : 4 * (R ^ 2 / N) / σ = 2 * (2 * (R ^ 2 / N) / σ) := by ring
      nlinarith [mul_nonneg hx0 hε2.le]
    have h₆ := hIP P hP
    rw [h_loc_18042 P] at h₆
    linarith [dist_triangle (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ (w.A.map_105 P v)) N)
      (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) (w.A.map_105 P v)) (exi_148 (w.A.map_105 P v))]

theorem bounded_siegel_parameter_estimate (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hΛ : (sc.G * sc.T) ^ 280 ≤ sc.ω.Λ) {Γ : Type} [Fintype Γ] {X : characteristic_locus → Γ} (hX : siegel_uniformization_1 X) {x : w.A.M.F}
    (hx0 : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (h_loc_23044 : bou_100 X x) {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hxR : w.WeightedFiberEstimate x sc.G sc.G o) :
    sc.ω.hol_101 (prime_power_residue_family_condition.neg_mul_error_bound sc 1) fun P => isi_100 (exi_148 (w.A.map_105 P x)) ≤ 4 * o + prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by
  obtain ⟨y, hy, hyx⟩ := hxR
  obtain ⟨hδ, hN, h_loc_20222, eval2_smul_of_is_homogeneous⟩ := ExtendedRiemannHypothesis_1.MatrixSeparation.ultrascale_epsilon_bound hT
  set ε := prime_power_residue_family_condition.neg_mul_error_bound sc 1 with h_loc_25206
  set δ := ε / 100 with h_loc_7233
  set N := ⌈sc.G ^ 2 * sc.T ^ 2⌉₊ with h_loc_1758
  set S := N * (sc.G + 8 * δ) + sc.G + 2 * δ with hSd
  have hε0 : 0 < ε / 2 := by linarith
  have h_le_1001 : 0 ≤ o := dist_nonneg.trans hyx
  have h_ne_zero_63 : isi_100 (exi_148 x) ≤ 0 := by
    have := SiegelGeneratorStep.projector_value_le_add_dist x
    rw [hx0, abs_zero] at this
    exact this
  have hy0 : isi_100 (exi_148 y) ≤ o := by
    have := ModularMeasures.projector_value_le_add_dist y x
    linarith
  obtain ⟨u, hu, hud, hum⟩ := exists_flat_measure_of_even_prime_power w sc.ω hy hN hε0 hδ
  have h_loc_10644 := rational_family_small_exception w sc.ω hN hu hδ le_rfl
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω hum h_loc_10644) h_loc_20222 ?_
  rintro P - ⟨h1, h2⟩
  have a1 := ModularMeasures.projector_value_le_add_dist (w.A.map_105 P x) (w.A.map_105 P y)
  have a2 := dist_map_to_residue_field_le P x y
  have a3 := cone_norm_le_add_dist (exi_148 (w.A.map_105 P y)) (finite_sequence_average (fun i => w.A.map_105 P (u i)) N)
  have le_one_sub_inv_mul := cone_norm_le_add_dist (finite_sequence_average u N) (exi_148 y)
  rw [dist_comm] at a3
  rw [dist_comm y x] at hyx
  linarith

end ExtendedRiemannHypothesis_1.Full_1.LocalCounting
