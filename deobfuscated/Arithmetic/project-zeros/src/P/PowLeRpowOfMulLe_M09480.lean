module
public import P.CardCarryPairsLe_M88407
public import P.PrimePowerScaleBound_M15733
public import P.IntegerWeightFamilyBound_M88267
public import P.SiegelUniformizationFstOfProd_M67785
public import P.NonnegOfInvariantApproximation_M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem pow_le_rpow_of_mul_le {Θ T : ℝ} {K j r : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ K ≤ T) (hr : r ≠ 0) (hj : j * r ≤ K) :
    Θ ^ j ≤ T ^ (1 / r : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  calc Θ ^ j = ((Θ ^ j) ^ r) ^ ((r : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by positivity) hr).symm
    _ ≤ (Θ ^ K) ^ ((r : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact pow_le_pow_right₀ hΘ hj) (by positivity)
    _ ≤ T ^ ((r : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hT (by positivity)
    _ = T ^ (1 / r : ℝ) := by rw [one_div]

theorem rpow_add_log_le_rpow {Θ T : ℝ} {K : ℕ} (hΘ : 100 ≤ Θ) (hT : Θ ^ K ≤ T) (hK : 20000 ≤ K) :
    T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ) := by
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_loc_3325 : Θ ^ 10 ≤ T ^ (1 / 2000 : ℝ) := by
    have h := pow_le_rpow_of_mul_le (j := 10) (r := 2000) h_le_5806 hT (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have adj_101 : 0 < T := lt_of_lt_of_le (by positivity) hT
  set x := T ^ (1 / 2000 : ℝ) with hx
  have hxpos : 0 < x := by positivity
  have hsq : T ^ (1 / 1000 : ℝ) = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
  have exh_100 : Real.log x = 1 / 2000 * Real.log T := Real.log_rpow adj_101 _
  have h_le_2154 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have h_loc_15676 : (42001 : ℝ) ≤ x :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 10)) h_loc_3325
  rw [hsq]
  nlinarith

theorem lex_product_le_two {τ h : ℝ} (h_loc_6163 : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hh : τ * h ≤ 1) : int_to_lex_product τ h ≤ 2 := by
  unfold int_to_lex_product
  have neg_three_quarters_lt_im : τ ^ ((3 : ℝ) / 4) ≤ 1 := Real.rpow_le_one h_loc_6163 hτ₁ (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h4]
  exact Real.sqrt_le_sqrt (by linarith)

theorem error_mul_small_power_le_one {sc : RationalUltrascale} {k : ℕ} (hk : k ≤ 6) : prime_power_residue_family_condition.neg_mul_error_bound sc k * sc.T ^ (1 / 2000 : ℝ) ≤ 1 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  rw [← Real.rpow_add adj_101]
  apply Real.rpow_le_one_of_one_le_of_nonpos pol_110
  have : (1 / 3 : ℝ) ^ 6 ≤ (1 / 3 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  norm_num at this ⊢
  linarith

theorem exists_small_error_index (sc : RationalUltrascale) (k : ℕ) : 0 < prime_power_residue_family_condition.neg_mul_error_bound sc k ∧ prime_power_residue_family_condition.neg_mul_error_bound sc k ≤ 1 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  refine ⟨Real.rpow_pos_of_pos adj_101 _, Real.rpow_le_one_of_one_le_of_nonpos pol_110 ?_⟩
  have : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := by positivity
  linarith

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem mem_log_interval {g : FiniteSetWithZeroAndFinset} {i₀ kl linear_approximation_filter k row j : ℕ} {μ : ℝ} (h : ball_row_profile g i₀ kl linear_approximation_filter k row j μ ≠ 0) :
    ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter), μ ∈ g.tendsto_centered_value_log i := by
  by_contra eva_108
  push_neg at eva_108
  apply h
  unfold ball_row_profile
  refine Finset.sum_eq_zero fun i hi => ?_
  split_ifs
  · simp [Set.indicator, eva_108 i hi]
  · rfl

theorem exists_residue_cell_estimate_1 {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {i₀ kl linear_approximation_filter m q : ℕ} [NeZero q] (hK : i₀ + linear_approximation_filter ≤ g.K)
    (hs : finite_ball_condition w sc g i₀ kl linear_approximation_filter m q) (d row : ℕ) :
    ∃ ζ : ResidueCellEstimate w sc q (iterate_ball_bound g i₀ kl linear_approximation_filter m d row), prime_power_residue_family_condition.ResidueMomentBounds ζ := by
  obtain ⟨hst, hon, hle⟩ := row_error_le_profile (kl := kl) hK (n := m) le_rfl d row
  obtain ⟨-, -, hei_103⟩ := ball_row_profile_dichotomy (kl := kl) (row := row) hK (n := m) (k := m) le_rfl
  refine (hs _ hst hon (fun j μ => ?_) (fun j μ eva_108 => ?_)).2
  · exact (hle j μ).trans (by rcases hei_103 j μ with h | h <;> simp [h])
  · exact mem_log_interval fun h0 => eva_108 (le_antisymm ((hle j μ).trans h0.le) (by positivity))

theorem exists_residue_cell_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {i₀ kl linear_approximation_filter m k q κ : ℕ} [NeZero q] (hK : i₀ + linear_approximation_filter ≤ g.K)
    (global_bound_of_local_estimates_1 : k ≤ m) (hs : finite_ball_condition w sc g i₀ kl linear_approximation_filter m q) (β : NormalizedWeightCoordinates κ k) :
    ∃ ζ : ResidueCellEstimate w sc q (normalized_ball_weight g i₀ kl linear_approximation_filter β), prime_power_residue_family_condition.ResidueMomentBounds ζ := by
  obtain ⟨hst, hon, hei_103⟩ := ball_row_profile_dichotomy (kl := kl) (row := β.2) hK (n := m) (k := k) global_bound_of_local_estimates_1
  refine (hs _ hst hon (fun j μ => ?_) (fun j μ eva_108 => mem_log_interval eva_108)).2
  rcases hei_103 j μ with h | h <;> simp [ball_profile_eq_row_profile, h]

theorem normalized_weight_modulus_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {i₀ kl linear_approximation_filter m k q κ : ℕ} [NeZero q] (hK : i₀ + linear_approximation_filter ≤ g.K)
    (global_bound_of_local_estimates_1 : k ≤ m) (hs : finite_ball_condition w sc g i₀ kl linear_approximation_filter m q) (β : NormalizedWeightCoordinates κ k) (Q₀ : ℕ) [NeZero Q₀]
    (h₁ : sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₀) (h₂ : Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Nonempty (w.InvariantPairApproximation sc Q₀ (normalized_ball_weight g i₀ kl linear_approximation_filter β)) := by
  obtain ⟨hst, hon, hei_103⟩ := ball_row_profile_dichotomy (kl := kl) (row := β.2) hK (n := m) (k := k) global_bound_of_local_estimates_1
  refine (hs _ hst hon (fun j μ => ?_) (fun j μ eva_108 => mem_log_interval eva_108)).1 Q₀ h₁ h₂
  rcases hei_103 j μ with h | h <;> simp [ball_profile_eq_row_profile, h]

theorem nat_cast_pos_of_ne_zero (n : ℕ) [NeZero n] : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)

theorem siegel_coordinate_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {κ m N Q q' i₀ kl linear_approximation_filter : ℕ} [NeZero N] [NeZero Q]
    [NeZero q'] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} {ξ : Inv_100 w (EquivariantDomainMap 𝓔 N)} {δ₀ δ₁ S Λ e τ : ℝ}
    (hmn : m ≤ sc.n) (hK : i₀ + linear_approximation_filter ≤ g.K) (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc)
    (h_loc_2028 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hcard : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_le_313 : finite_ball_condition w sc g i₀ kl linear_approximation_filter m Q) (hsq : finite_ball_condition w sc g i₀ kl linear_approximation_filter m q')
    (hq : (q' : ℝ) * sc.T ^ 10 ≤ Q) (hQ : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ))
    (hM : FiniteIndexData.dist_le_of_observable_family_close ξ S Λ e) (h_loc_6163 : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hτ : ((κ * (m + 1) * q' : ℕ) : ℝ) ≤ τ * Q)
    (h0 : ∀ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc Q (normalized_ball_weight g i₀ kl linear_approximation_filter α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
      Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := Q)) ξ (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (ζ α).toInv_100)) δ₀)
    (hk : ∀ k, k < m → ∀ ζ : ∀ β : NormalizedWeightCoordinates κ k, ResidueCellEstimate w sc q' (normalized_ball_weight g i₀ kl linear_approximation_filter β), (∀ β, prime_power_residue_family_condition.ResidueMomentBounds (ζ β)) →
      Le (marked_fiber_weight (k := k) 𝓔 N (N₁ := q')) ξ
        (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 ((m - k : ℕ) : ℝ≥0)) (Inv_100.smul ((4 * m + k : ℕ) : ℝ≥0) (Inv_100.wei_100 fun β => (ζ β).toInv_100)))
        δ₁) :
    ∀ d, d ≤ m → ∀ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc Q (iterate_ball_bound g i₀ kl linear_approximation_filter m d α.2), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
      Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := Q)) ξ (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (ζ α).toInv_100))
        (δ₀ + d * (δ₁ + e + Λ * int_to_lex_product τ S + 2 * (5 * m * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 * √((κ * (m + 1) : ℕ) : ℝ))))) := by
  intro d
  induction d with
  | zero =>
    intro _ ζ hζ
    exact FiniteIndexData.family_le_mono (h0 ζ hζ) (by simp)
  | succ d ih =>
    intro hd ζ hζ
    set k := m - (d + 1) with h_arg_1200
    have entry_bound_and_exists_pullback : k + (d + 1) = m := by omega
    have global_bound_of_local_estimates_1 : k < m := by omega
    choose ζ₁ hζ₁ using fun α : NormalizedWeightCoordinates κ m => exists_residue_cell_estimate_1 (kl := kl) hK h_le_313 d α.2
    choose ζ₂ hζ₂ using fun β : NormalizedWeightCoordinates κ k => exists_residue_cell_estimate (kl := kl) hK global_bound_of_local_estimates_1.le hsq β
    have h_loc_11977 : ((κ * (k + 1) * q' : ℕ) : ℝ) ≤ τ * Q := by
      refine le_trans ?_ hτ
      exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have h1 := joint_residue_estimate (ih (by omega) ζ₁ hζ₁) (hk k global_bound_of_local_estimates_1 ζ₂ hζ₂) hM h_loc_6163 hτ₁ h_loc_11977
    have h2 := FiniteIndexData.le_of_square_corner_bounds h1
      (prime_power_scale_bound entry_bound_and_exists_pullback hmn hK hT h_loc_2028 hcard h_le_313 hsq hq hQ ζ₁ ζ₂ ζ hζ₁ hζ₂ hζ)
    refine FiniteIndexData.family_le_mono h2 (le_of_eq ?_)
    push_cast
    ring

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

def residue_estimate_condition_2 (C c : ℕ) : Prop :=
  ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc →
    ∀ (ε Θ : ℝ) (r κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → r ≤ sc.n → (r : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
      ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ), kl ≤ i₀ → i₀ + linear_approximation_filter ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → linear_approximation_filter = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ m : ℕ, 1 ≤ m → m ≤ r →
    ∃ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (domain_weight_vector 𝓔 N) ∧
      (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        FiniteIndexData.SquareCornerBounds (SurjectiveParabolicLieEndomorphism (w := w) 𝓔 N ϖ R) (FiniteIndexData.square_corner_bounds_map (5 * m : ℝ≥0) id (lattice_span_locus_mono 𝓔 N ϖ R))
            (prime_power_residue_family_condition.neg_mul_error_bound sc 6) ∧
          ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
          (∀ (α : NormalizedWeightCoordinates κ m) (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q →
            Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.InvariantPairApproximation sc Q (normalized_ball_weight g i₀ kl linear_approximation_filter α))) →
          ∀ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc N₁ (normalized_ball_weight g i₀ kl linear_approximation_filter α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
            Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := N₁)) (lattice_span_locus_mono (w := w) 𝓔 N ϖ R)
              (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (ζ α).toInv_100)) (C * r ^ 2 * √(ε * κ))

def uniform_residue_estimate_condition (C₁ c₁ : ℕ) : Prop :=
  ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {ε Θ : ℝ} {κ m k N MonotoneOrbitBounds q' : ℕ} [NeZero N] [NeZero MonotoneOrbitBounds] [NeZero q']
      {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} {h_arg_8394 : Finset (NormalizedWeightCoordinates κ k → ℤ)} {ϖ : ℝ≥0} {R i₀ kl linear_approximation_filter : ℕ} {δ : ℝ},
    FiniteMeasureScaleBounds c sc g → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (domain_weight_vector 𝓔 N) →
    (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    Θ ^ (1000 * C) ≤ sc.T → 1 ≤ k → k < m → Function.Injective (domain_weight_vector h_arg_8394 MonotoneOrbitBounds) → h_arg_8394.Nonempty →
    (∀ x α, |(domain_weight_vector h_arg_8394 MonotoneOrbitBounds x α : ℝ)| ≤ MonotoneOrbitBounds * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C) →
    (MonotoneOrbitBounds : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 ≤ N → (q' : ℝ) * sc.T ^ c ≤ MonotoneOrbitBounds →
    FiniteIndexData.dist_le_of_observable_family_close (lattice_span_locus_mono (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (prime_power_residue_family_condition.neg_mul_error_bound sc 7) →
    FiniteIndexData.SquareCornerBounds (SurjectiveParabolicLieEndomorphism (w := w) h_arg_8394 MonotoneOrbitBounds ϖ R) (FiniteIndexData.square_corner_bounds_map (5 * k : ℝ≥0) id (lattice_span_locus_mono h_arg_8394 MonotoneOrbitBounds ϖ R)) (prime_power_residue_family_condition.neg_mul_error_bound sc 6) → 0 ≤ δ →
    ∀ ζ : ∀ β : NormalizedWeightCoordinates κ k, ResidueCellEstimate w sc q' (normalized_ball_weight g i₀ kl linear_approximation_filter β), (∀ β, prime_power_residue_family_condition.ResidueMomentBounds (ζ β)) →
    Le (twist_equivariant_map (𝓔 := h_arg_8394) (N₁ := q')) (lattice_span_locus_mono (w := w) h_arg_8394 MonotoneOrbitBounds ϖ R)
      (Inv_100.smul (5 * k : ℝ≥0) (Inv_100.wei_100 fun β => (ζ β).toInv_100)) δ →
    Le (marked_fiber_weight (k := k) 𝓔 N (N₁ := q')) (lattice_span_locus_mono (w := w) 𝓔 N ϖ R)
      (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 ((m - k : ℕ) : ℝ≥0)) (Inv_100.smul ((4 * m + k : ℕ) : ℝ≥0) (Inv_100.wei_100 fun β => (ζ β).toInv_100)))
      (C₁ * (δ + (m + 1) * prime_power_residue_family_condition.neg_mul_error_bound sc 7))

theorem combine_residue_estimates {polynomial_index_type_3 cF CompatibleRealComplexCoordinates nat_matrix_to_real C K₀ c : ℕ} (hFs : residue_estimate_condition_2 polynomial_index_type_3 cF) (hrank : uniform_residue_estimate_condition CompatibleRealComplexCoordinates nat_matrix_to_real)
    (hCF : polynomial_index_type_3 ≤ C) (projective_scalar_extension : CompatibleRealComplexCoordinates ≤ C) (hcF : cF ≤ K₀) (hcR : nat_matrix_to_real ≤ K₀) (hlo_156 : 10 ≤ K₀) (hKc : 2 * K₀ + 4 ≤ c)
    (integral_finset : (1 : ℝ) ≤ C) {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (hR : FiniteMeasureScaleBounds K₀ sc g)
    (h_loc_23403 : (g.β * sc.T) ^ cF ≤ sc.G) (h_arg_9260 : sc.G ^ cF ≤ sc.ω.Λ) (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc)
    {ε Θ : ℝ} {κ m k : ℕ} (hε : 0 < ε) (congruent_one_pow : ε ≤ 1 / 10) (hη : g.η ≤ 1 / 10) (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊)
    (h_le_1469 : (1 : ℝ) ≤ κ) (hmn : m ≤ sc.n) (h_loc_10017 : (m : ℝ) ≤ Θ) (h_loc_6687 : (κ : ℝ) ≤ Θ) (h_le_7869 : ε⁻¹ ≤ Θ)
    (hY : Real.log sc.Y ≤ Θ) (hΘ : 100 ≤ Θ) (h_loc_16224 : (C : ℝ) ≤ Θ) (h_loc_19580 : Θ ^ K₀ ≤ sc.T)
    (h_le_2271 : Θ ^ (1000 * C) ≤ sc.T) {ϖ : ℝ≥0} {i₀ kl linear_approximation_filter : ℕ} (exists_compatible_local_transform : kl ≤ i₀) (h_loc_10353 : i₀ + linear_approximation_filter ≤ g.K)
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (h_loc_13998 : linear_approximation_filter = ⌈Real.log 2 / g.η⌉₊)
    (h_le_1483 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) {N : ℕ} [NeZero N] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)}
    (hinj : Function.Injective (domain_weight_vector 𝓔 N)) (log_height_le_of_size_bound : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C)
    (h_le_5243 : Real.log N ≤ Θ) (h_le_5949 : sc.T ^ K₀ ≤ N) {R : ℕ} (hR1 : (ϖ : ℝ) * Θ ^ C ≤ R) (h_le_389 : (R : ℝ) ≤ ϖ * sc.T)
    (hM : FiniteIndexData.dist_le_of_observable_family_close (lattice_span_locus_mono (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (prime_power_residue_family_condition.neg_mul_error_bound sc 7))
    {N₁ : ℕ} [NeZero N₁] (hN₁ : (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N)
    (h_loc_16035 : ((polynomial_index_type_3 : ℝ) / ε) ^ k * sc.T ^ cF ≤ N₁) (hs : finite_ball_condition w sc g i₀ kl linear_approximation_filter m N₁)
    (val_151 : 1 ≤ k) (global_bound_of_local_estimates_1 : k < m)
    (ζ : ∀ β : NormalizedWeightCoordinates κ k, ResidueCellEstimate w sc N₁ (normalized_ball_weight g i₀ kl linear_approximation_filter β)) (hζ : ∀ β, prime_power_residue_family_condition.ResidueMomentBounds (ζ β)) :
    Le (marked_fiber_weight (k := k) 𝓔 N (N₁ := N₁)) (lattice_span_locus_mono (w := w) 𝓔 N ϖ R)
      (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 ((m - k : ℕ) : ℝ≥0)) (Inv_100.smul ((4 * m + k : ℕ) : ℝ≥0) (Inv_100.wei_100 fun β => (ζ β).toInv_100)))
      (CompatibleRealComplexCoordinates * ((polynomial_index_type_3 : ℝ) * (k : ℝ) ^ 2 * √(ε * κ) + (m + 1) * prime_power_residue_family_condition.neg_mul_error_bound sc 7)) := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈sc.T⌉₊ := ⟨_, rfl⟩
  have mem_base_of_mem_dvr_localizations : sc.T ≤ t := ht ▸ Nat.le_ceil _
  have exc_101 : t ≠ 0 := by rw [ht]; exact (Nat.ceil_pos.mpr adj_101).ne'
  have height_pair_one : (t : ℝ) ≤ sc.T ^ 2 := by
    have h := Nat.ceil_lt_add_one adj_101.le
    rw [← ht] at h
    nlinarith only [h, sc.hundred_le_thirtieth_power]
  have htp : ∀ a : ℕ, sc.T ^ a ≤ (t : ℝ) ^ a ∧ (t : ℝ) ^ a ≤ sc.T ^ (2 * a) := fun a =>
    ⟨pow_le_pow_left₀ adj_101.le mem_base_of_mem_dvr_localizations a, by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) height_pair_one a⟩
  obtain ⟨MonotoneOrbitBounds, h_loc_15795⟩ : ∃ MonotoneOrbitBounds : ℕ, MonotoneOrbitBounds = N₁ * t ^ K₀ := ⟨_, rfl⟩
  haveI : NeZero MonotoneOrbitBounds := ⟨by rw [h_loc_15795]; exact Nat.mul_ne_zero (NeZero.ne N₁) (pow_ne_zero _ exc_101)⟩
  have h_loc_17750 : (N₁ : ℝ) * sc.T ^ K₀ ≤ MonotoneOrbitBounds := by
    rw [h_loc_15795]; push_cast
    exact mul_le_mul_of_nonneg_left (htp _).1 (by positivity)
  have h_loc_11118 : (MonotoneOrbitBounds : ℝ) ≤ N₁ * sc.T ^ (2 * K₀) := by
    rw [h_loc_15795]; push_cast
    exact mul_le_mul_of_nonneg_left (htp _).2 (by positivity)
  have h_loc_21150 : (k : ℝ) ≤ m := by exact_mod_cast global_bound_of_local_estimates_1.le
  have h_loc_23448 : (1 : ℝ) ≤ k := by exact_mod_cast val_151
  have h_loc_22636 : (1 : ℝ) ≤ (κ : ℝ) * k := one_le_mul_of_one_le_of_one_le h_le_1469 h_loc_23448
  have h_loc_25002 : (MonotoneOrbitBounds : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 ≤ N := by
    calc (MonotoneOrbitBounds : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4
        ≤ (N₁ * sc.T ^ (2 * K₀)) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 := by
          gcongr <;> first | exact integral_finset | exact global_bound_of_local_estimates_1.le | omega
      _ = (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ (2 * K₀ + 4) := by ring
      _ ≤ (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by
          gcongr <;> first | exact pol_110 | omega
      _ ≤ N := hN₁
  have h_loc_21552 : (MonotoneOrbitBounds : ℝ) ≤ N := by
    refine le_trans ?_ h_loc_25002
    have h1 : (1 : ℝ) ≤ (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ integral_finset) (one_le_pow₀ h_loc_22636))
        (one_le_pow₀ pol_110)
    calc (MonotoneOrbitBounds : ℝ) ≤ (MonotoneOrbitBounds : ℝ) * ((C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = (MonotoneOrbitBounds : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 := by ring
  have h_le_2890 : Real.log MonotoneOrbitBounds ≤ Θ := (Real.log_le_log (nat_cast_pos_of_ne_zero MonotoneOrbitBounds) h_loc_21552).trans h_le_5243
  have h_loc_3181 : ((polynomial_index_type_3 : ℝ) / ε) ^ k * sc.T ^ cF ≤ MonotoneOrbitBounds :=
    h_loc_16035.trans (le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ pol_110)) h_loc_17750)
  have h_loc_12587 : (polynomial_index_type_3 : ℝ) ≤ Θ := le_trans (by exact_mod_cast hCF) h_loc_16224
  have h_le_4940 : Θ ^ cF ≤ sc.T := (pow_le_pow_right₀ h_le_5806 hcF).trans h_loc_19580
  obtain ⟨h_arg_8394, h_arg_611, h_arg_6130, h_le_7021, h_arg_7792⟩ := hFs w sc g (com_125.FiniteMeasureScaleBounds.mono hcF hR) h_loc_23403 h_arg_9260 hT ε Θ k κ hε congruent_one_pow hη hκ
    (global_bound_of_local_estimates_1.le.trans hmn) (h_loc_21150.trans h_loc_10017) h_loc_6687 h_le_7869 hY hΘ h_loc_12587 h_le_4940 ϖ i₀ kl linear_approximation_filter exists_compatible_local_transform h_loc_10353 hϖ h_loc_13998 h_le_1483 MonotoneOrbitBounds h_loc_3181 h_le_2890 k val_151
    le_rfl
  have h_loc_591 : (ϖ : ℝ) * Θ ^ polynomial_index_type_3 ≤ R :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_5806 hCF) ϖ.2) hR1
  obtain ⟨h_arg_10237, h_arg_12549⟩ := h_arg_7792 R h_loc_591 h_le_389
  have h_loc_15658 : (N₁ : ℝ) * sc.T ^ 10 ≤ MonotoneOrbitBounds :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 hlo_156) (by positivity)) h_loc_17750
  have h_le_3772 := h_arg_12549 N₁ h_loc_15658 h_loc_16035 (fun β Q₀ _ h₁ h₂ => normalized_weight_modulus_estimate h_loc_10353 global_bound_of_local_estimates_1.le hs β Q₀ h₁ h₂) ζ hζ
  have h_loc_16583 : ∀ x α, |(domain_weight_vector h_arg_8394 MonotoneOrbitBounds x α : ℝ)| ≤ MonotoneOrbitBounds * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C := by
    intro x α
    refine (h_le_7021 x α).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hCF) k)
      (by positivity)) (pow_le_pow_right₀ h_loc_22636 hCF) (by positivity) (by positivity)
  exact hrank C K₀ projective_scalar_extension hcR (w := w) (𝓔 := 𝓔) (h_arg_8394 := h_arg_8394) hR hT hε hκ h_loc_10017 h_loc_6687 hΘ h_loc_16224 h_loc_19580 hϖ hR1 h_le_389 hinj log_height_le_of_size_bound h_le_5243
    h_le_5949 h_le_2271 val_151 global_bound_of_local_estimates_1 h_arg_6130 h_arg_611 h_loc_16583 h_loc_25002 h_loc_17750 hM h_arg_10237 (by positivity) ζ hζ h_le_3772

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1

theorem positive_parameter_estimate {polynomial_index_type_3 CompatibleRealComplexCoordinates exists_nonvanishing_differentiable_multiplier C m : ℕ} {s h_loc_14860 eval_zero_combination_eq_sq e2 sq valuation_specialization_of_integral_generator : ℝ}
    (hC : 2 * (polynomial_index_type_3 : ℝ) + 2 * ((CompatibleRealComplexCoordinates : ℝ) + exists_nonvanishing_differentiable_multiplier) * ((polynomial_index_type_3 : ℝ) + 2) + 632 ≤ C) (hm : (1 : ℝ) ≤ m) (hs : 1 ≤ s)
    (h_loc_18332 : 0 ≤ h_loc_14860) (h_arg_7576 : h_loc_14860 ≤ 1) (abv_100 : 0 ≤ eval_zero_combination_eq_sq * sq) (h_ne_zero_575 : eval_zero_combination_eq_sq * sq ≤ 1) (h2 : 0 ≤ e2 * sq) (h2' : e2 * sq ≤ 1)
    (hkp : 0 ≤ valuation_specialization_of_integral_generator) (h_arg_14532 : valuation_specialization_of_integral_generator ≤ 2) :
    2 * ((polynomial_index_type_3 : ℝ) * (m : ℝ) ^ 2 * s + (m : ℝ) * (((CompatibleRealComplexCoordinates : ℝ) + exists_nonvanishing_differentiable_multiplier) * ((polynomial_index_type_3 : ℝ) * (m : ℝ) ^ 2 * s + (m + 1) * h_loc_14860) + h_loc_14860 +
      100 * m * valuation_specialization_of_integral_generator + 2 * (5 * m * (eval_zero_combination_eq_sq * sq)))) + 2 * (5 * m * (e2 * sq)) + h_loc_14860 + 100 * m * valuation_specialization_of_integral_generator ≤
      C * m ^ 3 * s + h_loc_14860 := by
  have hm0 : (0 : ℝ) ≤ m := by linarith
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have par_101 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have thr_100 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith
  have hXs : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 * s := le_mul_of_one_le_right (by positivity) hs
  have hX1 : (m : ℝ) ≤ (m : ℝ) ^ 3 * s := by linarith
  have hX2 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 * s := by linarith
  have h_le_4943 : (m : ℝ) ^ 2 * s ≤ (m : ℝ) ^ 3 * s := mul_le_mul_of_nonneg_right thr_100 hs0
  have h_loc_18548 : (0 : ℝ) ≤ polynomial_index_type_3 := Nat.cast_nonneg _
  have h_loc_19010 : (0 : ℝ) ≤ (CompatibleRealComplexCoordinates : ℝ) + exists_nonvanishing_differentiable_multiplier := by positivity
  have a1 : (polynomial_index_type_3 : ℝ) * ((m : ℝ) ^ 2 * s) ≤ polynomial_index_type_3 * ((m : ℝ) ^ 3 * s) := mul_le_mul_of_nonneg_left h_le_4943 h_loc_18548
  have h_loc_1007 : (m : ℝ) * ((m + 1) * h_loc_14860) ≤ 2 * ((m : ℝ) ^ 3 * s) := by nlinarith
  have a2 : (m : ℝ) * ((polynomial_index_type_3 : ℝ) * (m : ℝ) ^ 2 * s + (m + 1) * h_loc_14860) ≤ ((polynomial_index_type_3 : ℝ) + 2) * ((m : ℝ) ^ 3 * s) := by
    nlinarith
  have a2' := mul_le_mul_of_nonneg_left a2 h_loc_19010
  have a3 : (m : ℝ) * h_loc_14860 ≤ (m : ℝ) ^ 3 * s := by nlinarith
  have le_one_sub_inv_mul : (m : ℝ) ^ 2 * valuation_specialization_of_integral_generator ≤ 2 * ((m : ℝ) ^ 3 * s) := by nlinarith
  have iterate_two_pow_le_ack : (m : ℝ) ^ 2 * (eval_zero_combination_eq_sq * sq) ≤ (m : ℝ) ^ 3 * s := by nlinarith
  have iterate_ack_le_higher_ack : (m : ℝ) * (e2 * sq) ≤ (m : ℝ) ^ 3 * s := by nlinarith
  have a7 : (m : ℝ) * valuation_specialization_of_integral_generator ≤ 2 * ((m : ℝ) ^ 3 * s) := by nlinarith
  have h_loc_24386 : (0 : ℝ) ≤ (m : ℝ) ^ 3 * s := by positivity
  have complex_structure_intertwine := mul_le_mul_of_nonneg_right hC h_loc_24386
  nlinarith

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1
