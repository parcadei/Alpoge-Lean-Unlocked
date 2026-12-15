module

public import P.ExceptionalFiberHeightLeSum_M16567
public import P.ResidueParameterEstimate_M71572
public import P.ScaledCoefficientErrorEstimate_M12954
public import P.NonnegOfInvariantApproximation_M63565
public import P.MulInvPowLeOfLogLe_M92685
public import P.PrimePowerLiftConditionReindex_M74183

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

private theorem nat_cast_le_next_pow {T : ℝ} {k : ℕ} (hT : 100 ≤ T) (h_loc_17120 : (k : ℝ) < T ^ 60 + 1) : (k : ℝ) ≤ T ^ 61 := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have h_le_3122 : T ^ 61 = T ^ 60 * T := by ring
  have h_le_2297 : 1 ≤ T ^ 60 := one_le_pow₀ pol_110
  nlinarith

private theorem le_of_le_mul_one_sub_inv {T q ρ : ℝ} (hT : 0 < T) (hq : 0 ≤ q) (hρ : ρ ≤ q * (1 - 1 / T)) : ρ ≤ q := by
  have h0 : 0 ≤ 1 / T := by positivity
  nlinarith

private theorem mul_le_of_le_of_mul_le {n L Y T : ℝ} (hn : 0 ≤ n) (hL : L ≤ Y) (hY : n * Y ≤ T) : n * L ≤ T :=
  le_trans (mul_le_mul_of_nonneg_left hL hn) hY

private theorem one_lt_mul_of_large {β T : ℝ} (hβ : 1 ≤ β) (hT : 100 ≤ T) : 1 < β * T := by
  nlinarith

private theorem pow_add_linear_le_succ_pow {T : ℝ} (hT : 100 ≤ T) : T ^ 61 + 2 + T ≤ T ^ 62 := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have a1 : T ≤ T ^ 61 := le_self_pow₀ pol_110 (by norm_num)
  have a2 : T ^ 62 = T ^ 61 * T := by ring
  have a3 : 1 ≤ T ^ 61 := one_le_pow₀ pol_110
  nlinarith

private theorem two_mul_div_le_div_sq {T β hi : ℝ} {k : ℕ} (hT : 100 ≤ T) (hβ : 0 < β) (hhi : hi ≤ β * T ^ 2)
    (hk : T ^ 60 ≤ (k : ℝ)) : 2 * hi / k ≤ β / T ^ 2 := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have h_le_3296 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  rw [div_le_div_iff₀ h_le_3296 (by positivity)]
  have h4 : 2 * T ^ 4 ≤ T ^ 60 := by
    have a1 : T ^ 60 = T ^ 4 * T ^ 56 := by ring
    have a2 : (2 : ℝ) ≤ T ^ 56 := le_trans (by linarith) (le_self_pow₀ pol_110 (by norm_num))
    nlinarith [pow_pos adj_101 4]
  have h5 : 2 * hi * T ^ 2 ≤ 2 * (β * T ^ 2) * T ^ 2 := by
    have := pow_pos adj_101 2
    nlinarith
  have abv_100 : 2 * (β * T ^ 2) * T ^ 2 = β * (2 * T ^ 4) := by ring
  have h7 : β * (2 * T ^ 4) ≤ β * k := mul_le_mul_of_nonneg_left (h4.trans hk) hβ.le
  linarith

private theorem ceil_scaled_pow_le {T β fin_100 : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (h_le_7560 : 0 ≤ fin_100) (h_measurable_7 : fin_100 ≤ β * T ^ 2) :
    ((⌈2 * fin_100 * T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * β * T ^ 6 := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  push_cast
  have h1 : (⌈2 * fin_100 * T ^ 4⌉₊ : ℝ) < 2 * fin_100 * T ^ 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : 2 * fin_100 * T ^ 4 ≤ 2 * (β * T ^ 2) * T ^ 4 := by
    have := pow_pos adj_101 4
    nlinarith
  have h3 : (5 : ℝ) ≤ β * T ^ 6 := by
    have : (100 : ℝ) ≤ T ^ 6 := le_trans hT (le_self_pow₀ pol_110 (by norm_num))
    nlinarith
  have h4 : 2 * (β * T ^ 2) * T ^ 4 = 2 * (β * T ^ 6) := by ring
  linarith

private theorem hundred_le_mul_sq {T β : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) : 100 ≤ β * T ^ 2 := by
  have h : (100 : ℝ) ≤ T ^ 2 := by nlinarith
  nlinarith

private theorem three_le_of_pow_le {T : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : T ^ 60 ≤ (k : ℝ)) : 3 ≤ k := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have h3 : (3 : ℝ) ≤ k := le_trans (le_trans (by linarith) (le_self_pow₀ pol_110 (by norm_num))) hk
  exact_mod_cast h3

theorem prime_ball_extension_bound (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) {extension_set_of_finset : ℕ} (extension_size_le : 1 ≤ extension_set_of_finset)
    (h_loc_2028 : FiniteMeasureScaleBounds (2000 * (extension_set_of_finset + 100)) sc g) (q₀ : Nat.Primes) (hq₀ : (q₀ : ℝ) ≤ sc.T)
    {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T)
    (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (ha : ∀ α, nonnegative_function_family_bound sc.n (a α)) (h_mem_1067 : ∀ α, g.is_ball_bound (a α))
    (harnack_imaginary_part : ∀ α m μ, a α m μ ≤ 1) {fin_100 lo hi : ℝ} (h_arg_1825 : g.β ≤ fin_100) (h_measurable_7 : fin_100 ≤ g.β * sc.T ^ 2)
    (h_le_6179 : g.β ≤ lo) (h_loc_12016 : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (h_loc_12721 : hi / lo ≤ q₀ * (1 - 1 / sc.T))
    (hint : ∀ m μ, a (some (.inr j)) m μ ≤ a none m μ ∧ a none (m + 1) μ ≤ a (some (.inr j)) m μ)
    (weight_difference_bound : ∀ m μ, (a none m μ : ℝ) - a (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      g.β / sc.T ^ 2 ≤ fin_100 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ∧
      fin_100 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ≤ μ)
    {N : ℕ} [NeZero N] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
    (X : characteristic_locus → ZMod N) (T₀ : characteristic_locus → h_arg_11094) (T₁ : characteristic_locus → h_arg_10458)
    (h_mem_2028 : (Fintype.card h_arg_11094 : ℝ) ≤ Real.exp sc.T) (h_loc_22292 : (Fintype.card h_arg_10458 : ℝ) ≤ Real.exp sc.T)
    (h_loc_732 : siegel_uniformization_1 (fun ω => (X ω, T₀ ω, T₁ ω)))
    {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (Alg_100 β)] (U : ∀ β, characteristic_locus → ZMod (Alg_100 β))
    (hU : ∀ β, siegel_uniformization_1 (U β)) (hU₀ : ∀ a, observable_relation (U (.inl a)) T₀) (hU₁ : ∀ b, observable_relation (U (.inr b)) T₁)
    (hQb : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ (2000 * (extension_set_of_finset + 100)) ≤ Alg_100 β ∧ (Alg_100 β : ℝ) ≤ Real.exp sc.T)
    (h_arg_529 : ∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (fun ω β => E β ω) ∧
      ∀ β, thi_100 (fun ω => E β ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (U β)) ω) ≤ sc.τ / 4)
    (h_loc_8813 : (Alg_100 (.inr j) : ℝ) * sc.T ^ (2000 * (extension_set_of_finset + 100)) ≤ N) (hN : (N : ℝ) ≤ Real.exp sc.T)
    {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) (c : Fin k → ℤ) (hc : Function.Injective c)
    (h_loc_16502 : ∀ v, 1 ≤ c v ∧ c v ≤ k + 2) (ul : ZMod (q₀ : ℕ) → ℤ)
    (hul : ∀ v, ((ul v : ℤ) : ZMod (q₀ : ℕ)) = v ∧ (k : ℤ) + 2 < ul v ∧ ul v ≤ k + 2 + (q₀ : ℕ))
    (h_loc_332 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ sc.T ^ 2) (h_arg_11163 : ∀ v, Real.log (1 + |(ul v : ℝ)|) ≤ sc.T ^ 2)
    {h_arg_874 : ℝ} (h_lt_598 : h_arg_874 = (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ)
    (residue_injective_outside_exception : sc.ω.hol_101 h_arg_874 fun P => Function.Injective fun v => (c v : ZMod (P : ℕ)))
    (D : weighted_atlas_transform.Data_1 w.A.M k) (h_loc_2606 : ∀ v, D.g v = gal_200 (c v)) (h_le_487 : ∀ v, D.R v = ⌈2 * fin_100 * sc.T ^ 4⌉₊ + 4)
    (hfin : ∀ v, w.A.type_a_weight_parity_condition (D.z v)) (hD : ∀ v, w.d.D (D.z v) ≤ (g.β * sc.T) ^ extension_set_of_finset)
    (outside_exceptional_primes : ∀ v, sc.ω.hol_101 h_arg_874 fun P => ∀ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      prime_power_residue_condition_1 (sc.τ / 4) E (fun α => α.elim (exists_uniform_adjoint_residual_bound X) fun β => exists_uniform_adjoint_residual_bound (U β)) →
      dist (w.A.map_105 P (D.z v)) (w.homogeneous_mem_span_of_degree_gt P sc.n (fin_100.toNNReal • a)
        (row_transvection E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ sc.n)))) ≤ g.β * (sc.T ^ 190)⁻¹)
    {period_lattice_transform : ℕ} (h_loc_3709 : period_lattice_transform = ⌈g.β / sc.T ^ 10⌉₊) (v : ZMod (q₀ : ℕ)) :
    valuation_neighborhood_condition q₀ D.exi_107 v period_lattice_transform ≤ g.β ^ 2 * sc.T ^ 40 := by
  classical
  have h_loc_15467 := h_loc_2028
  obtain ⟨⟨he, -⟩, -, parabolic_lie_automorphism_exp_of_nilpotent_ad, h_loc_22088, h_arg_9598, h_mem_1573, h_arg_14349, h_loc_5707, -⟩ := h_loc_2028
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have adj_101 : (0 : ℝ) < sc.T := by linarith only [hT]
  have h_le_3604 : 100000 ≤ 2000 * (extension_set_of_finset + 100) := by omega
  have h_le_5762 : sc.T ^ 1000 ≤ g.β := le_trans (pow_le_pow_right₀ pol_110 (by omega)) h_loc_22088
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) h_loc_22088
  have h_ne_zero_1056 : 0 < g.β := g.beta_condition
  have h_le_7560 : 0 < fin_100 := lt_of_lt_of_le h_ne_zero_1056 h_arg_1825
  have hle_130 : 0 < lo := lt_of_lt_of_le h_ne_zero_1056 h_le_6179
  have h_loc_22281 : sc.T ^ 60 ≤ (k : ℝ) := hk ▸ Nat.le_ceil _
  have h_loc_17120 : (k : ℝ) < sc.T ^ 60 + 1 := hk ▸ Nat.ceil_lt_add_one (by positivity)
  have h_loc_1954 : (k : ℝ) ≤ sc.T ^ 61 := nat_cast_le_next_pow hT h_loc_17120
  have prime_measure_eq_4 : 3 ≤ k := three_le_of_pow_le hT h_loc_22281
  have h_lt_380 : 0 < k := by omega
  have h_loc_14375 : (0 : ℝ) < ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.pos
  have h_lt_505 : 0 ≤ hi / lo := div_nonneg (by linarith) hle_130.le
  have h_le_2761 : hi / lo ≤ sc.T := (le_of_le_mul_one_sub_inv adj_101 h_loc_14375.le h_loc_12721).trans hq₀
  have h_loc_14955 : (0 : ℝ) < Alg_100 (.inr j) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h_le_4259 := ResidueWeight.small_error_scale_estimate (T := sc.T) (e := sc.e) (τ := sc.τ) (Alg_100 := Alg_100 (.inr j)) (bounded_range_condition := N) (k := k)
    (q := ((q₀ : ℕ) : ℝ)) hT h_le_3604 sc.ramification_index_pos he sc.tau_eq_1 (by positivity) h_loc_1954 h_loc_14375.le hq₀ h_loc_14955 h_loc_8813
  have lie_103 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h_le_3045 : 0 ≤ ((k : ℝ) + 2 + ((q₀ : ℕ) : ℝ)) * Alg_100 (.inr j) / N := by positivity
  have h_le_4907 : 0 ≤ sc.τ / 4 := by have := sc.tau_pos; positivity
  have tau_le : sc.τ / 4 ≤ (sc.T ^ 900)⁻¹ := by linarith only [h_le_4259, h_le_3045]
  have h_loc_17117 : ((k : ℝ) + 2 + ((q₀ : ℕ) : ℝ)) * Alg_100 (.inr j) / N ≤ (sc.T ^ 900)⁻¹ := by linarith only [h_le_4259, h_le_4907]
  obtain ⟨h_loc_12056, galois_error_le_half⟩ := ResidueWeight.residue_count_bound_of_small_error (card := Fintype.card (Option (σ₀ ⊕ σ₁))) (k := k) hT h_le_5762 h_loc_1954
    hcard (by positivity) le_rfl
  have h_le_2464 : ∀ P ∈ sc.ω.S, sc.lo ≤ (P : ℝ) := fun P hP => (sc.exists_computable_growth_exponent P hP).1
  have hn : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have h_le_1176 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.seven_le_mem P hP
    have exh_100 : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by linarith only [h_le_1176]) (sc.exists_computable_growth_exponent P hP).2
    have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    exact mul_le_of_le_of_mul_le form_nonneg_of_mem exh_100 sc.log_bound_eq
  have h_loc_8098 : 1 < g.β * sc.T := one_lt_mul_of_large h_le_1699 hT
  have hK' : g.β * Real.exp (g.K * g.η) < sc.lo := by
    have h1 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left parabolic_lie_automorphism_exp_of_nilpotent_ad h_ne_zero_1056.le
    have h2 : (g.β * sc.T) ^ 1 < (g.β * sc.T) ^ (2000 * (extension_set_of_finset + 100)) := pow_lt_pow_right₀ h_loc_8098 (by omega)
    rw [pow_one] at h2
    linarith only [h1, h2, h_arg_9598]
  have h_le_8097 : sc.T ^ 62 ≤ (g.β * sc.T) ^ (2000 * (extension_set_of_finset + 100)) := by
    have h1 : sc.T ^ 62 ≤ sc.T ^ (2000 * (extension_set_of_finset + 100)) := pow_le_pow_right₀ pol_110 (by omega)
    have h2 : sc.T ^ (2000 * (extension_set_of_finset + 100)) ≤ (g.β * sc.T) ^ (2000 * (extension_set_of_finset + 100)) :=
      pow_le_pow_left₀ adj_101.le (le_mul_of_one_le_left adj_101.le h_le_1699) _
    linarith only [h1, h2]
  have h_le_8549 : ∀ P ∈ sc.ω.S, k + 2 + (q₀ : ℕ) < (P : ℕ) := by
    intro P hP
    have hsum : ((k + 2 + (q₀ : ℕ) : ℕ) : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := by
      rw [← h_arg_14349]
      push_cast
      have h_le_5537 : sc.T ^ 61 + 2 + sc.T ≤ sc.T ^ 62 := pow_add_linear_le_succ_pow hT
      linarith only [h_loc_1954, hq₀, h_le_5537, h_le_8097, h_arg_9598]
    have h1 := (h_loc_5707 P hP).1
    have h2 : k + 2 + (q₀ : ℕ) ≤ ⌊sc.lo⌋₊ := by exact_mod_cast hsum
    omega
  set V : Option (σ₀ ⊕ σ₁) → characteristic_locus → ℤ := fun α => α.elim (exists_uniform_adjoint_residual_bound X) fun β => exists_uniform_adjoint_residual_bound (U β) with h_arg_13208
  have h_loc_20584 : siegel_uniformization_1 X := (uniform_pair_iff.mp h_loc_732).1
  have h_loc_9825 : Indep X (exi_114 T₀ T₁) := (uniform_pair_iff.mp h_loc_732).2.2
  have h_loc_11553 : ∀ α, Loc (V α) := by
    intro α
    cases α with
    | none => exact Loc.comp h_loc_20584.1 (fun z : ZMod N => ((z.val : ℕ) : ℤ))
    | some β => exact Loc.comp (hU β).1 (fun z : ZMod (Alg_100 β) => ((z.val : ℕ) : ℤ))
  have h_ne_zero_1096 : ∀ a, observable_relation (V (some (.inl a))) T₀ := by
    intro a ω ω' h
    show (((U (.inl a) ω).val : ℕ) : ℤ) = (((U (.inl a) ω').val : ℕ) : ℤ)
    rw [hU₀ a ω ω' h]
  have hV₁ : ∀ b, observable_relation (V (some (.inr b))) T₁ := by
    intro b ω ω' h
    show (((U (.inr b) ω).val : ℕ) : ℤ) = (((U (.inr b) ω').val : ℕ) : ℤ)
    rw [hU₁ b ω ω' h]
  have h_loc_1740 : ∀ v : ZMod (q₀ : ℕ), thi_100 (fun ω => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (fun ω => ul v * V (some (.inr j)) ω)) ω ≠
      exists_uniform_adjoint_residual_bound X ω + ul v * V (some (.inr j)) ω) ≤ (sc.T ^ 900)⁻¹ := by
    intro v
    have hind : Indep X (fun ω => ul v * V (some (.inr j)) ω) :=
      h_loc_9825.mono (FiniteMeasureModels.random_variable_relation_refl X) (fun ω ω' h => by
        have h1 : T₁ ω = T₁ ω' := congrArg Prod.snd h
        show ul v * (((U (.inr j) ω).val : ℕ) : ℤ) = ul v * (((U (.inr j) ω').val : ℕ) : ℤ)
        rw [hU₁ j ω ω' h1])
    have hm : ∀ ω, |((ul v * V (some (.inr j)) ω : ℤ) : ℝ)| ≤
        ((k : ℝ) + 2 + ((q₀ : ℕ) : ℝ)) * Alg_100 (.inr j) := by
      intro ω
      have hu1 := (hul v).2.1
      have hu2 := (hul v).2.2
      have com_102 : (((U (.inr j) ω).val : ℕ) : ℝ) ≤ Alg_100 (.inr j) := by exact_mod_cast (ZMod.val_lt _).le
      have adjoint_intertwiner_rigidity : (0 : ℝ) ≤ (ul v : ℝ) := by
        have : (0 : ℤ) ≤ ul v := by omega
        exact_mod_cast this
      have h_loc_24920 : (ul v : ℝ) ≤ (k : ℝ) + 2 + ((q₀ : ℕ) : ℝ) := by exact_mod_cast hu2
      show |((ul v * (((U (.inr j) ω).val : ℕ) : ℤ) : ℤ) : ℝ)| ≤ _
      push_cast
      rw [abs_mul, abs_of_nonneg adjoint_intertwiner_rigidity, abs_of_nonneg (by positivity)]
      exact mul_le_mul h_loc_24920 com_102 (by positivity) (by positivity)
    exact (Ari_102.PrimeLocalAnalysis.measure_lift_add_error_le h_loc_20584 hind hm).trans h_loc_17117
  have h_ne_205 : ∀ v w', c w' ≠ ul v := by
    intro v w' h
    have := (h_loc_16502 w').2
    have := (hul v).2.1
    omega
  have hε0 : 0 ≤ h_arg_874 := by
    rw [h_lt_598]
    have := sc.ω.lambda_pos
    positivity
  have hv' : ∀ v, sc.ω.hol_101 h_arg_874 fun P' => ∀ w', (c w' : ZMod (P' : ℕ)) ≠ (ul v : ZMod (P' : ℕ)) := by
    intro v
    unfold indexed_polynomial_family_parameter_condition.hol_101
    refine le_trans (le_of_eq (Finset.sum_eq_zero ?_)) hε0
    intro P hP
    simp only [Finset.mem_filter] at hP
    exfalso
    apply hP.2
    intro w' heq
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at heq
    obtain ⟨h_le_8729, h1b⟩ := h_loc_16502 w'
    have h2 := (hul v).2.1
    have h3 := (hul v).2.2
    have hpos : 0 < ul v - c w' := by omega
    have hle := Int.le_of_dvd hpos heq
    have h_loc_24339 := h_le_8549 P hP.1
    omega
  obtain ⟨h_le_3715, h_arg_2990, h_loc_19203⟩ := residue_parameter_estimate (g := g) (n := sc.n) ha h_mem_1067 harnack_imaginary_part h_le_7560.le h_le_1699 hK'
  have h_loc_7487 : ∀ α m μ, ((fin_100.toNNReal • a) α m μ : ℝ) ≤ g.β * sc.T ^ 2 := fun α m μ => (h_arg_2990 α m μ).trans h_measurable_7
  have valuation_condition_of_analytic_hypotheses : 2 * hi / k ≤ g.β / sc.T ^ 2 := two_mul_div_le_div_sq hT h_ne_zero_1056 hhi h_loc_22281
  obtain ⟨hint', h_loc_10854, -⟩ := ordered_weight_scale_estimate (n := sc.n) (i := none) (j := (some (Sum.inr j) : Option (σ₀ ⊕ σ₁))) (β := g.β) (T := sc.T)
    (pair_indexed_matrix := g.β * sc.T ^ 2) (k := k) h_le_7560 hhi h_lt_380 valuation_condition_of_analytic_hypotheses hint weight_difference_bound
  have hR₀ : ((⌈2 * fin_100 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * g.β * sc.T ^ 6 := ceil_scaled_pow_le hT h_le_1699 h_le_7560.le h_measurable_7
  have h_loc_18941 := ResidueWeight.large_parameter_ratio_bound_1 (c' := extension_set_of_finset) (c := 2000 * (extension_set_of_finset + 100)) (R₀ := ⌈2 * fin_100 * sc.T ^ 4⌉₊ + 4) (k := k)
    hT (by omega) extension_size_le h_loc_22088 sc.ramification_index_pos he sc.cubic_splitting_bound sc.bound_trans_eq h_mem_1573 h_le_7560.le h_measurable_7 h_loc_1954 hR₀
  have hε : ((k : ℝ) + 2) * h_arg_874 ≤ 1 / 2 := by rw [h_lt_598]; exact h_loc_18941.2.2.2
  have hR : ∀ v, (D.R v : ℝ) ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + ((⌈2 * fin_100 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    intro v
    rw [h_le_487 v]
    exact le_add_of_nonneg_left (by positivity)
  have quadratic_scale_le_radius : (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 ≤
      (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + ((⌈2 * fin_100 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hundred_le_matrix_index : 100 ≤ g.β * sc.T ^ 2 := hundred_le_mul_sq hT h_le_1699
  have he₁ : g.β * (sc.T ^ 190)⁻¹ ≤ g.β * sc.T ^ 2 := by
    have h1 : (sc.T ^ 190)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
    have h2 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ pol_110
    exact mul_le_mul_of_nonneg_left (h1.trans h2) h_ne_zero_1056.le
  have exists_residue_coordinates := separated_scale_weight_bound (c := 2000 * (extension_set_of_finset + 100)) (by omega) h_loc_15467 j h_loc_732 hU₀ hU₁ hQb h_arg_529 h_loc_8813
  have hθ : (0 : ℝ) < 1 / sc.T := by positivity
  have h_le_5931 : 1 / sc.T ≤ 1 := by rw [div_le_one adj_101]; exact pol_110
  have h_loc_3471 := modular_weight_family_bound_1 (w := w) (j := j) (b := fin_100.toNNReal • a) (V := V) (c := c) (D := D)
    (ω := sc.ω) (n := sc.n) (T := sc.T) (pair_indexed_matrix := g.β * sc.T ^ 2) (lo := lo) (hi := hi) (h_le_7469 := sc.lo)
    (τ := sc.τ / 4) (h_arg_6757 := (sc.T ^ 900)⁻¹) (ε := h_arg_874) (e₁ := g.β * (sc.T ^ 190)⁻¹)
    (R := (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + ((⌈2 * fin_100 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ)) (B := (g.β * sc.T) ^ extension_set_of_finset)
    (hT := hT) (hn := hn) (hcard := hcard) (hb := h_le_3715) (hundred_le_matrix_index := hundred_le_matrix_index) (weight_le := h_loc_7487) (he₁ := he₁)
    (quadratic_scale_le_radius := quadratic_scale_le_radius) (hsupp := h_loc_19203) (prime_lower_bound := h_le_2464) (hint := hint') (hk := prime_measure_eq_4) (weight_difference_bound := h_loc_10854)
    (hlo := h_le_1699.trans h_le_6179) (hlh := h_loc_12016) (hhi := hhi) (hV := h_loc_11553) (exists_residue_coordinates := exists_residue_coordinates) (hτ := h_le_4907)
    (tau_le := tau_le) (galois_error_le_half := galois_error_le_half) (hc := hc) (exh_100 := h_loc_332) (residue_injective_outside_exception := residue_injective_outside_exception) (hg := h_loc_2606) (hR := hR)
    (hfin := hfin) (hD := hD) (outside_exceptional_primes := outside_exceptional_primes) (hε := hε) (hΛ := h_loc_18941.2.1) (X := X) (T₀ := T₀) (T₁ := T₁)
    (h_loc_732 := h_loc_732) (hN := hN) (h_mem_2028 := h_mem_2028) (h_loc_22292 := h_loc_22292) (h_le_6203 := rfl) (h_ne_zero_1096 := h_ne_zero_1096) (hV₁ := hV₁) (P := q₀)
    (ul := ul) (hul := fun v => (hul v).1) (h_arg_12615 := h_arg_11163) (h_ne_205 := h_ne_205) (hv' := hv') (h_loc_1740 := h_loc_1740)
    (θ := 1 / sc.T) (hθ := hθ) (h_le_5931 := h_le_5931) (h_loc_12721 := h_loc_12721)
    (q := max period_lattice_transform (2 * ceil_sq_mul_sq (g.β * sc.T ^ 2) sc.T)) (hq := le_max_right _ _) (v := v)
  have h_loc_5865 := valuation_neighborhood_monotone q₀ D.exi_107 v (le_max_left period_lattice_transform (2 * ceil_sq_mul_sq (g.β * sc.T ^ 2) sc.T))
  refine le_trans h_loc_5865 (le_trans h_loc_3471 ?_)
  rcases le_or_gt 0 (residue_count_bound (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
      (Fintype.card (Option (σ₀ ⊕ σ₁))) k) with h0 | h0
  · exact amplified_error_le hT h_lt_505 h_le_2761 h0 h_loc_12056
  · have h1 : 0 ≤ (1 + 1 / (1 / sc.T)) := by positivity
    have h2 : 0 ≤ 5 * (1 + hi / lo) := by positivity
    have h3 : (1 + 1 / (1 / sc.T)) * (5 * (1 + hi / lo) * residue_count_bound (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹
        (g.β * (sc.T ^ 190)⁻¹) (Fintype.card (Option (σ₀ ⊕ σ₁))) k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1 (mul_nonpos_of_nonneg_of_nonpos h2 h0.le)
    have h4 : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
    linarith only [h3, h4]

end com_125
