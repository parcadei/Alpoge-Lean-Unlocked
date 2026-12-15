import P.NumberFieldHeightBoundCondition_M45419

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1 Filter Topology

namespace w_arith.Hyperbolic_1

namespace PolynomialReduction_1

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k) in
def approximation_values {N : ℕ} (x : Fin N → K) (ξ : Fin n → K) : Set ℝ :=
  {q | ∃ (m j : ℕ) (s : K), 0 < m ∧ s ≠ 0 ∧ Wei_100 k x ξ ((n + 2) * m) j s ∧ q = j / m}

theorem one_le_approximation_value {N : ℕ} {x : Fin N → K} {ξ : Fin n → K}
    (hno : ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → ¬ Wei_100 k x ξ ((n + 2) * m) j s) {q : ℝ}
    (hq : q ∈ approximation_values k x ξ) : 1 ≤ q := by
  obtain ⟨m, j, s, hm, hs, h_loc_2874, rfl⟩ := hq
  have h_le_2117 : m ≤ j := not_lt.1 fun h => hno m j s h hs h_loc_2874
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm', one_mul]
  exact_mod_cast h_le_2117

theorem not_weighted_frame_of_small_value {N : ℕ} {x : Fin N → K} {ξ : Fin n → K} {m j : ℕ} {s : K} (hm : 0 < m)
    (hj : (j : ℝ) < m * sInf (approximation_values k x ξ)) (hs : s ≠ 0) :
    ¬ Wei_100 k x ξ ((n + 2) * m) j s := by
  intro h_loc_2874
  have hbdd : BddBelow (approximation_values k x ξ) := ⟨0, fun q hq => by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hq
    positivity⟩
  have hle := csInf_le hbdd (⟨m, j, s, hm, hs, h_loc_2874, rfl⟩ : (j : ℝ) / m ∈ approximation_values k x ξ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm'] at hle
  linarith [mul_comm (sInf (approximation_values k x ξ)) (m : ℝ)]

theorem ceil_interval_bounds {a τ : ℝ} {m E : ℕ} (ha : 1 ≤ a) (h_le_4907 : 0 < τ) (hτ1 : τ ≤ 1)
    (hm : (E + 2 : ℝ) ≤ m * τ) :
    ⌈(m : ℝ) * a⌉₊ - 1 ≤ ⌈(m : ℝ) * (a + τ)⌉₊ + E ∧
      ((⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1) : ℕ) : ℝ) ≤ 2 * m * τ ∧
      ((⌈(m : ℝ) * (a + τ)⌉₊ + E + 1 : ℕ) : ℝ) ≤ m * (a + 2) ∧
      ((⌈(m : ℝ) * a⌉₊ - 1 : ℕ) : ℝ) < m * a := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have h_loc_3700 : (m : ℝ) * τ ≤ m := mul_le_of_le_one_right hm0 hτ1
  have hpos : 0 < (m : ℝ) * a := by nlinarith
  have hc1 : 1 ≤ ⌈(m : ℝ) * a⌉₊ := Nat.ceil_pos.2 hpos
  have hmono : ⌈(m : ℝ) * a⌉₊ ≤ ⌈(m : ℝ) * (a + τ)⌉₊ := Nat.ceil_mono (by nlinarith)
  have hle : ⌈(m : ℝ) * a⌉₊ - 1 ≤ ⌈(m : ℝ) * (a + τ)⌉₊ + E := by omega
  have h1 : (m : ℝ) * a ≤ ⌈(m : ℝ) * a⌉₊ := Nat.le_ceil _
  have h2 : (⌈(m : ℝ) * (a + τ)⌉₊ : ℝ) < m * (a + τ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : (⌈(m : ℝ) * a⌉₊ : ℝ) < m * a + 1 := Nat.ceil_lt_add_one hpos.le
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (m : ℝ) * (a + τ) = m * a + m * τ := by ring
  refine ⟨hle, ?_, ?_, ?_⟩
  · rw [Nat.cast_sub hle, Nat.cast_sub hc1]
    push_cast
    linarith
  · push_cast
    linarith
  · rw [Nat.cast_sub hc1]
    push_cast
    linarith

end PolynomialReduction_1

open PolynomialReduction_1 in
theorem polynomial_coordinate_condition_17 : transfer_condition := by
  intro h_loc_24907 h_loc_5913 hSC h_mem_1709 h_loc_14464 h_loc_18705 h_loc_19122 submodule_integrality k K _ _ _ _ n Y C h hn trace_bound_of_entry_bounds hcone hh hbound
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨ξ, D, l, ζ, hN⟩ := h_loc_24907 k K n Y trace_bound_of_entry_bounds
  obtain ⟨t, Δ, Z, u, h_mem_2460, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := h_mem_1709 k K n Y C ξ D l ζ h hcone hN hh
  by_contra hnot
  have hno : ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → ¬ Wei_100 k Y.x ξ ((n + 2) * m) j s :=
    fun m j s hjm hs h_loc_2874 => hnot (h_loc_5913 k K n Y ξ D l ζ hN m j s hjm hs h_loc_2874)
  obtain ⟨hex, C', hC'⟩ := hSC k K n Y ξ hn hN.1
  have eva_108 : (approximation_values k Y.x ξ).Nonempty := by
    obtain ⟨j, s, hs, h_loc_2874⟩ := hex ((n + 2) * 1)
    exact ⟨_, 1, j, s, one_pos, hs, h_loc_2874, rfl⟩
  set a := sInf (approximation_values k Y.x ξ)
  have harnack_imaginary_part : 1 ≤ a := le_csInf eva_108 fun q hq => one_le_approximation_value hno hq
  have hei_109 : ∀ δ' > a - 1, ∃ g : MvPolynomial (Fin n) ℂ, g ≠ 0 ∧
      ∀ p ∈ Z.homogeneous_system_of_integral_extension, MvPolynomial.eval p.1 g ≠ 0 → C.integer_parameter_condition δ' (u.exi_109 p) := by
    intro δ' prime_measure_eq_3
    obtain ⟨q, ⟨m, j, s, hm, hs, h_loc_2874, rfl⟩, hq⟩ :=
      exists_lt_of_csInf_lt eva_108 (show a < 1 + δ' by linarith)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hj : (j : ℝ) ≤ (1 + δ') * m := by
      rw [div_lt_iff₀ hm'] at hq
      exact hq.le
    exact h_loc_14464 k K n Y C ξ t Δ Z u m j s δ' hcone h_mem_2460 hm hj hs h_loc_2874
  have hderiv : ∀ p ∈ Z.homogeneous_system_of_integral_extension, ∃ D, ∀ᶠ x in 𝓝 (u.exi_109 p), C.analytic_growth_at_point x D :=
    fun p hp => hbound _ (u.frame p hp).1 (exists_ad_nilpotent_eigenvector_of_row_pairings p hp)
  obtain ⟨w, A, hw, h_le_4465⟩ := h_loc_19122 Y.M n C Z u (a - 1) hn (by linarith) hderiv hei_109
  have h_le_5027 : ∀ p ∈ Z.homogeneous_system_of_integral_extension, w p ≤ A + a * Real.log (1 + exists_bounded_radical_certificate p.1) -
      ((n + 2 : ℕ) : ℝ) * Real.log (exists_bounded_radical_certificate (Z.tangent_minor_cross_identity (u.num 0) u.e p)) := fun p hp => by
    have hp' := h_le_4465 p hp
    rwa [show 1 + (a - 1) = a by ring] at hp'
  have analytic_geometry : (0 : ℝ) ≤ 2 * C' * (a + 2) ^ (n - 1) + 1 := by positivity
  obtain ⟨τ, ⟨h_le_4907, hτ1⟩, E, exi_115⟩ := submodule_integrality n Y.M u.e (n + 2) Z (u.num 0) w a A hn (by linarith)
    u.num_zero hw h_le_5027 (2 * C' * (a + 2) ^ (n - 1) + 1).toNNReal
  obtain ⟨m, ⟨r, S, hr, hS, h_mem_2329⟩, hmN⟩ :=
    (exi_115.and (eventually_ge_atTop ⌈((E : ℝ) + 2) / τ⌉₊)).exists
  have h_loc_3700 : ((E : ℝ) + 2) ≤ m * τ := by
    have h_loc_16460 := Nat.ceil_le.1 hmN
    rwa [div_le_iff₀ h_le_4907] at h_loc_16460
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, zero_mul] at h_loc_3700
    linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
  obtain ⟨s, h_loc_23603, h_arg_4984⟩ := h_loc_18705 k K n Y.M Y.x C ξ t Δ Z u ((n + 2) * m)
    (⌈(m : ℝ) * (a + τ)⌉₊ + E) r S h_mem_2460 hS h_mem_2329
  obtain ⟨hle, hi, hj1, hj0⟩ := ceil_interval_bounds harnack_imaginary_part h_le_4907 hτ1 h_loc_3700
  have house_zero_2 : ∀ t', Wei_100 k Y.x ξ ((n + 2) * m) (⌈(m : ℝ) * a⌉₊ - 1) t' → t' = 0 := by
    intro t' ht'
    by_contra exc_101
    exact not_weighted_frame_of_small_value hm0 hj0 exc_101 ht'
  have h_loc_18314 := hC' ((n + 2) * m) (⌈(m : ℝ) * a⌉₊ - 1)
    (⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1)) r s house_zero_2 h_loc_23603
    (by rw [Nat.add_sub_of_le hle]; exact h_arg_4984)
  rw [Nat.add_sub_of_le hle] at h_loc_18314
  have h1 : (r : ℝ) ≤ (C' : ℝ) * ((⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1) : ℕ) : ℝ) *
      ((⌈(m : ℝ) * (a + τ)⌉₊ + E + 1 : ℕ) : ℝ) ^ (n - 1) := by exact_mod_cast h_loc_18314
  have h2 : (r : ℝ) ≤ C' * (2 * m * τ) * (m * (a + 2)) ^ (n - 1) :=
    h1.trans (by gcongr)
  have hmn : (m : ℝ) ^ n = m * m ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [Real.coe_toNNReal _ analytic_geometry] at hr
  have h_le_6863 : 0 < τ * (m : ℝ) ^ n := by positivity
  have key : (2 * C' * (a + 2) ^ (n - 1) + 1) * τ * (m : ℝ) ^ n ≤
      2 * C' * (a + 2) ^ (n - 1) * τ * (m : ℝ) ^ n :=
    calc _ ≤ (r : ℝ) := hr
      _ ≤ C' * (2 * m * τ) * (m * (a + 2)) ^ (n - 1) := h2
      _ = _ := by rw [mul_pow, hmn]; ring
  nlinarith

end w_arith.Hyperbolic_1
