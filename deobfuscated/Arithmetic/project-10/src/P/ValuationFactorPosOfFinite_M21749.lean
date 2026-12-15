module
public import P.PermutedDensityOperator_M02563

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith.exists_symplectic_action_with_shift.Core NumberField IsDedekindDomain

section
variable {L : Type} [Field L] [NumberField L]

private theorem map_coordinate_triple (σ : L ≃ₐ[ℚ] L) (u : Fin 3) (y : L) : σ (coordinate_transform_triple u y) = coordinate_transform_triple u (σ y) := by
  fin_cases u <;> simp [coordinate_transform_triple]

theorem fixed_of_mem_zpowers {γ h : L ≃ₐ[ℚ] L} {y : L} (hγ : γ y = y) (hh : h ∈ Subgroup.zpowers γ) :
    h y = y := by
  have hs : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) y := MulAction.mem_stabilizer_iff.mpr hγ
  exact MulAction.mem_stabilizer_iff.mp ((Subgroup.zpowers_le.mpr hs) hh)

theorem sum_range_shift_of_last_eq_first {M : Type} [AddCommGroup M] (g : ℕ → M) (n : ℕ) (h : g n = g 0) :
    ∑ j ∈ Finset.range n, g (j + 1) = ∑ j ∈ Finset.range n, g j := by
  have h1 := Finset.sum_range_succ' g n
  have h2 := Finset.sum_range_succ g n
  rw [h] at h2
  exact add_right_cancel (h1.symm.trans h2)

theorem permuted_density_eq_sum {d : ℕ} (ζ : L) (x : Fin d → L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
    (k : Fin d.factorial) : (permuted_density_operator π u i k).exists_valuation_adapted_coordinates ζ x =
      ∑ j ∈ Finset.range d.factorial, ζ ^ (j * (k : ℕ)) * coordinate_transform_triple u (x ((π ^ j) i)) := by
  simp [permuted_density_operator, TensorDensityOperator.exists_valuation_adapted_coordinates]

theorem automorphism_permuted_density {d : ℕ} {ζ : L} {x : Fin d → L} {γ : L ≃ₐ[ℚ] L} {π : Equiv.Perm (Fin d)}
    (u : Fin 3) (i : Fin d) (k : Fin d.factorial) (hζ : IsPrimitiveRoot ζ d.factorial) (hact : ContinuousAutomorphismLift ζ x γ π) :
    ζ ^ (k : ℕ) * γ ((permuted_density_operator π u i k).exists_valuation_adapted_coordinates ζ x) = (permuted_density_operator π u i k).exists_valuation_adapted_coordinates ζ x := by
  have hπ : π ^ d.factorial = 1 := by
    have := pow_card_eq_one (x := π)
    rwa [Fintype.card_perm, Fintype.card_fin] at this
  have h3 : (fun j : ℕ => ζ ^ (j * (k : ℕ)) * coordinate_transform_triple u (x ((π ^ j) i))) d.factorial =
      (fun j : ℕ => ζ ^ (j * (k : ℕ)) * coordinate_transform_triple u (x ((π ^ j) i))) 0 := by
    simp [pow_mul, hζ.pow_eq_one, hπ]
  rw [permuted_density_eq_sum, map_sum, Finset.mul_sum]
  refine Eq.trans ?_ (sum_range_shift_of_last_eq_first _ _ h3)
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  rw [map_mul, map_pow, hact.1, map_coordinate_triple, hact.2, pow_succ' π j, Equiv.Perm.mul_apply,
    show (j + 1) * (k : ℕ) = k + j * k by ring, pow_add, mul_assoc]

theorem valuation_root_of_unity_3 (w : IntegralFieldRealization L) {ζ : L} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) :
    w.valuation L ζ = 1 := by
  have : w.valuation L ζ ^ n = 1 := by rw [← map_pow, h, map_one]
  exact (pow_eq_one_iff.mp this).resolve_right hn

theorem valuation_nat_lt_one_iff_mem_prime (w : IntegralFieldRealization L) (m : ℕ) :
    w.valuation L (m : L) < 1 ↔ (m : 𝓞 L) ∈ w.asIdeal := by
  rw [← map_natCast (algebraMap (𝓞 L) L) m, w.valuation_lt_one_iff_mem]

theorem valuation_not_lt_one_of_coprime (w : IntegralFieldRealization L) {q m : ℕ} (hq : Over w q) (hm : Nat.Coprime q m) :
    ¬ w.valuation L (m : L) < 1 := by
  intro h
  have hm' : (m : 𝓞 L) ∈ w.asIdeal := (valuation_nat_lt_one_iff_mem_prime w m).mp h
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hm
  have h1 : (1 : 𝓞 L) ∈ w.asIdeal := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) hab
    push_cast at this
    rw [← this]
    exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hq.2) (w.asIdeal.mul_mem_left _ hm')
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem valuation_one_sub_root_of_unity (w : IntegralFieldRealization L) {q N : ℕ} (hq : Over w q) (hN : Nat.Coprime q N) (lie_103 : N ≠ 0)
    {ω : L} (hω : ω ^ N = 1) (h_loc_17721 : ω ≠ 1) : w.valuation L (1 - ω) = 1 := by
  have wed_100 : w.valuation L ω = 1 := valuation_root_of_unity_3 w lie_103 hω
  have hle : w.valuation L (1 - ω) ≤ 1 :=
    ((w.valuation L).map_sub 1 ω).trans (max_le (by rw [map_one]) wed_100.le)
  by_contra eva_108
  have hlt := lt_of_le_of_ne hle eva_108
  apply valuation_not_lt_one_of_coprime w hq hN
  have hsum : (N : L) = ∑ j ∈ Finset.range N, (1 - ω ^ j) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq h_loc_17721, hω, sub_self, zero_div, sub_zero]
    simp
  rw [hsum]
  refine (w.valuation L).map_sum_lt one_ne_zero fun j _ => ?_
  have hfac : 1 - ω ^ j = (1 - ω) * ∑ t ∈ Finset.range j, ω ^ t := by
    linear_combination mul_geom_sum ω j
  have hs : w.valuation L (∑ t ∈ Finset.range j, ω ^ t) ≤ 1 :=
    (w.valuation L).map_sum_le fun t _ => by rw [map_pow, wed_100, one_pow]
  rw [hfac, map_mul]
  exact mul_lt_one_of_lt_of_le hlt hs

theorem valuation_factor_pos_of_finite {w : IntegralFieldRealization L} {y : L} (hy : y ≠ 0) (wed_100 : w.valuation L y < 1) : 0 < valuation_pow_degree_le_of_total_degree_le w y := by
  unfold valuation_pow_degree_le_of_total_degree_le
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at wed_100
  omega

theorem local_exponent_pos_of_valuation_lt_one {w : IntegralFieldRealization L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) (wed_100 : w.valuation L y < 1) :
    0 < exists_invariant_of_bounded_degree w q y := by
  unfold exists_invariant_of_bounded_degree
  have tan_101 : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr hq.1.ne_zero
  have hqv : w.valuation L (q : L) < 1 := (valuation_nat_lt_one_iff_mem_prime w q).mpr hq.2
  exact div_pos (by exact_mod_cast valuation_factor_pos_of_finite hy wed_100) (by exact_mod_cast valuation_factor_pos_of_finite tan_101 hqv)

theorem local_weight_of_prime_power (w : IntegralFieldRealization L) (q : ℕ) {y : L} (hy : y ≠ 0) (n : ℕ) : exists_invariant_of_bounded_degree w q (y ^ n) = n * exists_invariant_of_bounded_degree w q y := by
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  unfold exists_invariant_of_bounded_degree valuation_pow_degree_le_of_total_degree_le
  rw [map_pow, ← WithZero.exp_log h0, ← WithZero.exp_nsmul, WithZero.log_exp, WithZero.log_exp]
  simp only [nsmul_eq_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  ring

end

theorem integral_model_galois_condition : dedekind_extension_condition_44 := by
  intro h_loc_17295 L _ _ _ d ζ x w q γ π u i k e hζ hact
  refine ⟨automorphism_permuted_density u i k hζ hact, fun hq hdi_100 hγ hk he hfix hint eva_108 => ?_⟩
  set ξ := (permuted_density_operator π u i k).exists_valuation_adapted_coordinates ζ x with hξ
  have h_le_214 : ζ ^ (k : ℕ) * γ ξ = ξ := automorphism_permuted_density u i k hζ hact
  have lie_103 : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  have h_loc_6882 : w.valuation L ζ = 1 := valuation_root_of_unity_3 w lie_103 hζ.pow_eq_one
  have h_loc_5365 : w.valuation L ξ ≤ 1 := by
    rw [hξ, permuted_density_eq_sum]
    refine (w.valuation L).map_sum_le fun j _ => ?_
    rw [map_mul, map_pow, h_loc_6882, one_pow, one_mul]
    exact hint j
  have h_loc_21183 : ζ ^ (k : ℕ) ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hk k.isLt
  have hcop : Nat.Coprime q d.factorial := (Nat.Prime.coprime_iff_not_dvd hq.1).mpr fun h => by
    rw [hq.1.dvd_factorial] at h
    omega
  have h_loc_22482 : (ζ ^ (k : ℕ)) ^ d.factorial = 1 := by
    rw [← pow_mul, mul_comm (k : ℕ), pow_mul, hζ.pow_eq_one, one_pow]
  have hunit := valuation_one_sub_root_of_unity w hq hcop lie_103 h_loc_22482 h_loc_21183
  have h_lt_1160 : w.valuation L ξ < 1 := by
    have h1 := hγ.1 ξ h_loc_5365
    have h2 : (1 - ζ ^ (k : ℕ)) * ξ = ζ ^ (k : ℕ) * (γ ξ - ξ) := by linear_combination -h_le_214
    have h3 : w.valuation L ((1 - ζ ^ (k : ℕ)) * ξ) < 1 := by
      rw [h2, map_mul, map_pow, h_loc_6882, one_pow, one_mul]
      exact h1
    rwa [map_mul, hunit, one_mul] at h3
  have h_mem_2131 : ∀ n : ℕ, γ ^ n ∈ Subgroup.zpowers γ := fun n =>
    (Subgroup.zpowers γ).pow_mem (Subgroup.mem_zpowers γ) n
  have h_loc_7148 : (γ ^ e) ξ = ξ := by
    rw [hξ, permuted_density_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, fixed_of_mem_zpowers hact.1 (h_mem_2131 e), map_coordinate_triple, hfix j]
  have h_loc_11490 : ∀ n : ℕ, ζ ^ ((k : ℕ) * n) * (γ ^ n) ξ = ξ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h_loc_9076 : (γ ^ n) ζ = ζ := fixed_of_mem_zpowers hact.1 (h_mem_2131 n)
      have h := congrArg (γ ^ n) h_le_214
      rw [map_mul, map_pow, h_loc_9076] at h
      rw [pow_succ γ n, AlgEquiv.mul_apply, mul_add, pow_add, mul_one, mul_assoc, h, ih]
  have h_loc_20580 : ζ ^ ((k : ℕ) * e) = 1 := by
    have h := h_loc_11490 e
    rw [h_loc_7148] at h
    exact mul_right_cancel₀ eva_108 (h.trans (one_mul ξ).symm)
  have h_loc_21344 : γ (ξ ^ e) = ξ ^ e := by
    have h := congrArg (· ^ e) h_le_214
    rw [mul_pow, ← pow_mul, h_loc_20580, one_mul] at h
    rw [map_pow]
    exact h
  have h_mem_929 : ∀ h, preserves_valuation_subring w h → h (ξ ^ e) = ξ ^ e := fun h hh =>
    fixed_of_mem_zpowers h_loc_21344 (hγ.2 h hh)
  obtain ⟨n, hn⟩ := h_loc_17295 L w q (ξ ^ e) hq h_mem_929
  rw [local_weight_of_prime_power w q eva_108 e] at hn
  have hpos := local_exponent_pos_of_valuation_lt_one hq eva_108 h_lt_1160
  have lie_bracket_eq_zero_of_ne : (0 : ℝ) < e := by exact_mod_cast he
  have form_nonneg_of_mem : (0 : ℝ) < n := by rw [← hn]; positivity
  have hn1 : (1 : ℤ) ≤ n := by
    have : (0 : ℤ) < n := by exact_mod_cast form_nonneg_of_mem
    omega
  have h_loc_6540 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [div_le_iff₀ lie_bracket_eq_zero_of_ne]
  linarith

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
