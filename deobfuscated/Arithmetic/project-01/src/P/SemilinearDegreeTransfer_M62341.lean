import P.SystemLabelCondition_M05691
import P.IntegralConditionOfDvd_M96529

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K w_arith.AbelianHeights_1 MvPolynomial ArithmeticAnalysis

variable {g M : ℕ}

theorem map_theta_power_series {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (ζ : K) (b : Der_100 g M) :
    MvPowerSeries.map f (theta_power_series M ζ b) = theta_power_series M (f ζ) b := by
  ext d
  rw [MvPowerSeries.coeff_map]
  simp only [MvPowerSeries.coeff_apply, theta_power_series, map_sum, map_pow]

theorem is_primitive_root_ex_two_div_square (hM : M ≠ 0) : IsPrimitiveRoot (ex (2 / M ^ 2)) (M ^ 2) := by
  convert Complex.isPrimitiveRoot_exp (M ^ 2) (pow_ne_zero 2 hM) using 1
  rw [ex]
  push_cast
  ring_nf

private theorem primitive_root_pow_mod {ζ : ℂ} {N : ℕ} (hN : N ≠ 0) (hζ : IsPrimitiveRoot ζ N) (n : ℤ) :
    ζ ^ (n % N).toNat = ζ ^ n := by
  have h0 : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hN
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ h0)]
  conv_rhs => rw [← Int.emod_add_mul_ediv n N, zpow_add₀ (hζ.ne_zero hN), zpow_mul, hζ.zpow_eq_one, one_zpow, mul_one]

private def semilinear_degree_transfer (hM : M ≠ 0) (k : ℕ) (c : Der_100 g M) : Der_100 g M :=
  (c.1, fun i => ⟨k * c.2 i % M, Nat.mod_lt _ (Nat.pos_of_ne_zero hM)⟩)

private theorem degree_transfer_injective_of_coprime (hM : M ≠ 0) {k : ℕ} (hk : k.Coprime M) : Function.Injective (semilinear_degree_transfer (g := g) hM k) := by
  intro c c' h
  refine Prod.ext (congrArg Prod.fst h :) (funext fun i => Fin.ext ?_)
  have h1 : k * c.2 i ≡ k * c'.2 i [MOD M] := congrArg Fin.val (congrFun (congrArg Prod.snd h) i)
  exact Nat.ModEq.eq_of_lt_of_lt (h1.cancel_left_of_coprime hk.symm) (c.2 i).2 (c'.2 i).2

private theorem degree_transfer_snd_coe (hM : M ≠ 0) (k : ℕ) (c : Der_100 g M) (i : Fin g) :
    (((semilinear_degree_transfer hM k c).2 i : ℕ) : ℤ) = k * (c.2 i : ℕ) - M * (k * c.2 i / M : ℕ) := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast Nat.mod_add_div (k * c.2 i) M

private theorem relation_map_condition.semilinear_degree_transfer (hM : M ≠ 0) {k : ℕ} (hk : Odd k) {χ : FiniteRelationWitnesses (Fin g) 2 → FiniteRelationWitnesses (Fin g) M}
    (h : relation_map_condition χ) : relation_map_condition (semilinear_degree_transfer hM k ∘ χ) := by
  intro q hq
  obtain ⟨c, l, hl⟩ := h q hq
  obtain ⟨n, rfl⟩ := level_zero_iff_exists_torsion.1 hq
  obtain ⟨j, rfl⟩ := hk
  refine ⟨c, (l.1, fun i => j * n.2 i + (2 * j + 1) * l.2 i - 2 * ((2 * j + 1) * (χ c).2 i / M : ℕ)),
    Prod.ext (congrArg Prod.fst hl :) (funext fun i => ?_)⟩
  have h1 := congrFun (congrArg Prod.snd hl) i
  have h2 := congrArg (Int.cast : ℤ → ℝ) (degree_transfer_snd_coe hM (2 * j + 1) (χ c) i)
  have h3 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [field_range_le_of_ratios_generate, torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier, Prod.snd_sub, Pi.sub_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    Function.comp] at h1 ⊢
  generalize (2 * j + 1) * (χ c).2 i / M = m at h2 ⊢
  push_cast at h1 h2 ⊢
  rw [h2, sub_div, mul_div_assoc, mul_div_cancel_left₀ _ h3]
  linear_combination (2 * j + 1) * h1

theorem relation_preserving_permutation (hM : M ≠ 0) (h₄ : 4 ∣ M) {ζ η : ℂ} (hζ : IsPrimitiveRoot ζ (M ^ 2))
    (hη : IsPrimitiveRoot η (M ^ 2)) : ∃ (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ),
      (∀ c, ε c ^ M = 1) ∧ (∀ χ, relation_map_condition χ → relation_map_condition (σ ∘ χ)) ∧
        ∀ c, theta_power_series M η c = MvPowerSeries.C (ε c) * theta_power_series M ζ (σ c) := by
  have hN : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  have := NeZero.mk hN
  obtain ⟨k, -, hk, rfl⟩ := hζ.isPrimitiveRoot_iff.1 hη
  have h_le_3868 : k.Coprime M := (Nat.coprime_pow_right_iff two_pos _ _).1 hk
  have hodd : Odd k := Nat.coprime_two_right.1 (h_le_3868.coprime_dvd_right (dvd_trans ⟨2, rfl⟩ h₄))
  have h0 := hζ.ne_zero hN
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (degree_transfer_injective_of_coprime hM h_le_3868)),
    fun c => ζ ^ (M * ∑ i, c.1 i * (k * c.2 i / M)), fun c => ?_, fun χ h => h.semilinear_degree_transfer hM hodd, fun c => ?_⟩
  · rw [← pow_mul, mul_right_comm, ← sq, pow_mul, hζ.pow_eq_one, one_pow]
  · ext d
    rw [MvPowerSeries.coeff_C_mul]
    simp only [MvPowerSeries.coeff_apply, theta_power_series, Equiv.ofBijective_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v wed_100 => ?_
    choose w hw using (show ∀ i, (M : ℤ) ∣ v i - (c.1 i : ℕ) from (Finset.mem_filter.1 wed_100).2.1)
    rw [← Nat.cast_pow, primitive_root_pow_mod hN hη, primitive_root_pow_mod hN hζ, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
      ← zpow_add₀ h0]
    have e : (k : ℤ) * ∑ i, v i * (c.2 i : ℕ) = (M * ∑ i, c.1 i * (k * c.2 i / M) : ℕ) +
        ∑ i, v i * ((semilinear_degree_transfer hM k c).2 i : ℕ) + (M ^ 2 : ℕ) * ∑ i, w i * (k * c.2 i / M : ℕ) := by
      simp only [degree_transfer_snd_coe, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination (M * (k * c.2 i / M : ℕ)) * hw i
    rw [e, zpow_add₀ h0, zpow_mul, hζ.zpow_eq_one, one_zpow, mul_one]

end NumberFieldEmbeddings_1
