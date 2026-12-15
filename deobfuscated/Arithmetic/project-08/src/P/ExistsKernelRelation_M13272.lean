import P.ModularResidueValue_M31420

noncomputable section

namespace Corollaries_1

open ModularForm ModularFormClass EisensteinSeries PowerSeries UpperHalfPlane ArithmeticFunction
open scoped MatrixGroups ArithmeticFunction.sigma

private lemma twelve_dvd_divisor_sum_combination (n : ℕ) : (12 : ℤ) ∣ 5 * (σ 3 n : ℤ) + 7 * (σ 5 n : ℤ) := by
  simp only [sigma_apply, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.dvd_sum fun d _ => ?_
  have hres : ∀ x : ZMod 12, 5 * x ^ 3 + 7 * x ^ 5 = 0 := by decide
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp (by push_cast; exact hres d)

private def integral_power_series (k : ℕ) : PowerSeries ℤ := PowerSeries.mk fun n => (σ k n : ℤ)

private def integral_eisenstein_series : PowerSeries ℤ :=
  PowerSeries.mk fun n => (5 * (σ 3 n : ℤ) + 7 * (σ 5 n : ℤ)) / 12

private def integral_discriminant_series : PowerSeries ℤ :=
  integral_eisenstein_series + 100 * integral_power_series 3 ^ 2 + 8000 * integral_power_series 3 ^ 3 - 147 * integral_power_series 5 ^ 2

private lemma weighted_divisor_series_identity :
    12 * integral_eisenstein_series = 5 * integral_power_series 3 + 7 * integral_power_series 5 := by
  ext n
  simp only [PowerSeries.coeff_ofNat_mul, map_add, integral_eisenstein_series, integral_power_series, PowerSeries.coeff_mk]
  exact Int.mul_ediv_cancel' (twelve_dvd_divisor_sum_combination n)

private lemma eisenstein_discriminant_identity :
    (1 + 240 * integral_power_series 3) ^ 3 - (1 - 504 * integral_power_series 5) ^ 2 = 1728 * integral_discriminant_series := by
  unfold integral_discriminant_series
  linear_combination -144 * weighted_divisor_series_identity

private lemma eisenstein_four_q_expansion :
    qExpansion 1 E₄ = PowerSeries.map (Int.castRingHom ℂ) (1 + 240 * integral_power_series 3) := by
  ext n
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [integral_power_series, map_ofNat, -PowerSeries.coeff_zero_eq_constantCoeff]
  · have hb : bernoulli 4 = -1 / 30 := by decide +kernel
    simp [integral_power_series, hn.ne', hb, map_ofNat]
    norm_num

private lemma q_expansion_eisenstein_six :
    qExpansion 1 E₆ = PowerSeries.map (Int.castRingHom ℂ) (1 - 504 * integral_power_series 5) := by
  ext n
  rw [E_qExpansion_coeff _ ⟨3, rfl⟩]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [integral_power_series, map_ofNat, -PowerSeries.coeff_zero_eq_constantCoeff]
  · have hb : bernoulli 6 = 1 / 42 := by decide +kernel
    simp [integral_power_series, hn.ne', hb, map_ofNat]
    norm_num

private def weight_twelve_form_2 : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (E₄.pow 3) - ModularForm.mcast (by decide) (E₆.pow 2)

private lemma q_expansion_discriminant :
    qExpansion 1 ModularForm.discriminant =
      PowerSeries.map (Int.castRingHom ℂ) integral_discriminant_series := by
  have h_loc_24996 : (ModularForm.discriminant : ℍ → ℂ) = (1 / 1728 : ℂ) • ⇑weight_twelve_form_2 := by
    ext z
    rw [Pi.smul_apply, smul_eq_mul, discriminant_eq_E₄_cube_sub_E₆_sq]
    simp only [weight_twelve_form_2, sub_apply, coe_mcast, ModularForm.coe_pow, Pi.pow_apply]
    ring
  have h_loc_14487 : qExpansion 1 weight_twelve_form_2 = qExpansion 1 E₄ ^ 3 - qExpansion 1 E₆ ^ 2 := by
    simp only [weight_twelve_form_2, FunLike.coe_sub, coe_mcast,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hint := congrArg (PowerSeries.map (Int.castRingHom ℂ)) eisenstein_discriminant_identity
  simp only [map_sub, map_pow, map_mul, map_ofNat] at hint
  rw [h_loc_24996, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, h_loc_14487, eisenstein_four_q_expansion,
    q_expansion_eisenstein_six]
  simp only [map_sub, map_mul, map_ofNat, map_add, map_one] at hint ⊢
  rw [hint, PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_ofNat (PowerSeries.C (R := ℂ)) 1728,
    ← map_mul]
  norm_num

private def polynomials_over_subfield (A : Subring ℂ) : Subring (PowerSeries ℂ) :=
  (PowerSeries.map A.subtype).range

private lemma mem_iff_coeff_mem_subfield {A : Subring ℂ} {p : PowerSeries ℂ} :
    p ∈ polynomials_over_subfield A ↔ ∀ i, p.coeff i ∈ A := by
  constructor
  · rintro ⟨q, rfl⟩ i
    simp
  · intro hp
    refine ⟨PowerSeries.mk fun i => ⟨p.coeff i, hp i⟩, ?_⟩
    ext i
    simp

private lemma map_int_series_mem (A : Subring ℂ) (s : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom ℂ) s ∈ polynomials_over_subfield A :=
  mem_iff_coeff_mem_subfield.2 fun i => by simp [intCast_mem]

private def complex_power_series : PowerSeries ℂ :=
  PowerSeries.mk fun n => (qExpansion 1 ModularForm.discriminant).coeff (n + 1)

private lemma x_mul_normalized_discriminant :
    PowerSeries.X * complex_power_series = qExpansion 1 ModularForm.discriminant := by
  ext n
  rcases n with _ | n
  · simpa [complex_power_series] using (PowerSeries.coeff_of_lt_order 0
      (by rw [discriminant_qExpansion_order]; exact zero_lt_one)).symm
  · simp [complex_power_series, PowerSeries.coeff_succ_X_mul]

private lemma exists_discriminant_series_inverse (A : Subring ℂ) :
    ∃ V ∈ polynomials_over_subfield A, V * complex_power_series = 1 := by
  have hmem : complex_power_series ∈ polynomials_over_subfield A := by
    refine mem_iff_coeff_mem_subfield.2 fun i => ?_
    rw [complex_power_series, PowerSeries.coeff_mk]
    exact mem_iff_coeff_mem_subfield.1 (q_expansion_discriminant ▸ map_int_series_mem A _) (i + 1)
  obtain ⟨U, hU⟩ := hmem
  have hconst : PowerSeries.constantCoeff U = ((1 : Aˣ) : A) := by
    apply Subtype.ext
    have := congrArg (PowerSeries.coeff 0) hU
    simp only [PowerSeries.coeff_map, complex_power_series, PowerSeries.coeff_mk, zero_add,
      discriminant_qExpansion_coeff_one] at this
    simpa using this
  refine ⟨PowerSeries.map A.subtype (PowerSeries.invOfUnit U 1), ⟨_, rfl⟩, ?_⟩
  rw [← hU, ← map_mul, mul_comm, PowerSeries.mul_invOfUnit U 1 hconst, map_one]

private lemma coeff_mul_at_order_sum {V S : PowerSeries ℂ} {a : ℕ} (hV : PowerSeries.constantCoeff V = 1)
    (hS : ∀ j < a, S.coeff j = 0) :
    (∀ j < a, (V * S).coeff j = 0) ∧ (V * S).coeff a = S.coeff a := by
  obtain ⟨T, rfl⟩ := (PowerSeries.X_pow_dvd_iff (n := a)).2 hS
  rw [mul_left_comm]
  refine ⟨fun j hj => ?_, ?_⟩
  · simp [PowerSeries.coeff_X_pow_mul', show ¬ a ≤ j by omega]
  · simp [PowerSeries.coeff_X_pow_mul', hV]

private lemma q_expansion_sub_constant_decomposition {A : Subring ℂ} {k : ℕ}
    (g : ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ)) (hg : qExpansion 1 g ∈ polynomials_over_subfield A) :
    ∃ h : ModularForm 𝒮ℒ (((12 * k : ℕ) : ℤ) - 12), qExpansion 1 h ∈ polynomials_over_subfield A ∧
      qExpansion 1 g - (qExpansion 1 g).coeff 0 • qExpansion 1 E₄ ^ (3 * k) =
        PowerSeries.X * (complex_power_series * qExpansion 1 h) ∧
      ∀ τ, g τ = (qExpansion 1 g).coeff 0 * E₄ τ ^ (3 * k) +
        ModularForm.discriminant τ * h τ := by
  set c := (qExpansion 1 g).coeff 0 with hc
  set E : ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ) := ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * k))
  set f : ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ) := g - c • E with hf
  have hfq : qExpansion 1 f = qExpansion 1 g - c • qExpansion 1 E₄ ^ (3 * k) := by
    rw [hf, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
    simp only [E, coe_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have h_loc_1940 : (qExpansion 1 E₄).coeff 0 = 1 := E_qExpansion_coeff_zero _ ⟨2, rfl⟩
  have eq_zero_of_rat_mul_integral : (qExpansion 1 f).coeff 0 = 0 := by
    rw [hfq, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, h_loc_1940, one_pow, smul_eq_mul, mul_one, hc, sub_self]
  set h := CuspForm.discriminantEquiv (toCuspForm f eq_zero_of_rat_mul_integral)
  have h_loc_19515 : qExpansion 1 f = PowerSeries.X * (complex_power_series * qExpansion 1 h) := by
    rw [qExpansion_eq_qExpansion_discriminant_mul f eq_zero_of_rat_mul_integral, ← mul_assoc, x_mul_normalized_discriminant]
  have hfA : qExpansion 1 f ∈ polynomials_over_subfield A := by
    refine mem_iff_coeff_mem_subfield.2 fun i => ?_
    rw [hfq, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
    refine sub_mem (mem_iff_coeff_mem_subfield.1 hg i) (mul_mem (mem_iff_coeff_mem_subfield.1 hg 0) ?_)
    exact mem_iff_coeff_mem_subfield.1 (pow_mem (eisenstein_four_q_expansion ▸ map_int_series_mem A _) _) i
  have hSA : complex_power_series * qExpansion 1 h ∈ polynomials_over_subfield A := by
    refine mem_iff_coeff_mem_subfield.2 fun i => ?_
    have := mem_iff_coeff_mem_subfield.1 hfA (i + 1)
    rwa [h_loc_19515, PowerSeries.coeff_succ_X_mul] at this
  obtain ⟨V, h_le_2823, hV⟩ := exists_discriminant_series_inverse A
  refine ⟨h, ?_, hfq ▸ h_loc_19515, fun τ => ?_⟩
  · have hh : qExpansion 1 h = V * (complex_power_series * qExpansion 1 h) := by
      rw [← mul_assoc, hV, one_mul]
    rw [hh]
    exact mul_mem h_le_2823 hSA
  · have hτ : ModularForm.discriminant τ * h τ = f τ :=
      discriminant_mul_discriminantEquiv_apply (toCuspForm f eq_zero_of_rat_mul_integral) τ
    have hfτ : f τ = g τ - c * E₄ τ ^ (3 * k) := by
      simp only [hf, E, sub_apply, _root_.smul_apply, coe_mcast, ModularForm.coe_pow,
        Pi.pow_apply, smul_eq_mul]
    linear_combination -hfτ - hτ

private lemma normalized_discriminant_constant :
    PowerSeries.constantCoeff complex_power_series = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, complex_power_series, PowerSeries.coeff_mk,
    zero_add, discriminant_qExpansion_coeff_one]

private lemma exists_kernel_relation (A : Subring ℂ) (m : ℕ) :
    ∀ (g : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)) (a : ℕ), qExpansion 1 g ∈ polynomials_over_subfield A →
      (∀ i < a, (qExpansion 1 g).coeff i = 0) → ∃ c : ℕ → ℂ, (∀ i, c i ∈ A) ∧
        (∀ i < a, c i = 0) ∧ c a = (qExpansion 1 g).coeff a ∧ (∀ i, m < i → c i = 0) ∧
        ∀ τ, g τ = ∑ i ∈ Finset.range (m + 1),
          c i * ModularForm.discriminant τ ^ i * E₄ τ ^ (3 * (m - i)) := by
  induction m with
  | zero =>
    intro g a hg ha
    obtain ⟨h, -, hq, hτ⟩ := q_expansion_sub_constant_decomposition g hg
    have house_zero_2 : ⇑h = 0 := levelOne_neg_weight_eq_zero (by norm_num) h
    have h_mem_1918 : ∀ i, i ≠ 0 → (qExpansion 1 g).coeff i = 0 := by
      intro i hi
      have := congrArg (PowerSeries.coeff i) hq
      simpa [house_zero_2, qExpansion_zero, PowerSeries.coeff_one, hi] using this
    refine ⟨fun i => if i = 0 then (qExpansion 1 g).coeff 0 else 0, fun i => ?_, fun i hi => ?_, ?_,
      fun i hi => ?_, fun τ => ?_⟩
    · dsimp only
      split_ifs
      exacts [mem_iff_coeff_mem_subfield.1 hg 0, zero_mem _]
    · dsimp only
      split_ifs with h0
      · subst h0
        exact ha 0 hi
      · rfl
    · dsimp only
      split_ifs with h0
      · rw [h0]
      · exact (h_mem_1918 a h0).symm
    · simp [show i ≠ 0 by omega]
    · simp [hτ, house_zero_2]
  | succ m ih =>
    intro g a hg ha
    obtain ⟨h, weighted_polynomial_element_1, hq, hτ⟩ := q_expansion_sub_constant_decomposition g hg
    have hlead : (∀ i < a - 1, (qExpansion 1 h).coeff i = 0) ∧
        (0 < a → (qExpansion 1 h).coeff (a - 1) = (qExpansion 1 g).coeff a) := by
      rcases Nat.eq_zero_or_pos a with rfl | ha0
      · exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun h0 => absurd h0 (lt_irrefl 0)⟩
      obtain ⟨V, -, hV⟩ := exists_discriminant_series_inverse A
      have hV0 : PowerSeries.constantCoeff V = 1 := by
        have := congrArg PowerSeries.constantCoeff hV
        rwa [map_mul, normalized_discriminant_constant, mul_one, map_one] at this
      have hshift : ∀ j, (complex_power_series * qExpansion 1 h).coeff j =
          (qExpansion 1 g).coeff (j + 1) := by
        intro j
        have := congrArg (PowerSeries.coeff (j + 1)) hq
        rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_smul, ha 0 ha0, zero_smul,
          sub_zero] at this
        exact this.symm
      have h_loc_3471 := coeff_mul_at_order_sum hV0 (a := a - 1) fun j hj => by
        rw [hshift]
        exact ha (j + 1) (by omega)
      rw [← mul_assoc, hV, one_mul] at h_loc_3471
      refine ⟨h_loc_3471.1, fun _ => ?_⟩
      rw [h_loc_3471.2, hshift, Nat.sub_add_cancel ha0]
    obtain ⟨c', h_loc_24499, hc0, hca, commute_adjoin_of_commute_pow, h_loc_13229⟩ :=
      ih (ModularForm.mcast (by push_cast; ring) h) (a - 1) weighted_polynomial_element_1 hlead.1
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, c = fun i => if i = 0 then (qExpansion 1 g).coeff 0 else c' (i - 1) :=
      ⟨_, rfl⟩
    have h_loc_17894 : c 0 = (qExpansion 1 g).coeff 0 := by simp [hc]
    have h_loc_11481 : ∀ i, c (i + 1) = c' i := by simp [hc]
    refine ⟨c, fun i => ?_, fun i hi => ?_, ?_, fun i hi => ?_, fun τ => ?_⟩
    · rcases i with _ | i
      · rw [h_loc_17894]
        exact mem_iff_coeff_mem_subfield.1 hg 0
      · rw [h_loc_11481]
        exact h_loc_24499 i
    · rcases i with _ | i
      · rw [h_loc_17894]
        exact ha 0 hi
      · rw [h_loc_11481]
        exact hc0 i (by omega)
    · rcases a with _ | a
      · exact h_loc_17894
      · have hlast := hlead.2 (Nat.succ_pos a)
        simp only [Nat.add_sub_cancel] at hca hlast
        rw [h_loc_11481, hca]
        exact hlast
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [h_loc_11481]
      exact commute_adjoin_of_commute_pow i (by omega)
    · have hh : h τ = _ := h_loc_13229 τ
      rw [hτ, hh, Finset.mul_sum,
        Finset.sum_range_succ' (fun i => c i * ModularForm.discriminant τ ^ i * E₄ τ ^ (3 * (m + 1 - i)))]
      simp only [h_loc_11481, h_loc_17894, Nat.add_sub_add_right, Nat.sub_zero, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring

theorem discriminant_finset_property : elliptic_local_condition_2 := fun A m a g hA ha =>
  exists_kernel_relation A m g a (mem_iff_coeff_mem_subfield.2 hA) ha

end Corollaries_1
