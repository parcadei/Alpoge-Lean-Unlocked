import P.ModelLiftingPrinciples_M15797

noncomputable section

open MvPolynomial w_arith.V.EffectiveForm_1
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.PolynomialIdentities_3
open OppositeUnipotentFactorization
open HahnSeries (single)

variable {h_loc_7156 : Type} [CommRing h_loc_7156] {g : ℕ}

theorem eight_mul_add_two_le_ex (n : ℕ) : 8 * n + 2 ≤ ex n := by
  unfold ex
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have h3 : (n + 2) ^ 3 ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (n + 2) ^ 3 = (n + 2) * (n + 2) * (n + 2) := by ring
    have h5 : 8 * n + 2 ≤ (n + 2) * (n + 2) * (n + 2) := by nlinarith
    omega

theorem id_le_ex : id ≤ ex := fun n => by
  have := eight_mul_add_two_le_ex n
  simp only [id]
  omega

theorem iterate_le_of_monotone_bound {a b : ℕ} (h : a ≤ b) (n : ℕ) : ex^[a] n ≤ ex^[b] n :=
  Function.monotone_iterate_of_id_le id_le_ex h n

theorem monotone_ex_1 : Monotone ex := fun a b h => by
  unfold ex
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem small_le_triple_iterate (g : ℕ) : small g ≤ ex^[3] g := by
  have hX := eight_mul_add_two_le_ex g
  have hm : (4 * g + 2) ^ 4 ≤ ex (ex g) := by
    unfold ex at *
    calc (4 * g + 2) ^ 4 ≤ ((g + 2) ^ (g + 2) + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((g + 2) ^ (g + 2) + 2) ^ ((g + 2) ^ (g + 2) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : small g ≤ ex ((4 * g + 2) ^ 4) := by
    unfold small ex
    calc ((4 * g + 2) ^ 4).factorial ≤ ((4 * g + 2) ^ 4) ^ ((4 * g + 2) ^ 4) := Nat.factorial_le_pow _
      _ ≤ ((4 * g + 2) ^ 4 + 2) ^ ((4 * g + 2) ^ 4) := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((4 * g + 2) ^ 4 + 2) ^ ((4 * g + 2) ^ 4 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc small g ≤ ex ((4 * g + 2) ^ 4) := h1
    _ ≤ ex (ex (ex g)) := monotone_ex_1 hm
    _ = ex^[3] g := rfl

theorem seminorm_nat_cast_le_2 {T : Type} [CommRing T] (ν : RingSeminorm T) (h1 : ν 1 ≤ 1) (n : ℕ) :
    ν (n : T) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc ν ((n : T) + 1) ≤ ν n + ν 1 := map_add_le_add ν _ _
      _ ≤ n + 1 := add_le_add ih h1

theorem count_complement_bounded_triple {G : Finset ℕ} (hG : bounded_triple g G) :
    Nat.count (· ∉ G) (2 * g) = g := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (2 * g)).filter (· ∈ G) = G := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi => (hG.2 i hi).2
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g)) (· ∈ G)
  rw [hsub, Finset.card_range, hG.1] at h
  omega

theorem nth_complement_lt_twice_genus {G : Finset ℕ} (hG : bounded_triple g G) (a : Fin g) :
    Nat.nth (· ∉ G) a < 2 * g :=
  Nat.nth_lt_of_lt_count (by rw [count_complement_bounded_triple hG]; exact a.2)

theorem uniform_laurent_coefficient_bound (noe_100 : dedekind_domain_arithmetic_condition_2) (scaled_root_bound : integral_polynomial_family_condition_1) (C : FixedPairDecomposition h_loc_7156 g) (hg : 0 < g)
    (hC : C.theta_value_entry_nonvanishing) (local_condition_of_not_dvd : h_loc_7156) (ht : (small g : h_loc_7156) * local_condition_of_not_dvd = 1) {N : ℕ} (co : Fin N → ℕ × ℤ)
    (hbound : ∀ (R' : Type) [CommRing R'] (ρ : h_loc_7156 →+* R') (ν : RingSeminorm R'), ν 1 ≤ 1 → ν (ρ local_condition_of_not_dvd) ≤ 2 →
      (∀ p, ν (ρ (C.exists_embedding_tensor_retraction co p)) ≤ 2) → ∀ j, has_normalized_inverse_data ν (ex^[20 * (g + j + 1)] g) ((C.map ρ).f j))
    {T : Type} [CommRing T] (κ : h_loc_7156 →+* T) (b : Fin (2 * g) → T) (ν : RingSeminorm T)
    (Φ : T⸨X⸩ ≃ₐ[T] T⸨X⸩) (h1 : ν 1 ≤ 1) (denominator_mul_height_le_prod : ν (κ local_condition_of_not_dvd) ≤ 2) (hcb : ∀ p, ν (κ (C.exists_embedding_tensor_retraction co p)) ≤ 2)
    (h_ne_zero_1195 : ∀ h, ν (b h) ≤ 2) (hΦ : has_unit_multiplier 1 Φ)
    (h_loc_10489 : Φ ((C.map κ).fif_100 b) = single (-(2 * g : ℕ) : ℤ) 1) (S : Finset ℕ) :
    (∀ j ≤ 4 * g + 1, has_normalized_inverse_data ν (ex^[20 * (5 * g + 2) + 8] g) (Φ ((C.map κ).f j))) ∧
      ν ((C.map κ).laurent_finite_functional Φ S) ≤ 2 ^ ex^[20 * (5 * g + 2) + 10] g := by
  classical
  have L := noe_100 T ν h1
  have mono : ∀ {s s' : ℕ} {y : T⸨X⸩}, has_normalized_inverse_data ν s y → s ≤ s' → has_normalized_inverse_data ν s' y := fun hy hss => (L.2.1 _ _ hy).1 _ hss
  set k₀ := 20 * (5 * g + 2) with hk₀
  set s₀ := ex^[k₀] g with hs₀
  have h_le_408 : g ≤ s₀ := by
    have := iterate_le_of_monotone_bound (show 0 ≤ k₀ by omega) g
    simpa using this
  have h_le_6862 : small g ≤ s₀ := (small_le_triple_iterate g).trans (iterate_le_of_monotone_bound (by omega) g)
  have hf : ∀ j ≤ 4 * g + 1, has_normalized_inverse_data ν s₀ ((C.map κ).f j) := fun j hj =>
    mono (hbound T κ ν h1 denominator_mul_height_le_prod hcb j) (iterate_le_of_monotone_bound (by omega) g)
  have two_le : ∀ {s : ℕ}, 1 ≤ s → (2 : ℝ) ≤ 2 ^ s := fun hs => by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ _ := pow_le_pow_right₀ (by norm_num) hs
  have h_le_3218 : 1 ≤ s₀ := by omega
  have eval2_smul_of_is_homogeneous : ∀ h : Fin (2 * g), has_normalized_inverse_data ν (2 * s₀) (b h • (C.map κ).f h) := fun h =>
    (L.2.1 _ _ (hf h (by omega))).2.2.2.1 _ ((h_ne_zero_1195 h).trans (two_le h_le_3218))
  have hsum : has_normalized_inverse_data ν (2 * (2 * s₀)) (∑ h, b h • (C.map κ).f h) := by
    refine L.2.2.1 (Fin (2 * g)) Finset.univ _ (2 * s₀) ?_ fun h _ => eval2_smul_of_is_homogeneous h
    rw [Finset.card_univ, Fintype.card_fin]
    calc 2 * g ≤ 2 * s₀ := by omega
      _ ≤ 2 ^ (2 * s₀) := (Nat.lt_two_pow_self).le
  have pairing_neg_left : has_normalized_inverse_data ν (2 * (2 * (2 * s₀))) ((C.map κ).fif_100 b) := by
    have e : (C.map κ).fif_100 b = ∑ i : Fin 2, ![(C.map κ).f (2 * g), ∑ h, b h • (C.map κ).f h] i := by
      simp [FixedPairDecomposition.fif_100, Fin.sum_univ_two]
    rw [e]
    refine L.2.2.1 (Fin 2) Finset.univ _ (2 * (2 * s₀)) ?_ fun i _ => ?_
    · rw [Finset.card_univ, Fintype.card_fin]
      calc 2 ≤ 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * (2 * s₀)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · fin_cases i
      · exact mono (hf _ (by omega)) (by omega)
      · exact hsum
  set s₁ := ex s₀ with hs₁
  have h_loc_14754 := eight_mul_add_two_le_ex s₀
  have h_loc_12775 : has_normalized_inverse_data ν s₁ ((C.map κ).fif_100 b) := mono pairing_neg_left (by omega)
  have hf₁ : ∀ j ≤ 4 * g + 1, has_normalized_inverse_data ν s₁ ((C.map κ).f j) := fun j hj => mono (hf j hj) (by omega)
  have hdvd : 2 * g ∣ small g := Nat.dvd_factorial (by omega)
    ((show 2 * g ≤ 4 * g + 2 by omega).trans (Nat.le_self_pow (by norm_num) _))
  set t : T := ((small g / (2 * g) : ℕ) : T) * κ local_condition_of_not_dvd with h_arg_6956
  have hat : ((2 * g : ℕ) : T) * t = 1 := by
    rw [h_arg_6956, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    have := congrArg κ ht
    simpa using this
  have h_le_616 : ν t ≤ 2 ^ s₁ := by
    have e1 : ν t ≤ ((small g / (2 * g) : ℕ) : ℝ) * 2 :=
      (map_mul_le_mul ν _ _).trans (mul_le_mul (seminorm_nat_cast_le_2 ν h1 _) denominator_mul_height_le_prod (by positivity) (by positivity))
    have e2 : ((small g / (2 * g) : ℕ) : ℝ) * 2 ≤ ((2 * s₀ : ℕ) : ℝ) := by
      have : small g / (2 * g) ≤ s₀ := (Nat.div_le_self _ _).trans h_le_6862
      have : ((small g / (2 * g) : ℕ) : ℝ) ≤ s₀ := by exact_mod_cast this
      push_cast
      linarith
    have spe_100 : ((2 * s₀ : ℕ) : ℝ) ≤ 2 ^ s₁ := by
      have : 2 * s₀ < 2 ^ s₁ := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
      exact_mod_cast this.le
    exact e1.trans (e2.trans spe_100)
  have h_loc_7081 : ∀ j ≤ 4 * g + 1, has_normalized_inverse_data ν (ex^[k₀ + 8] g) (Φ ((C.map κ).f j)) := fun j hj => by
    have h := scaled_root_bound T ν (2 * g) s₁ t ((C.map κ).fif_100 b) ((C.map κ).f j) Φ (by omega) (by omega) hat h1 h_le_616 hΦ
      h_loc_10489 h_loc_12775 (hf₁ j hj)
    refine mono h ?_
    have e : ex^[6] s₁ = ex^[k₀ + 7] g := by
      rw [show k₀ + 7 = 6 + (k₀ + 1) by omega, Function.iterate_add_apply, Function.iterate_succ_apply' ex k₀ g]
    rw [e]
    exact iterate_le_of_monotone_bound (by omega) g
  refine ⟨h_loc_7081, ?_⟩
  set s₂ := ex^[k₀ + 8] g with hs₂
  have hcell : bounded_triple g C.card_mul_error_le := ⟨hC.card, hC.range⟩
  have h_loc_576 : ∀ a c : Fin g, ν ((Matrix.of fun a b : Fin g => (Φ ((C.map κ).f (Nat.nth (· ∉ (C.map κ).card_mul_error_le) a))).coeff
      (-(Nat.nth (· ∉ S) b : ℤ))) a c) ≤ 2 ^ ex s₂ := fun a c => by
    have hlt : Nat.nth (· ∉ C.card_mul_error_le) a < 2 * g := nth_complement_lt_twice_genus hcell a
    simp only [Matrix.of_apply]
    exact (L.2.1 _ _ (h_loc_7081 _ (by change Nat.nth (· ∉ C.card_mul_error_le) a ≤ 4 * g + 1; omega))).2.2.2.2.2 _ (by omega)
  have hg₂ : Fintype.card (Fin g) ≤ ex s₂ := by
    rw [Fintype.card_fin]
    have := eight_mul_add_two_le_ex s₂
    have := iterate_le_of_monotone_bound (show 0 ≤ k₀ + 8 by omega) g
    simp only [Function.iterate_zero, id] at this
    omega
  have dif_105 := (L.2.2.2.2 (Fin g) _ (ex s₂) hg₂ h_loc_576).1
  have e : ex (ex s₂) = ex^[k₀ + 10] g := by
    rw [show k₀ + 10 = k₀ + 8 + 1 + 1 by omega, Function.iterate_succ_apply' ex (k₀ + 8 + 1) g,
      Function.iterate_succ_apply' ex (k₀ + 8) g]
  rw [← e]
  exact dif_105

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.PolynomialIdentities_3
