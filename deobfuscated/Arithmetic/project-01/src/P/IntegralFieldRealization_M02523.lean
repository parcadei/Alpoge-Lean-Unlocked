import P.EventuallyScaleEstimateOfLiftAndShadow_M84734

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.ArithmeticMatrixTheory
open Matrix SiegelGeometry.weighted_degree_sequence_condition
variable {g : ℕ}

lemma dvd_coeff_of_dvd_chart {l : ℤ} {d : IntegralLieBracketBasis g} (H : ∀ n, l ∣ map_aeval_eq_zero_of_ker_le n d) (i : power_series_order_ideal g) : l ∣ d i := by
  rcases i with j | j
  · have := H (Pi.single (.inr j) 1)
    simpa [map_aeval_eq_zero_of_ker_le, J, fromBlocks_mulVec] using this
  · have := H (Pi.single (.inl j) 1)
    simpa [map_aeval_eq_zero_of_ker_le, J, fromBlocks_mulVec, neg_mulVec] using this
lemma congruent_iff_eq_add_smul {N : ℕ} {A B : upper_half_plane_relation g ℤ} : congruent_at_prime N A B ↔ ∃ C : upper_half_plane_relation g ℤ, A = B + (N : ℤ) • C := by
  constructor
  · intro H
    choose C hC using H
    refine ⟨Matrix.of C, ?_⟩
    ext i j
    have := hC i j
    simp only [Matrix.sub_apply] at this
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    omega
  · rintro ⟨C, rfl⟩ i j
    exact ⟨C i j, by rw [add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]⟩

section inj
variable {F : Type} [Field F] {l : ℤ} {ζ : ℤ → F} {u : IntegralLieBracketBasis g → F}

def W (ζ : ℤ → F) (u : IntegralLieBracketBasis g → F) (x c : IntegralLieBracketBasis g) : F := ζ (map_aeval_eq_zero_of_ker_le x c) * u (c + x)
def IntegralFieldRealization (l : ℤ) (ζ : ℤ → F) (u : IntegralLieBracketBasis g → F) (x x' : IntegralLieBracketBasis g) (κ : F) : Prop :=
  ∀ c, W ζ u x (l • c) = κ * W ζ u x' (l • c)

lemma exists_nonzero_theta_multiple (S : DerivationEmbeddingInvariance (2 * l) ζ u) (H : vanishes_on_lifts (2 * l) u) (x : IntegralLieBracketBasis g) : ∃ c, W ζ u x (l • c) ≠ 0 := by
  obtain ⟨m, hm⟩ := H x
  refine ⟨(2 : ℤ) • m, mul_ne_zero (theta_character_is_unit S _).ne_zero ?_⟩
  have : l • (2 : ℤ) • m + x = x + (2 * l) • m := by module
  rwa [this]
lemma IntegralFieldRealization.exists_root_reflection_matrix (x : IntegralLieBracketBasis g) : IntegralFieldRealization l ζ u x x 1 := fun _ => (one_mul _).symm
lemma IntegralFieldRealization.trans {x y z : IntegralLieBracketBasis g} {α β : F} (h1 : IntegralFieldRealization l ζ u x y α) (h2 : IntegralFieldRealization l ζ u y z β) :
    IntegralFieldRealization l ζ u x z (α * β) := fun c => by rw [h1, h2, mul_assoc]
lemma IntegralFieldRealization.lift_unique_of_jacobian (S : DerivationEmbeddingInvariance (2 * l) ζ u) (H : vanishes_on_lifts (2 * l) u) {x y : IntegralLieBracketBasis g} {α β : F} (h1 : IntegralFieldRealization l ζ u x y α)
    (h2 : IntegralFieldRealization l ζ u x y β) : α = β := by
  obtain ⟨c, hc⟩ := exists_nonzero_theta_multiple S H y
  exact mul_right_cancel₀ hc ((h1 c).symm.trans (h2 c))
lemma IntegralFieldRealization.eval_ne_zero_iff_eventually (S : DerivationEmbeddingInvariance (2 * l) ζ u) (H : vanishes_on_lifts (2 * l) u) {x y : IntegralLieBracketBasis g} {α : F} (h1 : IntegralFieldRealization l ζ u x y α) : α ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_nonzero_theta_multiple S H x
  rintro rfl
  exact hc (by rw [h1, zero_mul])

lemma even_theta_addition_identity (S : DerivationEmbeddingInvariance (2 * l) ζ u) (x y a b c s : IntegralLieBracketBasis g) :
    2 ^ g * (W ζ u (x + y) (l • a) * W ζ u (x - y) (l • b) * u (l • c) * u (l • ((2 : ℤ) • s - a - b - c))) =
      ∑ m : power_series_order_ideal g → Fin 2, ζ (16 * l ^ 2 * S.riemann_theta_addition.choose m - 4 * l ^ 2 * map_aeval_eq_zero_of_ker_le s (weighted_product_bound m)) *
        (W ζ u y (l • (a - s + (2 : ℤ) • weighted_product_bound m)) * W ζ u y (l • (s - b - (2 : ℤ) • weighted_product_bound m)) *
          W ζ u x (l • (s - c - (2 : ℤ) • weighted_product_bound m)) * W ζ u x (l • (a + b + c - s - (2 : ℤ) • weighted_product_bound m))) := by
  have R := S.riemann_theta_addition.choose_spec (l • a + (x + y)) (l • b + (x - y)) (l • c) (l • ((2 : ℤ) • s - a - b - c))
    (-(l • s) - x) (by module)
  have R' := congrArg (fun t => ζ (map_aeval_eq_zero_of_ker_le (x + y) (l • a)) * ζ (map_aeval_eq_zero_of_ker_le (x - y) (l • b)) * t) R
  simp only [Finset.mul_sum] at R'
  refine Eq.trans (by simp only [W]; ring) (R'.trans (Finset.sum_congr rfl fun m _ => ?_))
  have e1 : l • a + (x + y) + (-(l • s) - x) + (2 * l) • weighted_product_bound m = l • (a - s + (2 : ℤ) • weighted_product_bound m) + y := by module
  have e2 : l • b + (x - y) + (-(l • s) - x) + (2 * l) • weighted_product_bound m = -(l • (s - b - (2 : ℤ) • weighted_product_bound m) + y) := by module
  have spe_100 : l • c + (-(l • s) - x) + (2 * l) • weighted_product_bound m = -(l • (s - c - (2 : ℤ) • weighted_product_bound m) + x) := by module
  have finite_prime_condition_of_max_valuation_diff : l • ((2 : ℤ) • s - a - b - c) + (-(l • s) - x) + (2 * l) • weighted_product_bound m =
    -(l • (a + b + c - s - (2 : ℤ) • weighted_product_bound m) + x) := by module
  rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, S.even, S.even, S.even]
  have z : ζ (map_aeval_eq_zero_of_ker_le (x + y) (l • a)) * ζ (map_aeval_eq_zero_of_ker_le (x - y) (l • b)) * 
      ζ (4 * (2 * l) ^ 2 * S.riemann_theta_addition.choose m + 2 * (2 * l) * map_aeval_eq_zero_of_ker_le (-(l • s) - x) (weighted_product_bound m)) =
      ζ (16 * l ^ 2 * S.riemann_theta_addition.choose m - 4 * l ^ 2 * map_aeval_eq_zero_of_ker_le s (weighted_product_bound m)) * ζ (map_aeval_eq_zero_of_ker_le y (l • (a - s + (2 : ℤ) • weighted_product_bound m))) *
        ζ (map_aeval_eq_zero_of_ker_le y (l • (s - b - (2 : ℤ) • weighted_product_bound m))) * ζ (map_aeval_eq_zero_of_ker_le x (l • (s - c - (2 : ℤ) • weighted_product_bound m))) *
          ζ (map_aeval_eq_zero_of_ker_le x (l • (a + b + c - s - (2 : ℤ) • weighted_product_bound m))) := by
    simp only [← S.normalized_inverse_data_add_1]; congr 1
    simp only [chart_pairing_add_left, linearized_chart_add_right, linearized_chart_sub_left, linearized_chart_sub_right, linearized_chart_neg_left, linearized_chart_zsmul_left, chart_pairing_zsmul_right]; ring
  simp only [W]
  linear_combination (u (l • (a - s + (2 : ℤ) • weighted_product_bound m) + y) * u (l • (s - b - (2 : ℤ) • weighted_product_bound m) + y) *
    u (l • (s - c - (2 : ℤ) • weighted_product_bound m) + x) * u (l • (a + b + c - s - (2 : ℤ) • weighted_product_bound m) + x)) * z

lemma IntegralFieldRealization.add (S : DerivationEmbeddingInvariance (2 * l) ζ u) (H : vanishes_on_lifts (2 * l) u) (h2 : (2 : F) ≠ 0) {x x' y y' : IntegralLieBracketBasis g} {α β : F}
    (hx : IntegralFieldRealization l ζ u x x' α) (hy : IntegralFieldRealization l ζ u y y' β) (a b : IntegralLieBracketBasis g) :
    W ζ u (x + y) (l • a) * W ζ u (x - y) (l • b) =
      α ^ 2 * β ^ 2 * (W ζ u (x' + y') (l • a) * W ζ u (x' - y') (l • b)) := by
  obtain ⟨m, hm⟩ := H (l • (a + b))
  obtain ⟨m', hm'⟩ := H 0
  have e1 : l • (a + b) + (2 * l) • m = l • (a + b + (2 : ℤ) • m) := by module
  have e2 : (0 : IntegralLieBracketBasis g) + (2 * l) • m' = l • ((2 : ℤ) • (a + b + m + m') - a - b - (a + b + (2 : ℤ) • m)) := by
    module
  rw [e1] at hm; rw [e2] at hm'
  have R := even_theta_addition_identity S x y a b (a + b + (2 : ℤ) • m) (a + b + m + m')
  have R' := congrArg (fun t => α ^ 2 * β ^ 2 * t)
    (even_theta_addition_identity S x' y' a b (a + b + (2 : ℤ) • m) (a + b + m + m'))
  simp only [Finset.mul_sum] at R'
  have E := R.trans ((Finset.sum_congr rfl fun m _ => by rw [hx, hx, hy, hy]; ring).trans R'.symm)
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero g h2) (mul_ne_zero hm hm')) ?_
  linear_combination E

lemma theta_translate_multiple (S : DerivationEmbeddingInvariance (2 * l) ζ u) (x n : IntegralLieBracketBasis g) : IntegralFieldRealization l ζ u (x + (16 * l) • n) x (ζ (16 * l * map_aeval_eq_zero_of_ker_le n x)) := fun c => by
  have : l • c + (x + (16 * l) • n) = l • c + x + (4 * (2 * l)) • ((2 : ℤ) • n) := by module
  rw [W, W, this, theta_pair_lattice_translation S, ← mul_assoc (ζ _) (ζ _) (u _), ← mul_assoc (ζ _) (ζ _) (u _), ← S.normalized_inverse_data_add_1, ← S.normalized_inverse_data_add_1]
  congr 1
  refine theta_periodic S (map_aeval_eq_zero_of_ker_le n c) ?_
  simp only [chart_pairing_add_left, linearized_chart_add_right, linearized_chart_zsmul_left, chart_pairing_zsmul_right]; ring

lemma inj (L : ℕ) (hL : Odd L) (S : DerivationEmbeddingInvariance (2 * L) ζ u) (H : vanishes_on_lifts (2 * L) u) (h2 : (2 : F) ≠ 0) (hP : satisfies_hypersurface_equations L ζ)
    {x x' : IntegralLieBracketBasis g} {κ : F} (hx : IntegralFieldRealization L ζ u x x' κ) (i : power_series_order_ideal g) : (L : ℤ) ∣ (x - x') i := by
  obtain ⟨d, hd⟩ : ∃ d, d = x - x' := ⟨_, rfl⟩
  rw [← hd]
  obtain ⟨h_mem_1338, h1⟩ : ∃ h_mem_1338, IntegralFieldRealization L ζ u d 0 h_mem_1338 := by
    obtain ⟨a, ha⟩ := exists_nonzero_theta_multiple S H (x + x')
    refine ⟨κ ^ 2 * W ζ u (x' + x') ((L : ℤ) • a) / W ζ u (x + x') ((L : ℤ) • a), fun b => ?_⟩
    have := hx.add S H h2 (IntegralFieldRealization.exists_root_reflection_matrix x') a b
    rw [← hd, sub_self] at this
    field_simp
    linear_combination this
  have : ∀ y, ∃ μ, IntegralFieldRealization L ζ u (y + d) y μ := fun y => by
    obtain ⟨b, hb⟩ := exists_nonzero_theta_multiple S H (y - d)
    refine ⟨h_mem_1338 ^ 2 * W ζ u y ((L : ℤ) • b) / W ζ u (y - d) ((L : ℤ) • b), fun a => ?_⟩
    have := (IntegralFieldRealization.exists_root_reflection_matrix y).add S H h2 h1 a b
    rw [add_zero, sub_zero] at this
    field_simp
    linear_combination this
  choose μ hμ using this
  have mu_ne_zero : μ 0 ≠ 0 := (hμ 0).eval_ne_zero_iff_eventually S H
  have q : ∀ y z, μ (y + z) * μ (y - z) = μ y ^ 2 := fun y z => by
    obtain ⟨a, ha⟩ := exists_nonzero_theta_multiple S H (y + z)
    obtain ⟨b, hb⟩ := exists_nonzero_theta_multiple S H (y - z)
    have := (hμ y).add S H h2 (IntegralFieldRealization.exists_root_reflection_matrix z) a b
    have e1 : y + d + z = y + z + d := by module
    have e2 : y + d - z = y - z + d := by module
    rw [e1, e2, hμ, hμ] at this
    refine mul_right_cancel₀ (mul_ne_zero ha hb) ?_
    linear_combination this
  obtain ⟨χ, hχ⟩ : ∃ χ : IntegralLieBracketBasis g → F, ∀ a, μ a ^ 2 = μ 0 ^ 2 * χ a :=
    ⟨fun a => μ a ^ 2 / μ 0 ^ 2, fun a => by field_simp⟩
  have dot_product_singleton_words := pow_ne_zero 2 mu_ne_zero
  have h_loc_832 : ∀ a b, χ (a + b) = χ a * χ b := fun a b => by
    have bracket_quadratic_form_le := q a a
    have definable_formula_exists_arrays := q b b
    have eva_104 := q (a + b) (a - b)
    have e1 : a + b + (a - b) = a + a := by module
    have e2 : a + b - (a - b) = b + b := by module
    rw [sub_self, hχ] at bracket_quadratic_form_le definable_formula_exists_arrays
    rw [e1, e2, hχ] at eva_104
    refine mul_left_cancel₀ (mul_ne_zero dot_product_singleton_words dot_product_singleton_words) ?_
    linear_combination (-(μ 0 ^ 2)) * eva_104 + (μ (b + b) * μ 0) * bracket_quadratic_form_le + (μ 0 ^ 2 * χ a) * definable_formula_exists_arrays
  have chart_zero : χ 0 = 1 := mul_left_cancel₀ dot_product_singleton_words (by rw [mul_one]; exact (hχ 0).symm)
  have h_loc_17755 : ∀ (j : ℕ) a, χ ((j : ℤ) • a) = χ a ^ j := fun j a => by
    induction j with
    | zero => simp [chart_zero]
    | succ j ih => rw [pow_succ, ← ih, ← h_loc_832]; congr 1; push_cast; module
  have st : ∀ j : ℕ, ∃ ν : IntegralLieBracketBasis g → F, ∀ y, IntegralFieldRealization L ζ u (y + (j : ℤ) • d) y (ν y) ∧ ν y ^ 2 = ν 0 ^ 2 * χ y ^ j := by
    intro j
    induction j with
    | zero => exact ⟨fun _ => 1, fun y => ⟨by simpa using IntegralFieldRealization.exists_root_reflection_matrix y, by simp⟩⟩
    | succ j ih =>
      obtain ⟨ν, hν⟩ := ih
      refine ⟨fun y => μ (y + (j : ℤ) • d) * ν y, fun y => ⟨?_, ?_⟩⟩
      · have e : y + ((j + 1 : ℕ) : ℤ) • d = y + (j : ℤ) • d + d := by push_cast; module
        rw [e]; exact (hμ _).trans (hν y).1
      · rw [mul_pow, mul_pow, hχ, hχ (0 + _), (hν y).2, h_loc_832, h_loc_832, chart_zero]; ring
  obtain ⟨ν, hν⟩ := st (16 * L)
  have cast : ((16 * L : ℕ) : ℤ) = 16 * L := by push_cast; rfl
  have h_loc_21342 : ∀ y, ν y = ζ (16 * L * map_aeval_eq_zero_of_ker_le d y) := fun y => by
    have := (hν y).1
    rw [cast] at this
    exact this.lift_unique_of_jacobian S H (theta_translate_multiple S y d)
  refine dvd_coeff_of_dvd_chart (fun n => ?_) i
  have a1 := (hν n).2
  rw [h_loc_21342, h_loc_21342, ← h_loc_17755, cast, linearized_chart_zero, mul_zero, S.z0, one_pow, one_mul] at a1
  have a2 : μ ((16 * L : ℤ) • n) * 1 = ζ (16 * L * map_aeval_eq_zero_of_ker_le n d) * μ 0 := by
    have p1 := theta_translate_multiple S 0 n
    rw [zero_add, linearized_chart_zero, mul_zero, S.z0] at p1
    have p2 := theta_translate_multiple S d n
    have projection_eq_of_bracket_eq_zero := hμ 0
    rw [zero_add] at projection_eq_of_bracket_eq_zero
    rw [add_comm] at p2
    exact ((hμ _).trans p1).lift_unique_of_jacobian S H (p2.trans projection_eq_of_bracket_eq_zero)
  have a3 : ζ (16 * L * map_aeval_eq_zero_of_ker_le n d) ^ 2 = ζ (16 * L * map_aeval_eq_zero_of_ker_le d n) ^ 2 := by
    refine mul_left_cancel₀ dot_product_singleton_words ?_
    rw [a1, ← hχ, ← mul_one (μ (_ • n)), a2]; ring
  have le_one_sub_inv_mul : ζ (32 * L * (2 * map_aeval_eq_zero_of_ker_le n d)) = 1 := by
    have e : (32 * L * (2 * map_aeval_eq_zero_of_ker_le n d) : ℤ) = (4 : ℕ) * (16 * L * map_aeval_eq_zero_of_ker_le n d) := by push_cast; ring
    have z := normalized_inverse_neg_1 S (16 * L * map_aeval_eq_zero_of_ker_le n d)
    rw [← mul_neg, ← linearized_chart_skew] at z
    rw [e, theta_nat_mul S]
    calc _ = ζ (16 * L * map_aeval_eq_zero_of_ker_le n d) ^ 2 * ζ (16 * L * map_aeval_eq_zero_of_ker_le n d) ^ 2 := by ring
      _ = (ζ (16 * L * map_aeval_eq_zero_of_ker_le n d) * ζ (16 * L * map_aeval_eq_zero_of_ker_le d n)) ^ 2 := by rw [mul_pow, ← a3]
      _ = 1 := by rw [z, one_pow]
  obtain ⟨k, hk⟩ := hL
  exact IsCoprime.dvd_of_dvd_mul_left (x := (L : ℤ)) (y := 2) ⟨1, -k, by rw [hk]; push_cast; ring⟩ (hP _ le_one_sub_inv_mul)

lemma theta_proportional_of_odd (L : ℕ) (hL : Odd L) (S : DerivationEmbeddingInvariance (2 * L) ζ u) (H : vanishes_on_lifts (2 * L) u) (h2 : (2 : F) ≠ 0) (hP : satisfies_hypersurface_equations L ζ)
    {A B : upper_half_plane_relation g ℤ} (hA : congruent_at_prime 32 A 1) (hB : congruent_at_prime 32 B 1) {κ : F} (e : ∀ a, u (A *ᵥ a) = κ * u (B *ᵥ a)) :
    congruent_at_prime L A B := by
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (L : ℤ) ^ 2 = 1 + 8 * t := by
    obtain ⟨k, hk⟩ := hL
    obtain ⟨r, hr⟩ := Int.even_mul_succ_self k
    exact ⟨r, by rw [hk]; push_cast; linear_combination 4 * hr⟩
  have key : ∀ {A : upper_half_plane_relation g ℤ}, congruent_at_prime 32 A 1 → ∀ b c, W ζ u ((32 : ℤ) • A *ᵥ b) ((L : ℤ) • c) =
      u (A *ᵥ (((L : ℤ) ^ 3) • c + (32 : ℤ) • b)) := by
    intro A hA b c
    obtain ⟨C, hC⟩ := congruent_iff_eq_add_smul.1 hA
    obtain ⟨x, hx⟩ : ∃ x, x = A *ᵥ b := ⟨_, rfl⟩
    have e1 : A *ᵥ (((L : ℤ) ^ 3) • c + (32 : ℤ) • b) =
        (L : ℤ) • c + (32 : ℤ) • x + (4 * (2 * L) : ℤ) • (t • c + (4 * L ^ 2 : ℤ) • C *ᵥ c) := by
      have : (L : ℤ) ^ 3 = L + 8 * L * t := by linear_combination L * ht
      rw [mulVec_add, mulVec_smul, mulVec_smul, ← hx, hC, add_mulVec, one_mulVec, smul_mulVec]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      linear_combination (c i) * this
    rw [e1, ← hx, theta_pair_lattice_translation S, W]
    congr 1
    refine theta_periodic S (L * map_aeval_eq_zero_of_ker_le x c - L * map_aeval_eq_zero_of_ker_le (C *ᵥ c) ((L : ℤ) • c + (32 : ℤ) • x)) ?_
    simp only [chart_pairing_add_left, linearized_chart_add_right, linearized_chart_zsmul_left, chart_pairing_zsmul_right, linearized_chart_self, linearized_chart_skew x c]
    linear_combination (-(32 * L * map_aeval_eq_zero_of_ker_le x c)) * ht
  intro i j
  have := inj L hL S H h2 hP (x := (32 : ℤ) • A *ᵥ Pi.single j 1) (x' := (32 : ℤ) • B *ᵥ Pi.single j 1) (κ := κ)
    (fun c => by rw [key hA, key hB, e]) i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply, ← mul_sub] at this
  obtain ⟨k, hk⟩ := hL
  have c2 : IsCoprime (L : ℤ) 2 := ⟨1, -k, by rw [hk]; push_cast; ring⟩
  have h_loc_6072 : IsCoprime (L : ℤ) 32 := by simpa using c2.pow_right (n := 5)
  exact h_loc_6072.dvd_of_dvd_mul_left this
end inj

end SiegelGeometry.ArithmeticMatrixTheory
