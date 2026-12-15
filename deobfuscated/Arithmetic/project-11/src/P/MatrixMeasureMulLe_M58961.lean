import P.SiegelGeneratorStep_M66203

section

namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints

private lemma degree_expression_le_power_growth_bound (a b : ℕ) : a + b + 2 ≤ power_growth_bound a b := by
  unfold power_growth_bound
  calc a + b + 2 = (a + b + 2) ^ 1 := (pow_one _).symm
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega))

private lemma growth_bound_monotone (a : ℕ) : Monotone (power_growth_bound a) := fun _ _ h =>
  Nat.pow_le_pow_left (by omega) _

private lemma iterate_power_growth_le (a b : ℕ) :
    ∀ i, a + 2 + (power_growth_bound a)^[i] b ≤ (a + b + 2) ^ (a + 11) ^ (2 * i)
  | 0 => by simp; omega
  | i + 1 => by
    have ih := iterate_power_growth_le a b i
    have hN : 2 ≤ a + b + 2 := by omega
    have hE : 1 ≤ (a + 11) ^ (2 * i) := Nat.one_le_pow _ _ (by omega)
    have hM : (power_growth_bound a)^[i + 1] b ≤ (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) := by
      rw [Function.iterate_succ_apply', pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    have hk : 1 ≤ (a + 11) ^ (2 * i) * (a + 10) ^ 2 :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hM2 : 2 ≤ (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) :=
      hN.trans ((pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) hk))
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (a + 11) ^ (2 * i) * (a + 10) ^ 2 + 1 ≤ (a + 11) ^ (2 * (i + 1)) := by
      rw [show 2 * (i + 1) = 2 * i + 2 by ring, pow_add]
      nlinarith
    calc a + 2 + (power_growth_bound a)^[i + 1] b
        ≤ (a + b + 2) + (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) := by omega
      _ ≤ (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) * (a + b + 2) := by nlinarith
      _ = (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2 + 1) := (pow_succ _ _).symm
      _ ≤ (a + b + 2) ^ (a + 11) ^ (2 * (i + 1)) := Nat.pow_le_pow_right (by omega) parabolic_lie_automorphism_exp_of_nilpotent_ad

namespace is_monotone_majorant

variable {a : ℕ} {G : ℕ → ℕ}

private lemma id_le_prime_power_window (hG : is_monotone_majorant a G) : id ≤ G := fun b =>
  (by omega : b ≤ a + b + 2).trans ((degree_expression_le_power_growth_bound a b).trans (hG.2 b))

private lemma maj_100 (hG : is_monotone_majorant a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (hG.1.iterate i hb).trans (Function.monotone_iterate_of_id_le hG.id_le_prime_power_window hij b')

private lemma pow_le_span_bounded_monomials (hG : is_monotone_majorant a G) {i b x e : ℕ} (hx : x ≤ G^[i] b + a + 2)
    (he : e ≤ (a + 10) ^ 2) : x ^ e ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  calc x ^ e ≤ (a + G^[i] b + 2) ^ e := Nat.pow_le_pow_left (by omega) e
    _ ≤ (a + G^[i] b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
    _ ≤ G (G^[i] b) := hG.2 _

private lemma mat_101 (hG : is_monotone_majorant a G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    1000 * (x + y + x * y + 1) ≤ G^[i + 1] b := by
  have h1 : x + y + x * y + 1 ≤ (G^[i] b + 2) ^ 2 := by nlinarith
  have h2 : 1000 ≤ (G^[i] b + 2) ^ 10 :=
    (by norm_num : 1000 ≤ 2 ^ 10).trans (Nat.pow_le_pow_left (by omega) 10)
  calc 1000 * (x + y + x * y + 1) ≤ (G^[i] b + 2) ^ 10 * (G^[i] b + 2) ^ 2 :=
        Nat.mul_le_mul h2 h1
    _ = (G^[i] b + 2) ^ 12 := by ring
    _ ≤ G^[i + 1] b := hG.pow_le_span_bounded_monomials (by omega)
        ((by norm_num : 12 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))

private lemma siegel_step_of_iterate_le (hG : is_monotone_majorant a G) {i : ℕ} {G' : ℕ → ℕ}
    (h : ∀ b, G^[9 ^ (i + 1)] b ≤ G' b) : SiegelGeneratorStep a G^[9 ^ i] G' := by
  refine ⟨⟨hG.1.iterate _, fun b => (hG.2 b).trans ?_⟩, fun b => ?_⟩
  · simpa using Function.monotone_iterate_of_id_le hG.id_le_prime_power_window (Nat.one_le_pow i 9 (by omega)) b
  · rw [← Function.iterate_mul, ← pow_succ]
    exact h b

end is_monotone_majorant

theorem core_hypothesis_holds_1 : siegel_generator_iteration_bounds := fun a =>
  ⟨⟨growth_bound_monotone a, fun _ => le_rfl⟩,
    fun i b => (by omega : (power_growth_bound a)^[i] b ≤ a + 2 + (power_growth_bound a)^[i] b).trans
      (iterate_power_growth_le a b i),
    fun _ hG => ⟨fun _ _ _ _ hij hb => hG.maj_100 hij hb,
      fun _ _ _ _ hx he => hG.pow_le_span_bounded_monomials hx he,
      fun _ _ _ _ hx hy => ⟨hG.mat_101 hx hy, by
        rw [Function.iterate_succ_apply']
        exact hG.1 hx⟩,
      fun _ _ h => hG.siegel_step_of_iterate_le h⟩⟩

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
