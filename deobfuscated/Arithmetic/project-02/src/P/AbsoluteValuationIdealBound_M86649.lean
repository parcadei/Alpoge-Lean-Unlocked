import P.EquivariantRadialContraction_M76444

noncomputable section

open scoped NNReal

namespace w_arith.ValuedFieldExtensions_5.RingExpr

namespace IdealValuation

def valuation_radius (n : ℕ∞) : ℝ≥0 := if n = ⊤ then 0 else 2⁻¹ ^ n.toNat

lemma order_weight_add (m n : ℕ∞) : valuation_radius (m + n) = valuation_radius m * valuation_radius n := by
  induction m using ENat.recTopCoe with
  | top => simp [valuation_radius]
  | coe m =>
    induction n using ENat.recTopCoe with
    | top => simp [valuation_radius]
    | coe n =>
      simp only [valuation_radius, ← Nat.cast_add, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast,
        pow_add]

lemma antitone_order_weight : Antitone valuation_radius := by
  intro m n h
  induction n using ENat.recTopCoe with
  | top => simp [valuation_radius]
  | coe n =>
    induction m using ENat.recTopCoe with
    | top => simp at h
    | coe m =>
      simp only [valuation_radius, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by exact_mod_cast h)

lemma order_weight_le_one (n : ℕ∞) : valuation_radius n ≤ 1 := by
  simpa [valuation_radius] using antitone_order_weight (zero_le : (0 : ℕ∞) ≤ n)

lemma order_weight_pos_of_ne_top {n : ℕ∞} (hn : n ≠ ⊤) : 0 < valuation_radius n := by
  simp [valuation_radius, hn]

lemma order_weight_strict_anti_of_finite {m n : ℕ∞} (h : m < n) (hn : n ≠ ⊤) : valuation_radius n < valuation_radius m := by
  induction n using ENat.recTopCoe with
  | top => exact absurd rfl hn
  | coe n =>
    induction m using ENat.recTopCoe with
    | top => simp at h
    | coe m =>
      simp only [valuation_radius, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
      exact pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by exact_mod_cast h)

def prime_valuation_1 {R : Type} [CommRing R] [IsDomain R] {p : R} (hp : Prime p) : Valuation R ℝ≥0 where
  toFun a := valuation_radius (emultiplicity p a)
  map_zero' := by simp [valuation_radius, emultiplicity_zero_right]
  map_one' := by simp [valuation_radius, emultiplicity_of_one_right hp.not_isUnit]
  map_mul' a b := by simp only [emultiplicity_mul hp, order_weight_add]
  map_add_le_max' a b := by
    refine (antitone_order_weight min_le_emultiplicity_add).trans ?_
    rcases le_total (emultiplicity p a) (emultiplicity p b) with h | h
    · rw [min_eq_left h]; exact le_max_left _ _
    · rw [min_eq_right h]; exact le_max_right _ _

lemma prime_value_eq_multiplicity {R : Type} [CommRing R] [IsDomain R] {p : R} (hp : Prime p) (a : R) :
    prime_valuation_1 hp a = valuation_radius (emultiplicity p a) := rfl

end IdealValuation

open IdealValuation in
theorem absolute_valuation_ideal_bound : absolute_value_comparison_condition_18 := by
  intro R M _ _ _ _ _ _ c hc
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) c
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨p, hp, hlt⟩ : ∃ p : R, Prime p ∧ emultiplicity p a < emultiplicity p b := by
    by_contra! h
    obtain ⟨d, rfl⟩ := (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le analytic_polynomial_condition_of_special_linear).2 h
    refine hc ⟨d, ?_⟩
    rw [map_mul, mul_div_cancel_left₀]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hfin : ∀ s : R, s ≠ 0 → emultiplicity p s ≠ ⊤ := fun s hs =>
    (emultiplicity_lt_top.2 (FiniteMultiplicity.of_not_isUnit hp.not_isUnit hs)).ne
  have hS : nonZeroDivisors R ≤ (prime_valuation_1 hp).supp.primeCompl := by
    intro s hs
    rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff, prime_value_eq_multiplicity]
    exact (order_weight_pos_of_ne_top (hfin s (nonZeroDivisors.ne_zero hs))).ne'
  refine ⟨(prime_valuation_1 hp).extendToLocalization hS M, fun x => ?_, ?_⟩
  · rw [Valuation.extendToLocalization_apply_map_apply, prime_value_eq_multiplicity]
    exact order_weight_le_one _
  · rw [map_div₀, Valuation.extendToLocalization_apply_map_apply,
      Valuation.extendToLocalization_apply_map_apply, prime_value_eq_multiplicity, prime_value_eq_multiplicity,
      one_lt_div (order_weight_pos_of_ne_top (hfin b analytic_polynomial_condition_of_special_linear))]
    exact order_weight_strict_anti_of_finite hlt (hfin b analytic_polynomial_condition_of_special_linear)

end w_arith.ValuedFieldExtensions_5.RingExpr
