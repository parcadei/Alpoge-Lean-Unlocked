module
public import P.ResidueFourierCoefficient_M33339

public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Real UpperHalfPlane

private noncomputable def torsion_series_term_1 (p k : ℕ) [NeZero p] (b : ZMod p) (τ : ℍ) (d r : ℕ) : ℂ :=
  (-2 * π * Complex.I) ^ k / ((p : ℂ) ^ k * (k - 1).factorial) * (r : ℂ) ^ (k - 1) *
    ZMod.stdAddChar (b * (r : ZMod p)) * Function.Periodic.qParam p τ ^ (d * r)

private noncomputable def paired_index_sum (p k : ℕ) (b : ZMod p) (τ : ℍ) (d : ℕ) : ℂ :=
  ∑' n : ℤ, if (n : ZMod p) = b then (((d : ℂ) * τ + n) ^ k)⁻¹ else 0

private noncomputable def theta_lattice_summand (p k : ℕ) [NeZero p] (a : Fin 2 → ZMod p) (τ : ℍ) (x : ℕ × ℕ) : ℂ :=
  if x.1 = 0 then 0 else ((2 * π * Complex.I) ^ k)⁻¹ *
    ((if (x.1 : ZMod p) = a 0 then torsion_series_term_1 p k (a 1) τ x.1 x.2 else 0) +
      (-1) ^ k * if (x.1 : ZMod p) = -a 0 then torsion_series_term_1 p k (-a 1) τ x.1 x.2 else 0)

private lemma neg_two_pi_im_pow (k : ℕ) :
    (-2 * π * Complex.I : ℂ) ^ k = (-1) ^ k * (2 * π * Complex.I) ^ k := by
  rw [show (-2 * π * Complex.I : ℂ) = -(2 * π * Complex.I) by ring, neg_pow]

private lemma two_pi_i_pow_ne_zero (k : ℕ) : (2 * π * Complex.I : ℂ) ^ k ≠ 0 :=
  pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])

private lemma norm_fourier_summand_bound (p k : ℕ) [NeZero p] (b : ZMod p) (τ : ℍ) (d r : ℕ) :
    ‖torsion_series_term_1 p k b τ d r‖ = ‖(-2 * π * Complex.I) ^ k / ((p : ℂ) ^ k * (k - 1).factorial)‖ *
      ((r : ℝ) ^ (k - 1) * ‖Function.Periodic.qParam p τ‖ ^ (d * r)) := by
  simp only [torsion_series_term_1, norm_mul, norm_pow, ZMod.stdAddChar_apply, Circle.norm_coe, Complex.norm_natCast]
  ring

private lemma norm_fourier_term_le (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (b : ZMod p) (τ : ℍ) {d : ℕ}
    (hd : d ≠ 0) (r : ℕ) :
    ‖torsion_series_term_1 p k b τ d r‖ ≤ ‖(-2 * π * Complex.I) ^ k / ((p : ℂ) ^ k * (k - 1).factorial)‖ *
      (‖Function.Periodic.qParam p τ‖ ^ (d - 1) *
        ((r : ℝ) ^ (k - 1) * ‖Function.Periodic.qParam p τ‖ ^ r)) := by
  rw [norm_fourier_summand_bound]
  gcongr ?_ * ?_
  set t := ‖Function.Periodic.qParam p τ‖
  have exc_101 : 0 ≤ t := norm_nonneg _
  have mem_base_of_mem_dvr_localizations : t ≤ 1 := (UpperHalfPlane.norm_qParam_lt_one p τ).le
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [zero_pow (by omega : k - 1 ≠ 0)]
  · have h : d - 1 + r ≤ d * r := by
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
    calc (r : ℝ) ^ (k - 1) * t ^ (d * r) ≤ (r : ℝ) ^ (k - 1) * t ^ (d - 1 + r) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one exc_101 mem_base_of_mem_dvr_localizations h) (by positivity)
      _ = t ^ (d - 1) * ((r : ℝ) ^ (k - 1) * t ^ r) := by rw [pow_add]; ring

private lemma theta_series_polynomial_expansion (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a : Fin 2 → ZMod p) (τ : ℍ) :
    Summable (theta_lattice_summand p k a τ) := by
  set t := ‖Function.Periodic.qParam p τ‖
  set K := ‖(-2 * π * Complex.I) ^ k / ((p : ℂ) ^ k * (k - 1).factorial)‖
  have ht : t < 1 := UpperHalfPlane.norm_qParam_lt_one p τ
  have exc_101 : 0 ≤ t := norm_nonneg _
  have hg : Summable fun d : ℕ => t ^ (d - 1) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.add_sub_cancel] using summable_geometric_of_lt_one exc_101 ht
  have hf : Summable fun r : ℕ => (r : ℝ) ^ (k - 1) * t ^ r :=
    summable_pow_mul_geometric_of_norm_lt_one (k - 1) (by rwa [Real.norm_of_nonneg exc_101])
  have hgf := (hg.mul_of_nonneg hf (fun _ => by positivity) (fun _ => by positivity)).mul_left
    (‖((2 * π * Complex.I) ^ k)⁻¹‖ * (K + K))
  refine hgf.of_norm_bounded fun x => ?_
  obtain ⟨d, r⟩ := x
  by_cases hd : d = 0
  · simp only [theta_lattice_summand, hd, ↓reduceIte, norm_zero]; positivity
  · simp only [theta_lattice_summand, hd, ↓reduceIte]
    rw [norm_mul, mul_assoc _ (K + K)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    gcongr
    · split_ifs
      · exact norm_fourier_term_le p k hk _ τ hd r
      · simp only [norm_zero]; positivity
    · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      split_ifs
      · exact norm_fourier_term_le p k hk _ τ hd r
      · simp only [norm_zero]; positivity

private lemma has_sum_divisors_antidiagonal {F : ℕ × ℕ → ℂ} {T : ℂ} (hF : HasSum F T)
    (h0 : ∀ x : ℕ × ℕ, x.1 * x.2 = 0 → F x = 0) :
    HasSum (fun m : ℕ => ∑ x ∈ m.divisorsAntidiagonal, F x) T := by
  let e : (Σ m : ℕ, m.divisorsAntidiagonal) → ℕ × ℕ := fun y => y.2.1
  have he : Function.Injective e := by
    rintro ⟨m, x, hx⟩ ⟨n, y, hy⟩ h
    simp only [e] at h
    subst h
    rw [Nat.mem_divisorsAntidiagonal] at hx hy
    obtain rfl : m = n := hx.1.symm.trans hy.1
    rfl
  have h_monic_44 : HasSum (F ∘ e) T := (he.hasSum_iff fun x hx => h0 x (by
    by_contra eva_108
    exact hx ⟨⟨x.1 * x.2, x, Nat.mem_divisorsAntidiagonal.2 ⟨rfl, eva_108⟩⟩, rfl⟩)).2 hF
  exact h_monic_44.sigma fun m => Finset.hasSum _ F

private lemma theta_lattice_summand_zero_of_mul_zero (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a : Fin 2 → ZMod p) (τ : ℍ)
    (x : ℕ × ℕ) (hx : x.1 * x.2 = 0) : theta_lattice_summand p k a τ x = 0 := by
  rcases mul_eq_zero.1 hx with h | h
  · simp [theta_lattice_summand, h]
  · have h0 : ∀ b d, torsion_series_term_1 p k b τ d x.2 = 0 := fun b d => by
      simp [torsion_series_term_1, h, zero_pow (by omega : k - 1 ≠ 0)]
    simp [theta_lattice_summand, h0]

private lemma has_sum_theta_lattice_row (hL : residue_class_eisenstein_fourier_expansion) (p k : ℕ) [Fact p.Prime] (hk : 2 ≤ k)
    (a : Fin 2 → ZMod p) (τ : ℍ) {d : ℕ} (hd : d ≠ 0) :
    HasSum (fun r => theta_lattice_summand p k a τ (d, r)) (((2 * π * Complex.I) ^ k)⁻¹ *
      ((if (d : ZMod p) = a 0 then paired_index_sum p k (a 1) τ d else 0) +
        (-1) ^ k * if (d : ZMod p) = -a 0 then paired_index_sum p k (-a 1) τ d else 0)) := by
  simp only [theta_lattice_summand, hd, ↓reduceIte]
  refine (HasSum.add ?_ (HasSum.mul_left _ ?_)).mul_left _
  · split_ifs
    · exact hL p k d (a 1) τ hk (Nat.pos_of_ne_zero hd)
    · exact hasSum_zero
  · split_ifs
    · exact hL p k d (-a 1) τ hk (Nat.pos_of_ne_zero hd)
    · exact hasSum_zero

private lemma theta_antidiagonal_eq_fourier_term (p k : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (τ : ℍ) {m : ℕ}
    (hm : m ≠ 0) : ∑ x ∈ m.divisorsAntidiagonal, theta_lattice_summand p k a τ x =
      residue_fourier_coefficient p k a m * Function.Periodic.qParam p τ ^ m := by
  have hs := Nat.sum_divisorsAntidiagonal (n := m) (fun d r => theta_lattice_summand p k a τ (d, r))
  simp only [Prod.mk.eta] at hs
  rw [hs, residue_fourier_coefficient]
  simp only [hm, ↓reduceIte]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have has_matrix_derivative_at_ratio : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  have hdm : d * (m / d) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have h2 := two_pi_i_pow_ne_zero k
  simp only [theta_lattice_summand, has_matrix_derivative_at_ratio, ↓reduceIte, torsion_series_term_1, hdm]
  rw [neg_two_pi_im_pow, neg_mul (a 1)]
  rcases neg_one_pow_eq_or ℂ k with h | h <;> simp only [h] <;> split_ifs <;> field_simp <;> ring

private noncomputable def torsion_series_term (p k : ℕ) (a : Fin 2 → ZMod p) (τ : ℍ) (j : ℤ) : ℂ :=
  if (j : ZMod p) = a 0 then
    ∑' n : ℤ, (if (n : ZMod p) = a 1 then (((j : ℂ) * τ + n) ^ k)⁻¹ else 0) else 0

private lemma eisenstein_summand_residue_pair (p k : ℕ) (a : Fin 2 → ZMod p) (τ : ℍ) (j n : ℤ) :
    (if (fun i => ((![j, n] i : ℤ) : ZMod p)) = a then
        EisensteinSeries.eisSummand k ![j, n] τ else 0) =
      if (j : ZMod p) = a 0 then
        (if (n : ZMod p) = a 1 then (((j : ℂ) * τ + n) ^ k)⁻¹ else 0) else 0 := by
  have hc : ((fun i => ((![j, n] i : ℤ) : ZMod p)) = a) ↔
      ((j : ZMod p) = a 0 ∧ (n : ZMod p) = a 1) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp
  simp only [hc, ite_and, EisensteinSeries.eisSummand, zpow_neg, zpow_natCast]
  simp

private lemma eisenstein_sum_by_rows (p k : ℕ) [Fact p.Prime] (hk : 3 ≤ k) (a : Fin 2 → ZMod p)
    (τ : ℍ) : HasSum (torsion_series_term p k a τ) (∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0) := by
  set f : (Fin 2 → ℤ) → ℂ := fun v =>
    if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0
  have hf : Summable f := by
    refine (EisensteinSeries.summable_norm_eisSummand (k := k) (by exact_mod_cast hk) τ).of_norm_bounded
      fun v => ?_
    simp only [f]
    split_ifs <;> simp
  have he : HasSum (f ∘ (finTwoArrowEquiv ℤ).symm) (∑' v, f v) :=
    ((finTwoArrowEquiv ℤ).symm.hasSum_iff).2 hf.hasSum
  refine he.prod_fiberwise fun j => ?_
  have hs := ((finTwoArrowEquiv ℤ).symm.summable_iff.2 hf).prod_factor j
  have h_loc_5629 : ∀ n : ℤ, (f ∘ (finTwoArrowEquiv ℤ).symm) (j, n) = if (j : ZMod p) = a 0 then
      (if (n : ZMod p) = a 1 then (((j : ℂ) * τ + n) ^ k)⁻¹ else 0) else 0 :=
    fun n => eisenstein_summand_residue_pair p k a τ j n
  have height_bihomogeneous_le : torsion_series_term p k a τ j = ∑' n : ℤ, (f ∘ (finTwoArrowEquiv ℤ).symm) (j, n) := by
    simp only [h_loc_5629, torsion_series_term]
    split_ifs <;> simp
  rw [height_bihomogeneous_le]
  exact hs.hasSum

private lemma eisenstein_positive_row (p k : ℕ) (a : Fin 2 → ZMod p) (τ : ℍ) (d : ℕ) :
    torsion_series_term p k a τ d = if (d : ZMod p) = a 0 then paired_index_sum p k (a 1) τ d else 0 := by
  simp [torsion_series_term, paired_index_sum]

private lemma eisenstein_negative_row (p k : ℕ) (a : Fin 2 → ZMod p) (τ : ℍ) (d : ℕ) :
    torsion_series_term p k a τ (-d) =
      (-1) ^ k * if (d : ZMod p) = -a 0 then paired_index_sum p k (-a 1) τ d else 0 := by
  have hsum : ∑' n : ℤ, (if (n : ZMod p) = a 1 then ((((-d : ℤ) : ℂ) * τ + n) ^ k)⁻¹ else 0) =
      (-1) ^ k * paired_index_sum p k (-a 1) τ d := by
    rw [paired_index_sum, ← (Equiv.neg ℤ).tsum_eq (fun n : ℤ =>
      if (n : ZMod p) = -a 1 then (((d : ℂ) * τ + n) ^ k)⁻¹ else 0), ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [Equiv.neg_apply, Int.cast_neg, Int.cast_natCast, neg_inj]
    split_ifs
    · rw [show -(d : ℂ) * τ + n = -((d : ℂ) * τ + -n) by ring, neg_pow, mul_inv, ← inv_pow,
        inv_neg_one]
    · rw [mul_zero]
  rw [torsion_series_term, hsum]
  simp only [Int.cast_neg, Int.cast_natCast, neg_eq_iff_eq_neg]
  split_ifs <;> simp

private lemma eisenstein_constant_coefficient (hC : modular_series_condition) (p k : ℕ) [Fact p.Prime] (hk : 2 ≤ k)
    (a : Fin 2 → ZMod p) (τ : ℍ) :
    residue_fourier_coefficient p k a 0 = ((2 * π * Complex.I) ^ k)⁻¹ * torsion_series_term p k a τ 0 := by
  simp only [residue_fourier_coefficient, torsion_series_term, ↓reduceIte, Int.cast_zero, zero_mul, zero_add]
  by_cases h : a 0 = 0
  · simp only [h, ↓reduceIte, hC p k (a 1) hk]
    rw [inv_mul_cancel_left₀ (two_pi_i_pow_ne_zero k)]
  · simp [h, Ne.symm h]

theorem prime_polynomial_condition_40 : prime_polynomial_property_2 := by
  intro hC hL p k _ a τ hk
  have valuation_condition_of_analytic_hypotheses : 2 ≤ k := by omega
  set c : ℂ := ((2 * π * Complex.I) ^ k)⁻¹
  set S := ∑' v : Fin 2 → ℤ,
    if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0
  set R := torsion_series_term p k a τ
  have hRS : HasSum R S := eisenstein_sum_by_rows p k hk a τ
  obtain ⟨T, hT⟩ := theta_series_polynomial_expansion p k valuation_condition_of_analytic_hypotheses a τ
  have height_bihomogeneous_le : HasSum (fun d : ℕ => if d = 0 then 0 else c * (R d + R (-d))) T := by
    refine hT.prod_fiberwise fun d => ?_
    by_cases hd : d = 0
    · simp only [hd, ↓reduceIte]
      simp [theta_lattice_summand]
    · simp only [hd, ↓reduceIte, R, eisenstein_positive_row, eisenstein_negative_row]
      exact has_sum_theta_lattice_row hL p k valuation_condition_of_analytic_hypotheses a τ hd
  have h_ne_171 : HasSum (fun d : ℕ => if d = 0 then 0 else c * (R d + R (-d)))
      (c * (S + R 0) - 2 * c * R 0) := by
    convert (hRS.nat_add_neg.mul_left c).sub (hasSum_ite_eq (0 : ℕ) (2 * c * R 0)) using 1
    funext d
    by_cases hd : d = 0
    · simp only [hd, ↓reduceIte, Nat.cast_zero, neg_zero]
      ring
    · simp [hd]
  have h_lt_1271 := height_bihomogeneous_le.unique h_ne_171
  have hm := has_sum_divisors_antidiagonal hT (theta_lattice_summand_zero_of_mul_zero p k valuation_condition_of_analytic_hypotheses a τ)
  convert hm.add (hasSum_ite_eq (0 : ℕ) (c * R 0)) using 1
  · funext m
    by_cases hm0 : m = 0
    · simp [hm0, eisenstein_constant_coefficient hC p k valuation_condition_of_analytic_hypotheses a τ, R, c]
    · simp [hm0, theta_antidiagonal_eq_fourier_term p k a τ hm0]
  · rw [h_lt_1271]
    ring

end w_arith.Variants_1.is_surjective_mod_prime
