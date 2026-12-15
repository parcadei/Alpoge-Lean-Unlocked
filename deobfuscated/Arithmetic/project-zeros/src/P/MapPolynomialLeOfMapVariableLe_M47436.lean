module

public import P.FieldRangeLeOfRatiosGenerate_M06834
public import P.PolynomialCoefficientMatrixMulSameBoun_M02149
public import P.CoeffEqOfPowDvdSub_M06095
public import P.MulVecInjectiveOfDetNeZero_M50673
public import P.LogQuadraticBound_M09312

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.Loc.PolynomialReduction

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial
open scoped ENNReal

variable {A : DenseRationalPlaceSystem}

theorem padic_val_int_pow (ℓ : Nat.Primes) (c : ℤ) (n : ℕ) :
    padicValInt ℓ (c ^ n) = n * padicValInt ℓ c := by
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  simp only [padicValInt, Int.natAbs_pow]
  exact padicValNat.pow _ n

open int_102 int_102.Sub upper_half_plane_relation Poly in
theorem map_polynomial_le_of_map_variable_le (ℓ : Nat.Primes) {b : ℕ} {L : (A.pl ℓ).T.Sub (Fin b)}
    (hX : L.map (rectangular_polynomial_matrix (Polynomial.X : ℤ[X]) b b) ≤ L) (p : ℤ[X]) : L.map (rectangular_polynomial_matrix p b b) ≤ L := by
  letI : Module ℤ (A.pl ℓ).T.W := (A.pl ℓ).T.mod
  have hX' := Sub.map_le_iff_le_comap_2.1 hX
  rw [Sub.map_le_iff_le_comap_2]
  have hC : ∀ c : ℤ, L ≤ L.exi_108 (rectangular_polynomial_matrix (C c) b b) := fun c => Sub.map_le_iff_le_comap_2.1 (by
    rw [coefficient_matrix_constant]
    exact (Sub.map_smul_le c 1 L).trans (Sub.map_one_1 L).le)
  induction p using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq =>
    have e : rectangular_polynomial_matrix (p + q) b b = rectangular_polynomial_matrix p b b + rectangular_polynomial_matrix q b b := by
      ext r i
      simp [rectangular_polynomial_matrix, add_mul]
    rw [e, Sub.le_iff_pointwise]
    intro x hx
    rw [Sub.mem_matrix_preimage_iff, witt_action_add]
    exact add_mem (Sub.mem_matrix_preimage_iff.1 (Sub.le_iff_pointwise.1 hp hx)) (Sub.mem_matrix_preimage_iff.1 (Sub.le_iff_pointwise.1 hq hx))
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, polynomial_coefficient_matrix_mul_same_bound, Sub.le_iff_pointwise]
    intro x hx
    rw [Sub.mem_matrix_preimage_iff, matrix_mul_action_eq_comp_apply]
    exact Sub.mem_matrix_preimage_iff.1 (Sub.le_iff_pointwise.1 h (Sub.mem_matrix_preimage_iff.1 (Sub.le_iff_pointwise.1 hX' hx)))

open int_102 int_102.Sub upper_half_plane_relation in
theorem polynomial_map_local_relation (ℓ : Nat.Primes) {b : ℕ} {J : A.M.Sub (Fin b)}
    (blo_104 : (J.map (cast_int_matrix ℚ (rectangular_polynomial_matrix (Polynomial.X : ℤ[X]) b b)) : A.M.Sub (Fin b)) ≤ J) {p : ℤ[X]}
    (hp : p.coeff 0 ≠ 0) (q : ℤ[X]) :
    (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ J) ((A.disjoint_average_norm_dist_bounds ℓ J).map (rectangular_polynomial_matrix (p * q) b b)) =
      (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ J) ((A.disjoint_average_norm_dist_bounds ℓ J).map (rectangular_polynomial_matrix p b b)) +
        (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ J) ((A.disjoint_average_norm_dist_bounds ℓ J).map (rectangular_polynomial_matrix q b b)) := by
  have hX : (A.disjoint_average_norm_dist_bounds ℓ J).map (rectangular_polynomial_matrix (Polynomial.X : ℤ[X]) b b) ≤ A.disjoint_average_norm_dist_bounds ℓ J :=
    (A.local_subspace_map ℓ _ J).trans ((A.disjoint_average_norm_dist_bounds ℓ).mono blo_104)
  have h_loc_6968 : A.disjoint_average_norm_dist_bounds ℓ J ∈ (A.pl ℓ).T.C (Fin b) := (A.prime_congruence_1 ℓ J).1.1
  have hinj : Function.Injective (rectangular_polynomial_matrix p b b).mulVec :=
    Ari_102.polynomial_matrix_compatibility.mul_vec_injective_of_det_ne_zero (by rw [det_polynomial_coefficient_matrix]; exact pow_ne_zero _ hp)
  rw [polynomial_coefficient_matrix_mul_same_bound, ← Sub.ring_map_comp_compatible,
    (A.pl ℓ).T.rel_add (Sub.map_monomial_1 _ (map_polynomial_le_of_map_variable_le ℓ hX q)) (map_polynomial_le_of_map_variable_le ℓ hX p),
    Ari_102.polynomial_matrix_compatibility.rel_map_of_injective A ℓ hinj h_loc_6968 ((A.pl ℓ).T.matrix_mem_1 _ _ h_loc_6968)]

open upper_half_plane_relation in
theorem constant_map_rel_eq_valuation (ℓ : Nat.Primes) {b : ℕ} (J : A.M.Sub (Fin b)) {c : ℤ} (hc : c ≠ 0) :
    (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ J) ((A.disjoint_average_norm_dist_bounds ℓ J).map (rectangular_polynomial_matrix (C c) b b)) =
      ENNReal.ofReal (padicValInt ℓ c * Fin_101.eta_100 J) := by
  obtain ⟨hpure, hrk⟩ := A.prime_congruence_1 ℓ J
  rw [coefficient_matrix_constant, A.exists_monic_annihilator_of_commute ℓ _ hpure.1 c hc, hpure.rel_transform_eq (Nat.cast_nonneg _), hrk]

theorem local_relation_of_constant_ne_zero (ℓ : Nat.Primes) {b : ℕ} {J : A.M.Sub (Fin b)}
    (blo_104 : (J.map (cast_int_matrix ℚ (rectangular_polynomial_matrix (Polynomial.X : ℤ[X]) b b)) : A.M.Sub (Fin b)) ≤ J) {f : ℤ[X]}
    (hf : f.coeff 0 ≠ 0) :
    (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ J) ((A.disjoint_average_norm_dist_bounds ℓ J).map (rectangular_polynomial_matrix f b b)) =
      ENNReal.ofReal (padicValInt ℓ (f.coeff 0) * Fin_101.eta_100 J) := by
  set τ : ℤ[X] → ℝ≥0∞ := fun p => (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ J) ((A.disjoint_average_norm_dist_bounds ℓ J).map (rectangular_polynomial_matrix p b b))
    with h_arg_7988
  set v : ℕ := padicValInt ℓ (f.coeff 0) with h_arg_13349
  set a : ℝ≥0∞ := ENNReal.ofReal (v * Fin_101.eta_100 J) with h_arg_1638
  have ha : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have h_le_1542 : ∀ (c : ℤ) (n : ℕ), c ≠ 0 → padicValInt ℓ c = n * v → τ (C c) = n * a := by
    intro c n hc h_le_1258
    simp only [h_arg_7988]
    rw [constant_map_rel_eq_valuation ℓ J hc, h_le_1258, h_arg_1638, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul
      (Nat.cast_nonneg n)]
    push_cast
    ring_nf
  have h_loc_24305 : ∀ p q : ℤ[X], (∀ i < b, p.coeff i = q.coeff i) → τ p = τ q := by
    intro p q h
    simp only [h_arg_7988, upper_half_plane_relation.coefficient_matrix_congr h]
  have hmul : ∀ p q : ℤ[X], p.coeff 0 ≠ 0 → τ (p * q) = τ p + τ q := fun p q hp =>
    polynomial_map_local_relation ℓ blo_104 hp q
  have height_linear_forms_le : ∀ (p : ℤ[X]) (n : ℕ), p.coeff 0 ≠ 0 → padicValInt ℓ (p.coeff 0) = n * v →
      τ p ≤ (b * n : ℕ) * a := by
    intro p n hp h_loc_17970
    obtain ⟨r, hr⟩ := Poly.exists_mul_eq_const_mod_x_pow p b
    have h1 : τ (p * r) = τ (C (p.coeff 0 ^ b)) := h_loc_24305 _ _ fun i hi => by
      rw [hr i hi, coeff_C]
    rw [hmul p r hp, h_le_1542 _ (b * n) (pow_ne_zero _ hp) (by rw [padic_val_int_pow ℓ _, h_loc_17970]; push_cast; ring)]
      at h1
    rw [← h1]
    exact le_self_add
  have eq_zero_of_rat_mul_integral : ∀ k : ℕ, (f ^ k).coeff 0 ≠ 0 := fun k => by
    rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
    exact pow_ne_zero _ hf
  have ten_101 : ∀ k : ℕ, τ (f ^ k) = k * τ f := by
    intro k
    induction k with
    | zero =>
      have h0 : τ (f ^ 0) = τ (C 1) := h_loc_24305 _ _ fun i _ => by simp
      rw [h0, h_le_1542 1 0 one_ne_zero (by simp)]
      simp
    | succ k ih =>
      rw [pow_succ, hmul _ _ (eq_zero_of_rat_mul_integral k), ih]
      push_cast
      ring
  have hbounds : ∀ k : ℕ, b ≤ k → 1 ≤ k →
      ((k + 1 - b : ℕ) : ℝ≥0∞) * a ≤ k * τ f ∧ (k : ℝ≥0∞) * τ f ≤ ((k + 1 - b + b * (b - 1) : ℕ) : ℝ≥0∞) * a := by
    intro k h_loc_1268 _
    obtain ⟨q, tan_101, hq⟩ := Poly.exists_pow_coeff_factor f h_loc_1268
    have hc : f.coeff 0 ^ (k + 1 - b) ≠ 0 := pow_ne_zero _ hf
    have h_ne_zero_449 : q.coeff 0 ≠ 0 := by rw [tan_101]; exact pow_ne_zero _ hf
    have h1 : τ (f ^ k) = τ (C (f.coeff 0 ^ (k + 1 - b)) * q) := h_loc_24305 _ _ hq
    rw [ten_101, hmul _ _ (by rw [coeff_C_zero]; exact hc),
      h_le_1542 _ (k + 1 - b) hc (by rw [padic_val_int_pow ℓ _])] at h1
    have h2 := height_linear_forms_le q (b - 1) h_ne_zero_449 (by rw [tan_101, padic_val_int_pow ℓ _])
    rw [h1]
    refine ⟨le_self_add, ?_⟩
    rw [Nat.cast_add, add_mul]
    exact add_le_add le_rfl h2
  set K : ℕ := b + 1
  have hfin : τ f ≠ ⊤ := by
    obtain ⟨-, h⟩ := hbounds K (by omega) (by omega)
    intro htop
    rw [htop, ENNReal.mul_top (by exact_mod_cast (show K ≠ 0 by omega))] at h
    exact (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ha) (top_le_iff.1 h)
  change τ f = a
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal ha]
  congr 1
  set t := (τ f).toReal
  set α := a.toReal
  have h_loc_17422 : ∀ k : ℕ, K ≤ k → ((k : ℝ) + 1 - b) * α ≤ k * t ∧ k * t ≤ ((k : ℝ) + 1 - b + b * (b - 1)) * α := by
    intro k hk
    obtain ⟨h1, h2⟩ := hbounds k (by omega) (by omega)
    have e1 : (((k + 1 - b : ℕ) : ℝ≥0∞) * a).toReal = ((k : ℝ) + 1 - b) * α := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_sub (by omega)]
      push_cast
      ring
    have e2 : (((k + 1 - b + b * (b - 1) : ℕ) : ℝ≥0∞) * a).toReal = ((k : ℝ) + 1 - b + b * (b - 1)) * α := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
      rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb
        rw [Nat.mul_zero, Nat.add_zero, Nat.cast_sub (by omega)]
        push_cast
        ring
      · rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub hb]
        push_cast
        ring
    have spe_100 : ((k : ℝ≥0∞) * τ f).toReal = k * t := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    constructor
    · rw [← e1, ← spe_100]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin) h1
    · rw [← e2, ← spe_100]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ha) h2
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  set has_scaled_derivative_denominators : ℝ := (b : ℝ) * (b - 1) * α + (b + 1) * α + 1
  have h_lt_213 : 0 < has_scaled_derivative_denominators := by
    have : 0 ≤ (b : ℝ) * (b - 1) * α + (b + 1) * α := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb
        norm_num [hα0]
      · have : (1 : ℝ) ≤ b := by exact_mod_cast hb
        positivity
    linarith
  have h_loc_8553 : ∀ k : ℕ, K ≤ k → k * |t - α| ≤ has_scaled_derivative_denominators := by
    intro k hk
    obtain ⟨h1, h2⟩ := h_loc_17422 k hk
    rcases le_total α t with h | h
    · rw [abs_of_nonneg (by linarith)]
      nlinarith
    · rw [abs_of_nonpos (by linarith)]
      have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith
  by_contra eva_108
  have hpos : 0 < |t - α| := abs_pos.2 (sub_ne_zero.2 eva_108)
  obtain ⟨k, hk⟩ := exists_nat_gt (has_scaled_derivative_denominators / |t - α| + K)
  have val_151 : K ≤ k := by
    have : (K : ℝ) < k := by
      have : 0 ≤ has_scaled_derivative_denominators / |t - α| := div_nonneg h_lt_213.le hpos.le
      linarith
    exact_mod_cast this.le
  have h := h_loc_8553 k val_151
  have : has_scaled_derivative_denominators < k * |t - α| := by
    have h3 : has_scaled_derivative_denominators / |t - α| < k := by
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      linarith
    rw [div_lt_iff₀ hpos] at h3
    linarith
  linarith

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.Loc.PolynomialReduction
