module
public import P.PolynomialBoundSpec_M16620
public import P.LogParameterIntegrality_M95130
public import P.EvalAbsLeOfNearRoot_M93476

@[expose] public section

noncomputable section

namespace Corollaries_1

open Polynomial AbcStatement_1

def integral_polynomial_bound_spec (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (α : ℝ) (f : ℤ[X]), (f.map (Int.castRingHom ℚ)).Separable →
    (∀ q : ℚ, (f.map (Int.castRingHom ℚ)).eval q ≠ 0) → (f.map (Int.castRingHom ℝ)).eval α = 0 →
    ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (a : ℤ) (b : ℕ), 0 < b →
      1 / ((c f.natDegree H n : ℝ) * (b : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))) ≤ |α - a / b|

def integral_degree_bound_2 (K : ℕ → ℕ → ℕ → ℕ) (e H n : ℕ) : ℕ := (K e H n + 1) * (e + 1) ^ 2 * (H + 3) ^ (e + 1)

private lemma homogeneous_eval_eq_pow_mul_eval {F : Type*} [Field F] (f : ℤ[X]) (a b : ℤ) (hb : (b : F) ≠ 0) :
    (differential_exactness f a b : F) = (b : F) ^ f.natDegree * (f.map (Int.castRingHom F)).eval ((a : F) / b) := by
  rw [eval_eq_sum_range' (n := f.natDegree + 1) (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _)),
    Finset.mul_sum, differential_exactness]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have pri_105 : (b : F) ^ i ≠ 0 := pow_ne_zero _ hb
  rw [coeff_map, eq_intCast, div_pow, ← pow_sub_mul_pow (b : F) hi]
  field_simp

private lemma one_le_integral_polynomial_bound (K : ℕ → ℕ → ℕ → ℕ) (e H n : ℕ) : 1 ≤ integral_degree_bound_2 K e H n := by
  unfold integral_degree_bound_2
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

private lemma rational_approximation_root_bound {K : ℕ → ℕ → ℕ → ℕ} (h : uniform_polynomial_bound_condition_2 K) {α : ℝ} {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (scaled_root_bound : ∀ q : ℚ, (f.map (Int.castRingHom ℚ)).eval q ≠ 0)
    (hα : (f.map (Int.castRingHom ℝ)).eval α = 0) (eq_zero_of_rat_mul_integral : f ≠ 0) (hf2 : 2 ≤ f.natDegree) {H n : ℕ}
    (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) {a b : ℤ} (hab : IsCoprime a b) (hb : 0 < b) :
    1 / ((integral_degree_bound_2 K f.natDegree H n : ℝ) * (b : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))) ≤ |α - a / b| := by
  set s : ℝ := 1 / ((n : ℝ) + 1) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hc : (integral_degree_bound_2 K f.natDegree H n : ℝ) =
      ((K f.natDegree H n : ℝ) + 1) * (((f.natDegree + 1) ^ 2 * (H + 3) ^ (f.natDegree + 1) : ℕ) : ℝ) := by
    simp only [integral_degree_bound_2]
    push_cast
    ring
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h_lt_1018 : (0 : ℝ) < b := by linarith
  have integral_finset : (1 : ℝ) ≤ integral_degree_bound_2 K f.natDegree H n := by exact_mod_cast one_le_integral_polynomial_bound K _ H n
  have hQ : 1 ≤ (b : ℝ) ^ (2 + s) := Real.one_le_rpow hb1 (by linarith)
  by_cases ht : 1 ≤ |α - a / b|
  · refine le_trans ?_ ht
    rw [div_le_one (by positivity)]
    nlinarith
  rw [not_le] at ht
  have h_mem_2387 : differential_exactness f a b ≠ 0 := by
    intro h0
    have h_loc_24222 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have h := homogeneous_eval_eq_pow_mul_eval (F := ℚ) f a b h_loc_24222
    rw [h0, Int.cast_zero] at h
    exact scaled_root_bound _ ((mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ h_loc_24222))
  have hbF : b * differential_exactness f a b ≠ 0 := mul_ne_zero hb.ne' h_mem_2387
  have h1 := h f hsep H n hH a b hab hbF
  have h_loc_1568 : (naturalRadical_1 (b * differential_exactness f a b).natAbs : ℝ) ≤ (b : ℝ) * |(differential_exactness f a b : ℝ)| := by
    have h : naturalRadical_1 (b * differential_exactness f a b).natAbs ≤ (b * differential_exactness f a b).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hbF) (Nat.prod_primeFactors_dvd _)
    calc (naturalRadical_1 (b * differential_exactness f a b).natAbs : ℝ) ≤ ((b * differential_exactness f a b).natAbs : ℝ) := by
          exact_mod_cast h
      _ = (b : ℝ) * |(differential_exactness f a b : ℝ)| := by
          rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, abs_mul, abs_of_pos h_lt_1018]
  have hL := eval_abs_le_of_near_root eq_zero_of_rat_mul_integral le_rfl hH hα (x := (a : ℝ) / b)
    (by rw [abs_sub_comm]; exact ht.le)
  set M : ℝ := (((f.natDegree + 1) ^ 2 * (H + 3) ^ (f.natDegree + 1) : ℕ) : ℝ) with hM
  have hF : |(differential_exactness f a b : ℝ)| ≤ (b : ℝ) ^ f.natDegree * (M * |α - a / b|) := by
    rw [homogeneous_eval_eq_pow_mul_eval f a b h_lt_1018.ne', abs_mul, abs_of_pos (pow_pos h_lt_1018 _), abs_sub_comm α]
    exact mul_le_mul_of_nonneg_left hL (pow_pos h_lt_1018 _).le
  have hE : (0 : ℝ) ≤ (f.natDegree : ℝ) - 1 - s := by
    have : (2 : ℝ) ≤ f.natDegree := by exact_mod_cast hf2
    linarith
  have hmax : (b : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := le_max_of_le_right (le_abs_self _)
  have hP : 0 < (b : ℝ) ^ ((f.natDegree : ℝ) - 1 - s) := Real.rpow_pos_of_pos h_lt_1018 _
  have ten_101 : (b : ℝ) * (b : ℝ) ^ f.natDegree =
      (b : ℝ) ^ ((f.natDegree : ℝ) - 1 - s) * (b : ℝ) ^ (2 + s) := by
    rw [← Real.rpow_add h_lt_1018, ← pow_succ', ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hK0 : (0 : ℝ) ≤ K f.natDegree H n := Nat.cast_nonneg _
  have h_le_4350 : (0 : ℝ) ≤ naturalRadical_1 (b * differential_exactness f a b).natAbs := Nat.cast_nonneg _
  have h_loc_3471 : (b : ℝ) ^ ((f.natDegree : ℝ) - 1 - s) * 1 ≤ (b : ℝ) ^ ((f.natDegree : ℝ) - 1 - s) *
      (((K f.natDegree H n : ℝ) + 1) * M * (b : ℝ) ^ (2 + s) * |α - a / b|) :=
    calc (b : ℝ) ^ ((f.natDegree : ℝ) - 1 - s) * 1 ≤ max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - s) := by
          rw [mul_one]
          exact Real.rpow_le_rpow h_lt_1018.le hmax hE
      _ ≤ (K f.natDegree H n : ℝ) * (naturalRadical_1 (b * differential_exactness f a b).natAbs : ℝ) := h1
      _ ≤ ((K f.natDegree H n : ℝ) + 1) * (naturalRadical_1 (b * differential_exactness f a b).natAbs : ℝ) := by nlinarith
      _ ≤ ((K f.natDegree H n : ℝ) + 1) * ((b : ℝ) * ((b : ℝ) ^ f.natDegree * (M * |α - a / b|))) := by
          gcongr
          exact h_loc_1568.trans (mul_le_mul_of_nonneg_left hF h_lt_1018.le)
      _ = ((K f.natDegree H n : ℝ) + 1) * (((b : ℝ) * (b : ℝ) ^ f.natDegree) * (M * |α - a / b|)) := by ring
      _ = _ := by rw [ten_101]; ring
  have h2 := le_of_mul_le_mul_left h_loc_3471 hP
  have h_lt_1269 : (0 : ℝ) < M := by rw [hM]; positivity
  rw [hc, div_le_iff₀ (mul_pos (mul_pos (by positivity) h_lt_1269) (by positivity))]
  linarith

theorem integral_polynomial_bound_of_ring_bound {K : ℕ → ℕ → ℕ → ℕ} (h : uniform_polynomial_bound_condition_2 K) :
    integral_polynomial_bound_spec (integral_degree_bound_2 K) := by
  intro α f hsep scaled_root_bound hα H n hH a b hb
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    exact not_separable_zero (by simpa using hsep)
  have h_ne_zero_1138 : f.map (Int.castRingHom ℚ) ≠ 0 := fun h0 => not_separable_zero (h0 ▸ hsep)
  have exists_weighted_homogeneous_monic_relation := natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective f
  have hf2 : 2 ≤ f.natDegree := by
    by_contra hlt
    rw [not_le] at hlt
    rcases Nat.lt_succ_iff.mp hlt |>.lt_or_eq with h0 | h1
    · have hfd : f.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero hfd, Polynomial.map_C, eval_C] at hα
      apply eq_zero_of_rat_mul_integral
      rw [eq_C_of_natDegree_eq_zero hfd]
      simpa using hα
    · have h_loc_21736 : (f.map (Int.castRingHom ℚ)).degree = 1 := by
        rw [degree_eq_natDegree h_ne_zero_1138, exists_weighted_homogeneous_monic_relation, h1]
        rfl
      obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one h_loc_21736
      exact scaled_root_bound r hr
  have hC : (0 : ℝ) < integral_degree_bound_2 K f.natDegree H n := by exact_mod_cast one_le_integral_polynomial_bound K _ H n
  have hg : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hb.ne')
  obtain ⟨g, a', b', hg0, hcop, ha, hb'⟩ := Int.exists_gcd_one' hg
  have h_loc_23712 : (0 : ℝ) < g := by exact_mod_cast hg0
  have h_mem_925 : (a : ℝ) = a' * g := by exact_mod_cast ha
  have h_mem_1178 : ((b : ℤ) : ℝ) = b' * g := by exact_mod_cast hb'
  have h_loc_964 : (b : ℝ) = b' * g := by exact_mod_cast h_mem_1178
  have h_lt_167 : 0 < b' := by
    have h : (0 : ℤ) < b' * g := by rw [← hb']; exact_mod_cast hb
    by_contra h'
    rw [not_lt] at h'
    have : (0 : ℤ) ≤ g := by exact_mod_cast hg0.le
    nlinarith
  have h_loc_23758 : (0 : ℝ) < b' := by exact_mod_cast h_lt_167
  have hle : (b' : ℝ) ≤ b := by
    rw [h_loc_964]
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg0
    nlinarith
  have hab : (a : ℝ) / b = a' / b' := by
    rw [h_mem_925, h_loc_964]
    exact mul_div_mul_right _ _ h_loc_23712.ne'
  calc 1 / ((integral_degree_bound_2 K f.natDegree H n : ℝ) * (b : ℝ) ^ (2 + 1 / ((n : ℝ) + 1)))
        ≤ 1 / ((integral_degree_bound_2 K f.natDegree H n : ℝ) * (b' : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))) :=
        one_div_le_one_div_of_le (mul_pos hC (Real.rpow_pos_of_pos h_loc_23758 _))
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h_loc_23758.le hle (by positivity)) hC.le)
    _ ≤ |α - a' / b'| := rational_approximation_root_bound h hsep scaled_root_bound hα eq_zero_of_rat_mul_integral hf2 hH
          (Int.isCoprime_iff_gcd_eq_one.mpr hcop) h_lt_167
    _ = |α - a / b| := by rw [hab]

theorem algebraic_condition_of_positive_integral_bound {c : ℕ → ℕ → ℕ → ℕ} (hc : ∀ e H n, 0 < c e H n)
    (h : integral_polynomial_bound_spec c) : prime_ideal_factorization_condition_1 := by
  intro α hα hirr ε hε
  have hint : IsIntegral ℚ α := hα.isIntegral
  have h_irred_40 : Irreducible (minpoly ℚ α) := minpoly.irreducible hint
  have h_loc_5024 : ∀ r : ℚ, (minpoly ℚ α).eval r ≠ 0 := by
    intro r hr
    have h1 : minpoly ℚ α = minpoly ℚ r :=
      minpoly.eq_of_irreducible_of_monic h_irred_40 (by simpa [aeval_def] using hr) (minpoly.monic hint)
    rw [minpoly.eq_X_sub_C'] at h1
    have h2 := minpoly.aeval ℚ α
    rw [h1] at h2
    simp only [map_sub, aeval_X, aeval_C, sub_eq_zero] at h2
    exact hirr ⟨r, h2.symm⟩
  obtain ⟨d, hd, hf⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ α)
  set f := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α) with h_arg_849
  have has_matrix_derivative_at_ratio : (d : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hd
  have h_mem_1557 : f.map (Int.castRingHom ℚ) = C (d : ℚ) * minpoly ℚ α := by
    rw [← algebraMap_int_eq, hf, ← smul_eq_C_mul, Int.cast_smul_eq_zsmul]
  have hsep : (f.map (Int.castRingHom ℚ)).Separable := by
    rw [h_mem_1557]
    exact ((irreducible_isUnit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr has_matrix_derivative_at_ratio))).mpr h_irred_40).separable
  have scaled_root_bound : ∀ q : ℚ, (f.map (Int.castRingHom ℚ)).eval q ≠ 0 := by
    intro q
    rw [h_mem_1557, eval_mul, eval_C]
    exact mul_ne_zero has_matrix_derivative_at_ratio (h_loc_5024 q)
  have h_loc_24799 : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    have hfR : f.map (Int.castRingHom ℝ) = (C (d : ℚ) * minpoly ℚ α).map (algebraMap ℚ ℝ) := by
      rw [← h_mem_1557, map_map]
      congr 1
    rw [hfR, eval_map_algebraMap, map_mul, aeval_C, minpoly.aeval, mul_zero]
  set H : ℕ := f.support.sup fun i => (f.coeff i).natAbs with h_arg_3458
  have hH : ∀ i, |f.coeff i| ≤ (H : ℤ) := by
    intro i
    by_cases hi : i ∈ f.support
    · have := Finset.le_sup (f := fun i => (f.coeff i).natAbs) hi
      rw [Int.abs_eq_natAbs]
      exact_mod_cast this
    · rw [notMem_support_iff.mp hi]
      simp
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hC : (0 : ℝ) < c f.natDegree H n := by exact_mod_cast hc _ H n
  refine ⟨1 / (c f.natDegree H n : ℝ), by positivity, fun a b hb => ?_⟩
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  calc 1 / (c f.natDegree H n : ℝ) / (b : ℝ) ^ (2 + ε) = 1 / ((c f.natDegree H n : ℝ) * (b : ℝ) ^ (2 + ε)) := by
        rw [div_div]
    _ ≤ 1 / ((c f.natDegree H n : ℝ) * (b : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))) :=
        one_div_le_one_div_of_le (mul_pos hC (Real.rpow_pos_of_pos (by linarith) _))
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)) hC.le)
    _ ≤ |α - a / b| := h α f hsep scaled_root_bound h_loc_24799 H n hH a b hb

theorem computable_induced_integral_bound {K : ℕ → ℕ → ℕ → ℕ} (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ => integral_degree_bound_2 K p.1 p.2.1 p.2.2 := by
  have ten_101 : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have log_height_add_le_of_finrank_le : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have he : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hH : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have he1 : Computable fun p : ℕ × ℕ × ℕ => p.1 + 1 := log_height_add_le_of_finrank_le.comp he (Computable.const 1)
  exact hmul.comp (hmul.comp (log_height_add_le_of_finrank_le.comp hK (Computable.const 1)) (ten_101.comp he1 (Computable.const 2)))
    (ten_101.comp (log_height_add_le_of_finrank_le.comp hH (Computable.const 3)) he1)

end Corollaries_1
