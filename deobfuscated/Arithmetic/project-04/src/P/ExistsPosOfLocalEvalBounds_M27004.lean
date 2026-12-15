import Mathlib
import P.BoundedCoefficientFamily_M44476

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.G.PolynomialSubstitution_19

open Polynomial

theorem modular_affine_samples_injective (b : ℕ) : ∀ (k : ℕ) (a c : Fin k → ℕ), (∀ i, a i < b) → (∀ i, c i < b) →
    ∑ i, a i * b ^ (i : ℕ) = ∑ i, c i * b ^ (i : ℕ) → a = c := by
  intro k
  induction k with
  | zero => intro a c _ _ _; funext i; exact i.elim0
  | succ k ih =>
    intro a c ha hc h
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (ha 0)
    have key : ∀ (d : Fin (k + 1) → ℕ),
        ∑ i, d i * b ^ (i : ℕ) = d 0 + b * ∑ i : Fin k, d i.succ * b ^ (i : ℕ) := by
      intro d
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [key a, key c] at h
    have h0 : a 0 = c 0 := by
      have h' := congrArg (· % b) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hc 0)] at h'
      exact h'
    have h1 : ∑ i : Fin k, a i.succ * b ^ (i : ℕ) = ∑ i : Fin k, c i.succ * b ^ (i : ℕ) := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel h)
    have ht := ih (fun i => a i.succ) (fun i => c i.succ) (fun i => ha _) (fun i => hc _) h1
    funext i
    exact Fin.cases h0 (fun j => congrFun ht j) i

noncomputable def monomial_weight_fin_eleven (n : ℕ) (m : Fin 11 →₀ ℕ) : ℕ := ∑ i : Fin 11, m i * (n + 1) ^ (i : ℕ)

noncomputable def exists_pos_of_local_eval_bounds (n : ℕ) : MvPolynomial (Fin 11) ℤ →+* ℤ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => X ^ ((n + 1) ^ (i : ℕ)))

theorem map_monomial_eq_reindexed_monomial (n : ℕ) (m : Fin 11 →₀ ℕ) (a : ℤ) :
    exists_pos_of_local_eval_bounds n (MvPolynomial.monomial m a) = Polynomial.monomial (monomial_weight_fin_eleven n m) a := by
  simp only [exists_pos_of_local_eval_bounds, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i : Fin 11, (n + 1) ^ (i : ℕ) * m i = monomial_weight_fin_eleven n m :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [hs, Polynomial.C_mul_X_pow_eq_monomial]

theorem coeff_eq_sum_fiber (n : ℕ) (f : MvPolynomial (Fin 11) ℤ) (k : ℕ) :
    (exists_pos_of_local_eval_bounds n f).coeff k = ∑ m ∈ f.support, if monomial_weight_fin_eleven n m = k then f.coeff m else 0 := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [map_monomial_eq_reindexed_monomial, Polynomial.coeff_monomial]

theorem sum_exponents_le_degree {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n)
    {m : Fin 11 →₀ ℕ} (hm : m ∈ f.support) : ∑ i, m i ≤ n := by
  have h1 := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
  omega

theorem exponent_le_of_total_degree {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n)
    {m : Fin 11 →₀ ℕ} (hm : m ∈ f.support) (i : Fin 11) : m i ≤ n := by
  have h1 := sum_exponents_le_degree hf hm
  have h2 : m i ≤ ∑ j, m j :=
    Finset.single_le_sum (f := fun j => m j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem exponent_encoding_lt_power {n : ℕ} {m : Fin 11 →₀ ℕ} (hm : ∑ i, m i ≤ n) : monomial_weight_fin_eleven n m < (n + 1) ^ 11 := by
  have h : monomial_weight_fin_eleven n m ≤ (∑ i, m i) * (n + 1) ^ 10 := by
    unfold monomial_weight_fin_eleven
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by have := i.isLt; omega)))
  calc monomial_weight_fin_eleven n m ≤ (∑ i, m i) * (n + 1) ^ 10 := h
    _ ≤ n * (n + 1) ^ 10 := Nat.mul_le_mul_right _ hm
    _ < (n + 1) * (n + 1) ^ 10 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = (n + 1) ^ 11 := by ring

theorem bounded_exponent_encoding_injective {n : ℕ} {m m' : Fin 11 →₀ ℕ} (hm : ∀ i, m i ≤ n) (hm' : ∀ i, m' i ≤ n)
    (h : monomial_weight_fin_eleven n m = monomial_weight_fin_eleven n m') : m = m' := by
  have ht := modular_affine_samples_injective (n + 1) 11 (fun i => m i) (fun i => m' i)
    (fun i => Nat.lt_succ_of_le (hm i)) (fun i => Nat.lt_succ_of_le (hm' i)) h
  ext i
  exact congrFun ht i

theorem encoded_polynomial_coeff {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n)
    (m : Fin 11 →₀ ℕ) (hm : m ∈ f.support) : (exists_pos_of_local_eval_bounds n f).coeff (monomial_weight_fin_eleven n m) = f.coeff m := by
  rw [coeff_eq_sum_fiber, Finset.sum_eq_single m]
  · simp
  · intro m' hm' eva_108
    rw [if_neg]
    intro h
    exact eva_108 (bounded_exponent_encoding_injective (exponent_le_of_total_degree hf hm') (exponent_le_of_total_degree hf hm) h)
  · intro h
    exact absurd hm h

theorem encoded_polynomial_nat_degree_lt {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n) :
    (exists_pos_of_local_eval_bounds n f).natDegree < (n + 1) ^ 11 := by
  have hD : 0 < (n + 1) ^ 11 := by positivity
  have h : (exists_pos_of_local_eval_bounds n f).natDegree ≤ (n + 1) ^ 11 - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_eq_sum_fiber]
    refine Finset.sum_eq_zero (fun m hm => ?_)
    have hl := exponent_encoding_lt_power (sum_exponents_le_degree hf hm)
    rw [if_neg (by omega)]
  omega

theorem coeff_nat_abs_le_complexity_1 {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n) :
    ∑ k ∈ Finset.range ((n + 1) ^ 11), ((exists_pos_of_local_eval_bounds n f).coeff k).natAbs ≤ residue_matrix_condition_6.G.coefficient_complexity f := by
  unfold residue_matrix_condition_6.G.coefficient_complexity
  calc ∑ k ∈ Finset.range ((n + 1) ^ 11), ((exists_pos_of_local_eval_bounds n f).coeff k).natAbs
      ≤ ∑ k ∈ Finset.range ((n + 1) ^ 11),
          ∑ m ∈ f.support, (if monomial_weight_fin_eleven n m = k then f.coeff m else 0).natAbs := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        rw [coeff_eq_sum_fiber]
        exact Int.natAbs_sum_le _ _
    _ = ∑ m ∈ f.support, ∑ k ∈ Finset.range ((n + 1) ^ 11),
          (if monomial_weight_fin_eleven n m = k then f.coeff m else 0).natAbs := Finset.sum_comm
    _ = ∑ m ∈ f.support, (f.coeff m).natAbs := by
        refine Finset.sum_congr rfl (fun m hm => ?_)
        have hlt := exponent_encoding_lt_power (sum_exponents_le_degree hf hm)
        rw [Finset.sum_eq_single (monomial_weight_fin_eleven n m)]
        · simp
        · intro k _ hk
          rw [if_neg (Ne.symm hk)]
          rfl
        · intro h
          exact absurd (Finset.mem_range.2 hlt) h

theorem local_eval_coeff_sum_bound {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n) :
    residue_matrix_condition_6.G.coefficient_complexity f ≤ ∑ k ∈ Finset.range ((n + 1) ^ 11), ((exists_pos_of_local_eval_bounds n f).coeff k).natAbs := by
  unfold residue_matrix_condition_6.G.coefficient_complexity
  have hinj : Set.InjOn (monomial_weight_fin_eleven n) (f.support : Set (Fin 11 →₀ ℕ)) := by
    intro m hm m' hm' h
    exact bounded_exponent_encoding_injective (exponent_le_of_total_degree hf (Finset.mem_coe.1 hm))
      (exponent_le_of_total_degree hf (Finset.mem_coe.1 hm')) h
  have e1 : ∑ m ∈ f.support, (f.coeff m).natAbs =
      ∑ m ∈ f.support, ((exists_pos_of_local_eval_bounds n f).coeff (monomial_weight_fin_eleven n m)).natAbs := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [encoded_polynomial_coeff hf m hm]
  have e2 : ∑ m ∈ f.support, ((exists_pos_of_local_eval_bounds n f).coeff (monomial_weight_fin_eleven n m)).natAbs =
      ∑ k ∈ f.support.image (monomial_weight_fin_eleven n), ((exists_pos_of_local_eval_bounds n f).coeff k).natAbs := by
    rw [Finset.sum_image hinj]
  have hsub : f.support.image (monomial_weight_fin_eleven n) ⊆ Finset.range ((n + 1) ^ 11) := by
    intro k hk
    obtain ⟨m, hm, uniform_intermediate_valuation_condition_1⟩ := Finset.mem_image.1 hk
    rw [← uniform_intermediate_valuation_condition_1]
    exact Finset.mem_range.2 (exponent_encoding_lt_power (sum_exponents_le_degree hf hm))
  rw [e1, e2]
  exact Finset.sum_le_sum_of_subset hsub

theorem coeff_sum_le_pow_mul_coeff_sum (D : ℕ) (g f : ℤ[X]) (hf : f ≠ 0) (hgf : g ∣ f) (hg : g.natDegree < D)
    (h_loc_4093 : f.natDegree < D) :
    ∑ k ∈ Finset.range D, (g.coeff k).natAbs ≤
      2 ^ g.natDegree * ∑ k ∈ Finset.range D, (f.coeff k).natAbs := by
  obtain ⟨h, rfl⟩ := hgf
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hf
  have hM : 1 ≤ (h.map (Int.castRingHom ℂ)).mahlerMeasure :=
    Polynomial.one_le_mahlerMeasure_of_ne_zero hh
  have exists_weighted_homogeneous_monic_relation : (g.map (Int.castRingHom ℂ)).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) g
  have h_loc_16179 : ∀ k, ((g.coeff k).natAbs : ℝ) ≤
      (g.natDegree.choose k : ℝ) * ((g * h).map (Int.castRingHom ℂ)).mahlerMeasure := by
    intro k
    have h1 := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure k
      (g.map (Int.castRingHom ℂ)) (h.map (Int.castRingHom ℂ)) hM
    rw [← Polynomial.map_mul, exists_weighted_homogeneous_monic_relation, Polynomial.coeff_map] at h1
    simpa [Nat.cast_natAbs] using h1
  have h_le_5587 : ((g * h).map (Int.castRingHom ℂ)).mahlerMeasure ≤
      ∑ k ∈ Finset.range D, (((g * h).coeff k).natAbs : ℝ) := by
    have h1 := Polynomial.mahlerMeasure_le_sum_norm_coeff ((g * h).map (Int.castRingHom ℂ))
    rw [Polynomial.sum_over_range' _ (fun _ => norm_zero) D
      (lt_of_le_of_lt (Polynomial.natDegree_map_le) h_loc_4093)] at h1
    refine h1.trans (le_of_eq (Finset.sum_congr rfl (fun x _ => ?_)))
    rw [Polynomial.coeff_map]
    simp [Nat.cast_natAbs]
  have h_mem_1759 : ∑ k ∈ Finset.range D, (g.natDegree.choose k : ℝ) = 2 ^ g.natDegree := by
    have h1 : ∑ k ∈ Finset.range D, g.natDegree.choose k = 2 ^ g.natDegree := by
      rw [← Nat.sum_range_choose]
      symm
      apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_range] at hk ⊢
        omega
      · intro k _ hk
        simp only [Finset.mem_range] at hk
        exact Nat.choose_eq_zero_of_lt (by omega)
    exact_mod_cast h1
  have hR : (∑ k ∈ Finset.range D, ((g.coeff k).natAbs : ℝ)) ≤
      2 ^ g.natDegree * ∑ k ∈ Finset.range D, (((g * h).coeff k).natAbs : ℝ) := by
    calc (∑ k ∈ Finset.range D, ((g.coeff k).natAbs : ℝ))
        ≤ ∑ k ∈ Finset.range D,
            (g.natDegree.choose k : ℝ) * ((g * h).map (Int.castRingHom ℂ)).mahlerMeasure :=
          Finset.sum_le_sum (fun k _ => h_loc_16179 k)
      _ = 2 ^ g.natDegree * ((g * h).map (Int.castRingHom ℂ)).mahlerMeasure := by
          rw [← Finset.sum_mul, h_mem_1759]
      _ ≤ _ := by gcongr
  exact_mod_cast hR

end residue_matrix_condition_6.G.PolynomialSubstitution_19

namespace residue_matrix_condition_6.G

open residue_matrix_condition_6.G.PolynomialSubstitution_19 in
theorem valuation_normalization_2 : residue_matrix_condition_6.G.valuation_normalization_condition := by
  intro n P χ hχ hP exists_weighted_homogeneous_monic_relation
  obtain ⟨Q, hQ⟩ := hP
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hQ
    exact hχ hQ
  have h_ne_zero_368 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hχ hQ
  have hPdeg : P.totalDegree ≤ n := by
    have h1 := MvPolynomial.totalDegree_mul_of_isDomain hP0 h_ne_zero_368
    rw [← hQ] at h1
    omega
  have h_ne_zero_1099 : exists_pos_of_local_eval_bounds n χ ≠ 0 := by
    intro h0
    have eva_108 : χ.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 (fun h => hχ (MvPolynomial.support_eq_empty.1 h))
    obtain ⟨m, hm⟩ := eva_108
    have h1 := encoded_polynomial_coeff exists_weighted_homogeneous_monic_relation m hm
    rw [h0, Polynomial.coeff_zero] at h1
    exact (MvPolynomial.mem_support_iff.1 hm) h1.symm
  have hdvd : exists_pos_of_local_eval_bounds n P ∣ exists_pos_of_local_eval_bounds n χ := by
    rw [hQ]
    exact ⟨exists_pos_of_local_eval_bounds n Q, map_mul _ _ _⟩
  have hu := coeff_sum_le_pow_mul_coeff_sum _ (exists_pos_of_local_eval_bounds n P) (exists_pos_of_local_eval_bounds n χ) h_ne_zero_1099 hdvd (encoded_polynomial_nat_degree_lt hPdeg)
    (encoded_polynomial_nat_degree_lt exists_weighted_homogeneous_monic_relation)
  calc coefficient_complexity P ≤ _ := local_eval_coeff_sum_bound hPdeg
    _ ≤ _ := hu
    _ ≤ 2 ^ ((n + 1) ^ 11) * coefficient_complexity χ :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (encoded_polynomial_nat_degree_lt hPdeg).le)
          (coeff_nat_abs_le_complexity_1 exists_weighted_homogeneous_monic_relation)

end residue_matrix_condition_6.G
