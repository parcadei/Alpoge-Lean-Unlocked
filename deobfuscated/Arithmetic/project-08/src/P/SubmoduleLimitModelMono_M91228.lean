module
public import P.LogHeightLeSumLogHeight_M57199

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField AbcStatement_1 Finset
open NumberFieldTower_7
namespace NumberFieldTower_7

section weighted_congruence_relation
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem submodule_limit_model_mono_1 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : SubmoduleLimitModel F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : SubmoduleLimitModel F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_8034, h_ne_zero_85, local_valuation_transfer_of_variable_family⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_le_2249.trans hg,
    fun i j => (h_loc_8034 i j).trans hH, fun j => (h_ne_zero_85 j).trans hH, local_valuation_transfer_of_variable_family⟩

theorem limit_model_algebra_map (t y : K) (c : F) : SubmoduleLimitModel F t y 0 (ht c) (algebraMap F K c) := by
  refine ⟨C (C c), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_,
    by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp
  · rw [coeff_C]
    split_ifs
    · rw [coeff_C]
      split_ifs
      · exact le_rfl
      · simp [ht_nonneg_of_number_field]
    · simp [ht_nonneg_of_number_field]
  · rw [coeff_one]
    split_ifs <;> simp [ht_nonneg_of_number_field]

theorem exists_submodule_limit_model_3 (t y : K) : SubmoduleLimitModel F t y 1 0 t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp
  · rw [coeff_C]
    split_ifs
    · rw [coeff_X]
      split_ifs <;> simp
    · simp
  · rw [coeff_one]
    split_ifs <;> simp

theorem finite_feature_bound {F : Type} [Field F] [NumberField F] (n : ℕ) {p : F[X]}
    {finite_feature_condition : ℝ} (h : ∀ j, ht (p.coeff j) ≤ finite_feature_condition) : weighted_polynomial_height_1 n p ≤ (n + 1) * finite_feature_condition := by
  refine (polynomial_height_le_sum_coeff n p).trans ?_
  calc ∑ i : Fin (n + 1), ht (p.coeff i) ≤ ∑ _i : Fin (n + 1), finite_feature_condition :=
        Finset.sum_le_sum fun i _ => h i
    _ = (n + 1) * finite_feature_condition := by simp

theorem log_mul_le_twice_log {a b L : ℕ} (ha : a ≤ L) (hb : b ≤ L) :
    Real.log ((a * b : ℕ)) ≤ 2 * Real.log (L : ℕ) := by
  rcases Nat.eq_zero_or_pos (a * b) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    have := Real.log_natCast_nonneg L
    linarith
  · have h2 : a * b ≤ L ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul ha hb
    have h3 : Real.log ((L : ℝ) ^ 2) = 2 * Real.log (L : ℝ) := by
      rw [Real.log_pow]; norm_num
    rw [← h3]
    apply Real.log_le_log (by exact_mod_cast h)
    exact_mod_cast h2

theorem rational_matrix_height_estimate {c g H Hc RationalMatrixFamilyBounds : ℝ} (hc : 0 ≤ c) (hg : 1 ≤ g) (hH : 0 ≤ H)
    (h_loc_1738 : 0 ≤ Hc) (hL : 0 ≤ RationalMatrixFamilyBounds) :
    2 * Hc + (c * ((g + 1) * H) + c * (2 * RationalMatrixFamilyBounds)) + 2 * RationalMatrixFamilyBounds ≤
        (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * RationalMatrixFamilyBounds) ∧
      c * ((g + 1) * Hc + c * ((g + 1) * H) + (g + 1) * H + (c + 2) * (2 * RationalMatrixFamilyBounds)) + c * (2 * RationalMatrixFamilyBounds) ≤
        (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * RationalMatrixFamilyBounds) := by
  have hcg : 0 ≤ c * g := mul_nonneg hc (by linarith)
  have h_loc_10879 : 0 ≤ (g + 1) * H := mul_nonneg (by linarith) hH
  constructor
  · have e : (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * RationalMatrixFamilyBounds) -
        (2 * Hc + (c * ((g + 1) * H) + c * (2 * RationalMatrixFamilyBounds)) + 2 * RationalMatrixFamilyBounds) =
        Hc * (c * g + c + (g - 1)) + (g + 1) * H * (c ^ 2 + c + 1) + 2 * (c + 1) ^ 2 * RationalMatrixFamilyBounds := by
      ring
    have t1 : 0 ≤ Hc * (c * g + c + (g - 1)) := mul_nonneg h_loc_1738 (by linarith)
    have t2 : 0 ≤ (g + 1) * H * (c ^ 2 + c + 1) :=
      mul_nonneg h_loc_10879 (add_nonneg (add_nonneg (sq_nonneg c) hc) zero_le_one)
    have matrix_submodule_bound_combined : 0 ≤ 2 * (c + 1) ^ 2 * RationalMatrixFamilyBounds := mul_nonneg (by positivity) hL
    linarith
  · have e : (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * RationalMatrixFamilyBounds) -
        (c * ((g + 1) * Hc + c * ((g + 1) * H) + (g + 1) * H + (c + 2) * (2 * RationalMatrixFamilyBounds)) + c * (2 * RationalMatrixFamilyBounds)) =
        (g + 1) * Hc + (c + 1) * ((g + 1) * H) + 4 * RationalMatrixFamilyBounds := by
      ring
    have t1 : 0 ≤ (g + 1) * Hc := mul_nonneg (by linarith) h_loc_1738
    have t2 : 0 ≤ (c + 1) * ((g + 1) * H) := mul_nonneg (by linarith) h_loc_10879
    linarith

theorem limit_model_polynomial_combination {ι : Type} [Fintype ι] {t y : K}
    (trace_bound_of_entry_bounds : Transcendental F t) {g : ℕ} (hg : 1 ≤ g) {H Hc : ℝ} (hH : 0 ≤ H) (h_loc_1738 : 0 ≤ Hc)
    (f : ι → K) (hf : ∀ l, SubmoduleLimitModel F t y g H (f l)) (P : ι → F[X]) (hP : ∀ l, (P l).natDegree ≤ g)
    (h_loc_15897 : ∀ l j, ht ((P l).coeff j) ≤ Hc) (E : F[X]) (h_loc_1940 : E ≠ 0) (hE : E.natDegree ≤ 1)
    (h_loc_13119 : ∀ j, ht (E.coeff j) ≤ Hc) :
    SubmoduleLimitModel F t y ((Fintype.card ι + 2) * g + 1)
      ((Fintype.card ι + 1) * ((g + 1) * (Hc + (Fintype.card ι + 1) * H) +
        2 * (Fintype.card ι + 2) * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ))))
      ((∑ l, aeval t (P l) * f l) / aeval t E) := by
  classical
  choose A B hB hA h_le_2249 h_loc_8034 h_ne_zero_85 local_valuation_transfer_of_variable_family using hf
  obtain ⟨Q, hQ⟩ : ∃ Q : ι → F[X], Q = fun l => ∏ l', if l' = l then (1 : F[X]) else B l' :=
    ⟨_, rfl⟩
  have h_mem_1411 : aeval t E ≠ 0 := fun h => trace_bound_of_entry_bounds ⟨E, h_loc_1940, h⟩
  have hcard : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  have h_loc_7348 : ∀ l, Q l * B l = ∏ l', B l' := by
    intro l
    have h1 : B l = ∏ l', if l' = l then B l' else 1 := by simp
    rw [hQ, h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l' _ => ?_
    split_ifs with h <;> simp [h]
  have h_loc_7783 : ∀ l, (Q l).natDegree ≤ Fintype.card ι * g := by
    intro l
    rw [hQ]
    exact (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ g fun l' _ => by
      split_ifs <;> simp [h_le_2249]).trans (by simp))
  have h_le_5939 : (∏ l', B l').natDegree ≤ Fintype.card ι * g :=
    (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ g fun l' _ => h_le_2249 l').trans
      (by simp))
  have h_loc_16179 : ∀ i, (∑ l, C (P l * Q l) * A l).coeff i = ∑ l, P l * Q l * (A l).coeff i := by
    intro i
    rw [finsetSum_coeff]
    simp only [coeff_C_mul]
  have h_le_8564 : ∀ i l, (P l * Q l * (A l).coeff i).natDegree ≤ g + Fintype.card ι * g + g :=
    fun i l => natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans
      (add_le_add (hP l) (h_loc_7783 l))) ((hA l).2 i))
  have hpQ : ∀ l, weighted_polynomial_height_1 (Fintype.card ι * g) (Q l) ≤ Fintype.card ι * ((g + 1) * H) +
      Fintype.card ι * Real.log (((Fintype.card ι * g + 2) * (g + 2) : ℕ)) := by
    intro l
    have h := polynomial_product_height_bound Finset.univ (fun l' => if l' = l then (1 : F[X]) else B l') g
      (fun l' _ => by split_ifs <;> simp [h_le_2249])
    rw [hcard] at h
    have h2 : ∑ l' ∈ Finset.univ, weighted_polynomial_height_1 g (if l' = l then (1 : F[X]) else B l') ≤
        ∑ _l' ∈ (Finset.univ : Finset ι), (g + 1) * H := by
      refine Finset.sum_le_sum fun l' _ => ?_
      split_ifs
      · exact finite_feature_bound g fun j => by rw [coeff_one]; split_ifs <;> simp [hH]
      · exact finite_feature_bound g (h_ne_zero_85 l')
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h2
    rw [hQ]
    beta_reduce at h ⊢
    linarith
  refine ⟨∑ l, C (P l * Q l) * A l, E * ∏ l, B l,
    mul_ne_zero h_loc_1940 (Finset.prod_ne_zero_iff.mpr fun l _ => hB l), ⟨?_, fun i => ?_⟩, ?_,
    fun i j => ?_, fun j => ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun l _ =>
      (natDegree_C_mul_le _ _).trans ((hA l).1.trans (by nlinarith))
  · rw [h_loc_16179 i]
    exact natDegree_sum_le_of_forall_le _ _ fun l _ => (h_le_8564 i l).trans (by nlinarith)
  · exact natDegree_mul_le.trans (by nlinarith)
  · rw [h_loc_16179 i]
    have h_le_694 : (∑ l, P l * Q l * (A l).coeff i).natDegree ≤ g + Fintype.card ι * g + g :=
      natDegree_sum_le_of_forall_le _ _ fun l _ => h_le_8564 i l
    have h1 := coeff_height_le_polynomial_height h_le_694 j
    have h2 := polynomial_height_sum_le Finset.univ (fun l => P l * Q l * (A l).coeff i)
      (g + Fintype.card ι * g + g)
    rw [hcard] at h2
    have h_loc_21703 := Real.log_natCast_nonneg ((Fintype.card ι + 2) * g + 2)
    have legendre_parameter : Real.log (((g + Fintype.card ι * g + 2) * (g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_mul_le_twice_log (by nlinarith) (by nlinarith)
    have h_le_5680 : Real.log (((g + 2) * (Fintype.card ι * g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_mul_le_twice_log (by nlinarith) (by nlinarith)
    have h_loc_2072 : Real.log (((Fintype.card ι * g + 2) * (g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_mul_le_twice_log (by nlinarith) (by nlinarith)
    have height_one_prime_weight : Real.log (((g + Fintype.card ι * g + g + 2) * (g + Fintype.card ι * g + g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_mul_le_twice_log (by nlinarith) (by nlinarith)
    have hc0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h_loc_5629 : ∀ l, weighted_polynomial_height_1 (g + Fintype.card ι * g + g) (P l * Q l * (A l).coeff i) ≤
        (g + 1) * Hc + Fintype.card ι * ((g + 1) * H) + (g + 1) * H +
          (Fintype.card ι + 2) * (2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ))) := by
      intro l
      have m1 := log_size_mul_le (natDegree_mul_le.trans (add_le_add (hP l) (h_loc_7783 l)))
        ((hA l).2 i)
      have dot_product_singleton_words := log_size_mul_le (hP l) (h_loc_7783 l)
      have q := hpQ l
      have p1 := finite_feature_bound g (h_loc_15897 l)
      have a1 := finite_feature_bound g (fun j => h_loc_8034 l i j)
      have h_loc_22463 := mul_le_mul_of_nonneg_left h_loc_2072 hc0
      linarith
    have hs : ∑ l ∈ Finset.univ, weighted_polynomial_height_1 (g + Fintype.card ι * g + g) (P l * Q l * (A l).coeff i) ≤
        ∑ _l ∈ (Finset.univ : Finset ι), ((g + 1) * Hc + Fintype.card ι * ((g + 1) * H) +
          (g + 1) * H + (Fintype.card ι + 2) * (2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)))) :=
      Finset.sum_le_sum fun l _ => h_loc_5629 l
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hs
    have h_loc_22987 := mul_le_mul_of_nonneg_left height_one_prime_weight hc0
    have hb := (rational_matrix_height_estimate (c := (Fintype.card ι : ℝ)) (g := (g : ℝ)) hc0
      (by exact_mod_cast hg) hH h_loc_1738 h_loc_21703).2
    linarith
  · have hN : (E * ∏ l', B l').natDegree ≤ 1 + Fintype.card ι * g :=
      natDegree_mul_le.trans (add_le_add hE h_le_5939)
    have h1 := coeff_height_le_polynomial_height hN j
    have h2 := log_size_mul_le hE h_le_5939
    have h3 := polynomial_product_height_bound Finset.univ B g (fun l _ => h_le_2249 l)
    rw [hcard] at h3
    have h4 : ∑ l ∈ Finset.univ, weighted_polynomial_height_1 g (B l) ≤ ∑ _l ∈ (Finset.univ : Finset ι), (g + 1) * H :=
      Finset.sum_le_sum fun l _ => finite_feature_bound g (h_ne_zero_85 l)
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h4
    have h5 := finite_feature_bound 1 h_loc_13119
    norm_num at h5
    have h_loc_21703 := Real.log_natCast_nonneg ((Fintype.card ι + 2) * g + 2)
    have l1 : Real.log (((1 + 2) * (Fintype.card ι * g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_mul_le_twice_log (by nlinarith) (by nlinarith)
    have exists_square_decomposition_of_quartic : Real.log (((Fintype.card ι * g + 2) * (g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_mul_le_twice_log (by nlinarith) (by nlinarith)
    have hc0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have exi_119 := mul_le_mul_of_nonneg_left exists_square_decomposition_of_quartic hc0
    have hb := (rational_matrix_height_estimate (c := (Fintype.card ι : ℝ)) (g := (g : ℝ)) hc0
      (by exact_mod_cast hg) hH h_loc_1738 h_loc_21703).1
    linarith
  · have key : ∀ l, aeval t (P l * Q l) * (aeval t (B l) * f l) =
        aeval t (∏ l', B l') * (aeval t (P l) * f l) := by
      intro l
      rw [← h_loc_7348 l]
      simp only [map_mul]
      ring
    rw [eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C]
    simp only [← local_valuation_transfer_of_variable_family]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp only [key]
    rw [← Finset.mul_sum, map_mul]
    field_simp

theorem coeff_height_mul_variable_le {F : Type} [Field F] [NumberField F] {p : F[X]} {H : ℝ}
    (hH : 0 ≤ H) (hp : ∀ j, ht (p.coeff j) ≤ H) (j : ℕ) : ht ((X * p).coeff j) ≤ H := by
  cases j with
  | zero => simpa [coeff_X_mul_zero] using hH
  | succ n => rw [coeff_X_mul]; exact hp n

theorem height_coeff_mul_le {F : Type} [Field F] [NumberField F] {E p : F[X]}
    {H lattice_hermite_polynomial : ℝ} (hH : 0 ≤ H) (hE : E.natDegree ≤ 1) (h_loc_13119 : ∀ j, ht (E.coeff j) ≤ lattice_hermite_polynomial)
    (hp : ∀ j, ht (p.coeff j) ≤ H) (j : ℕ) :
    ht ((E * p).coeff j) ≤ 2 * (H + lattice_hermite_polynomial) + Real.log 2 := by
  have h_loc_18923 := Polynomial.eq_X_add_C_of_natDegree_le_one hE
  have h2 : (C (E.coeff 1) * X + C (E.coeff 0)) * p = C (E.coeff 1) * (X * p) + C (E.coeff 0) * p := by
    ring
  rw [h_loc_18923, h2, coeff_add, coeff_C_mul, coeff_C_mul]
  have h3 := ht_add_le (E.coeff 1 * (X * p).coeff j) (E.coeff 0 * p.coeff j)
  have h4 := height_mul_le_2 (E.coeff 1) ((X * p).coeff j)
  have h5 := height_mul_le_2 (E.coeff 0) (p.coeff j)
  have abv_100 := coeff_height_mul_variable_le hH hp j
  linarith [h_loc_13119 0, h_loc_13119 1, hp j]

theorem limit_model_linear_polynomial {t y f₀ : K} (trace_bound_of_entry_bounds : Transcendental F t) {g : ℕ} {H lattice_hermite_polynomial : ℝ}
    (hH : 0 ≤ H) (h_mem_1351 : 0 ≤ lattice_hermite_polynomial) (hf : SubmoduleLimitModel F t y g H f₀) (c : F) (E : F[X]) (h_loc_1940 : E ≠ 0)
    (hE : E.natDegree ≤ 1) (h_loc_13119 : ∀ j, ht (E.coeff j) ≤ lattice_hermite_polynomial) :
    SubmoduleLimitModel F t y (g + 1) (2 * (H + lattice_hermite_polynomial) + ht c + Real.log 2) (algebraMap F K c * f₀ / aeval t E) := by
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_8034, h_ne_zero_85, local_valuation_transfer_of_variable_family⟩ := hf
  have h_mem_1411 : aeval t E ≠ 0 := fun h => trace_bound_of_entry_bounds ⟨E, h_loc_1940, h⟩
  have exc_100 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc := ht_nonneg_of_number_field c
  refine ⟨C (C c) * A, E * B, mul_ne_zero h_loc_1940 hB, ⟨?_, fun i => ?_⟩, ?_, fun i j => ?_,
    fun j => ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (Nat.le_succ g))
  · rw [coeff_C_mul]
    exact (natDegree_C_mul_le _ _).trans ((hA.2 i).trans (Nat.le_succ _))
  · exact natDegree_mul_le.trans (by omega)
  · rw [coeff_C_mul, coeff_C_mul]
    have := height_mul_le_2 c ((A.coeff i).coeff j)
    linarith [h_loc_8034 i j]
  · have := height_coeff_mul_le hH hE h_loc_13119 h_ne_zero_85 j
    linarith
  · rw [eval₂_mul, eval₂_C, ← local_valuation_transfer_of_variable_family, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
    field_simp

end weighted_congruence_relation

end NumberFieldTower_7
end Corollaries_1.Curves_1
