module
public import P.SpecializedRootHeightBound_M59607

@[expose] public section

namespace Corollaries_1.MvPolynomialReduction

open AbcStatement_1 Real PowerSeries Matrix

def monomial_count (n : ℕ) : ℕ := 6 * (3 * n + 1).factorial

noncomputable def polynomial_coefficient_series (P : ℕ → Polynomial ℤ) (M : ℕ) : (Polynomial ℤ)⟦X⟧ :=
  PowerSeries.mk fun n => Polynomial.C (((monomial_count M / monomial_count n) ^ (100 * n) : ℕ) : ℤ) * P n

noncomputable def indexed_polynomial_series_1 (P : ℕ → Polynomial ℤ) (M : ℕ) (j₀ : ℤ) (k : ℕ × ℕ) :
    (Polynomial ℤ)⟦X⟧ :=
  (C (Polynomial.C j₀) + C (Polynomial.C ((monomial_count M : ℤ) ^ 100)) * X) ^ k.1 *
    (C (Polynomial.C j₀) + polynomial_coefficient_series P M) ^ k.2

noncomputable def indexed_integer_polynomial_1 (P : ℕ → Polynomial ℤ) (M : ℕ) (j₀ : ℤ) (k : ℕ × ℕ) (m : ℕ) :
    Polynomial ℤ :=
  coeff m (indexed_polynomial_series_1 P M j₀ k)

noncomputable def scaled_affine_power_sum (p h : ℕ) (a b : ℤ) (w : Polynomial ℤ) (m : ℕ) :
    Polynomial ℤ :=
  ∑ i ∈ Finset.range (m + 1), Polynomial.C (w.coeff i * (p : ℤ) ^ (h * (m - i))) *
    (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ (2 * h * i)

noncomputable def series_coefficient_size (m : ℕ) (f : ℂ⟦X⟧) : ℝ :=
  ∑ n ∈ Finset.range (m + 1), ‖coeff n f‖

def polynomial_level_bound_1 (M : ℕ) : ℕ :=
  1728 + monomial_count M ^ 100 + (M + 1) ^ 2 * monomial_count M ^ (300 * M)

theorem scaled_coeff_degree_le {f g : (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n, (coeff n f).natDegree ≤ n) (hg : ∀ n, (coeff n g).natDegree ≤ n) (n : ℕ) :
    (coeff n (f * g)).natDegree ≤ n := by
  rw [coeff_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  refine (Polynomial.natDegree_mul_le).trans ?_
  have := hf x.1
  have := hg x.2
  omega

theorem coeff_degree_add_le {f g : (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n, (coeff n f).natDegree ≤ n) (hg : ∀ n, (coeff n g).natDegree ≤ n) (n : ℕ) :
    (coeff n (f + g)).natDegree ≤ n := by
  rw [map_add]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (hf n) (hg n))

theorem coeff_degree_pow_le {f : (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n, (coeff n f).natDegree ≤ n) (k n : ℕ) :
    (coeff n (f ^ k)).natDegree ≤ n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih => rw [pow_succ]; exact scaled_coeff_degree_le ih hf n

theorem coeff_degree_const_le (c : ℤ) (n : ℕ) :
    (coeff n (C (Polynomial.C c) : (Polynomial ℤ)⟦X⟧)).natDegree ≤ n := by
  rw [coeff_C]
  split_ifs <;> simp

theorem degree_coeff_const_mul_x (c : ℤ) (n : ℕ) :
    (coeff n (C (Polynomial.C c) * X : (Polynomial ℤ)⟦X⟧)).natDegree ≤ n := by
  rw [coeff_C_mul, coeff_X]
  split_ifs <;> simp

theorem auxiliary_coeff_degree_le (P : ℕ → Polynomial ℤ) (hP : ∀ n, (P n).natDegree ≤ n)
    (M : ℕ) (j₀ : ℤ) (k : ℕ × ℕ) (m : ℕ) : (indexed_integer_polynomial_1 P M j₀ k m).natDegree ≤ m := by
  have hs : ∀ n, (coeff n (polynomial_coefficient_series P M)).natDegree ≤ n := fun n => by
    rw [polynomial_coefficient_series, coeff_mk]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hP n)
  exact scaled_coeff_degree_le
    (coeff_degree_pow_le (coeff_degree_add_le (coeff_degree_const_le j₀)
      (degree_coeff_const_mul_x _)) _)
    (coeff_degree_pow_le (coeff_degree_add_le (coeff_degree_const_le j₀) hs) _) m

theorem rescale_constant {K : Type} [Field K] (t r : K) : rescale t (C r) = C r := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem bivariate_of_coeffs_aeval {K : Type} [Field K] [CharZero K] (D : ℕ)
    (c : Fin (D + 1) × Fin (D + 1) → ℚ) (x y : K⟦X⟧) :
    MvPolynomial.aeval ![x, y] (bivariate_of_coeffs D c) =
      ∑ k, C (c k : K) * x ^ (k.1 : ℕ) * y ^ (k.2 : ℕ) := by
  simp only [bivariate_of_coeffs, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, PowerSeries.algebraMap_apply]
  rfl

theorem coefficient_specialization_relation (P : ℕ → Polynomial ℤ) (M D : ℕ) (j₀ : ℤ)
    {K : Type} [Field K] [CharZero K] (u : K) (φ : K⟦X⟧)
    (hφ : ∀ n < M, ((monomial_count n : ℕ) : K) ^ (100 * n) * coeff n φ = Polynomial.aeval u (P n))
    (c : Fin (D + 1) × Fin (D + 1) → ℚ) :
    (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (bivariate_of_coeffs D c) ↔
      ∀ m < M, ∑ k, (c k : K) * Polynomial.aeval u (indexed_integer_polynomial_1 P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) = 0 := by
  classical
  have h_lt_1250 : ((monomial_count M : ℕ) : K) ≠ 0 := by
    have : 0 < monomial_count M := by unfold monomial_count; positivity
    exact_mod_cast this.ne'
  set g : K := ((monomial_count M : ℕ) : K) ^ 100 with hg
  have hg0 : g ≠ 0 := pow_ne_zero _ h_lt_1250
  set t : K := g⁻¹ with ht
  have exc_101 : t ≠ 0 := inv_ne_zero hg0
  have polynomial_growth_of_matrix_bounds : t * g = 1 := inv_mul_cancel₀ hg0
  have key : ∀ n, t ^ n * ((monomial_count M : ℕ) : K) ^ (100 * n) = 1 := by
    intro n
    rw [pow_mul, ← hg, ← mul_pow, polynomial_growth_of_matrix_bounds, one_pow]
  set ev : Polynomial ℤ →+* K := (Polynomial.aeval u : Polynomial ℤ →ₐ[ℤ] K).toRingHom with exi_115
  have h_loc_22423 : ∀ z : ℤ, ev (Polynomial.C z) = (z : K) := by
    intro z; simp [exi_115]
  set ψ : K⟦X⟧ := PowerSeries.map ev (polynomial_coefficient_series P M) with hψ
  have h1 : (X : K⟦X⟧) ^ M ∣ φ - rescale t ψ := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, coeff_rescale, hψ, coeff_map, polynomial_coefficient_series, coeff_mk, map_mul, h_loc_22423]
    have height_ratio_le : monomial_count n ∣ monomial_count M := by
      simp only [monomial_count]
      exact Nat.mul_dvd_mul_left 6 (Nat.factorial_dvd_factorial (by omega))
    have hcast : ((monomial_count M / monomial_count n : ℕ) : K) * (monomial_count n : K) = monomial_count M := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel height_ratio_le]
    have h_loc_6106 : ev (P n) = Polynomial.aeval u (P n) := rfl
    rw [h_loc_6106, ← hφ n hn]
    have hfin : t ^ n * (((monomial_count M / monomial_count n : ℕ) : K) ^ (100 * n) *
        ((monomial_count n : K) ^ (100 * n) * coeff n φ)) = coeff n φ := by
      rw [← mul_assoc (((monomial_count M / monomial_count n : ℕ) : K) ^ (100 * n)), ← mul_pow, hcast,
        ← mul_assoc,
        key, one_mul]
    simp only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] at hfin ⊢
    rw [hfin, sub_self]
  have h2 : (X : K⟦X⟧) ^ M ∣
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (bivariate_of_coeffs D c) -
        MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + rescale t ψ] (bivariate_of_coeffs D c) := by
    rw [bivariate_of_coeffs_aeval, bivariate_of_coeffs_aeval, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    refine h1.trans ?_
    have := sub_dvd_pow_sub_pow (C (j₀ : K) + φ) (C (j₀ : K) + rescale t ψ) (k.2 : ℕ)
    rwa [add_sub_add_left_eq_sub] at this
  have h3 : (X : K⟦X⟧) ^ M ∣
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (bivariate_of_coeffs D c) ↔
      (X : K⟦X⟧) ^ M ∣
        MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + rescale t ψ] (bivariate_of_coeffs D c) := by
    constructor
    · intro hb
      have := dvd_sub hb h2
      rwa [sub_sub_cancel] at this
    · intro hc
      have := dvd_add h2 hc
      rwa [sub_add_cancel] at this
  set F : K⟦X⟧ := ∑ k : Fin (D + 1) × Fin (D + 1),
    C (c k : K) * PowerSeries.map ev (indexed_polynomial_series_1 P M j₀ ((k.1 : ℕ), (k.2 : ℕ))) with hF
  have hmono : ∀ k : ℕ × ℕ, PowerSeries.map ev (indexed_polynomial_series_1 P M j₀ k) =
      (C (j₀ : K) + C g * X) ^ k.1 * (C (j₀ : K) + ψ) ^ k.2 := by
    intro k
    simp only [indexed_polynomial_series_1, map_mul, map_pow, map_add, PowerSeries.map_C, PowerSeries.map_X, h_loc_22423,
      hψ]
    congr 3
    simp [hg]
  have h4 : rescale t F =
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + rescale t ψ] (bivariate_of_coeffs D c) := by
    rw [bivariate_of_coeffs_aeval, hF, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hX : C g * (C t * X) = (X : K⟦X⟧) := by
      rw [← mul_assoc, ← map_mul, mul_comm g t, polynomial_growth_of_matrix_bounds, map_one, one_mul]
    rw [hmono]
    simp only [map_mul, map_pow, map_add, rescale_constant, rescale_X, hX]
    ring
  rw [h3, ← h4, PowerSeries.X_pow_dvd_iff]
  refine forall₂_congr fun m _ => ?_
  rw [coeff_rescale, hF, map_sum]
  simp only [coeff_C_mul, coeff_map]
  rw [mul_eq_zero, or_iff_right (pow_ne_zero _ exc_101)]
  rfl

theorem aeval_scaled_even_power {K : Type} [Field K] (p h : ℕ) (a b : ℤ) (w : Polynomial ℤ)
    (m : ℕ) (hw : w.natDegree ≤ m) (θ : K) (hp : (p : K) ≠ 0) :
    (p : K) ^ (h * m) * Polynomial.aeval (((a : K) + b * θ) ^ (2 * h) / (p : K) ^ h) w =
      Polynomial.aeval θ (scaled_affine_power_sum p h a b w m) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hw), Finset.mul_sum]
  simp only [scaled_affine_power_sum, map_sum, map_mul, map_pow, map_add, Polynomial.aeval_X,
    eq_intCast, map_intCast, map_natCast]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have ten_101 : (p : K) ^ (h * m) = (p : K) ^ (h * (m - i)) * ((p : K) ^ h) ^ i := by
    rw [← pow_mul, ← pow_add]
    congr 1
    rw [← Nat.mul_add, Nat.sub_add_cancel hi']
  have hph : ((p : K) ^ h) ^ i ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp)
  rw [zsmul_eq_mul, ten_101, div_pow, ← pow_mul, ← pow_mul]
  field_simp

theorem aeval_eq_linear_remainder {K : Type} [CommRing K] (mp R : Polynomial ℤ)
    (hmp : mp.Monic) (h_arg_11254 : mp.natDegree = 2) (θ : K) (hθ : Polynomial.aeval θ mp = 0) :
    Polynomial.aeval θ R = ((R %ₘ mp).coeff 0 : K) + ((R %ₘ mp).coeff 1 : K) * θ := by
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root hθ]
  have exists_weighted_homogeneous_monic_relation : (R %ₘ mp).degree ≤ 1 := by
    have eva_108 : mp ≠ 1 := by
      rintro rfl
      simp at h_arg_11254
    have h1 := Polynomial.natDegree_modByMonic_lt R hmp eva_108
    have h2 : (R %ₘ mp).natDegree ≤ 1 := by omega
    simpa using Polynomial.degree_le_of_natDegree_le h2
  conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_le_one exists_weighted_homogeneous_monic_relation]
  simp only [map_add, map_mul, Polynomial.aeval_X, eq_intCast, map_intCast]
  ring

theorem abs_remainder_constant_le (mp R : Polynomial ℤ) (hmp : mp.Monic)
    (h_arg_11254 : mp.natDegree = 2) (h_mem_467 : ℂ) (h_cont_15 : Polynomial.aeval h_mem_467 mp = 0)
    (h_arg_6532 : 1 / 2 ≤ |h_mem_467.im|) (h_lt_798 : ‖h_mem_467‖ = 1) :
    |((R %ₘ mp).coeff 0 : ℝ)| ≤ 3 * ‖Polynomial.aeval h_mem_467 R‖ ∧
      |((R %ₘ mp).coeff 1 : ℝ)| ≤ 3 * ‖Polynomial.aeval h_mem_467 R‖ := by
  have key := aeval_eq_linear_remainder mp R hmp h_arg_11254 h_mem_467 h_cont_15
  set z := Polynomial.aeval h_mem_467 R
  set α := (R %ₘ mp).coeff 0
  set β := (R %ₘ mp).coeff 1
  have has_fderiv_at_im_of_has_deriv_at : z.im = (β : ℝ) * h_mem_467.im := by rw [key]; simp
  have hβ : |(β : ℝ)| ≤ 2 * ‖z‖ := by
    have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    rw [has_fderiv_at_im_of_has_deriv_at, abs_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_left h_arg_6532 (abs_nonneg (β : ℝ))]
  have hα : |(α : ℝ)| ≤ 3 * ‖z‖ := by
    have hz : (α : ℂ) = z - β * h_mem_467 := by rw [key]; ring
    calc |(α : ℝ)| = ‖(α : ℂ)‖ := (Complex.norm_intCast α).symm
      _ = ‖z - β * h_mem_467‖ := by rw [hz]
      _ ≤ ‖z‖ + ‖(β : ℂ) * h_mem_467‖ := norm_sub_le _ _
      _ = ‖z‖ + |(β : ℝ)| := by rw [norm_mul, h_lt_798, mul_one, Complex.norm_intCast]
      _ ≤ 3 * ‖z‖ := by linarith
  exact ⟨hα, hβ.trans (by linarith [norm_nonneg z])⟩

theorem truncated_norm_mul_le (m : ℕ) (f g : ℂ⟦X⟧) :
    series_coefficient_size m (f * g) ≤ series_coefficient_size m f * series_coefficient_size m g := by
  unfold series_coefficient_size
  have hdisj : ((Finset.range (m + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun n => Finset.HasAntidiagonal.antidiagonal n) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxa hxb
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxa hxb
    exact hab (hxa.symm.trans hxb)
  calc ∑ n ∈ Finset.range (m + 1), ‖coeff n (f * g)‖
      ≤ ∑ n ∈ Finset.range (m + 1), ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
          ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := by
        gcongr with n hn
        rw [coeff_mul]
        exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => norm_mul _ _))
    _ = ∑ x ∈ (Finset.range (m + 1)).biUnion (fun n => Finset.HasAntidiagonal.antidiagonal n),
          ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ x ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1), ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx
          obtain ⟨n, hn, hx⟩ := hx
          simp only [Finset.mem_product, Finset.mem_range]
          omega
        · intros; positivity
    _ = _ := by rw [Finset.sum_product, Finset.sum_mul_sum]

lemma norm_aeval_le_coeff_sum {f : Polynomial ℤ} {c : ℝ} (hc : ∀ i, |(f.coeff i : ℝ)| ≤ c)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Polynomial.aeval z f‖ ≤ (f.natDegree + 1) * c := by
  rw [Polynomial.aeval_eq_sum_range]
  calc _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i • z ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), c := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [zsmul_eq_mul, norm_mul, norm_pow]
        calc _ ≤ |(f.coeff i : ℝ)| * 1 := by
              gcongr
              · simp [Complex.norm_intCast]
              · exact pow_le_one₀ (norm_nonneg _) hz
          _ ≤ c := by simpa using hc i
    _ = _ := by simp

noncomputable abbrev evaluate_series_coefficients (u : ℂ) : (Polynomial ℤ)⟦X⟧ →+* ℂ⟦X⟧ :=
  PowerSeries.map (Polynomial.aeval u).toRingHom

lemma power_series_partial_sum_nonneg (m : ℕ) (f : ℂ⟦X⟧) : 0 ≤ series_coefficient_size m f :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma norm_coeff_le_trunc_norm {m n : ℕ} (h : n ≤ m) (f : ℂ⟦X⟧) :
    ‖coeff n f‖ ≤ series_coefficient_size m f :=
  Finset.single_le_sum (f := fun n => ‖coeff n f‖) (fun _ _ => norm_nonneg _)
    (show n ∈ Finset.range (m + 1) from Finset.mem_range.mpr (by omega))

lemma truncated_norm_add_le (m : ℕ) (f g : ℂ⟦X⟧) :
    series_coefficient_size m (f + g) ≤ series_coefficient_size m f + series_coefficient_size m g := by
  unfold series_coefficient_size
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [map_add]; exact norm_add_le _ _

lemma constant_polynomial_norm (m : ℕ) (a : ℂ) : series_coefficient_size m (C a) = ‖a‖ := by
  unfold series_coefficient_size
  rw [Finset.sum_eq_single 0]
  · simp
  · intro n _ hn; simp [coeff_C, hn]
  · intro h; simp at h

lemma trunc_norm_const_mul_x (m : ℕ) (a : ℂ) : series_coefficient_size m (C a * X) ≤ ‖a‖ := by
  unfold series_coefficient_size
  calc _ ≤ ∑ n ∈ Finset.range (m + 2), ‖coeff n (C a * X)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
          fun _ _ _ => norm_nonneg _
    _ = ‖coeff 1 (C a * X)‖ := by
        refine Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega)) fun n _ hn => ?_
        simp [coeff_C_mul, coeff_X, hn]
    _ = ‖a‖ := by simp

lemma trunc_norm_one (m : ℕ) : series_coefficient_size m (1 : ℂ⟦X⟧) = 1 := by
  rw [← map_one (C (R := ℂ)), constant_polynomial_norm, norm_one]

lemma truncated_norm_pow_le (m : ℕ) (f : ℂ⟦X⟧) (k : ℕ) :
    series_coefficient_size m (f ^ k) ≤ series_coefficient_size m f ^ k := by
  induction k with
  | zero => simp [trunc_norm_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (truncated_norm_mul_le m _ _).trans
      (mul_le_mul_of_nonneg_right ih (power_series_partial_sum_nonneg m f))

lemma one_le_monomial_count (n : ℕ) : 1 ≤ monomial_count n := by
  unfold monomial_count; have := Nat.factorial_pos (3 * n + 1); omega

lemma monomial_count_mono {n M : ℕ} (h : n ≤ M) : monomial_count n ≤ monomial_count M := by
  unfold monomial_count
  exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))

lemma monomial_count_pow_bound {n M : ℕ} (hn : n ≤ M) :
    (monomial_count M / monomial_count n) ^ (100 * n) * ((n + 1) * monomial_count n ^ (200 * n)) ≤
      (M + 1) * monomial_count M ^ (300 * M) := by
  have hc := one_le_monomial_count M
  calc _ ≤ monomial_count M ^ (100 * n) * ((M + 1) * monomial_count M ^ (200 * n)) := by
        gcongr
        all_goals first | exact Nat.div_le_self _ _ | omega | exact monomial_count_mono hn
    _ ≤ monomial_count M ^ (100 * M) * ((M + 1) * monomial_count M ^ (200 * M)) := by
        gcongr
    _ = (M + 1) * monomial_count M ^ (300 * M) := by ring_nf

theorem polynomial_family_coeff_bound (P : ℕ → Polynomial ℤ)
    (hPdeg : ∀ n, (P n).natDegree ≤ n)
    (h_arg_9303 : ∀ n i, ((P n).coeff i).natAbs ≤ monomial_count n ^ (200 * n))
    (M : ℕ) (j₀ : ℤ) (degree_budget : |j₀| ≤ 1728) (D : ℕ) (k : ℕ × ℕ) (val_151 : k.1 ≤ D) (valuation_condition_of_analytic_hypotheses : k.2 ≤ D)
    (m : ℕ) (hm : m < M) (u : ℂ) (hu : ‖u‖ = 1) :
    ‖Polynomial.aeval u (indexed_integer_polynomial_1 P M j₀ k m)‖ ≤ (polynomial_level_bound_1 M : ℝ) ^ (2 * D) := by
  have hc1 : (1 : ℝ) ≤ monomial_count M := by exact_mod_cast one_le_monomial_count M
  have hc0 : (0 : ℝ) ≤ monomial_count M := zero_le_one.trans hc1
  have h_le_1238 := pow_nonneg hc0 100
  have h_loc_3932 := pow_nonneg hc0 (300 * M)
  have hB1 : (1 : ℝ) ≤ polynomial_level_bound_1 M := by
    unfold polynomial_level_bound_1; push_cast; nlinarith
  have hj : ‖((j₀ : ℤ) : ℂ)‖ ≤ 1728 := by rw [Complex.norm_intCast]; exact_mod_cast degree_budget
  have hg : ∀ a : ℤ, (Polynomial.aeval u).toRingHom (Polynomial.C a) = (a : ℂ) := by
    intro a; simp
  have h1 : series_coefficient_size m (evaluate_series_coefficients u (C (Polynomial.C j₀) +
      C (Polynomial.C ((monomial_count M : ℤ) ^ 100)) * X)) ≤ polynomial_level_bound_1 M := by
    rw [map_add, map_mul, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_X, hg, hg]
    calc _ ≤ _ := truncated_norm_add_le m _ _
      _ ≤ 1728 + (monomial_count M : ℝ) ^ 100 := by
          rw [constant_polynomial_norm]
          gcongr
          refine (trunc_norm_const_mul_x m _).trans (le_of_eq ?_)
          push_cast; rw [norm_pow, Complex.norm_natCast]
      _ ≤ polynomial_level_bound_1 M := by
          unfold polynomial_level_bound_1; push_cast; nlinarith
  have h_loc_5629 : ∀ n ≤ m, ‖coeff n (evaluate_series_coefficients u (polynomial_coefficient_series P M))‖ ≤
      ((M + 1) * monomial_count M ^ (300 * M) : ℕ) := by
    intro n hn
    rw [PowerSeries.coeff_map, polynomial_coefficient_series, coeff_mk]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, eq_intCast, Int.cast_natCast,
      norm_mul]
    have h_mem_1963 : ‖Polynomial.aeval u (P n)‖ ≤ (n + 1) * (monomial_count n ^ (200 * n) : ℕ) := by
      calc _ ≤ ((P n).natDegree + 1) * ((monomial_count n ^ (200 * n) : ℕ) : ℝ) :=
            norm_aeval_le_coeff_sum (fun i => by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h_arg_9303 n i) hu.le
        _ ≤ _ := by gcongr; exact_mod_cast hPdeg n
    calc _ ≤ (((monomial_count M / monomial_count n) ^ (100 * n) : ℕ) : ℝ) *
          ((n + 1) * (monomial_count n ^ (200 * n) : ℕ)) := by
          gcongr
          all_goals simp [map_natCast]
      _ ≤ _ := by exact_mod_cast monomial_count_pow_bound (M := M) (n := n) (by omega)
  have h2 : series_coefficient_size m (evaluate_series_coefficients u (C (Polynomial.C j₀) + polynomial_coefficient_series P M)) ≤ polynomial_level_bound_1 M := by
    rw [map_add, PowerSeries.map_C, hg]
    calc _ ≤ _ := truncated_norm_add_le m _ _
      _ ≤ 1728 + ((M + 1) * ((M + 1) * monomial_count M ^ (300 * M) : ℕ) : ℝ) := by
          rw [constant_polynomial_norm]
          gcongr
          unfold series_coefficient_size
          calc _ ≤ ∑ n ∈ Finset.range (m + 1), (((M + 1) * monomial_count M ^ (300 * M) : ℕ) : ℝ) :=
                Finset.sum_le_sum fun n hn => h_loc_5629 n (by simp at hn; omega)
            _ = (m + 1) * (((M + 1) * monomial_count M ^ (300 * M) : ℕ) : ℝ) := by simp
            _ ≤ _ := by gcongr
      _ ≤ polynomial_level_bound_1 M := by
          unfold polynomial_level_bound_1; push_cast; nlinarith
  have hF : Polynomial.aeval u (indexed_integer_polynomial_1 P M j₀ k m) =
      coeff m (evaluate_series_coefficients u (indexed_polynomial_series_1 P M j₀ k)) := by
    rw [PowerSeries.coeff_map]; rfl
  rw [hF, indexed_polynomial_series_1, map_mul (evaluate_series_coefficients u), map_pow (evaluate_series_coefficients u), map_pow (evaluate_series_coefficients u)]
  calc _ ≤ series_coefficient_size m _ := norm_coeff_le_trunc_norm le_rfl _
    _ ≤ _ := truncated_norm_mul_le m _ _
    _ ≤ (polynomial_level_bound_1 M : ℝ) ^ k.1 * (polynomial_level_bound_1 M : ℝ) ^ k.2 := by
        gcongr
        · exact power_series_partial_sum_nonneg _ _
        · exact (truncated_norm_pow_le m _ _).trans (pow_le_pow_left₀ (power_series_partial_sum_nonneg _ _) h1 _)
        · exact (truncated_norm_pow_le m _ _).trans (pow_le_pow_left₀ (power_series_partial_sum_nonneg _ _) h2 _)
    _ ≤ (polynomial_level_bound_1 M : ℝ) ^ D * (polynomial_level_bound_1 M : ℝ) ^ D := by
        gcongr
    _ = _ := by ring

theorem polynomial_level_pow_bound (M D : ℕ) (hM : M ≤ 10 ^ 16) (hD : D ≤ 10 ^ 9) :
    3 * polynomial_level_bound_1 M ^ (2 * D) ≤ 2 ^ 2 ^ 160 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 2 ^ 160 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 3 * 10 ^ 16 + 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = 300 * 10 ^ 16 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = 2 * 10 ^ 9 := ⟨_, rfl⟩
  rw [← hT]
  have hMN : 3 * M + 1 ≤ N := by omega
  have h_loc_19639 : 3 * M + 1 ≤ 2 ^ 55 := by omega
  have hf : (3 * M + 1).factorial ≤ 2 ^ (55 * N) := by
    calc (3 * M + 1).factorial ≤ (3 * M + 1) ^ (3 * M + 1) := Nat.factorial_le_pow _
      _ ≤ (2 ^ 55) ^ (3 * M + 1) := Nat.pow_le_pow_left h_loc_19639 _
      _ ≤ (2 ^ 55) ^ N := Nat.pow_le_pow_right (by positivity) hMN
      _ = 2 ^ (55 * N) := by rw [← pow_mul]
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 3 + 55 * N := ⟨_, rfl⟩
  have hc : monomial_count M ≤ 2 ^ E := by
    unfold monomial_count
    rw [hE, pow_add]
    have abv_100 : (6 : ℕ) ≤ 2 ^ 3 := by norm_num
    exact Nat.mul_le_mul abv_100 hf
  have number_field_polynomial_4 : E * 100 ≤ E * G := Nat.mul_le_mul_left _ (by omega)
  have double_block_equiv_1 : E * (300 * M) ≤ E * G := Nat.mul_le_mul_left _ (by omega)
  have t1 : monomial_count M ^ 100 ≤ 2 ^ (E * G) := by
    calc monomial_count M ^ 100 ≤ (2 ^ E) ^ 100 := Nat.pow_le_pow_left hc _
      _ = 2 ^ (E * 100) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) number_field_polynomial_4
  have t2 : monomial_count M ^ (300 * M) ≤ 2 ^ (E * G) := by
    calc monomial_count M ^ (300 * M) ≤ (2 ^ E) ^ (300 * M) := Nat.pow_le_pow_left hc _
      _ = 2 ^ (E * (300 * M)) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) double_block_equiv_1
  have matrix_submodule_bound_combined : (M + 1) ^ 2 ≤ 2 ^ 108 := by
    have h_loc_16838 : M + 1 ≤ 2 ^ 54 := by omega
    calc (M + 1) ^ 2 ≤ (2 ^ 54) ^ 2 := Nat.pow_le_pow_left h_loc_16838 2
      _ = 2 ^ 108 := by rw [← pow_mul]
  have integral_base_of_positive_level : (1 : ℕ) ≤ 2 ^ (E * G) := Nat.one_le_two_pow
  have hB : polynomial_level_bound_1 M ≤ 2 ^ (E * G + 110) := by
    unfold polynomial_level_bound_1
    rw [pow_add]
    have valuation_of_lie_reduction_1 : (M + 1) ^ 2 * monomial_count M ^ (300 * M) ≤ 2 ^ 108 * 2 ^ (E * G) :=
      Nat.mul_le_mul matrix_submodule_bound_combined t2
    generalize 2 ^ (E * G) = Y at t1 integral_base_of_positive_level valuation_of_lie_reduction_1 ⊢
    have h_loc_4717 : (2 : ℕ) ^ 108 = 324518553658426726783156020576256 := by norm_num
    have h_loc_6614 : (2 : ℕ) ^ 110 = 1298074214633706907132624082305024 := by norm_num
    rw [h_loc_4717] at valuation_of_lie_reduction_1
    rw [h_loc_6614]
    omega
  have analytic_norm_bound_eq : 2 * D ≤ W := by omega
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 2 + (E * G + 110) * W ≤ T := by
    rw [hT, hE, hN, hG, hW]; norm_num
  calc 3 * polynomial_level_bound_1 M ^ (2 * D) ≤ 2 ^ 2 * (2 ^ (E * G + 110)) ^ W := by
        have h3 : (3 : ℕ) ≤ 2 ^ 2 := by norm_num
        refine Nat.mul_le_mul h3 ?_
        calc polynomial_level_bound_1 M ^ (2 * D) ≤ (2 ^ (E * G + 110)) ^ (2 * D) :=
              Nat.pow_le_pow_left hB _
          _ ≤ _ := Nat.pow_le_pow_right (by positivity) analytic_norm_bound_eq
    _ = 2 ^ (2 + (E * G + 110) * W) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) parabolic_lie_automorphism_exp_of_nilpotent_ad

end Corollaries_1.MvPolynomialReduction
