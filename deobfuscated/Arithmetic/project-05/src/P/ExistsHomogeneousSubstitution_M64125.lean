module
public import P.ExistsCommonNumberField_M03717
public import P.AbsIntCastLe_M97804

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1

def adic_height_bound (e H : ℕ) : ℕ :=
  (2 * (e + 1)) ^ 2 * (H * H) + (4 * (e + 1)) ^ 2 * (integral_degree_bound_5 e (H * H) * 2) ^ 4 + 1

theorem adic_height_bound_mono {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    adic_height_bound e H ≤ adic_height_bound e' H' := by
  have hb := integral_degree_bound_mono he (Nat.mul_le_mul hH hH)
  unfold adic_height_bound
  gcongr

theorem primrec_adic_height_bound : Primrec₂ adic_height_bound := by
  have ten_101 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hE : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
  have h_loc_20275 : Primrec fun p : ℕ × ℕ => p.2 * p.2 := Primrec.nat_mul.comp Primrec.snd Primrec.snd
  have hb : Primrec fun p : ℕ × ℕ => integral_degree_bound_5 p.1 (p.2 * p.2) :=
    primrec_integral_degree_bound.comp Primrec.fst h_loc_20275
  have ha : Primrec fun p : ℕ × ℕ => (2 * (p.1 + 1)) ^ 2 * (p.2 * p.2) :=
    Primrec.nat_mul.comp (ten_101.comp (Primrec.nat_mul.comp (Primrec.const 2) hE) (Primrec.const 2)) h_loc_20275
  have hc : Primrec fun p : ℕ × ℕ => (4 * (p.1 + 1)) ^ 2 * (integral_degree_bound_5 p.1 (p.2 * p.2) * 2) ^ 4 :=
    Primrec.nat_mul.comp (ten_101.comp (Primrec.nat_mul.comp (Primrec.const 4) hE) (Primrec.const 2))
      (ten_101.comp (Primrec.nat_mul.comp hb (Primrec.const 2)) (Primrec.const 4))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp ha hc) (Primrec.const 1)

private def exists_homogeneous_substitution (n : ℕ) (f : ℚ[X]) : MvPolynomial (Fin 2) ℚ :=
  ∑ i ∈ Finset.range (n + 1),
    MvPolynomial.C (f.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (n - i)

private lemma homogeneous_substitution_is_homogeneous_1 (n : ℕ) (f : ℚ[X]) : (exists_homogeneous_substitution n f).IsHomogeneous n := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (f.coeff i)).mul
    ((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow i)).mul
    ((MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).pow (n - i))
  convert h using 1
  omega

private lemma aeval_homogeneous_substitution_2 {F : Type} [Field F] [CharZero F] {n : ℕ} {f : ℚ[X]} (hf : f.natDegree ≤ n)
    (x : F) : MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (exists_homogeneous_substitution n f)) = aeval x f := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hf), exists_homogeneous_substitution]
  simp [Algebra.smul_def]

private lemma homogenization_eq_sum_3 (n : ℕ) (f : ℚ[X]) :
    exists_homogeneous_substitution n f = ∑ i ∈ Finset.range (n + 1),
      MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 (n - i)) (f.coeff i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial]

private lemma card_support_homogenization_le_1 (n : ℕ) (f : ℚ[X]) : (exists_homogeneous_substitution n f).support.card ≤ n + 1 := by
  classical
  have hsub : (exists_homogeneous_substitution n f).support ⊆ (Finset.range (n + 1)).image
      fun i => Finsupp.single 0 i + Finsupp.single 1 (n - i) := by
    rw [homogenization_eq_sum_3]
    intro s hs
    obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
    have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hsi)
    exact Finset.mem_image.mpr ⟨i, hi, this.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private lemma exists_bounded_integral_coefficient {f : ℚ[X]} {D Hc : ℕ}
    (h : ∀ i, ∃ z : ℤ, |z| ≤ (Hc : ℤ) ∧ (z : ℚ) = D * f.coeff i) (n : ℕ) (s : Fin 2 →₀ ℕ) :
    ∃ z : ℤ, |z| ≤ (Hc : ℤ) ∧ (z : ℚ) = D * (exists_homogeneous_substitution n f).coeff s := by
  rw [homogenization_eq_sum_3, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hs : ∃ i ∈ Finset.range (n + 1), Finsupp.single 0 i + Finsupp.single 1 (n - i) = s
  · obtain ⟨i, hi, his⟩ := hs
    rw [Finset.sum_eq_single i (fun j _ hji => ite_eq_right fun hjs => hji (by
      simpa using congrArg (fun t : Fin 2 →₀ ℕ => t 0) (hjs.trans his.symm))) (absurd hi), ite_eq_left his]
    exact h i
  · rw [Finset.sum_eq_zero fun i hi => ite_eq_right fun his => hs ⟨i, hi, his⟩]
    exact ⟨0, by simp, by simp⟩

private lemma exists_bounded_scaled_coeff {c : ℚ[X]} {m k D B K Hc : ℕ}
    (hc : ∀ i, ∃ z : ℤ, |z| ≤ (B : ℤ) ∧ (z : ℚ) = (Polynomial.C (m : ℚ) * c).coeff i) (hk : k ≤ K)
    (h_le_6544 : K * B ≤ Hc) (hD : D = k * m) (i : ℕ) :
    ∃ z : ℤ, |z| ≤ (Hc : ℤ) ∧ (z : ℚ) = D * c.coeff i := by
  obtain ⟨z, hz, bounded_integral_weighted_coeff⟩ := hc i
  refine ⟨k * z, ?_, ?_⟩
  · rw [abs_mul, Nat.abs_cast]
    calc (k : ℤ) * |z| ≤ K * B := mul_le_mul (by exact_mod_cast hk) hz (abs_nonneg _) (by positivity)
      _ ≤ Hc := by exact_mod_cast h_le_6544
  · push_cast
    rw [bounded_integral_weighted_coeff, coeff_C_mul, hD]
    push_cast
    ring

private lemma degree_height_bound_x_pow {n k : ℕ} (hn : n ≤ k) : degree_and_integral_coeff_bounds ((X : ℚ[X]) ^ n) k 1 := by
  refine ⟨by simpa using hn, fun i => ⟨if i = n then 1 else 0, by split_ifs <;> simp, ?_⟩⟩
  rw [coeff_X_pow]
  split_ifs <;> simp

private lemma eval_homogenized_pair {F : Type} [Field F] [CharZero F] {p q : ℚ[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) (x : F) :
    (fun j => MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (![exists_homogeneous_substitution N p, exists_homogeneous_substitution N q] j))) =
      ![aeval x p, aeval x q] := by
  funext j
  fin_cases j <;> simp [aeval_homogeneous_substitution_2 hp, aeval_homogeneous_substitution_2 hq]

private lemma abs_height_error_le {H h d K L N : ℝ} (hd : 0 < d) (height_linear_forms_le : H ≤ K * d + N * h)
    (hlo : N * h - L * d ≤ H) : |H / d - N * (h / d)| ≤ max K L := by
  have e : H / d - N * (h / d) = (H - N * h) / d := by field_simp
  rw [e, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
  have hK := mul_le_mul_of_nonneg_right (le_max_left K L) hd.le
  have hL := mul_le_mul_of_nonneg_right (le_max_right K L) hd.le
  constructor <;> linarith

private lemma num_100 {F : Type} [Field F] [NumberField F] {p q : ℚ[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) {K : ℝ}
    (hK : log (max (Height.mulHeightBound (fun j => MvPolynomial.map (algebraMap ℚ F)
      (![exists_homogeneous_substitution N p, exists_homogeneous_substitution N q] j))) 1) ≤ K * finrank ℚ F) (x : F) :
    Height.logHeight ![aeval x p, aeval x q] ≤ K * finrank ℚ F + N * Height.logHeight ![x, 1] := by
  have hom : ∀ j, (MvPolynomial.map (algebraMap ℚ F) (![exists_homogeneous_substitution N p, exists_homogeneous_substitution N q] j)).IsHomogeneous N := by
    intro j
    fin_cases j <;> exact (homogeneous_substitution_is_homogeneous_1 N _).map _
  have h := Height.logHeight_eval_le hom ![x, 1]
  have wed_100 := eval_homogenized_pair hp hq x
  rw [wed_100] at h
  linarith

private lemma homogeneous_family_height_bound {F : Type} [Field F] [NumberField F] {p q : ℚ[X]} {N M : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) {A : Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ}
    (hA : ∀ a, (A a).IsHomogeneous M) {K : ℝ}
    (hK : log (max (Height.mulHeightBound (fun a => MvPolynomial.map (algebraMap ℚ F) (A a))) 1) ≤
      K * finrank ℚ F) {x : F}
    (hrel : ∀ k, ∑ j, MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (A (k, j))) *
      ![aeval x p, aeval x q] j = (![x, 1] k) ^ (M + N)) :
    N * Height.logHeight ![x, 1] - (log 2 + K) * finrank ℚ F ≤
      Height.logHeight ![aeval x p, aeval x q] := by
  have hom : ∀ a, (MvPolynomial.map (algebraMap ℚ F) (A a)).IsHomogeneous M := fun a => (hA a).map _
  have wed_100 := eval_homogenized_pair hp hq x
  have hv' := congrFun wed_100
  have h := Height.logHeight_eval_ge hom
    (fun j => MvPolynomial.map (algebraMap ℚ F) (![exists_homogeneous_substitution N p, exists_homogeneous_substitution N q] j)) (x := ![x, 1]) (N := N)
    (fun k => by simpa only [hv'] using hrel k)
  rw [wed_100] at h
  have hB : 0 < max (Height.mulHeightBound (fun a => MvPolynomial.map (algebraMap ℚ F) (A a))) 1 :=
    lt_of_lt_of_le one_pos (le_max_right _ _)
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_ofNat] at h
  rw [Real.log_mul (by positivity) hB.ne', Real.log_pow] at h
  rw [NumberField.totalWeight_eq_finrank] at h
  linarith

private lemma triple_product_le_cube {a b c B : ℕ} (ha : a ≤ B) (hb : b ≤ B) (hc : c ≤ B) : a * b * c ≤ B ^ 3 :=
  (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc).trans (le_of_eq (by ring))

private lemma rational_function_height_error_bound {P Q : ℚ[X]} {e H₀ : ℕ} (hpq : IsCoprime P Q) (hP : degree_and_integral_coeff_bounds P e H₀)
    (hQ : degree_and_integral_coeff_bounds Q e H₀) (F : Type) [Field F] [NumberField F] (x : F) :
    |ht (aeval x P / aeval x Q) - ((max P.natDegree Q.natDegree : ℕ) : ℝ) * ht x| ≤
      (((2 * (e + 1)) ^ 2 * H₀ + (4 * (e + 1)) ^ 2 * (integral_degree_bound_5 e H₀ * 2) ^ 4 + 1 : ℕ) : ℝ) := by
  set N := max P.natDegree Q.natDegree with h_loc_22791
  have hp : P.natDegree ≤ N := le_max_left _ _
  have hq : Q.natDegree ≤ N := le_max_right _ _
  have hNe : N ≤ e := max_le hP.1 hQ.1
  obtain ⟨B, hB⟩ : ∃ B, integral_degree_bound_5 e H₀ * 2 = B := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, (2 * (e + 1)) ^ 2 * H₀ = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, (4 * (e + 1)) ^ 2 * B ^ 4 = b := ⟨_, rfl⟩
  rw [hB, ha, hb]
  have h_loc_16179 : ∀ j s, ∃ z : ℤ, |z| ≤ (H₀ : ℤ) ∧
      (z : ℚ) = ((1 : ℕ) : ℚ) * (![exists_homogeneous_substitution N P, exists_homogeneous_substitution N Q] j).coeff s := by
    intro j s
    fin_cases j
    · exact exists_bounded_integral_coefficient (fun i => by simpa using hP.2 i) N s
    · exact exists_bounded_integral_coefficient (fun i => by simpa using hQ.2 i) N s
  have hsupp : ∀ j, (![exists_homogeneous_substitution N P, exists_homogeneous_substitution N Q] j).support.card ≤ e + 1 := by
    intro j
    fin_cases j <;> exact (card_support_homogenization_le_1 N _).trans (by simp; omega)
  have hK₁ := polynomial_family_bound_of_support_le ![exists_homogeneous_substitution N P, exists_homogeneous_substitution N Q] one_pos h_loc_16179 hsupp F
  rw [Fintype.card_fin, ha] at hK₁
  obtain ⟨L, h_ne_zero_1086, hL⟩ : ∃ L : ℝ, L ≤ b + 1 ∧
      (N : ℝ) * Height.logHeight ![x, 1] - L * finrank ℚ F ≤ Height.logHeight ![aeval x P, aeval x Q] := by
    rcases Nat.eq_zero_or_pos N with lie_103 | h_le_1119
    · refine ⟨0, by positivity, ?_⟩
      rw [lie_103]
      simpa using Height.logHeight_nonneg _
    obtain ⟨c₀, e₀, hc₀, he₀, h₀, ⟨m₀, hm₀, h_arg_11683, hs₀⟩, ⟨m₁, hm₁, h_arg_1618, hs₁⟩⟩ :=
      exists_bounded_bezout_coefficients hpq hP hQ h_le_1119 (degree_height_bound_x_pow le_rfl)
    obtain ⟨c₁, e₁, hc₁, he₁, h₁, ⟨m₂, hm₂, h_arg_2138, hs₂⟩, ⟨m₃, h_loc_22255, h_arg_1990, hs₃⟩⟩ :=
      exists_bounded_bezout_coefficients hpq hP hQ h_le_1119 (f := X ^ 0) (degree_height_bound_x_pow (Nat.zero_le _))
    have h_loc_20404 : integral_degree_bound_5 e H₀ * (1 + 1) = B := hB
    rw [h_loc_20404] at h_arg_11683 hs₀ h_arg_1618 hs₁ h_arg_2138 hs₂ h_arg_1990 hs₃
    have h_le_6544 : B ^ 3 * B ≤ B ^ 4 := le_of_eq (by ring)
    let A : Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ :=
      fun a => exists_homogeneous_substitution (N - 1) (![![c₀, e₀], ![c₁, e₁]] a.1 a.2)
    have h_exists_146 : ∀ j s, ∃ z : ℤ, |z| ≤ ((B ^ 4 : ℕ) : ℤ) ∧
        (z : ℚ) = ((m₀ * m₁ * m₂ * m₃ : ℕ) : ℚ) * (A j).coeff s := by
      rintro ⟨i, j⟩ s
      fin_cases i <;> fin_cases j
      · exact exists_bounded_integral_coefficient (exists_bounded_scaled_coeff hs₀.2 (triple_product_le_cube h_arg_1618 h_arg_2138 h_arg_1990) h_le_6544 (by ring)) _ s
      · exact exists_bounded_integral_coefficient (exists_bounded_scaled_coeff hs₁.2 (triple_product_le_cube h_arg_11683 h_arg_2138 h_arg_1990) h_le_6544 (by ring)) _ s
      · exact exists_bounded_integral_coefficient (exists_bounded_scaled_coeff hs₂.2 (triple_product_le_cube h_arg_11683 h_arg_1618 h_arg_1990) h_le_6544 (by ring)) _ s
      · exact exists_bounded_integral_coefficient (exists_bounded_scaled_coeff hs₃.2 (triple_product_le_cube h_arg_11683 h_arg_1618 h_arg_2138) h_le_6544 (by ring)) _ s
    have h_le_5720 : ∀ j, (A j).support.card ≤ e + 1 := fun j => (card_support_homogenization_le_1 _ _).trans (by omega)
    have hK₂ := polynomial_family_bound_of_support_le A (by positivity) h_exists_146 h_le_5720 F
    rw [show Fintype.card (Fin 2 × Fin 2) = 4 by simp, hb] at hK₂
    refine ⟨log 2 + log ((b : ℝ) + 1), ?_,
      homogeneous_family_height_bound hp hq (M := N - 1) (A := A) (fun a => homogeneous_substitution_is_homogeneous_1 _ _) hK₂ ?_⟩
    · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (b : ℝ) + 1 by positivity)
      have h2 := Real.log_two_lt_d9
      norm_num at h2
      linarith
    rw [Fin.forall_fin_two]
    constructor
    · have h := congrArg (aeval x) h₀
      simp only [map_add, map_mul, map_pow, aeval_X] at h
      rw [show N - 1 + N = 2 * N - 1 by omega]
      simp only [Fin.sum_univ_two, A, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [aeval_homogeneous_substitution_2 hc₀, aeval_homogeneous_substitution_2 he₀, h]
    · have h := congrArg (aeval x) h₁
      simp only [map_add, map_mul, pow_zero] at h
      simp only [Fin.sum_univ_two, A, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [aeval_homogeneous_substitution_2 hc₁, aeval_homogeneous_substitution_2 he₁, h]
      simp
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold ht
  rw [Height.logHeight₁_div_eq_logHeight, Height.logHeight₁_eq_logHeight]
  refine (abs_height_error_le hd (num_100 hp hq hK₁ x) hL).trans (max_le ?_ ?_)
  · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (a : ℝ) + 1 by positivity)
    have h3 : (0 : ℝ) ≤ b := b.cast_nonneg
    push_cast
    linarith
  · have h3 : (0 : ℝ) ≤ a := a.cast_nonneg
    push_cast
    linarith

theorem height_rational_map_error_le {p q : ℚ[X]} {e H : ℕ} (hpq : IsCoprime p q) (hp : rational_polynomial_bounds p e H)
    (hq : rational_polynomial_bounds q e H) (F : Type) [Field F] [NumberField F] (x : F) :
    |ht (aeval x p / aeval x q) - ((max p.natDegree q.natDegree : ℕ) : ℝ) * ht x| ≤
      adic_height_bound e H := by
  obtain ⟨mp, hmp, h_arg_11778, h_loc_22801⟩ := hp
  obtain ⟨minpoly_eq_of_monic_irreducible, parabolic_lie_automorphism_iff_real, h_arg_1227, h_loc_19606⟩ := hq
  have hc0 : ((mp * minpoly_eq_of_monic_irreducible : ℕ) : ℚ) ≠ 0 := by positivity
  have hpd : (C ((mp : ℕ) : ℚ) * p).natDegree = p.natDegree := natDegree_C_mul (by positivity)
  have h_loc_3709 : (C ((minpoly_eq_of_monic_irreducible : ℕ) : ℚ) * q).natDegree = q.natDegree := natDegree_C_mul (by positivity)
  have h_loc_3635 : degree_and_integral_coeff_bounds (C ((mp * minpoly_eq_of_monic_irreducible : ℕ) : ℚ) * p) e (H * H) := by
    refine ⟨(natDegree_C_mul hc0).trans_le (hpd ▸ h_loc_22801.1), fun i => ?_⟩
    obtain ⟨z, hz, bounded_integral_weighted_coeff⟩ := exists_bounded_scaled_coeff (D := mp * minpoly_eq_of_monic_irreducible) h_loc_22801.2 h_arg_1227 le_rfl (by ring) i
    exact ⟨z, hz, by rw [coeff_C_mul]; exact bounded_integral_weighted_coeff⟩
  have h_loc_17510 : degree_and_integral_coeff_bounds (C ((mp * minpoly_eq_of_monic_irreducible : ℕ) : ℚ) * q) e (H * H) := by
    refine ⟨(natDegree_C_mul hc0).trans_le (h_loc_3709 ▸ h_loc_19606.1), fun i => ?_⟩
    obtain ⟨z, hz, bounded_integral_weighted_coeff⟩ := exists_bounded_scaled_coeff (D := mp * minpoly_eq_of_monic_irreducible) h_loc_19606.2 h_arg_11778 le_rfl rfl i
    exact ⟨z, hz, by rw [coeff_C_mul]; exact bounded_integral_weighted_coeff⟩
  have hu : IsUnit (C ((mp * minpoly_eq_of_monic_irreducible : ℕ) : ℚ)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  have hcF : algebraMap ℚ F ((mp * minpoly_eq_of_monic_irreducible : ℕ) : ℚ) ≠ 0 := (_root_.map_ne_zero _).mpr hc0
  have h := rational_function_height_error_bound ((isCoprime_mul_unit_left hu p q).mpr hpq) h_loc_3635 h_loc_17510 F x
  simp only [map_mul, aeval_C] at h
  rw [mul_div_mul_left _ _ hcF, natDegree_C_mul hc0, natDegree_C_mul hc0] at h
  exact h

end Corollaries_1
