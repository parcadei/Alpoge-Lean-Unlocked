module
public import P.GeneralPosition_M20894

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc
open Polynomial w_arith.exists_symplectic_action_with_shift.Core

namespace PolynomialEmbeddingBounds

theorem norm_coeff_prod_sub_le {L α : Type} [CommRing L] (τ : L →+* ℂ) (r : α → L) (s : Finset α) :
    ∀ k, ‖τ ((∏ a ∈ s, (X - C (r a))).coeff k)‖ ≤ ∏ a ∈ s, (1 + ‖τ (r a)‖) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k; rw [Finset.prod_empty, Finset.prod_empty, coeff_one]; split_ifs <;> simp
  | insert b s hb ih =>
    intro k
    rw [Finset.prod_insert hb, Finset.prod_insert hb, mul_comm (X - C (r b))]
    have hP : 0 ≤ ∏ a ∈ s, (1 + ‖τ (r a)‖) := Finset.prod_nonneg fun a _ => by positivity
    have hr := norm_nonneg (τ (r b))
    rcases k with _ | k
    · rw [mul_coeff_zero, map_mul, norm_mul]
      have : ‖τ ((X - C (r b)).coeff 0)‖ = ‖τ (r b)‖ := by simp
      rw [this]
      nlinarith [ih 0, norm_nonneg (τ ((∏ a ∈ s, (X - C (r a))).coeff 0))]
    · rw [coeff_mul_X_sub_C, map_sub, map_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      nlinarith [ih k, ih (k + 1), norm_nonneg (τ ((∏ a ∈ s, (X - C (r a))).coeff (k + 1)))]

theorem map_power_series_aeval {L : Type} [Field L] [NumberField L] (τ : L →+* ℂ) (p : ℚ[X]) (x : L) :
    τ (aeval x p) = aeval (τ x) p := by
  rw [aeval_def, aeval_def, hom_eval₂]; congr 1; exact Subsingleton.elim _ _

theorem aeval_conj_rat_poly (p : ℚ[X]) (z : ℂ) : aeval (starRingEnd ℂ z) p = starRingEnd ℂ (aeval z p) := by
  rw [aeval_def, aeval_def, hom_eval₂]; congr 1; exact Subsingleton.elim _ _

theorem aeval_eq_or_conj {L : Type} [Field L] [NumberField L] (τ : L →+* ℂ) (p : ℚ[X]) {x y : L}
    (h : τ y = τ x ∨ τ y = starRingEnd ℂ (τ x)) :
    τ (aeval y p) = τ (aeval x p) ∨ τ (aeval y p) = starRingEnd ℂ (τ (aeval x p)) := by
  rw [map_power_series_aeval, map_power_series_aeval]
  rcases h with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, aeval_conj_rat_poly])

theorem norm_aeval_div_eq_of_conj {L : Type} [Field L] [NumberField L] (τ : L →+* ℂ) (p : ℚ[X]) (D : ℚ)
    {x y : L} (h : τ y = τ x ∨ τ y = starRingEnd ℂ (τ x)) :
    ‖τ (aeval y p / (D : L))‖ = ‖τ (aeval x p / (D : L))‖ := by
  rw [map_div₀, map_div₀, norm_div, norm_div]
  rcases aeval_eq_or_conj τ p h with h' | h'
  · rw [h']
  · rw [h', Complex.norm_conj]

theorem exists_number_field_tower {L ι : Type} [Field L] [NumberField L] [Fintype ι] (p : ℚ[X]) (r : ι → L)
    (hp : p.map (algebraMap ℚ L) = ∏ i, (X - C (r i))) (γ : L ≃ₐ[ℚ] L) (i : ι) : ∃ j, γ (r i) = r j := by
  have h0 : aeval (r i) p = 0 := by
    rw [aeval_def, ← eval_map, hp, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hz : (p.map (algebraMap ℚ L)).eval (γ (r i)) = 0 := by
    have := Polynomial.aeval_algHom_apply (γ : L →ₐ[ℚ] L) (r i) p
    rw [h0, map_zero] at this
    rw [eval_map, ← aeval_def]; simpa using this
  rw [hp, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨j, -, hj⟩ := hz
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
  exact ⟨j, hj⟩

theorem exists_conjugate_root {L ι : Type} [Field L] [NumberField L] [Fintype ι] (τ : L →+* ℂ) (p : ℚ[X])
    (r : ι → L) (hp : p.map (algebraMap ℚ L) = ∏ i, (X - C (r i))) (i : ι) :
    ∃ j, τ (r j) = starRingEnd ℂ (τ (r i)) := by
  have h0 : aeval (r i) p = 0 := by
    rw [aeval_def, ← eval_map, hp, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hq : p.map (algebraMap ℚ ℂ) = ∏ j, (X - C (τ (r j))) := by
    have : algebraMap ℚ ℂ = τ.comp (algebraMap ℚ L) := Subsingleton.elim _ _
    rw [this, ← Polynomial.map_map, hp, Polynomial.map_prod]; simp
  have hz : (p.map (algebraMap ℚ ℂ)).eval (starRingEnd ℂ (τ (r i))) = 0 := by
    rw [eval_map, ← aeval_def, aeval_conj_rat_poly, ← map_power_series_aeval, h0, map_zero, map_zero]
  rw [hq, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨j, -, hj⟩ := hz
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
  exact ⟨j, hj.symm⟩

def complex_lex_key (z : ℂ) : ℝ ×ₗ ℝ := toLex (z.re, |z.im|)

def complex_auxiliary_function (z : ℂ) : ℂ := if 0 < z.im then Complex.I else if z.im < 0 then -Complex.I else 0

def complex_family_polynomial_value {ι : Type} [Fintype ι] (f : ι → ℂ) (z : ℂ) : ℂ :=
  ((Finset.univ.filter fun j => complex_lex_key (f j) < complex_lex_key z).card : ℂ) + complex_auxiliary_function z

theorem complex_lex_key_conj (z : ℂ) : complex_lex_key (starRingEnd ℂ z) = complex_lex_key z := by
  simp [complex_lex_key, abs_neg]

theorem imaginary_marker_conj (z : ℂ) : complex_auxiliary_function (starRingEnd ℂ z) = starRingEnd ℂ (complex_auxiliary_function z) := by
  unfold complex_auxiliary_function
  rw [Complex.conj_im]
  split_ifs <;> first | (exfalso; linarith) | simp

theorem imaginary_marker_re (z : ℂ) : (complex_auxiliary_function z).re = 0 := by
  unfold complex_auxiliary_function; split_ifs <;> simp

theorem imaginary_sign_im (z : ℂ) : (complex_auxiliary_function z).im = if 0 < z.im then 1 else if z.im < 0 then -1 else 0 := by
  unfold complex_auxiliary_function; split_ifs <;> simp

theorem norm_imaginary_marker_le_one (z : ℂ) : ‖complex_auxiliary_function z‖ ≤ 1 := by
  unfold complex_auxiliary_function; split_ifs <;> simp

theorem separating_map_conj {ι : Type} [Fintype ι] (f : ι → ℂ) (z : ℂ) :
    complex_family_polynomial_value f (starRingEnd ℂ z) = starRingEnd ℂ (complex_family_polynomial_value f z) := by
  unfold complex_family_polynomial_value
  rw [complex_lex_key_conj, imaginary_marker_conj, map_add, map_natCast]

theorem norm_rank_code_le_card {ι : Type} [Fintype ι] (f : ι → ℂ) (i : ι) :
    ‖complex_family_polynomial_value f (f i)‖ ≤ Fintype.card ι := by
  classical
  unfold complex_family_polynomial_value
  have hsub : (Finset.univ.filter fun j => complex_lex_key (f j) < complex_lex_key (f i)) ⊆ Finset.univ.erase i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    rintro rfl; exact lt_irrefl _ hj
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at hc
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hc' : ((Finset.univ.filter fun j => complex_lex_key (f j) < complex_lex_key (f i)).card : ℝ) + 1 ≤ Fintype.card ι := by
    exact_mod_cast (by omega : (Finset.univ.filter fun j => complex_lex_key (f j) < complex_lex_key (f i)).card + 1 ≤ Fintype.card ι)
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_natCast]
  linarith [norm_imaginary_marker_le_one (f i)]

theorem rank_code_re {ι : Type} [Fintype ι] (f : ι → ℂ) (z : ℂ) :
    (complex_family_polynomial_value f z).re = ((Finset.univ.filter fun j => complex_lex_key (f j) < complex_lex_key z).card : ℝ) := by
  simp [complex_family_polynomial_value, imaginary_marker_re]

theorem rank_code_im {ι : Type} [Fintype ι] (f : ι → ℂ) (z : ℂ) : (complex_family_polynomial_value f z).im = (complex_auxiliary_function z).im := by
  simp [complex_family_polynomial_value]

theorem one_le_norm_separating_map_sub {ι : Type} [Fintype ι] (f : ι → ℂ) (hf : Function.Injective f) {i j : ι}
    (hij : i ≠ j) : 1 ≤ ‖complex_family_polynomial_value f (f i) - complex_family_polynomial_value f (f j)‖ := by
  have key : ∀ i j, complex_lex_key (f i) < complex_lex_key (f j) → 1 ≤ ‖complex_family_polynomial_value f (f i) - complex_family_polynomial_value f (f j)‖ := by
    intro i j hlt
    have hsub : (Finset.univ.filter fun l => complex_lex_key (f l) < complex_lex_key (f i)) ⊂
        (Finset.univ.filter fun l => complex_lex_key (f l) < complex_lex_key (f j)) := by
      refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨i, ?_, ?_⟩
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        exact hl.trans hlt
      · simpa using hlt
      · simp
    have hc := Finset.card_lt_card hsub
    have hc' : ((Finset.univ.filter fun l => complex_lex_key (f l) < complex_lex_key (f i)).card : ℝ) + 1 ≤
        ((Finset.univ.filter fun l => complex_lex_key (f l) < complex_lex_key (f j)).card : ℝ) := by exact_mod_cast hc
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, rank_code_re, rank_code_re, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  rcases lt_trichotomy (complex_lex_key (f i)) (complex_lex_key (f j)) with h | h | h
  · exact key i j h
  · have hp : ((f i).re, |(f i).im|) = ((f j).re, |(f j).im|) := toLex.injective h
    simp only [Prod.mk.injEq] at hp
    have has_fderiv_at_im_of_has_deriv_at : (f i).im ≠ (f j).im := fun has_fderiv_at_im_of_has_deriv_at => hij (hf (Complex.ext hp.1 has_fderiv_at_im_of_has_deriv_at))
    have hneg : (f i).im = -(f j).im := by
      rcases abs_eq_abs.mp hp.2 with h' | h'
      · exact absurd h' has_fderiv_at_im_of_has_deriv_at
      · exact h'
    have eva_108 : (f j).im ≠ 0 := fun h0 => has_fderiv_at_im_of_has_deriv_at (by rw [hneg, h0, neg_zero])
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, rank_code_im, rank_code_im, imaginary_sign_im, imaginary_sign_im, hneg]
    rcases lt_or_gt_of_ne eva_108 with h0 | h0
    · have : 0 < -(f j).im := by linarith
      simp only [this, ite_true, h0, not_lt.mpr h0.le]; norm_num
    · have : ¬ (0 < -(f j).im) := by linarith
      have : -(f j).im < 0 := by linarith
      simp only [*, ite_true, ite_false, not_lt.mpr h0.le]; norm_num
  · rw [norm_sub_rev]; exact key j i h

def complex_auxiliary_function_2 (w : ℂ) (a b : ℝ) (z : ℂ) : ℂ := if z = w ∨ z = starRingEnd ℂ w then a else b

theorem auxiliary_function_conj (w : ℂ) (a b : ℝ) (z : ℂ) :
    complex_auxiliary_function_2 w a b (starRingEnd ℂ z) = starRingEnd ℂ (complex_auxiliary_function_2 w a b z) := by
  unfold complex_auxiliary_function_2
  have hiff : (starRingEnd ℂ z = w ∨ starRingEnd ℂ z = starRingEnd ℂ w) ↔ (z = w ∨ z = starRingEnd ℂ w) := by
    constructor <;> rintro (h | h)
    · right; rw [← h, Complex.conj_conj]
    · left; exact (starRingEnd ℂ).injective h
    · right; rw [h]
    · left; rw [h, Complex.conj_conj]
  by_cases hz : z = w ∨ z = starRingEnd ℂ w
  · rw [ite_cond_eq_true _ _ (eq_true (hiff.mpr hz)), ite_cond_eq_true _ _ (eq_true hz),
      Complex.conj_ofReal]
  · rw [ite_cond_eq_false _ _ (eq_false (mt hiff.mp hz)), ite_cond_eq_false _ _ (eq_false hz),
      Complex.conj_ofReal]

theorem log_height_rat_int (z : ℤ) : Height.logHeight₁ (z : ℚ) = derivation_finset_prod z := by
  rw [Rat.logHeight₁_eq_log_max, derivation_finset_prod]
  congr 1
  simp [max_comm]

theorem logHeight₁_natCast {M : ℕ} (hM : 0 < M) : Height.logHeight₁ (M : ℚ) = Real.log M := by
  have h := log_height_rat_int (M : ℤ)
  rw [Int.cast_natCast] at h
  rw [h, derivation_finset_prod]
  have : (1 : ℝ) ≤ M := by exact_mod_cast hM
  congr 1
  simp [max_eq_right this]

theorem log_height_coeff_le_twice {a : ℚ[X]} {h : ℝ} (ha : HeightAxioms a h) (k : ℕ) :
    Height.logHeight₁ (a.coeff k) ≤ 2 * h := by
  obtain ⟨M, hM, h_loc_13404, hz⟩ := ha
  obtain ⟨z, integral_linear_independence, h_loc_9044⟩ := hz k
  rw [integral_linear_independence, div_eq_mul_inv]
  refine (Height.logHeight₁_mul_le _ _).trans ?_
  rw [Height.logHeight₁_inv, log_height_rat_int, logHeight₁_natCast hM]
  linarith

theorem exists_rat_between_with_height (v B : ℝ) (hB : 0 ≤ B) (wed_100 : Real.exp (-B) ≤ v) (hv' : v ≤ Real.exp B) :
    ∃ β : ℚ, v ≤ β ∧ (β : ℝ) ≤ 2 * v ∧ Height.logHeight₁ β ≤ B + 1 := by
  have height_cons_one_le_sum : 0 < v := (Real.exp_pos _).trans_le wed_100
  have he := Real.exp_one_gt_d9
  by_cases h1 : 1 ≤ v
  · have hc1 : (1 : ℝ) ≤ ⌈v⌉₊ := h1.trans (Nat.le_ceil v)
    have nor_101 := Nat.ceil_lt_add_one height_cons_one_le_sum.le
    refine ⟨(⌈v⌉₊ : ℚ), by push_cast; exact Nat.le_ceil v, by push_cast; linarith, ?_⟩
    rw [logHeight₁_natCast (by exact_mod_cast (by linarith : (0 : ℝ) < ⌈v⌉₊)),
      Real.log_le_iff_le_exp (by linarith)]
    have : Real.exp (B + 1) = Real.exp B * Real.exp 1 := Real.exp_add B 1
    have : 1 ≤ Real.exp B := Real.one_le_exp hB
    nlinarith
  · push_neg at h1
    have hx : 1 ≤ 1 / v := by rw [le_div_iff₀ height_cons_one_le_sum]; linarith
    set m := ⌊1 / v⌋₊ with hm
    have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hx)
    have h_le_2578 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h_le_4818 : (m : ℝ) ≤ 1 / v := Nat.floor_le (by linarith)
    have h_lt_254 : 1 / v < m + 1 := Nat.lt_floor_add_one _
    have hvm : v * m ≤ 1 := by rw [le_div_iff₀ height_cons_one_le_sum] at h_le_4818; linarith
    have h_le_812 : 1 ≤ 2 * v * m := by
      have h_loc_23618 : v * (1 / v) = 1 := by field_simp
      by_cases h2 : 1 / v ≤ 2
      · nlinarith
      · push_neg at h2; nlinarith
    refine ⟨((m : ℚ))⁻¹, ?_, ?_, ?_⟩
    · push_cast; rw [le_inv_comm₀ height_cons_one_le_sum (by linarith), ← one_div]; exact h_le_4818
    · push_cast; rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    · rw [Height.logHeight₁_inv, logHeight₁_natCast (by omega), Real.log_le_iff_le_exp (by linarith)]
      have h3 : 1 / v ≤ Real.exp B := by
        rw [div_le_iff₀ height_cons_one_le_sum]
        have := Real.exp_neg B
        calc (1 : ℝ) = Real.exp B * Real.exp (-B) := by rw [← Real.exp_add]; simp
          _ ≤ Real.exp B * v := by gcongr
      have : Real.exp B ≤ Real.exp (B + 1) := Real.exp_le_exp.mpr (by linarith)
      linarith

def root_filtration_family {L ι : Type} [Field L] [NumberField L] [Fintype ι] (p : ℚ[X]) (r : ι → L) (hr : Function.Injective r)
    (hp : p.map (algebraMap ℚ L) = ∏ i, (X - C (r i))) (i₀ : ι) : EquivariantFiltrationFamily L ι :=
  ⟨r, hr, fun γ i => exists_number_field_tower p r hp γ i, i₀⟩

theorem equivariant_filtration_estimate (h_le_1577 : dedekind_ideal_condition_3) {L ι : Type} [Field L] [NumberField L] [Fintype ι] (Φ : EquivariantFiltrationFamily L ι)
    (τ : L →+* ℂ) (B N : ℝ) (g : ℂ → ℂ) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hg : ∀ z, g (starRingEnd ℂ z) = starRingEnd ℂ (g z))
    (nonvanishing_on_closed_ball_of_frequently : ∀ i, ∃ j, τ (Φ.ρ j) = starRingEnd ℂ (τ (Φ.ρ i)))
    (hb : ∀ i, ‖τ (Φ.ρ i)‖ ≤ Real.exp B ∧ ‖g (τ (Φ.ρ i))‖ ≤ 2 * Fintype.card ι)
    (hsep : ∀ i j, i ≠ j → Real.exp (-B) ≤ ‖τ (Φ.ρ i - Φ.ρ j)‖) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧ HeightAxioms b (N + 6 * Fintype.card ι * (B + 2)) ∧
      ∀ i, ‖τ (aeval (Φ.ρ i) b) - g (τ (Φ.ρ i))‖ ≤ Real.exp (-N) :=
  h_le_1577 L ι Φ τ B N (fun i => g (τ (Φ.ρ i))) hB hN
    (fun i => by obtain ⟨j, hj⟩ := nonvanishing_on_closed_ball_of_frequently i; exact ⟨j, hj, by rw [hj, hg]⟩) hb hsep

theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

theorem three_pow_le_exp_twice (n : ℕ) : (3 : ℝ) ^ n ≤ Real.exp (2 * n) := by
  have h : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc (3 : ℝ) ^ n ≤ Real.exp 2 ^ n := pow_le_pow_left₀ (by norm_num) h n
    _ = Real.exp (2 * n) := by rw [← Real.exp_nat_mul, mul_comm]

theorem norm_auxiliary_function_le_one (w : ℂ) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (z : ℂ) : ‖complex_auxiliary_function_2 w a b z‖ ≤ 1 := by
  unfold complex_auxiliary_function_2
  split_ifs <;> rwa [Complex.norm_real, Real.norm_eq_abs]

theorem norm_le_reciprocal_of_mul_eq_one {L : Type} [CommRing L] (τ : L →+* ℂ) {x y : L} {m : ℝ} (hm : 0 < m)
    (hxy : x * y = 1) (hy : m ≤ ‖τ y‖) : ‖τ x‖ ≤ 1 / m := by
  have h1 : ‖τ x‖ * ‖τ y‖ = 1 := by rw [← norm_mul, ← map_mul, hxy, map_one, norm_one]
  rw [le_div_iff₀ hm]
  nlinarith [norm_nonneg (τ x)]

theorem approximate_indicator_power_bound {A : Type} [Fintype A] (u : A → ℂ) (P : A → Prop) [DecidablePred P] (a₀ : A)
    (hP : P a₀) (η : ℝ) (h_le_3447 : η ≤ 1) (k : ℕ) (hk : 0 < k) (h1 : ∀ a, P a → ‖u a - 1‖ ≤ η)
    (h0 : ∀ a, ¬ P a → ‖u a‖ ≤ η) (h_loc_18716 : Fintype.card A * (k * 2 ^ k) * η ≤ 1 / 2) :
    1 / 2 ≤ ‖∑ a, u a ^ k‖ := by
  have val_151 : (1 : ℝ) ≤ k * 2 ^ k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
  have h_loc_5629 : ∀ a, ‖u a ^ k - (if P a then 1 else 0)‖ ≤ k * 2 ^ k * η := by
    intro a
    by_cases ha : P a
    · rw [ite_cond_eq_true _ _ (eq_true ha)]
      have hlt_103 : 0 ≤ η := (norm_nonneg _).trans (h1 a ha)
      have hu : ‖u a‖ ≤ 2 := by
        have := norm_sub_norm_le (u a) 1
        rw [norm_one] at this
        linarith [h1 a ha]
      rw [← geom_sum_mul, norm_mul]
      have hs : ‖∑ i ∈ Finset.range k, u a ^ i‖ ≤ k * 2 ^ k := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i ∈ Finset.range k, ‖u a ^ i‖ ≤ ∑ _i ∈ Finset.range k, (2 : ℝ) ^ k := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [norm_pow]
              exact (pow_le_pow_left₀ (norm_nonneg _) hu i).trans
                (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hi).le)
          _ = k * 2 ^ k := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul hs (h1 a ha) (norm_nonneg _) (by positivity)
    · rw [ite_cond_eq_false _ _ (eq_false ha), sub_zero, norm_pow]
      have hu := h0 a ha
      have hu1 : ‖u a‖ ≤ 1 := hu.trans h_le_3447
      calc ‖u a‖ ^ k ≤ ‖u a‖ := pow_le_of_le_one (norm_nonneg _) hu1 hk.ne'
        _ ≤ η := hu
        _ ≤ k * 2 ^ k * η := le_mul_of_one_le_left ((norm_nonneg _).trans hu) val_151
  have hind : ∑ a, (if P a then (1 : ℂ) else 0) = ((Finset.univ.filter P).card : ℂ) := by
    rw [Finset.sum_boole]
  have hcard : (1 : ℝ) ≤ (Finset.univ.filter P).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨a₀, by simp [hP]⟩
  have hdiff : ‖∑ a, u a ^ k - ∑ a, (if P a then (1 : ℂ) else 0)‖ ≤ Fintype.card A * (k * 2 ^ k * η) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => h_loc_5629 a).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := norm_sub_norm_le (∑ a, (if P a then (1 : ℂ) else 0)) (∑ a, u a ^ k)
  rw [norm_sub_rev] at this
  rw [hind, Complex.norm_natCast] at this
  rw [hind] at hdiff
  rw [mul_assoc] at h_loc_18716
  linarith

theorem succ_le_three_pow (δ : ℕ) : (δ : ℝ) + 1 ≤ 3 ^ δ := by
  have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 2) δ
  norm_num at this
  linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)]

end PolynomialEmbeddingBounds

open PolynomialEmbeddingBounds

theorem RootEnumerationCertificate.exists_jet_coordinate_witness {R η ζ A : Type} {E : ζ → Type} [CommRing R] [Fintype η] [Fintype ζ] [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (T : RootEnumerationCertificate R η ζ A E) (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (a : A) :
    ∃ w, T.analytic_jet_coordinates j a = T.f670928 a * w ∧ (w = 1 ∨ w = T.vp ∨ w = T.le_pow_of_exponent_le a ∨ (∃ l, w = T.y l a) ∨
      ∃ i, w = T.exists_rational_intertwiner_of_weight_vanishing i (T.s i a) ∨ w = T.ia i a ∨ w = T.ib i a) := by
  rcases j with j | j | ⟨m, i⟩
  · fin_cases j
    · exact ⟨1, by simp [RootEnumerationCertificate.analytic_jet_coordinates], Or.inl rfl⟩
    · exact ⟨T.vp, by simp [RootEnumerationCertificate.analytic_jet_coordinates], Or.inr (Or.inl rfl)⟩
    · exact ⟨T.le_pow_of_exponent_le a, by simp [RootEnumerationCertificate.analytic_jet_coordinates], Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨T.y j a, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))⟩
  · fin_cases m
    · exact ⟨T.exists_rational_intertwiner_of_weight_vanishing i (T.s i a), by simp [RootEnumerationCertificate.analytic_jet_coordinates], Or.inr (Or.inr (Or.inr (Or.inr ⟨i, Or.inl rfl⟩)))⟩
    · exact ⟨T.ia i a, by simp [RootEnumerationCertificate.analytic_jet_coordinates], Or.inr (Or.inr (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩)))⟩
    · exact ⟨T.ib i a, by simp [RootEnumerationCertificate.analytic_jet_coordinates], Or.inr (Or.inr (Or.inr (Or.inr ⟨i, Or.inr (Or.inr rfl)⟩)))⟩

theorem RootEnumerationCertificate.jet_enumeration_bound {L η ζ A : Type} {E : ζ → Type} [CommRing L] [Fintype η] [Fintype ζ] [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (T : RootEnumerationCertificate L η ζ A E) (τ : L →+* ℂ) (δ c : ℕ) (G : ℝ)
    (hG : 1 ≤ G) (hA : Fintype.card A ≤ δ) (hE : ∀ i, Fintype.card (E i) ≤ δ)
    (hc : Fintype.card η + Fintype.card ζ ≤ c) (h_loc_7969 : ∀ j a, ‖τ (T.analytic_jet_coordinates j a)‖ ≤ G)
    (h_loc_3150 : ∀ i σ, ‖τ (T.exists_rational_intertwiner_of_weight_vanishing i σ)‖ ≤ G) (hep : ∀ i σ, ‖τ (T.ep' i σ)‖ ≤ G)
    (h_ne_zero_1258 : ∀ i σ, ‖τ (T.ep' i σ * T.z i σ)‖ ≤ G) (h_loc_21909 : ‖τ T.integral_field_realization_norm_of_coords‖ ≤ G) :
    ∀ t ∈ T.filtered_piece_le_homogeneous_image, ‖τ t‖ ≤ (2 * ((δ : ℝ) + 1) * G) ^ ((3 * c + 5) * (δ + 1)) := by
  classical
  set Q := 2 * ((δ : ℝ) + 1) * G with hQ
  have prime_bound_le : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have h_loc_4582 : G ≤ Q := by nlinarith
  have h_loc_3705 : 1 ≤ Q := hG.trans h_loc_4582
  have h_le_3344 : 2 * G ≤ Q := by nlinarith
  have h_loc_7783 : (δ : ℝ) ≤ Q := by nlinarith
  set M := (3 * c + 5) * (δ + 1) with hM
  have ten_101 : ∀ n, n ≤ M → Q ^ n ≤ Q ^ M := fun n hn => pow_le_pow_right₀ h_loc_3705 hn
  have h_le_5094 : δ + 2 ≤ M := by nlinarith
  have height_bound_prod : ∀ {α : Type} (s : Finset α) (r : α → L), (∀ a ∈ s, ‖τ (r a)‖ ≤ G) → s.card ≤ δ →
      ∀ k, ‖τ ((∏ a ∈ s, (X - C (r a))).coeff k)‖ ≤ Q ^ δ := by
    intro α s r hr hs k
    refine (norm_coeff_prod_sub_le τ r s k).trans ?_
    calc ∏ a ∈ s, (1 + ‖τ (r a)‖) ≤ ∏ _a ∈ s, (2 * G) :=
          Finset.prod_le_prod₀ (fun a _ => by positivity) (fun a ha => by linarith [hr a ha])
      _ = (2 * G) ^ s.card := Finset.prod_const _
      _ ≤ Q ^ s.card := pow_le_pow_left₀ (by linarith) h_le_3344 _
      _ ≤ Q ^ δ := pow_le_pow_right₀ h_loc_3705 hs
  have h_loc_4064 : ∀ i (a : E i → L), (∀ σ, ‖τ (a σ)‖ ≤ G) → ∀ k, ‖τ ((T.polynomial_growth_and_local_extension i a).coeff k)‖ ≤ Q ^ M := by
    intro i a ha k
    unfold RootEnumerationCertificate.polynomial_growth_and_local_extension
    rw [finset_sum_coeff, map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ σ, ‖τ ((C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (T.exists_rational_intertwiner_of_weight_vanishing i σ'))).coeff k)‖
        ≤ ∑ _σ : E i, G * Q ^ δ := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [coeff_C_mul, map_mul, norm_mul]
          exact mul_le_mul (ha σ) (height_bound_prod _ _ (fun σ' _ => h_loc_3150 i σ')
            ((Finset.card_erase_le).trans (by rw [Finset.card_univ]; exact hE i)) k)
            (norm_nonneg _) (by linarith)
      _ = Fintype.card (E i) * (G * Q ^ δ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Q * (Q * Q ^ δ) := by
          have : (Fintype.card (E i) : ℝ) ≤ Q := le_trans (by exact_mod_cast hE i) h_loc_7783
          have h0 : 0 ≤ G * Q ^ δ := by positivity
          calc _ ≤ Q * (G * Q ^ δ) := mul_le_mul_of_nonneg_right this h0
            _ ≤ Q * (Q * Q ^ δ) := by gcongr
      _ = Q ^ (δ + 2) := by ring
      _ ≤ Q ^ M := ten_101 _ h_le_5094
  intro t ht
  simp only [RootEnumerationCertificate.filtered_piece_le_homogeneous_image, Set.mem_setOf_eq] at ht
  rcases ht with rfl | ⟨i, k, rfl | rfl | rfl⟩ | ⟨j, k, rfl⟩ | ⟨μ, hμ, rfl⟩
  · exact h_loc_21909.trans (h_loc_4582.trans (by simpa using ten_101 1 (by nlinarith)))
  · exact (height_bound_prod _ _ (fun σ _ => h_loc_3150 i σ) (by rw [Finset.card_univ]; exact hE i) k).trans (ten_101 _ (by omega))
  · exact h_loc_4064 i _ (hep i) k
  · exact h_loc_4064 i _ (h_ne_zero_1258 i) k
  · exact (height_bound_prod _ _ (fun a _ => h_loc_7969 j a) (by rw [Finset.card_univ]; exact hA) k).trans (ten_101 _ (by omega))
  · rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    have blo_104 : Fintype.card (Fin 3 ⊕ η ⊕ Fin 3 × ζ) ≤ 3 + 3 * c := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
    have hsum : ∑ j, μ j ≤ (3 + 3 * c) * δ := by
      calc ∑ j, μ j ≤ ∑ _j : Fin 3 ⊕ η ⊕ Fin 3 × ζ, δ :=
            Finset.sum_le_sum fun j _ => ((hμ j).le.trans (by omega))
        _ = Fintype.card (Fin 3 ⊕ η ⊕ Fin 3 × ζ) * δ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ (3 + 3 * c) * δ := Nat.mul_le_mul_right _ blo_104
    calc ∑ a, ‖τ (∏ j, T.analytic_jet_coordinates j a ^ μ j)‖ ≤ ∑ _a : A, G ^ ((3 + 3 * c) * δ) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [map_prod, norm_prod]
          calc ∏ j, ‖τ (T.analytic_jet_coordinates j a ^ μ j)‖ ≤ ∏ j, G ^ μ j := by
                refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
                rw [map_pow, norm_pow]
                exact pow_le_pow_left₀ (norm_nonneg _) (h_loc_7969 j a) _
            _ = G ^ ∑ j, μ j := Finset.prod_pow_eq_pow_sum _ _ _
            _ ≤ G ^ ((3 + 3 * c) * δ) := pow_le_pow_right₀ hG hsum
      _ = Fintype.card A * G ^ ((3 + 3 * c) * δ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Q * Q ^ ((3 + 3 * c) * δ) := by
          have : (Fintype.card A : ℝ) ≤ Q := le_trans (by exact_mod_cast hA) h_loc_7783
          exact mul_le_mul this (pow_le_pow_left₀ (by linarith) h_loc_4582 _) (by positivity) (by linarith)
      _ = Q ^ ((3 + 3 * c) * δ + 1) := by ring
      _ ≤ Q ^ M := ten_101 _ (by nlinarith)


end w_arith.exists_symplectic_action_with_shift.Loc
