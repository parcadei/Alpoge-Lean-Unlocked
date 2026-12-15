import P.QuadraticGrowthSequence_M47429

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial NumberField Module Height w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 AbcStatement_1
open Fintype (card)

namespace has_rational_zero

theorem eval_two_option_equiv_left_eq_aeval_1 {σ F : Type} [CommRing F] (w : σ → F) (t : F) (Q : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ Q).eval₂ (aeval w).toRingHom t = aeval (fun o => o.elim t w) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | k <;> simp

theorem option_equiv_partial_derivative {σ : Type} (Q : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none Q) = Polynomial.derivative (optionEquivLeft ℤ σ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C n => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    rcases o with _ | s
    · simp [Derivation.leibniz, hp, optionEquivLeft_X_none, Polynomial.derivative_mul] <;> ring
    · simp [Derivation.leibniz, hp, optionEquivLeft_X_some, Polynomial.derivative_mul, pderiv_X] <;> ring

theorem eval_pderiv_none {σ F : Type} [CommRing F] {w : σ → F} {t : F} {Q : MvPolynomial (Option σ) ℤ}
    (h : ∀ k, aeval w ((optionEquivLeft ℤ σ Q).coeff k) = 0) : aeval (fun o => o.elim t w) (pderiv none Q) = 0 := by
  rw [← eval_two_option_equiv_left_eq_aeval_1, option_equiv_partial_derivative, ← Polynomial.eval_map, ← Polynomial.derivative_map]
  have h0 : (optionEquivLeft ℤ σ Q).map (aeval w).toRingHom = 0 := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    exact h k
  rw [h0, Polynomial.derivative_zero, Polynomial.eval_zero]

theorem option_to_sum_injective_1 {σ ν : Type} (l : ν) :
    Function.Injective (fun o : Option σ => o.elim (Sum.inr l) Sum.inl : Option σ → σ ⊕ ν) := by
  intro o o' h
  rcases o with _ | s <;> rcases o' with _ | s' <;> simp_all

theorem pderiv_collapse_of_ne {σ ν : Type} (R : ν → MvPolynomial (Option σ) ℤ) {i j : ν} (h : i ≠ j) :
    pderiv (Sum.inr j) (collapse_dual_numbers R i) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars ?_
  intro hj
  unfold collapse_dual_numbers at hj
  obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ (R i) hj)
  rcases o with _ | s
  · simp at ho; exact h ho
  · simp at ho

theorem comp_option_to_sum {σ F : Type} {r : ℕ} (x : σ ⊕ Fin r → F) (l : Fin r) :
    x ∘ (fun o : Option σ => o.elim (Sum.inr l) Sum.inl) = fun o => o.elim (x (.inr l)) (x ∘ Sum.inl) := by
  funext o
  rcases o with _ | s <;> rfl

section Point
variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {r : ℕ} {R : Fin r → MvPolynomial (Option σ) ℤ}
  {x : σ ⊕ Fin r → F} {V : σ → σ ⊕ Fin r → F}

theorem leading_term_eq_neg_sum_of_root_1 (htan : Tangent_1 (collapse_dual_numbers R) x V) (l : Fin r) :
    (optionEquivLeft ℤ σ (R l)).eval₂ (aeval (x ∘ Sum.inl)).toRingHom (x (.inr l)) = 0 := by
  rw [eval_two_option_equiv_left_eq_aeval_1, ← comp_option_to_sum, ← aeval_rename]
  exact htan.1 l

theorem coeff_zero_ne_zero_of_prod_eq_int (htan : Tangent_1 (collapse_dual_numbers R) x V) (l : Fin r) :
    ∃ k, aeval (x ∘ Sum.inl) ((optionEquivLeft ℤ σ (R l)).coeff k) ≠ 0 := by
  by_contra szp_100
  push Not at szp_100
  apply htan.2.1
  refine Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_
  rw [Matrix.of_apply]
  by_cases hj : l = j
  · subst hj
    rw [show pderiv (Sum.inr l) (collapse_dual_numbers R l) =
        rename (fun o : Option σ => o.elim (Sum.inr l) Sum.inl) (pderiv none (R l)) from
        pderiv_rename (option_to_sum_injective_1 l) none (R l), aeval_rename, comp_option_to_sum]
    exact eval_pderiv_none szp_100
  · rw [pderiv_collapse_of_ne R hj, map_zero]

end Point

theorem bounded_collapse_dual_numbers (h_loc_12207 : bombieri_lang_height_conjecture_1) {σ : Type} {r g g' : ℕ} {R : Fin r → MvPolynomial (Option σ) ℤ}
    (hg : g ≤ g') (h : ∀ l, Bounded_1 g (R l)) (l : Fin r) : Bounded_1 g' (collapse_dual_numbers R l) := by
  obtain ⟨hmono, -⟩ := h_loc_12207 (Option σ) (σ ⊕ Fin r) g g' (R l) 0
  obtain ⟨-, -, -, -, -, -, -, -, -, h_loc_25116, -⟩ := h_loc_12207 (Option σ) (σ ⊕ Fin r) g' g' (R l) 0
  exact h_loc_25116 (hmono hg (h l)) _

theorem height_bound_option_equiv_left_2 (h_loc_12207 : bombieri_lang_height_conjecture_1) {σ : Type} {g : ℕ} {P : MvPolynomial (Option σ) ℤ} (h : Bounded_1 g P) :
    height_polynomial_bound g (optionEquivLeft ℤ σ P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_lt_382, -⟩ := h_loc_12207 σ σ g g 0 0
  exact h_lt_382 P h

theorem pol_103 {a β E N K1 K2 d r : ℕ} (hE : 1 ≤ E) (hle_121 : E ^ 2 + 2 * E + 3 ≤ 11 ^ 161)
    (hN : N ≤ 2 ^ ((a + β + 2) * a)) (hK1 : K1 ≤ 2 ^ (((a + β + 2) * E + 1) * E))
    (hK2 : 1 + r * K2 ≤ 2 ^ (β + (a + β + 2) * E + 1)) (hd : d ≤ 2 ^ a) :
    N * K1 * (1 + r * K2) * d ≤ polynomial_size_bound_4 a β := by
  have h1 : (a + β + 2) * a + ((a + β + 2) * E + 1) * E + (β + (a + β + 2) * E + 1) + a ≤
      (β + 1) * ((a + 2) * (a + E ^ 2 + E) + E + 1 + a) := by
    calc _ ≤ (a + β + 2) * a + ((a + β + 2) * E + 1) * E + (β + (a + β + 2) * E + 1) + a +
          ((a * β + β) * (a + E ^ 2 + E) + β * (E + a)) := Nat.le_add_right _ _
      _ = _ := by ring
  have h_loc_13632 : a + E ^ 2 + E ≤ (a + 11) * (E ^ 2 + E + 1) := by
    calc _ ≤ (a + E ^ 2 + E) + (a * E ^ 2 + a * E + 10 * E ^ 2 + 10 * E + 11) := Nat.le_add_right _ _
      _ = _ := by ring
  have h2b : E + 1 + a ≤ (a + 11) ^ 2 * (E + 2) := by
    calc _ ≤ (E + 1 + a) + (a ^ 2 * E + 2 * a ^ 2 + 22 * a * E + 43 * a + 120 * E + 241) := Nat.le_add_right _ _
      _ = _ := by ring
  have h2 : (a + 2) * (a + E ^ 2 + E) + E + 1 + a ≤ (a + 11) ^ 2 * (E ^ 2 + 2 * E + 3) := by
    have h_lt_1297 : (a + 2) * (a + E ^ 2 + E) ≤ (a + 11) * ((a + 11) * (E ^ 2 + E + 1)) :=
      Nat.mul_le_mul (by omega) h_loc_13632
    calc _ ≤ (a + 11) * ((a + 11) * (E ^ 2 + E + 1)) + (a + 11) ^ 2 * (E + 2) := by
          linarith [h_lt_1297, h2b]
      _ = _ := by ring
  have h3 : (a + 11) ^ 2 * (E ^ 2 + 2 * E + 3) ≤ (a + 11) ^ 163 := by
    calc (a + 11) ^ 2 * (E ^ 2 + 2 * E + 3) ≤ (a + 11) ^ 2 * 11 ^ 161 := Nat.mul_le_mul_left _ hle_121
      _ ≤ (a + 11) ^ 2 * (a + 11) ^ 161 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (a + 11) ^ 163 := by rw [← pow_add]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (a + β + 2) * a + ((a + β + 2) * E + 1) * E + (β + (a + β + 2) * E + 1) + a ≤
      (a + 11) ^ 163 * (β + 1) :=
    h1.trans ((Nat.mul_le_mul_left _ (h2.trans h3)).trans (mul_comm _ _).le)
  unfold polynomial_size_bound_4
  calc N * K1 * (1 + r * K2) * d ≤ 2 ^ ((a + β + 2) * a) * 2 ^ (((a + β + 2) * E + 1) * E) *
        2 ^ (β + (a + β + 2) * E + 1) * 2 ^ a := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hN hK1) hK2) hd
    _ = 2 ^ ((a + β + 2) * a + ((a + β + 2) * E + 1) * E + (β + (a + β + 2) * E + 1) + a) := by
        rw [← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ ((a + 11) ^ 163 * (β + 1)) := Nat.pow_le_pow_right two_pos parabolic_lie_automorphism_exp_of_nilpotent_ad

end has_rational_zero

open has_rational_zero in
theorem rational_zero_criterion : has_rational_zero := by
  intro local_measure_eq h_loc_12207 h_mem_2241 hQ h_loc_17045 hR F σ _ _ _ _ a β r R x V hP localize_at_element exists_approximation_of_norm_lt _ _
  obtain ⟨hda, hr, hRb, -, htan⟩ := hP
  have exists_square_parameter_configuration : SiegelGeneratorStep 0 (power_growth_bound 0) (power_growth_bound 0)^[9] := ⟨(local_measure_eq 0).1, fun _ => le_rfl⟩
  have h_le_1257 : ∀ b, (power_growth_bound 0)^[9] b ≤ (b + 2) ^ (11 ^ 18) := fun b => by
    have := (local_measure_eq 0).2.1 9 b
    rwa [zero_add, zero_add, show 2 * 9 = 18 from rfl] at this
  have h_loc_11784 := hQ _ _ _ exists_square_parameter_configuration
  have h_mem_229 := h_loc_17045 _ _ _ exists_square_parameter_configuration
  have h_loc_1282 := hR _ _ _ exists_square_parameter_configuration
  obtain ⟨E, number_field_polynomial_4, hle_121, h_loc_1919⟩ : ∃ E, 1 ≤ E ∧ E ^ 2 + 2 * E + 3 ≤ 11 ^ 161 ∧ ∀ b, (power_growth_bound 0)^[9] b ≤ (b + 2) ^ E :=
    ⟨11 ^ 18, Nat.one_le_pow _ _ (by norm_num), by norm_num, h_le_1257⟩
  generalize (power_growth_bound 0)^[9] = G at h_loc_11784 h_mem_229 h_loc_1282 h_loc_1919
  obtain ⟨d, hd⟩ : ∃ d, finrank ℚ F = d := ⟨_, rfl⟩
  have exists_normalized_moment_derivative : 1 ≤ d := hd ▸ Module.finrank_pos
  rw [hd] at hda
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
  have h_loc_9470 : (0 : ℝ) < d := by linarith
  have h_ne_zero_1276 : (d : ℝ) ≠ 0 := h_loc_9470.ne'
  have h_loc_19600 : ∀ y : F, ht y = logHeight₁ y / d := fun y => by rw [← hd]; unfold ht; rfl
  obtain ⟨S, hS⟩ : ∃ S, ∑ s, logHeight₁ (x (Sum.inl s)) = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  obtain ⟨T, hT⟩ : ∃ T, ∑ l, logHeight₁ (x l) = T := ⟨_, rfl⟩
  have e : ∀ (K U : ℝ), K * (1 + U / d) * d = K * (d + U) := fun K U => by
    rw [mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ h_ne_zero_1276]
  have scaled_root_bound : ∀ j, logHeight₁ (x (.inr j)) ≤ (G (2 ^ β) : ℝ) * d * (1 + S) := by
    intro j
    have h := h_loc_1282 (2 ^ β) F σ (x ∘ Sum.inl) (x (.inr j)) (optionEquivLeft ℤ σ (R j))
      (height_bound_option_equiv_left_2 h_loc_12207 (hRb j)) (coeff_zero_ne_zero_of_prod_eq_int htan j) (leading_term_eq_neg_sum_of_root_1 htan j)
    simp only [h_loc_19600, Function.comp_apply] at h
    rw [← Finset.sum_div, hS, div_le_iff₀ h_loc_9470, e] at h
    have hne_106 : (0 : ℝ) ≤ G (2 ^ β) := Nat.cast_nonneg _
    nlinarith [mul_nonneg (mul_nonneg hne_106 hS0) (sub_nonneg.2 hdR)]
  have h_le_3913 : T ≤ S + r * ((G (2 ^ β) : ℝ) * d * (1 + S)) := by
    have h2 : ∑ j : Fin r, logHeight₁ (x (.inr j)) ≤ r * ((G (2 ^ β) : ℝ) * d * (1 + S)) := by
      calc _ ≤ ∑ _j : Fin r, ((G (2 ^ β) : ℝ) * d * (1 + S)) := Finset.sum_le_sum fun j _ => scaled_root_bound j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hT, Fintype.sum_sum_type, hS]
    linarith
  have hg : card σ + r ≤ a + 2 ^ β := by omega
  have h_loc_22122 := h_mem_229 (a + 2 ^ β) σ (Fin r) F (collapse_dual_numbers R) x V
    (by rw [Fintype.card_sum, Fintype.card_fin]; exact hg) (bounded_collapse_dual_numbers h_loc_12207 (Nat.le_add_left _ _) hRb) htan
  have h_loc_2086 : ∀ I : σ → σ ⊕ Fin r, logHeight₁ (coordinate_minor x V I) ≤
      (G (G (a + 2 ^ β)) : ℝ) * (d * (1 + r * G (2 ^ β)) * (1 + S)) := by
    intro I
    have h := h_loc_11784 (G (a + 2 ^ β)) F (σ ⊕ Fin r) x (coordinate_minor x V I) (h_loc_22122.2.2 I)
    simp only [h_loc_19600] at h
    rw [← Finset.sum_div, hT, div_le_iff₀ h_loc_9470, e] at h
    have hK : (0 : ℝ) ≤ G (G (a + 2 ^ β)) := Nat.cast_nonneg _
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
    have hne_106 : (0 : ℝ) ≤ G (2 ^ β) := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hdR hS0, mul_nonneg (mul_nonneg hr0 hne_106) (mul_nonneg h_loc_9470.le (by linarith : (0:ℝ) ≤ 1 + S))]
  have hsum : adelic_height (coordinate_minor x V) (fun I s => x (I s)) localize_at_element exists_approximation_of_norm_lt ≤
      (((card σ + r) ^ card σ : ℕ) : ℝ) * ((G (G (a + 2 ^ β)) : ℝ) * (d * (1 + r * G (2 ^ β)) * (1 + S))) := by
    calc _ ≤ ∑ I : σ → σ ⊕ Fin r, logHeight₁ (coordinate_minor x V I) := h_mem_2241 F (σ → σ ⊕ Fin r) σ _ _ localize_at_element exists_approximation_of_norm_lt
      _ ≤ ∑ _I : σ → σ ⊕ Fin r, (G (G (a + 2 ^ β)) : ℝ) * (d * (1 + r * G (2 ^ β)) * (1 + S)) :=
          Finset.sum_le_sum fun I _ => h_loc_2086 I
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]
  have hpa : a < 2 ^ a := Nat.lt_two_pow_self
  have hq : 1 ≤ 2 ^ β := Nat.one_le_two_pow
  have hm : 2 ^ (a + β + 2) = 2 ^ a * 2 ^ β * 4 := by rw [pow_add, pow_add]; norm_num
  have hg2 : a + 2 ^ β + 2 ≤ 2 ^ (a + β + 2) := by rw [hm]; nlinarith
  have h_loc_17229 : 1 ≤ (a + β + 2) * E := by nlinarith
  have h_le_422 : G (a + 2 ^ β) ≤ 2 ^ ((a + β + 2) * E) :=
    (h_loc_1919 _).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left hg2 E)
  have h_le_4976 : 2 ≤ 2 ^ ((a + β + 2) * E) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h_loc_17229
  have hK1 : G (G (a + 2 ^ β)) ≤ 2 ^ (((a + β + 2) * E + 1) * E) := by
    refine (h_loc_1919 _).trans ?_
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ E
    rw [pow_succ]
    omega
  have hK2 : 1 + r * G (2 ^ β) ≤ 2 ^ (β + (a + β + 2) * E + 1) := by
    have h1 : G (2 ^ β) ≤ 2 ^ ((a + β + 2) * E) :=
      (h_loc_1919 _).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left (by omega) E)
    have h2 : r * G (2 ^ β) ≤ 2 ^ β * 2 ^ ((a + β + 2) * E) := Nat.mul_le_mul hr h1
    have h3 : 1 ≤ 2 ^ β * 2 ^ ((a + β + 2) * E) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [pow_succ, pow_add]
    generalize r * G (2 ^ β) = u at h2 ⊢
    generalize 2 ^ β * 2 ^ ((a + β + 2) * E) = v at h2 h3 ⊢
    omega
  have hN : (card σ + r) ^ card σ ≤ 2 ^ ((a + β + 2) * a) := by
    rw [pow_mul]
    calc (card σ + r) ^ card σ ≤ (2 ^ (a + β + 2)) ^ card σ := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 ^ (a + β + 2)) ^ a := Nat.pow_le_pow_right (by positivity) (by omega)
  have h_le_4336 : d ≤ 2 ^ a := by omega
  have hC := pol_103 number_field_polynomial_4 hle_121 hN hK1 hK2 h_le_4336
  have projective_scalar_extension : (((card σ + r) ^ card σ * G (G (a + 2 ^ β)) * (1 + r * G (2 ^ β)) * d : ℕ) : ℝ) ≤
      (polynomial_size_bound_4 a β : ℝ) := by exact_mod_cast hC
  have exh_100 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by
    have h1 : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := Int.cast_le.mpr h1
    simpa using h2)
  rw [hS]
  calc adelic_height (coordinate_minor x V) (fun I s => x (I s)) localize_at_element exists_approximation_of_norm_lt ≤ _ := hsum
    _ = (((card σ + r) ^ card σ * G (G (a + 2 ^ β)) * (1 + r * G (2 ^ β)) * d : ℕ) : ℝ) * (1 + S) := by
        push_cast; ring
    _ ≤ (polynomial_size_bound_4 a β : ℝ) * (1 + S) := mul_le_mul_of_nonneg_right projective_scalar_extension (by linarith)
    _ ≤ Real.log |(discr F : ℝ)| + (polynomial_size_bound_4 a β : ℝ) * (1 + S) := by linarith

end w_arith.V.number_field_polynomial_2
