import P.ExistsGluedResidueData_M36312

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module

section CommonModulusApproximation_1
variable (F : Type) [Field F] [NumberField F]

private lemma one_le_abs_discr_1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma log_discriminant_nonneg_3 : 0 ≤ log_discriminant F :=
  div_nonneg (Real.log_nonneg (one_le_abs_discr_1 F)) (Nat.cast_nonneg _)

private lemma exp_matrix_height_constant :
    Real.exp (matrix_height_constant F) = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * log_discriminant F) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  unfold matrix_height_constant degree_exponential_bound
  rw [Real.exp_add, Real.exp_log (by positivity),
    show 2 * log_discriminant F = log_discriminant F + log_discriminant F by ring, Real.exp_add]
  ring

private lemma one_le_matrix_height_constant : 1 ≤ matrix_height_constant F := by
  have hd : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast.mpr finrank_pos)
  have he : 1 ≤ Real.exp (2 * log_discriminant F) :=
    Real.one_le_exp (by linarith [log_discriminant_nonneg_3 F])
  have abv_100 : (6 : ℝ) ≤ Real.exp (matrix_height_constant F) := by
    rw [exp_matrix_height_constant]
    nlinarith
  by_contra h
  have := Real.exp_lt_exp.mpr (lt_of_not_ge h)
  linarith [Real.exp_one_lt_d9]

private lemma two_le_indicator_decomposition : 2 ≤ inp_100 F := by
  unfold inp_100; omega

private lemma house_coe_zero : house ((0 : 𝓞 F) : F) = 0 := by
  simp [house]

end CommonModulusApproximation_1

section Bounds

private lemma cubic_rank_le_pow {m n r g : ℕ} (hm : m + 1 ≤ n) (hr : r ≤ 9 * g) (hg : 2 ≤ g) :
    30 * (m + 1) ^ 3 * (r + g) ≤ (100 * n * g) ^ (n + 3) := by
  have h1 : (m + 1) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hm 3
  have h5 : g ≤ g ^ 3 := Nat.le_self_pow (by norm_num) g
  have hpos : 1 ≤ 100 * n * g := by nlinarith
  calc 30 * (m + 1) ^ 3 * (r + g) ≤ 30 * n ^ 3 * (10 * g) := by gcongr; omega
    _ = 300 * (n ^ 3 * g) := by ring
    _ ≤ 1000000 * (n ^ 3 * g ^ 3) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left _ h5)
    _ = (100 * n * g) ^ 3 := by ring
    _ ≤ (100 * n * g) ^ (n + 3) := Nat.pow_le_pow_right hpos (by omega)

private lemma cubic_genus_bound {m n : ℕ} {g X : ℝ} (hm : m + 1 ≤ n) (hX : 0 ≤ X) :
    200 * ((m + 1 : ℕ) : ℝ) ^ 3 * (2 * 10 ^ 6 * g ^ 2 * X) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h1 : ((m + 1 : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm) 3).trans
      (pow_le_pow_right₀ hn' (by norm_num))
  have hY : 0 ≤ g ^ 2 * X := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hY
  have h3 : 0 ≤ (n : ℝ) ^ 6 * (g ^ 2 * X) := by positivity
  nlinarith

private lemma scaled_product_genus_bound {ℓ r : ℝ} {n : ℕ} {g X : ℝ} (hn : 1 ≤ n) (hX : 0 ≤ X)
    (h : ℓ * r ≤ 2 * 10 ^ 6 * g ^ 2 * X) :
    ℓ * (r * (4 * n)) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ≤ (n : ℝ) ^ 6 := le_self_pow₀ hn' (by norm_num)
  have hY : 0 ≤ g ^ 2 * X := by positivity
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 4 * n)
  have h3 := mul_le_mul_of_nonneg_right h1 hY
  have h4 : 0 ≤ (n : ℝ) ^ 6 * (g ^ 2 * X) := by positivity
  nlinarith

end Bounds

section Lifts
variable {F : Type} [Field F] [NumberField F]

private lemma polynomial_growth_mono {r k k' : ℕ} {ℓ B B' : ℝ} {P : MvPolynomial (Fin r) ℤ} (hk : k ≤ k')
    (hB : B ≤ B') (h : integral_polynomial_growth_condition ℓ k P B) : integral_polynomial_growth_condition ℓ k' P B' :=
  ⟨fun i => (h.1 i).trans hk, fun μ => (h.2 μ).trans hB⟩

private lemma house_bound_of_constant_congruence {r m : ℕ} (ℓ : ℝ) (x : 𝓞 F) {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : polynomial_congruence m η (MvPolynomial.C x)) : integral_mv_polynomial_scale_bound ℓ m η (house (x : F)) := by
  intro μ hμ
  rw [h μ hμ, MvPolynomial.coeff_C]
  split_ifs with h0
  · subst h0
    simp
  · rw [house_coe_zero, zero_mul]
    exact house_nonneg _

private lemma aeval_surjective_of_generators (hN : number_field_polynomial_height_condition_5) {r : ℕ} {s : Fin r → 𝓞 F} {ℓ Λ : ℝ}
    (hP : BoundedIntegralFrame s ℓ Λ) :
    Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => MvPolynomial.aeval s P) := by
  intro x
  obtain ⟨c, hc, -⟩ := hP.presentation_relation.lift x
  obtain ⟨P, -, hPc⟩ := (hN F r 0 0 0 s ℓ (∑ J, |(c J : ℝ)| * Real.exp (ℓ * J.card)) 0
    hP.norm_embedding_le_mul_height_of_ne_zero).2.2 c fun J =>
      Finset.single_le_sum (f := fun J => |(c J : ℝ)| * Real.exp (ℓ * J.card))
        (fun J _ => by positivity) (Finset.mem_univ J)
  exact ⟨P, hPc.trans hc⟩

end Lifts

theorem number_field_polynomial_hypothesis_valid : glued_residue_number_field_polynomial_hypothesis := by
  unfold glued_residue_number_field_polynomial_hypothesis arithmetic_matrix_condition_4
  intro h_loc_22160 h_loc_23042 h_arg_8552 h_loc_23857 F _ _ n K hn
  have h0 : house (((0 : 𝓞 F) : 𝓞 F) : F) ≤ Real.exp (3 * matrix_height_constant F) := by
    rw [house_coe_zero]
    exact (Real.exp_pos _).le
  obtain ⟨r, s, i₁, i₂, v, ℓ, hr, -, -, hoff, hP⟩ := h_loc_22160 F K 0 h0
  have hg := two_le_indicator_decomposition F
  have hX : 0 ≤ matrix_height_constant F + Real.log ((K : ℝ) + 1) := by
    have := one_le_matrix_height_constant F
    have : 0 ≤ Real.log ((K : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
    linarith
  have hsurj := aeval_surjective_of_generators h_loc_23042 hP
  refine ⟨⟨r * (4 * n), ?_, fun j => s (finProdFinEquiv.symm j).1, ℓ, fun j => hP.norm_embedding_le_mul_height_of_ne_zero _, ?_,
    fun j u hu => hoff _ u hu, fun m hm => Classical.choice ?_⟩⟩
  · calc r * (4 * n) ≤ 9 * inp_100 F * (4 * n) := Nat.mul_le_mul_right _ hr
      _ ≤ 40 * n * inp_100 F := by nlinarith
  · refine ⟨hP.size.1, ?_⟩
    unfold number_field_scale
    push_cast
    exact scaled_product_genus_bound hn hX hP.size.2.1
  · have hm' : m + 1 ≤ n := hm
    refine h_loc_23857 F r (m + 1) (4 * n) s ℓ _ _ (Nat.succ_pos m) (by omega) fun x hx => ?_
    obtain ⟨P, hPx⟩ := hx r s hsurj
    have blo_104 : polynomial_congruence (m + 1) (taylor_hom_subst s P) (MvPolynomial.C x) := hPx
    obtain ⟨P', h_loc_24639, h_le_1876⟩ :=
      h_arg_8552 F r (m + 1) s ℓ _ (house (x : F)) hP (house_nonneg _) P (house_bound_of_constant_congruence ℓ x blo_104)
    refine ⟨P', fun μ hμ => (h_loc_24639 μ hμ).trans (blo_104 μ hμ), polynomial_growth_mono (by omega) ?_ h_le_1876⟩
    have hT : 30 * ((m + 1 : ℕ) : ℝ) ^ 3 * ((r : ℝ) + inp_100 F) ≤ number_field_constant_1 F n := by
      unfold number_field_constant_1
      exact_mod_cast cubic_rank_le_pow hm' hr hg
    have hH : 200 * ((m + 1 : ℕ) : ℝ) ^ 3 *
        (2 * 10 ^ 6 * (inp_100 F : ℝ) ^ 2 * (matrix_height_constant F + Real.log ((K : ℝ) + 1))) ≤
          number_field_scale F n K := by
      unfold number_field_scale
      exact cubic_genus_bound hm' hX
    exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hT) (house_nonneg _))
      (Real.exp_le_exp.mpr hH)

end w_arith.AllDegreesForm_1
