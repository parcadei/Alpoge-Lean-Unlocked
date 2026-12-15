import P.BinaryFormShearLaws_M99866

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial NumberField w_arith.translated_modular_norm

namespace polynomial_height_condition_2
variable {F : Type} [Field F]

theorem coe_eval_bivariate (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F) :
    ((eval_bivariate G x y : 𝓞 F) : F) =
      ∑ m ∈ G.support, (G.coeff m : F) * ((x : F) ^ m 0 * (y : F) ^ m 1) := by
  rw [eval_bivariate, eval_eq']
  simp [Fin.prod_univ_two]

theorem binary_support_degree {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {m : Fin 2 →₀ ℕ} (hm : m ∈ G.support) : m 0 + m 1 = q := by
  have h := hG.degree_eq_sum_deg_support hm
  rw [Finset.sum_subset (Finset.subset_univ _)
    (fun i _ hi => Finsupp.notMem_support_iff.mp hi)] at h
  simpa [Fin.sum_univ_two] using h.symm

theorem card_support_le_of_homogeneous {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : G.support.card ≤ q + 1 := by
  have h := Finset.card_le_card_of_injOn (fun m : Fin 2 →₀ ℕ => m 1) (t := Finset.range (q + 1))
    (fun m hm => by
      have := binary_support_degree hG hm
      simp only [Finset.coe_range, Set.mem_Iio]
      omega)
    (fun m hm m' hm' hmm => by
      have h1 := binary_support_degree hG hm
      have h2 := binary_support_degree hG hm'
      simp only at hmm
      ext i
      fin_cases i <;> simp <;> omega)
  simpa using h

variable [NumberField F]

theorem house_le_exp_of_height_bound {c : 𝓞 F} {B : ℝ} (h : lie_hom_of_commutator c ≤ B) : house (c : F) ≤ Real.exp B := by
  rw [lie_hom_of_commutator, Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h
  exact le_trans (le_max_right _ _) h

theorem house_eval_bivariate_le {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (x y : 𝓞 F)
    (hG : G.IsHomogeneous q) (hB : ∀ i, lie_hom_of_commutator (G.coeff i) ≤ B) :
    house ((eval_bivariate G x y : 𝓞 F) : F) ≤
      (q + 1) * (Real.exp B * max 1 (max (house (x : F)) (house (y : F))) ^ q) := by
  set M := max 1 (max (house (x : F)) (house (y : F)))
  have h_loc_19113 : house (x : F) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_mem_436 : house (y : F) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_loc_5629 : ∀ m ∈ G.support,
      house ((G.coeff m : F) * ((x : F) ^ m 0 * (y : F) ^ m 1)) ≤ Real.exp B * M ^ q := by
    intro m hm
    rw [← polynomial_height_condition_2.binary_support_degree hG hm, pow_add]
    refine le_trans (house_mul_le _ _) (mul_le_mul (house_le_exp_of_height_bound (hB m)) ?_
      (house_nonneg _) (Real.exp_pos B).le)
    refine le_trans (house_mul_le _ _) (mul_le_mul ?_ ?_ (house_nonneg _) (by positivity))
    · exact le_trans (house_pow _ _).le (pow_le_pow_left₀ (house_nonneg _) h_loc_19113 _)
    · exact le_trans (house_pow _ _).le (pow_le_pow_left₀ (house_nonneg _) h_mem_436 _)
  rw [coe_eval_bivariate]
  refine le_trans (house_sum_le_sum_house _ _) (le_trans (Finset.sum_le_card_nsmul _ _ _ h_loc_5629) ?_)
  rw [nsmul_eq_mul]
  gcongr
  exact_mod_cast card_support_le_of_homogeneous hG

theorem log_max_add_le (x y : 𝓞 F) :
    Real.log (max 1 (max (house (x : F)) (house (y : F)))) ≤ max (lie_hom_of_commutator x) (lie_hom_of_commutator y) := by
  rcases le_total (house (x : F)) (house (y : F)) with h | h
  · rw [max_eq_right h]
    exact le_max_right _ _
  · rw [max_eq_left h]
    exact le_max_left _ _

end polynomial_height_condition_2

open polynomial_height_condition_2 in
theorem polynomial_height_condition_verified : polynomial_height_condition_2 := by
  intro F _ _ q G B x y hG hB0 hB
  set M := max 1 (max (house (x : F)) (house (y : F)))
  have hM : 1 ≤ M := le_max_left _ _
  have hq : (1 : ℝ) ≤ q + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have h_loc_15676 : 1 ≤ (q + 1) * (Real.exp B * M ^ q) :=
    one_le_mul_of_one_le_of_one_le hq
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB0) (one_le_pow₀ hM))
  have hle : max 1 (house ((eval_bivariate G x y : 𝓞 F) : F)) ≤ (q + 1) * (Real.exp B * M ^ q) :=
    max_le h_loc_15676 (house_eval_bivariate_le x y hG hB)
  have exh_100 := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow] at exh_100
  have h_loc_19743 : (q : ℝ) * Real.log M ≤ q * max (lie_hom_of_commutator x) (lie_hom_of_commutator y) :=
    mul_le_mul_of_nonneg_left (log_max_add_le x y) (Nat.cast_nonneg q)
  have wed_100 : lie_hom_of_commutator (eval_bivariate G x y) = Real.log (max 1 (house ((eval_bivariate G x y : 𝓞 F) : F))) := rfl
  linarith
end w_arith.ridout_form_condition
