import P.BinaryFormShearLaws_M99866
import P.Bounded_M85888
import P.PadicInvNormLeOfDvd_M01568

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial

namespace binary_form_shear_laws

variable {R : Type} [CommRing R]

lemma polynomial_specialization_variable_zero (j : R) : finite_polynomial_system_estimate j (X 0) = X 0 - C j * X 1 := by
  simp [finite_polynomial_system_estimate]

lemma shear_second_var (j : R) : finite_polynomial_system_estimate j (X 1) = X 1 := by
  simp [finite_polynomial_system_estimate]

lemma polynomial_estimate_constant (j a : R) : finite_polynomial_system_estimate j (C a) = C a := by
  simp [finite_polynomial_system_estimate, algebraMap_eq]

lemma shear_add (j : R) (p q : MvPolynomial (Fin 2) R) : finite_polynomial_system_estimate j (p + q) =
    finite_polynomial_system_estimate j p + finite_polynomial_system_estimate j q := by
  simp [finite_polynomial_system_estimate]

lemma polynomial_estimate_mul (j : R) (p q : MvPolynomial (Fin 2) R) : finite_polynomial_system_estimate j (p * q) =
    finite_polynomial_system_estimate j p * finite_polynomial_system_estimate j q := by
  simp [finite_polynomial_system_estimate]

lemma aeval_ternary_specialization (v : Fin 2 → R) (g : Fin 2 → MvPolynomial (Fin 2) R) (φ : MvPolynomial (Fin 2) R) :
    eval v (aeval g φ) = eval (fun i => eval v (g i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

lemma eval_shear_translate (j : R) (G : MvPolynomial (Fin 2) R) (x y : R) :
    eval_bivariate (finite_polynomial_system_estimate j G) (x + j * y) y = eval_bivariate G x y := by
  unfold eval_bivariate finite_polynomial_system_estimate
  rw [aeval_ternary_specialization]
  congr 2
  funext i
  fin_cases i <;> simp

lemma eval_translated_bivariate (j : R) (G : MvPolynomial (Fin 2) R) :
    eval_bivariate (finite_polynomial_system_estimate j G) 0 1 = eval_bivariate G (-j) 1 := by
  have h := eval_shear_translate j G (-j) 1
  simpa using h

lemma homogeneous_coordinate_transform_1 (j : R) (G : MvPolynomial (Fin 2) R) (q : ℕ) (hG : G.IsHomogeneous q) :
    (finite_polynomial_system_estimate j G).IsHomogeneous q := by
  have h := hG.aeval (![X 0 - C j * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1)
      (fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).sub ((isHomogeneous_C_mul_X j 1))
    · simpa using isHomogeneous_X R 1)
  rw [one_mul] at h
  unfold finite_polynomial_system_estimate
  exact h

lemma map_coordinate_reindex {S : Type} [CommRing S] (f : R →+* S) (j : R) (G : MvPolynomial (Fin 2) R) :
    map f (finite_polynomial_system_estimate j G) = finite_polynomial_system_estimate (f j) (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [polynomial_estimate_constant]
  | add p q hp hq => simp [shear_add, hp, hq]
  | mul_X p n hp =>
    rw [polynomial_estimate_mul, map_mul, hp, map_mul, polynomial_estimate_mul, map_X]
    fin_cases n <;> simp [polynomial_specialization_variable_zero, shear_second_var]

lemma inverse_translation_first_variable (j : R) : finite_polynomial_system_estimate (-j) (finite_polynomial_system_estimate j (X 0)) = X 0 := by
  rw [polynomial_specialization_variable_zero]
  simp [finite_polynomial_system_estimate, algebraMap_eq]

lemma negative_shift_cancels_shift (j : R) (G : MvPolynomial (Fin 2) R) : finite_polynomial_system_estimate (-j) (finite_polynomial_system_estimate j G) = G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [polynomial_estimate_constant]
  | add p q hp hq => simp [shear_add, hp, hq]
  | mul_X p n hp =>
    rw [polynomial_estimate_mul, polynomial_estimate_mul, hp]
    fin_cases n
    · show p * finite_polynomial_system_estimate (-j) (finite_polynomial_system_estimate j (X 0)) = p * X 0
      rw [inverse_translation_first_variable]
    · simp [shear_second_var]

end binary_form_shear_laws

open binary_form_shear_laws in
theorem ridout_polynomial_bound_1 : w_arith.ridout_form_condition.binary_form_shear_laws := by
  intro R _ j G
  exact ⟨homogeneous_coordinate_transform_1 j G, eval_shear_translate j G, eval_translated_bivariate j G,
    fun S _ f => map_coordinate_reindex f j G, negative_shift_cancels_shift j G⟩

end w_arith.ridout_form_condition

end

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial NumberField Module w_arith.translated_modular_norm w_arith.F
open Ari_102.Pri_101.PrimeSupport_2 (ex)

def bounded_bezout_for_bivariate_specialization : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (B' : ℝ),
  1 ≤ q → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → eval_bivariate G 0 1 ≠ 0 →
      0 ≤ B' →
    (∀ i, lie_hom_of_commutator (G.coeff i) ≤ B') →
    ∃ (h_loc_24364 : 𝓞 F) (u w : Polynomial (𝓞 F)), h_loc_24364 ≠ 0 ∧
      u * bivariate_specialization G + w * Polynomial.derivative (bivariate_specialization G) = Polynomial.C h_loc_24364 ∧
      lie_hom_of_commutator h_loc_24364 ≤ 8 * q ^ 2 * (B' + 1)

def evaluation_of_height_and_degree_bounds : Prop := has_bounded_height_point → specialization_degree_and_separability → bounded_bezout_constant_for_derivative → bounded_bezout_for_bivariate_specialization

end w_arith.ridout_form_condition

end

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial NumberField Module w_arith.translated_modular_norm w_arith.F

namespace log_norm_lower_bound

theorem eval_bivariate_zero_one {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : eval_bivariate G 0 1 = G.coeff (Finsupp.single 1 q) := by
  rw [eval_bivariate, eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro m hm eva_108
    have exists_weighted_homogeneous_monic_relation : m 0 + m 1 = q := by
      have := hG (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply eva_108
      ext j
      fin_cases j <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    simp [notMem_support_iff.mp h]

end log_norm_lower_bound

end w_arith.ridout_form_condition

end

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial

namespace polynomial_estimate_transfer_1

theorem polynomial_estimate_mul {R : Type} [CommRing R] (j : R) (a b : MvPolynomial (Fin 2) R) :
    finite_polynomial_system_estimate j (a * b) = finite_polynomial_system_estimate j a * finite_polynomial_system_estimate j b := by
  unfold finite_polynomial_system_estimate
  exact map_mul _ a b

theorem substitution_preserves_dvd {R : Type} [CommRing R] (j : R) {a b : MvPolynomial (Fin 2) R} (h : a ∣ b) :
    finite_polynomial_system_estimate j a ∣ finite_polynomial_system_estimate j b := by
  unfold finite_polynomial_system_estimate
  exact map_dvd _ h

theorem substitution_preserves_units {R : Type} [CommRing R] (j : R) {a : MvPolynomial (Fin 2) R} (h : IsUnit a) :
    IsUnit (finite_polynomial_system_estimate j a) := by
  unfold finite_polynomial_system_estimate
  exact h.map _

end polynomial_estimate_transfer_1

open polynomial_estimate_transfer_1 in
theorem polynomial_estimate_transfer : polynomial_estimate_transfer_1 := by
  intro hA K _ j G hG x hx
  have hinv : finite_polynomial_system_estimate j (finite_polynomial_system_estimate (-j) x) = x := by
    simpa using (hA K (-j) x).2.2.2.2
  have hlo_120 : finite_polynomial_system_estimate (-j) (finite_polynomial_system_estimate j G) = G := (hA K j G).2.2.2.2
  have hd : finite_polynomial_system_estimate (-j) x * finite_polynomial_system_estimate (-j) x ∣ G := by
    rw [← polynomial_estimate_mul, ← hlo_120]
    exact substitution_preserves_dvd (-j) hx
  rw [← hinv]
  exact substitution_preserves_units j (hG _ hd)

end w_arith.ridout_form_condition

end

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial

namespace has_bounded_height_point

theorem bivariate_specialization_eq_sum {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    bivariate_specialization G = ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 1) := by
  rw [bivariate_specialization, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem specialization_coeff_eq_fiber_sum {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (i : ℕ) :
    (bivariate_specialization G).coeff i = ∑ m ∈ G.support, if m 1 = i then G.coeff m else 0 := by
  rw [bivariate_specialization_eq_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h₁ h₂ h₂ <;> first | rfl | (exfalso; omega)

theorem binary_exponent_decomposition {q : ℕ} (m : Fin 2 →₀ ℕ) (h : m 0 + m 1 = q) :
    m = Finsupp.single 0 (q - m 1) + Finsupp.single 1 (m 1) := by
  ext j
  fin_cases j
  · simp; omega
  · simp

theorem bivariate_specialization_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) :
    bivariate_specialization (map f G) = (bivariate_specialization G).map f := by
  rw [bivariate_specialization, bivariate_specialization, aeval_def, aeval_def, eval₂_map, ← Polynomial.coe_mapRingHom,
      hom_eval₂]
  congr 1
  · ext a
    simp
  · funext j
    fin_cases j <;> simp

end has_bounded_height_point

open has_bounded_height_point in
theorem bounded_height_point_exists : has_bounded_height_point := by
  intro R _ q G hG
  refine ⟨fun i => ?_, fun S _ f => bivariate_specialization_map f G⟩
  have exists_weighted_homogeneous_monic_relation : ∀ m ∈ G.support, m 0 + m 1 = q := fun m hm => by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [specialization_coeff_eq_fiber_sum]
  split_ifs with hi
  · have key : ∀ m ∈ G.support, (if m 1 = i then G.coeff m else 0) =
        if Finsupp.single 0 (q - i) + Finsupp.single 1 i = m then G.coeff m else 0 := fun m hm => by
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · rw [binary_exponent_decomposition m (exists_weighted_homogeneous_monic_relation m hm), h]
      · simp [← h]
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
    split_ifs with hmem
    · rfl
    · exact (notMem_support_iff.mp hmem).symm
  · refine Finset.sum_eq_zero fun m hm => ?_
    have := exists_weighted_homogeneous_monic_relation m hm
    simp [show m 1 ≠ i by omega]

end w_arith.ridout_form_condition

end

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial

private lemma eval_swap_eq_specialization {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    aeval ![Polynomial.X, 1] (rename (Equiv.swap (0 : Fin 2) 1) G) = bivariate_specialization G := by
  rw [bivariate_specialization, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

private lemma rename_swap_involutive {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) G) = G := by
  rw [rename_rename]
  have local_valuation_transfer_of_variable_family : ⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = id := by
    funext i
    simp
  rw [local_valuation_transfer_of_variable_family, rename_id_apply]

private lemma homogenize_specialization_eq_swap {K : Type} [Field K] {q : ℕ} {G : MvPolynomial (Fin 2) K}
    (hG : G.IsHomogeneous q) :
    (bivariate_specialization G).homogenize q = rename (Equiv.swap (0 : Fin 2) 1) G :=
  Polynomial.homogenize_eq_of_isHomogeneous (hG.rename_isHomogeneous) (eval_swap_eq_specialization G)

private lemma eval_homogenize_at_infinity {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    eval ![1, 0] (p.homogenize n) = p.coeff n := by
  rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (n, 0)]
  · simp [eval_monomial, Finsupp.prod_fintype]
  · rintro ⟨k, l⟩ exists_compatible_local_transform eva_108
    have hl : l ≠ 0 := by
      rintro rfl
      simp_all
    simp [eval_monomial, Finsupp.prod_fintype, hl]
  · simp

theorem number_field_height_condition_holds_3 : specialization_degree_and_separability := by
  intro K _ _ q G hG hsq hei_103
  have hH := homogenize_specialization_eq_swap hG
  have hc : (bivariate_specialization G).coeff q ≠ 0 := by
    rw [← eval_homogenize_at_infinity, hH]
    rw [eval_bivariate, ← rename_swap_involutive G, eval_rename] at hei_103
    convert hei_103 using 3
    funext i
    fin_cases i <;> simp
  have hne_106 : G ≠ 0 := by
    rintro rfl
    simp [eval_bivariate] at hei_103
  have hle : (bivariate_specialization G).natDegree ≤ q := by
    have h := aeval_natDegree_le (n := 1) G (hG.totalDegree hne_106).le ![1, Polynomial.X]
      (fun i => by fin_cases i <;> simp)
    simpa [bivariate_specialization] using h
  have exists_weighted_homogeneous_monic_relation : (bivariate_specialization G).natDegree = q :=
      le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc)
  refine ⟨exists_weighted_homogeneous_monic_relation, ?_⟩
  rw [PerfectField.separable_iff_squarefree]
  rintro p ⟨g, hpg⟩
  have eq_zero_of_rat_mul_integral : bivariate_specialization G ≠ 0 := fun h => hc (by simp [h])
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp_all
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp_all
  have hsum : q = p.natDegree + p.natDegree + g.natDegree := by
    rw [← exists_weighted_homogeneous_monic_relation, hpg, Polynomial.natDegree_mul (mul_ne_zero hp0 hp0) hg0,
        Polynomial.natDegree_mul hp0 hp0]
  have height_bound_prod : G = rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (g.homogenize g.natDegree) := by
    rw [← map_mul, ← map_mul, ← Polynomial.homogenize_mul _ _ le_rfl le_rfl,
      ← Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le le_rfl, ← hsum, ← hpg, hH,
      rename_swap_involutive]
  have hunit := (hsq _ ⟨_, height_bound_prod⟩).map (rename (Equiv.swap (0 : Fin 2) 1))
  rw [rename_swap_involutive] at hunit
  simpa [Polynomial.aeval_homogenize_X_one _ le_rfl] using hunit.map
      (aeval ![Polynomial.X, (1 : Polynomial K)])

end w_arith.ridout_form_condition

end

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial NumberField w_arith.translated_modular_norm w_arith.F

namespace evaluation_of_height_and_degree_bounds

theorem eval_bivariate_map_zero_one {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : eval_bivariate (map f G) 0 1 = f (eval_bivariate G 0 1) := by
  have h : (f ∘ ![(0 : R), 1]) = ![0, 1] := by funext i; fin_cases i <;> simp
  rw [eval_bivariate, eval_bivariate, eval_map, eval, coe_eval₂Hom, eval₂_comp_left, h, RingHom.comp_id]

theorem commutator_map_zero {F : Type} [Field F] [NumberField F] : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
  simp [lie_hom_of_commutator, house]

end evaluation_of_height_and_degree_bounds

open evaluation_of_height_and_degree_bounds in
theorem number_field_polynomial_reduction_of_height_data : evaluation_of_height_and_degree_bounds := by
  intro hAC h_le_13 h_loc_13804 F _ _ q G B' hq hG hsq hei_103 hB' h_loc_16179
  obtain ⟨h_arg_3677, h_arg_9348⟩ := hAC (𝓞 F) q G hG
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have h_ne_zero_1021 : eval_bivariate (map (algebraMap (𝓞 F) F) G) 0 1 ≠ 0 := by
    rw [eval_bivariate_map_zero_one]
    exact fun h => hei_103 (hinj (h.trans (map_zero _).symm))
  obtain ⟨exists_weighted_homogeneous_monic_relation, hsep⟩ := h_le_13 F q _ (hG.map _) hsq h_ne_zero_1021
  rw [h_arg_9348] at exists_weighted_homogeneous_monic_relation hsep
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at exists_weighted_homogeneous_monic_relation
  refine h_loc_13804 F q (bivariate_specialization G) B' hq exists_weighted_homogeneous_monic_relation hsep hB' fun i => ?_
  rw [h_arg_3677 i]
  split_ifs
  · exact h_loc_16179 _
  · rw [commutator_map_zero]; exact hB'

end w_arith.ridout_form_condition

end

noncomputable section
namespace w_arith.ridout_form_condition
open NumberField Module w_arith.translated_modular_norm w_arith.F

namespace polynomial_estimate_reduction

variable {F : Type} [Field F] [NumberField F]

theorem sum_log_places_eq_log_norm (y : 𝓞 F) (hy : y ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F)) = log_residue_norm y := by
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have h1 := InfinitePlace.prod_eq_abs_norm (y : F)
  have h2 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : F) := Algebra.coe_norm_int y
  rw [← h2] at h1
  push_cast at h1
  unfold log_residue_norm
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hy').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

omit [NumberField F] in
theorem log_add_log_max_div (w : InfinitePlace F) (x y : F) (hy : y ≠ 0) :
    Real.log (w y) + Real.log (max 1 (w (x / y))) = Real.log (max (w x) (w y)) := by
  have hwy : 0 < w y := InfinitePlace.pos_iff.2 hy
  rw [← Real.log_mul hwy.ne' (lt_of_lt_of_le one_pos (le_max_left _ _)).ne', map_div₀,
    mul_max_of_nonneg _ _ hwy.le, mul_one, mul_div_cancel₀ _ hwy.ne', max_comm]

end polynomial_estimate_reduction

open polynomial_estimate_reduction in
theorem reduce_polynomial_estimate : polynomial_estimate_reduction := by
  intro h_loc_9366 F _ _ x y hy
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  rw [h_loc_9366 F x y hy, ← sum_log_places_eq_log_norm y hy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_add, log_add_log_max_div w _ _ hy']

end w_arith.ridout_form_condition

end
