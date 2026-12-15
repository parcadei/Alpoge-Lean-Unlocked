module
public import P.ExistsGeometricBoundOfGenerators_M09459
public import P.EffectiveFormBoundMono_M06258
public import P.QuotOfSizeMono_M92642
public import P.RationalPlaceNormPos_M77571

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.is_arithmetic_degree_bound
open MvPolynomial NumberField AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open w_arith.V.weighted_order_bound (rational_place_norm)
open Fintype (card)
open w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.is_arithmetic_degree_bound.homogeneous_separator_condition w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.is_arithmetic_degree_bound.NumberFieldPolynomials_3

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}

theorem pow_le_monotone_majorant {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : (a + b + 2) ^ 100 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold power_growth_bound
  refine Nat.pow_le_pow_right (by omega) ?_
  calc 100 = 10 ^ 2 := by norm_num
    _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2

theorem add_two_le_majorant_1 {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 := pow_le_monotone_majorant hG b
  have h2 : a + b + 2 ≤ (a + b + 2) ^ 100 := Nat.le_self_pow (by norm_num) _
  omega

theorem thousand_le_majorant {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : 1000 ≤ G b := by
  have h1 := pow_le_monotone_majorant hG b
  have h2 : 2 ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100
  have h3 : 1000 ≤ 2 ^ 100 := by norm_num
  omega

theorem le_iterate_of_growth {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) : ∀ (k b : ℕ), b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply]
    exact (show b ≤ G b by have := add_two_le_majorant_1 hG b; omega).trans (le_iterate_of_growth hG k (G b))

theorem iterate_le_generator_step {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') {i : ℕ} (hi : i ≤ 9) (b : ℕ) :
    G^[i] b ≤ G' b := by
  have e : G^[9] b = G^[i] (G^[9 - i] b) := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  calc G^[i] b ≤ G^[i] (G^[9 - i] b) := (h.1.1.iterate i) (le_iterate_of_growth h.1 _ _)
    _ = G^[9] b := e.symm
    _ ≤ G' b := h.2 b

theorem le_of_siegel_generator_step {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') (b : ℕ) : G b ≤ G' b :=
  iterate_le_generator_step h (i := 1) (by norm_num) b

theorem pow_le_two_pow_of_log_le (b k : ℕ) : b ^ k ≤ 2 ^ (b * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k

theorem add_four_le_add_two_sq (v : ℕ) : v + 4 ≤ (v + 2) ^ 2 := by nlinarith

theorem add_le_mul_of_two_le {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) : x + y ≤ x * y := by nlinarith

theorem siegel_generator_step_lower_bound {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') (g : ℕ) :
    (a + G (G (G g)) + 4) ^ 8 ≤ G' g := by
  have h3 : a + G (G (G g)) + 4 ≤ (a + G (G (G g)) + 2) ^ 2 := add_four_le_add_two_sq _
  have h1 := pow_le_monotone_majorant h.1 (G (G (G g)))
  have h2 : G (G (G (G g))) ≤ G' g := iterate_le_generator_step h (i := 4) (by norm_num) g
  calc (a + G (G (G g)) + 4) ^ 8 ≤ ((a + G (G (G g)) + 2) ^ 2) ^ 8 := Nat.pow_le_pow_left h3 8
    _ = (a + G (G (G g)) + 2) ^ 16 := by ring
    _ ≤ (a + G (G (G g)) + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ G' g := h1.trans h2

theorem integrality_degree_le_pow (M Q : ℕ) (hQ : M + 4 ≤ Q) :
    IntegralPolynomialCoordinates.integrality_degree_bound_2 M M ≤ 2 ^ (8 * Q ^ 4) := by
  unfold IntegralPolynomialCoordinates.integrality_degree_bound_2
  refine (pow_le_two_pow_of_log_le _ _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have := Nat.pow_le_pow_left (show M + 2 ≤ Q by omega) 3
  calc (M + M + 3) * (4 * (M + 2) ^ 3) ≤ (2 * Q) * (4 * Q ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    _ = 8 * Q ^ 4 := by ring

theorem iterated_coordinate_bound {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') (g : ℕ) :
    IntegralPolynomialCoordinates.iterated_integrality_degree_bound (G (G (G g))) (G (G (G g))) ≤ 2 ^ G' g := by
  set M := G (G (G g)) with h_arg_5284
  set Q := a + M + 4 with h_loc_22225
  have hM : 1000 ≤ M := thousand_le_majorant h.1 _
  have h_le_4308 : Q ^ 8 ≤ G' g := siegel_generator_step_lower_bound h g
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) h_le_4308)
  have bra_100 := integrality_degree_le_pow M Q (by omega)
  have h_le_4883 : 2 ≤ IntegralPolynomialCoordinates.integrality_degree_bound_2 M M := by
    unfold IntegralPolynomialCoordinates.integrality_degree_bound_2
    exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)
  have hq4 : Q ≤ Q ^ 4 := Nat.le_self_pow (by norm_num) Q
  have h_le_6437 : 36 * Q ^ 7 ≤ Q ^ 8 := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have spe_100 : (8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3) ≤ Q ^ 8 :=
    calc (8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3) ≤ (9 * Q ^ 4) * (4 * Q ^ 3) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 36 * Q ^ 7 := by ring
      _ ≤ Q ^ 8 := h_le_6437
  have hbase : IntegralPolynomialCoordinates.integrality_degree_bound_2 M M + (M + 1) + 3 ≤ 2 ^ (8 * Q ^ 4 + (M + 4)) :=
    calc IntegralPolynomialCoordinates.integrality_degree_bound_2 M M + (M + 1) + 3 ≤ IntegralPolynomialCoordinates.integrality_degree_bound_2 M M * (M + 4) := by
          have := add_le_mul_of_two_le h_le_4883 (show 2 ≤ M + 4 by omega)
          omega
      _ ≤ 2 ^ (8 * Q ^ 4) * 2 ^ (M + 4) := Nat.mul_le_mul bra_100 Nat.lt_two_pow_self.le
      _ = 2 ^ (8 * Q ^ 4 + (M + 4)) := (pow_add _ _ _).symm
  have e2 : 4 * (M + 1 + 2) ^ 3 ≤ 4 * Q ^ 3 := by
    have := Nat.pow_le_pow_left (show M + 1 + 2 ≤ Q by omega) 3
    omega
  unfold IntegralPolynomialCoordinates.iterated_integrality_degree_bound
  conv_lhs => unfold IntegralPolynomialCoordinates.integrality_degree_bound_2
  calc (IntegralPolynomialCoordinates.integrality_degree_bound_2 M M + (M + 1) + 3) ^ (4 * (M + 1 + 2) ^ 3)
        ≤ (2 ^ (8 * Q ^ 4 + (M + 4))) ^ (4 * (M + 1 + 2) ^ 3) := Nat.pow_le_pow_left hbase _
    _ ≤ (2 ^ (8 * Q ^ 4 + (M + 4))) ^ (4 * Q ^ 3) := Nat.pow_le_pow_right (by positivity) e2
    _ = 2 ^ ((8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3)) := by rw [← pow_mul]
    _ ≤ 2 ^ (Q ^ 8) := Nat.pow_le_pow_right (by norm_num) spe_100

theorem siegel_generator_growth_bound {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') (g m r s : ℕ) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    G g * (1 + ((IntegralPolynomialCoordinates.integrality_degree_bound_2 (G (G (G g))) (G (G (G g)))) ^ G (G (G g)) + G (G (G g)) +
      (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 *
      IntegralPolynomialCoordinates.integrality_degree_bound_2 (G (G (G g))) (G (G (G g))) ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g := by
  have h_le_422 : G g ≤ G (G (G g)) := le_iterate_of_growth h.1 2 (G g)
  have h_le_6187 : G (G g) ≤ G (G (G g)) := le_iterate_of_growth h.1 1 (G (G g))
  have h_le_4308 := siegel_generator_step_lower_bound h g
  set M := G (G (G g)) with h_arg_5284
  set Q := a + M + 4 with h_loc_22225
  have hM : 1000 ≤ M := thousand_le_majorant h.1 _
  set logarithmic_error_bound_1 := IntegralPolynomialCoordinates.integrality_degree_bound_2 M M with h_arg_10414
  have bra_100 : logarithmic_error_bound_1 ≤ 2 ^ (8 * Q ^ 4) := integrality_degree_le_pow M Q (by omega)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (m + r) ^ s + 1 ≤ Q := by
    have h1 : (m + r) ^ s ≤ (m + r + 1) ^ s := Nat.pow_le_pow_left (by omega) s
    have h2 : (m + r + 1) ^ s ≤ (m + r + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have tangent_size_one_of_height_axioms : 1 ≤ Q := by omega
  have rat_norm_inv_two_le_one : Q ^ 2 ≤ Q ^ 5 := Nat.pow_le_pow_right tangent_size_one_of_height_axioms (by norm_num)
  have hq4 : Q ^ 4 ≤ Q ^ 5 := Nat.pow_le_pow_right tangent_size_one_of_height_axioms (by norm_num)
  have h_le_491 : Q ≤ Q ^ 5 := Nat.le_self_pow (by norm_num) Q
  have h_loc_18155 : 13 ≤ Q ^ 5 := by omega
  have h_le_6437 : 87 * Q ^ 5 ≤ Q ^ 8 := by
    have hc : 87 ≤ Q ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) Q)
    calc 87 * Q ^ 5 ≤ Q ^ 3 * Q ^ 5 := Nat.mul_le_mul_right _ hc
      _ = Q ^ 8 := by ring
  have hA : logarithmic_error_bound_1 ^ M ≤ 2 ^ (8 * Q ^ 5) := by
    calc logarithmic_error_bound_1 ^ M ≤ (2 ^ (8 * Q ^ 4)) ^ M := Nat.pow_le_pow_left bra_100 M
      _ = 2 ^ (8 * Q ^ 4 * M) := by rw [← pow_mul]
      _ ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by
          calc 8 * Q ^ 4 * M ≤ 8 * Q ^ 4 * Q := Nat.mul_le_mul_left _ (by omega)
            _ = 8 * Q ^ 5 := by ring)
  have hB : (G (G g) + 1) ^ ((m + r) ^ s + 1) ≤ 2 ^ (8 * Q ^ 5) := by
    calc (G (G g) + 1) ^ ((m + r) ^ s + 1) ≤ Q ^ ((m + r) ^ s + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ Q ^ Q := Nat.pow_le_pow_right tangent_size_one_of_height_axioms parabolic_lie_automorphism_exp_of_nilpotent_ad
      _ ≤ 2 ^ (Q * Q) := pow_le_two_pow_of_log_le Q Q
      _ ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by rw [← sq]; omega)
  have hC : M + 2 ≤ 2 ^ (8 * Q ^ 5) := by
    have : Q < 2 ^ Q := Nat.lt_two_pow_self
    have : 2 ^ Q ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hN : logarithmic_error_bound_1 ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2 ≤ 2 ^ (8 * Q ^ 5 + 2) := by
    have finite_prime_condition_of_max_valuation_diff : 2 ^ (8 * Q ^ 5 + 2) = 4 * 2 ^ (8 * Q ^ 5) := by
      rw [pow_add, mul_comm, show (2 : ℕ) ^ 2 = 4 by norm_num]
    omega
  have abv_100 : (logarithmic_error_bound_1 ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 ≤ 2 ^ ((8 * Q ^ 5 + 2) * 6) :=
    (Nat.pow_le_pow_left hN 6).trans_eq (by rw [← pow_mul])
  have h3 : logarithmic_error_bound_1 ^ 3 ≤ 2 ^ (8 * Q ^ 4 * 3) := (Nat.pow_le_pow_left bra_100 3).trans_eq (by rw [← pow_mul])
  have hsq : 1 + G g ^ 2 ≤ 2 ^ (Q ^ 2) := by
    have : G g ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : Q ^ 2 < 2 ^ (Q ^ 2) := Nat.lt_two_pow_self
    omega
  set E := (8 * Q ^ 5 + 2) * 6 + 8 * Q ^ 4 * 3 + Q ^ 2 with h_loc_18443
  have hP : (logarithmic_error_bound_1 ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 * logarithmic_error_bound_1 ^ 3 * (1 + G g ^ 2) ≤ 2 ^ E := by
    calc _ ≤ 2 ^ ((8 * Q ^ 5 + 2) * 6) * 2 ^ (8 * Q ^ 4 * 3) * 2 ^ (Q ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul abv_100 h3) hsq
      _ = 2 ^ E := by rw [h_loc_18443, pow_add, pow_add]
  have h1P : 1 + (logarithmic_error_bound_1 ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 * logarithmic_error_bound_1 ^ 3 * (1 + G g ^ 2) ≤
      2 ^ (E + 1) := by
    have : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    have e2 : 2 ^ (E + 1) = 2 * 2 ^ E := by rw [pow_succ, mul_comm]
    omega
  have h_loc_5163 : G g ≤ 2 ^ Q := by
    have : Q < 2 ^ Q := Nat.lt_two_pow_self
    omega
  have h_inj_131 : Q + (E + 1) ≤ G' g := by
    have : Q + (E + 1) ≤ 87 * Q ^ 5 := by rw [h_loc_18443]; omega
    omega
  calc _ ≤ 2 ^ Q * 2 ^ (E + 1) := Nat.mul_le_mul h_loc_5163 h1P
    _ = 2 ^ (Q + (E + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) h_inj_131

theorem auxiliary_index_card_le {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') (g k m r s : ℕ) (hk : k ≤ G g) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    100 * (k + s + 1) * (2 * G g + 2) ^ 3 ≤ G' g ∧ k + m * k ≤ G' g := by
  have h1 := pow_le_monotone_majorant h.1 (G g)
  have h2 : G (G g) ≤ G' g := iterate_le_generator_step h (i := 2) (by norm_num) g
  have hG := thousand_le_majorant h.1 g
  have parabolic_automorphism_of_scale : m + r + 1 ≤ a := le_trans (Nat.le_self_pow (by omega) _) ha
  set u := a + G g + 2 with h_arg_9824
  have h_le_7587 : u ^ 5 ≤ u ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
  constructor
  · calc 100 * (k + s + 1) * (2 * G g + 2) ^ 3 ≤ 100 * u * (2 * u) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (by omega) 3)
      _ = 800 * u ^ 4 := by ring
      _ ≤ u ^ 5 := by
          rw [pow_succ, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ G' g := h_le_7587.trans (h1.trans h2)
  · calc k + m * k = (m + 1) * k := by ring
      _ ≤ u * u := Nat.mul_le_mul (by omega) (by omega)
      _ = u ^ 2 := (sq u).symm
      _ ≤ u ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ G' g := h_le_7587.trans (h1.trans h2)

theorem arithmetic_tuple_bound_mono {ι : Type} {e e' : ℕ} {R R' : ℝ} {t : ι → ℚ} (he : e ≤ e') (hR : R ≤ R')
    (h : bounded_field_coordinates e R t) : bounded_field_coordinates e' R' t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hR, hz⟩

theorem exceptional_mono_1 {ι F : Type} [CommRing F] {e e' : ℕ} {t : ι → F} (he : e ≤ e')
    (h : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, bombieri_lang_height_conjecture_1.effective_form_bound_mono he hb, hz⟩

omit [Fintype σ] [DecidableEq σ] in
theorem polynomial_size_bounds_mono_4 (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {g g' : ℕ}
    (hg : g ≤ g') (h : 𝒮.Pol_100 ρ g) : 𝒮.Pol_100 ρ g' := by
  obtain ⟨hγ, hW, hB, hA, hρ⟩ := h
  have hP : ∀ q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), height_polynomial_bound g q → height_polynomial_bound g' q :=
    fun q hq => ⟨hq.1.trans hg, fun k => bombieri_lang_height_conjecture_1.effective_form_bound_mono hg (hq.2 k)⟩
  exact ⟨hγ.trans hg, hP _ hW, hP _ hB, fun l => hP _ (hA l), fun i => bombieri_lang_height_conjecture_1.effective_form_bound_mono hg (hρ i)⟩

theorem quot_size_of_change {τ τ' : Type} {g : ℕ} {w : τ → ℚ} (f : τ' → τ) {v : ℚ}
    (h : Quo_100 g (w ∘ f) v) : Quo_100 g w v := by
  obtain ⟨p, q, hp, hq, eva_108, heq⟩ := h
  refine ⟨rename f p, rename f q, bombieri_lang_height_conjecture_1.bounded_rename_of_le hp f, bombieri_lang_height_conjecture_1.bounded_rename_of_le hq f, ?_, ?_⟩
  · rwa [aeval_rename]
  · rwa [aeval_rename, aeval_rename]

theorem ht_nonneg_of_number_field (q : ℚ) : 0 ≤ ht q :=
  div_nonneg (Height.zero_le_logHeight₁ q) (Nat.cast_nonneg _)

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.is_arithmetic_degree_bound

namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial NumberField AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1
open Fintype (card)
open w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.is_arithmetic_degree_bound w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.is_arithmetic_degree_bound.homogeneous_separator_condition
  w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.is_arithmetic_degree_bound.NumberFieldPolynomials_3

theorem number_field_integrality_condition_holds_2 : number_field_integrality_condition_34 := by
  intro hT hS h_loc_13004 a G G' exists_square_parameter_configuration h_arg_10505 h_loc_8218 h_loc_8291 h_le_3214 σ _ _ r 𝓛 g x V A ha hρ hsize h_loc_14065
  choose ρ hρ using hρ
  have hG : ∀ b, b + 2 ≤ G b := add_two_le_majorant_1 exists_square_parameter_configuration.1
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have h_le_2133 : 1 ≤ 𝓛.height_1 := by
    unfold PointedFieldExtension.height_1
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => ht_nonneg_of_number_field (𝓛.c k)]
  have hgg : G g ≤ G' g := le_of_siegel_generator_step exists_square_parameter_configuration g
  have ten_101 : (G' g : ℝ) ≤ 2 ^ G' g := by exact_mod_cast (Nat.lt_two_pow_self).le
  rcases h_arg_10505 σ r 𝓛 g x V A ρ ha' hρ hsize h_loc_14065 with hrel | ⟨γ, _, 𝒮, c, ϑ, h_loc_18029, hc, com_102, hreg, h_loc_18213, hq,
    h_arg_11738, hlast⟩
  · exact Or.inr (Or.inl (arithmetic_tuple_bound_mono hgg
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hgg.trans Nat.lt_two_pow_self.le)) (by linarith)) hrel))
  set t : Fin 𝓛.s → ℚ := fun i => x (.inl (𝓛.e i)) with h_arg_6956
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  set m := G (G (G g)) with hm
  have h_measurable_43 : Monotone G := exists_square_parameter_configuration.1.1
  have h1 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (hG _)
  have h2 : G (G g) ≤ m := (Nat.le_add_right _ 2).trans (hG _)
  have h_loc_3008 : 𝒮.Pol_100 ρ (G (G g)) := polynomial_size_bounds_mono_4 𝒮 ρ h1 h_loc_18029
  obtain ⟨κ, _, V', h_arg_2048, hV'⟩ := h_le_3214 γ σ 𝓛.s r (G g) 𝒮 ρ 𝓛.e ha' h_loc_18029
  obtain ⟨ι, κ₂, _, _, Y, hι, h_le_854, hY⟩ := h_loc_8291 γ σ 𝓛.s r (G (G g)) (G (G g)) 𝒮 ρ hs ha le_rfl h_loc_3008
  let Y' : κ₂ → MvPolynomial ((γ ⊕ Bool) ⊕ ι) ℤ := fun i => rename (Sum.map Sum.inl id) (Y i)
  have h_le_3720 : card (γ ⊕ Bool) ≤ m := by
    have := h_loc_18029.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG (G g)
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ₂ κ m m V' Y' h_le_3720 hι (fun i => bombieri_lang_height_conjecture_1.effective_form_bound_mono h2 (h_arg_2048 i))
    (fun i => bombieri_lang_height_conjecture_1.bounded_rename_of_le (h_le_854 i) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, h_loc_13664, co_mul_vec_eq_map_of_real_mul_vec⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, h_loc_18741, hw⟩ := h_loc_8218 γ σ Ω 𝓛.s r (G g) 𝒮 ρ 𝓛.e (c' ∘ Sum.inl) (t' ∘ 𝓛.e) (c' (.inr true))
        ha' h_loc_18029 hvalid h_loc_13664 (by rw [co_mul_vec_eq_map_of_real_mul_vec]; exact hind)
      obtain ⟨y, hy⟩ := (hY Ω (c' ∘ Sum.inl)).1 z q t₀ h_loc_18741 hw
      refine ⟨y, fun i => ?_⟩
      simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id]
      exact hy i)
  obtain ⟨y₀, hy₀⟩ := (hV' ℚ (x ∘ Sum.inl) c ϑ).2 ⟨com_102, hreg, by
    show 𝒮.exists_geometric_bound_of_generators c t ϑ ∘ Sum.inl = x ∘ Sum.inl
    rw [h_loc_18213]⟩
  set Ω := AlgebraicClosure ℚ
  rcases hT' Ω (algebraMap ℚ Ω ∘ (x ∘ Sum.inl)) (algebraMap ℚ Ω ∘ Sum.elim c fun b => cond b ϑ y₀) (by
      intro i
      rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]) with h_loc_16384 | ⟨h_arg_1746, h_mem_1621⟩
  · left
    refine exceptional_mono_1 (iterated_coordinate_bound exists_square_parameter_configuration g) ?_
    obtain ⟨H, hH, hb, hz⟩ := h_loc_16384
    refine ⟨H, hH, hb, (algebraMap ℚ Ω).injective ?_⟩
    rw [map_zero, ← aeval_algebraMap_apply]
    exact hz
  have hme_100 : IntegralPolynomialCoordinates.mv_polynomial_family_specialization Y (algebraMap ℚ (AlgebraicClosure ℚ) ∘ c) := by
    refine ⟨h_arg_1746, fun i => ?_⟩
    have := h_mem_1621 i
    simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id] at this
    exact this
  obtain ⟨E, _, _, h_arg_9885, specialized_y_eq_d, exists_weighted_homogeneous_monic_relation, h_arg_2376, h_loc_18099⟩ := hS γ ι κ₂ ℚ m m Y c hι (fun i => h_le_854 i) hme_100
  obtain rfl : h_arg_9885 = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨z, q, t₀, h_loc_18741, hw, hzy, h_loc_14388⟩ := (hY E (algebraMap ℚ E ∘ c)).2 specialized_y_eq_d h_loc_18099
  classical
  set logarithmic_error_bound_1 := IntegralPolynomialCoordinates.integrality_degree_bound_2 m m
  set N := logarithmic_error_bound_1 ^ m + m + (G (G g) + 1) ^ ((card σ + r) ^ 𝓛.s + 1)
  set h := (logarithmic_error_bound_1 : ℝ) ^ 3 * (1 + ∑ j, ht (c j))
  have hsum : ∑ j, ht (c j) ≤ G g * (G g * 𝓛.height_1) := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, (G g * 𝓛.height_1) := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * (G g * 𝓛.height_1) := by simp
      _ ≤ G g * (G g * 𝓛.height_1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_18029.1) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have bra_100 : 1 ≤ logarithmic_error_bound_1 := Nat.one_le_pow _ _ (by omega)
  have hh : 1 ≤ h := by
    have : (1 : ℝ) ≤ (logarithmic_error_bound_1 : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast bra_100)
    have : 0 ≤ ∑ j, ht (c j) := Finset.sum_nonneg fun j _ => ht_nonneg_of_number_field (c j)
    nlinarith
  obtain ⟨z', m₀, m₁, h0, h_loc_21736, exh_100, h_arg_1388, h_loc_22273, h_arg_1396⟩ := h_loc_13004 γ σ E 𝓛.s r (G (G g)) N 𝒮 ρ c h
    (Finset.univ.image specialized_y_eq_d) z q t₀ h_loc_18741 hw (exists_weighted_homogeneous_monic_relation.trans (by simp only [N]; omega)) ((Finset.card_image_le).trans (by
      simp only [Finset.card_univ, N]; omega)) (by simp only [N]; omega) hh
    (by simpa using fun l => h_arg_2376 l) (fun b k => by simpa using hzy b k)
    (fun b I l k α => by simpa using h_loc_14388 b I l k α)
  have hK : G g * (1 + (N + 2) ^ 6 * logarithmic_error_bound_1 ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g :=
    siegel_generator_growth_bound exists_square_parameter_configuration g (card σ) r 𝓛.s hs ha
  set K : ℕ := (N + 2) ^ 6 * logarithmic_error_bound_1 ^ 3 * (1 + G g ^ 2) with h_arg_5142
  have h_loc_9194 : h = (logarithmic_error_bound_1 : ℝ) ^ 3 * (1 + ∑ j, ht (c j)) := rfl
  clear_value K h N logarithmic_error_bound_1
  have h_loc_21873 : (1 : ℝ) ≤ G g := by exact_mod_cast (Nat.le_add_left 1 1).trans ((Nat.le_add_left _ _).trans (hG g))
  have hKr : (G g : ℝ) * (1 + K) ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast hK
  have hh' : ((N : ℝ) + 2) ^ 6 * h ≤ K * 𝓛.height_1 := by
    have hsum' : 1 + ∑ j, ht (c j) ≤ (1 + (G g : ℝ) ^ 2) * 𝓛.height_1 := by nlinarith
    calc ((N : ℝ) + 2) ^ 6 * h = ((N : ℝ) + 2) ^ 6 * logarithmic_error_bound_1 ^ 3 * (1 + ∑ j, ht (c j)) := by rw [h_loc_9194]; ring
      _ ≤ ((N : ℝ) + 2) ^ 6 * logarithmic_error_bound_1 ^ 3 * ((1 + (G g : ℝ) ^ 2) * 𝓛.height_1) := by gcongr
      _ = K * 𝓛.height_1 := by rw [h_arg_5142]; push_cast; ring
  have log_height_linear_family : 0 ≤ ((N : ℝ) + 2) ^ 6 * h := mul_nonneg (by positivity) (by linarith)
  have hΛ : ((N : ℝ) + 2) ^ 6 * h ≤ ((2 ^ G' g : ℕ) : ℝ) * 𝓛.height_1 := by
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have h3 : (K : ℝ) * 𝓛.height_1 ≤ G g * (1 + K) * 𝓛.height_1 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have h4 : (G g : ℝ) * (1 + K) * 𝓛.height_1 ≤ ((2 ^ G' g : ℕ) : ℝ) * 𝓛.height_1 :=
      mul_le_mul_of_nonneg_right hKr (by linarith)
    linarith
  rcases hlast E z' t₀ h_loc_18741 _ h_arg_1388 hw.2.1 h_loc_22273 with hrel | hlo_136
  · refine Or.inr (Or.inl (arithmetic_tuple_bound_mono hgg ?_ hrel))
    rw [abs_of_nonneg log_height_linear_family]
    calc (G g : ℝ) * (𝓛.height_1 + ((N : ℝ) + 2) ^ 6 * h) ≤ G g * (𝓛.height_1 + K * 𝓛.height_1) := by gcongr
      _ = G g * (1 + K) * 𝓛.height_1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKr (by linarith)
  refine Or.inr (Or.inr ⟨γ ⊕ (Fin (card σ) × γ), inferInstance, Sum.elim c fun p => (z' p.1 p.2 : ℚ), card σ,
    fun b l => x l * 𝒮.extended_substitution c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) 0) l, ?_, ?_, le_rfl, ?_, ?_⟩)
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (auxiliary_index_card_le exists_square_parameter_configuration g (card γ) (card σ) r 𝓛.s h_loc_18029.1 hs ha).2
  · rintro (k | ⟨b, k⟩)
    · refine (hc k).trans ?_
      push_cast
      gcongr
      exact (Nat.cast_le.mpr hgg).trans ten_101
    · exact (h_arg_1388 b k).trans hΛ
  · intro b l
    refine quot_of_size_mono (auxiliary_index_card_le exists_square_parameter_configuration g (card γ) (card σ) r 𝓛.s h_loc_18029.1 hs ha).1 ?_
    refine monic_system_coordinate_condition 𝒮 c t ϑ _ l _ (G g) (Sum.elim (fun k => .inl (.inl k)) fun j => .inr (.inl (𝓛.e j)))
      ?_ (fun k => .inl (.inr (b, k))) rfl (.inr l) h_loc_18029.2.1 h_loc_18029.2.2.1 (h_loc_18029.2.2.2.1 l)
      (quot_size_of_change (Sum.map Sum.inl id) ?_) hreg
    · funext k
      rcases k with k | j <;> rfl
    · convert hq using 2
      funext k
      rcases k with k | j <;> rfl
  · exact pointed_extension_system_condition 𝓛 x V A h_loc_14065 ρ hρ 𝒮 c ϑ h_loc_18213 h_arg_11738 z' m₀ m₁ h0 h_loc_21736 _ (exh_100.trans hΛ) hlo_136
      (h_arg_1396 t ϑ hreg)

end w_arith.V.CoprimeSumHypotheses
