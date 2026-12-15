import P.NumberFieldCoordinateConditions_M92926

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial NumberField Module w_arith.translated_modular_norm w_arith.F

def number_field_polynomial_condition_27 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (finrank ℚ F : ℝ) * AbcStatement_1.ht ((x : F) / y) + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) =
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (x : F)) (w (y : F)))

def polynomial_field_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ μ : 𝓞 F, μ ≠ 0 ∧ a₁ * b = μ * a ∧
    (∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (μ : F))) ≤ AbcStatement_1.ht ((a : F) / b) + number_field_log_bound F) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, μ}) : ℝ) ≤ finrank ℚ F * number_field_log_bound F

def height_div_sub_le_log_max : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (∀ w : InfinitePlace F, Real.log (max (w (x : F)) (w (y : F))) ≤ AbcStatement_1.ht ((x : F) / y) + number_field_log_bound F) →
  ∀ w : InfinitePlace F, AbcStatement_1.ht ((x : F) / y) - finrank ℚ F * number_field_log_bound F ≤ Real.log (max (w (x : F)) (w (y : F)))

def has_common_zero_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)),
  G ≠ 0 → G.IsHomogeneous q → ∀ (x y : 𝓞 F) (H : ℝ), (∀ w : InfinitePlace F, H ≤ Real.log (max (w (x : F)) (w (y : F)))) →
    ∃ j : ℕ, j ≤ finrank ℚ F + q ∧ eval_bivariate G (-(j : 𝓞 F)) 1 ≠ 0 ∧
      ∀ w : InfinitePlace F, H - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w ((x : F) + j * y))

def binary_form_shear_laws : Prop := ∀ (R : Type) [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R),
  (∀ q, G.IsHomogeneous q → (finite_polynomial_system_estimate j G).IsHomogeneous q) ∧
  (∀ x y : R, eval_bivariate (finite_polynomial_system_estimate j G) (x + j * y) y = eval_bivariate G x y) ∧
  eval_bivariate (finite_polynomial_system_estimate j G) 0 1 = eval_bivariate G (-j) 1 ∧
  (∀ (S : Type) [CommRing S] (f : R →+* S), map f (finite_polynomial_system_estimate j G) = finite_polynomial_system_estimate (f j) (map f G)) ∧
  finite_polynomial_system_estimate (-j) (finite_polynomial_system_estimate j G) = G

def squarefree_polynomial_transform : Prop := ∀ (K : Type) [Field K] (j : K) (G : MvPolynomial (Fin 2) K),
  Squarefree G → Squarefree (finite_polynomial_system_estimate j G)

def specialized_integral_coeff_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (j : ℕ), G.IsHomogeneous q → 0 ≤ B → (∀ i, lie_hom_of_commutator (G.coeff i) ≤ B) →
    ∀ i, lie_hom_of_commutator ((finite_polynomial_system_estimate (j : 𝓞 F) G).coeff i) ≤ B + q * Real.log (2 * (j + 1)) + Real.log (q + 1)

def has_bounded_height_point : Prop := ∀ (R : Type) [CommRing R] (q : ℕ) (G : MvPolynomial (Fin 2) R), G.IsHomogeneous q →
  (∀ i, (bivariate_specialization G).coeff i =
    if i ≤ q then G.coeff (Finsupp.single 0 (q - i) + Finsupp.single 1 i) else 0) ∧
  ∀ (S : Type) [CommRing S] (f : R →+* S), bivariate_specialization (map f G) = (bivariate_specialization G).map f

def specialization_degree_and_separability : Prop := ∀ (K : Type) [Field K] [CharZero K] (q : ℕ) (G : MvPolynomial (Fin 2) K),
  G.IsHomogeneous q → Squarefree G → eval_bivariate G 0 1 ≠ 0 →
    (bivariate_specialization G).natDegree = q ∧ (bivariate_specialization G).Separable

def bounded_bezout_constant_for_derivative : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (f : Polynomial (𝓞 F)) (B' : ℝ),
  1 ≤ q → f.natDegree = q → (f.map (algebraMap (𝓞 F) F)).Separable → 0 ≤ B' → (∀ i, lie_hom_of_commutator (f.coeff i) ≤ B') →
    ∃ (h_loc_24364 : 𝓞 F) (u w : Polynomial (𝓞 F)), h_loc_24364 ≠ 0 ∧ u * f + w * Polynomial.derivative f = Polynomial.C h_loc_24364 ∧
      lie_hom_of_commutator h_loc_24364 ≤ 8 * q ^ 2 * (B' + 1)

def polynomial_inverse_criterion : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * number_field_log_bound F ∧
    lie_hom_of_commutator (y * ζ ^ r) ≤ log_residue_norm y / finrank ℚ F + r * number_field_log_bound F ∧
    lie_hom_of_commutator α ≤ (lie_hom_of_commutator y - log_residue_norm y / finrank ℚ F) / r + finrank ℚ F * number_field_log_bound F

def has_smooth_point : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (x y : 𝓞 F), y ≠ 0 → eval_bivariate G x y ≠ 0 →
    log_ideal_norm (Ideal.span {eval_bivariate G x y}) ≤
      finrank ℚ F * binary_eval_weight q G x y + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ)

def homogeneous_ratio_invariance : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (a b a₁ μ : 𝓞 F), G.IsHomogeneous q → b ≠ 0 → μ ≠ 0 → a₁ * b = μ * a →
    binary_eval_weight q G a₁ μ = binary_eval_weight q G a b

def binary_eval_shear_invariance : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (j : ℕ) (x y : 𝓞 F), binary_eval_weight q (finite_polynomial_system_estimate (j : 𝓞 F) G) (x + j * y) y = binary_eval_weight q G x y

def polynomial_height_condition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (x y : 𝓞 F), G.IsHomogeneous q → 0 ≤ B → (∀ i, lie_hom_of_commutator (G.coeff i) ≤ B) →
    lie_hom_of_commutator (eval_bivariate G x y) ≤ B + Real.log (q + 1) + q * max (lie_hom_of_commutator x) (lie_hom_of_commutator y)

def polynomial_estimate_reduction : Prop := ideal_norm_condition_42 → number_field_polynomial_condition_27
def polynomial_field_condition_of_ideal_conditions : Prop := number_field_ideal_condition_3 → number_field_polynomial_condition_27 → polynomial_field_condition
def number_field_mv_polynomial_bound : Prop := number_field_polynomial_condition_27 → height_div_sub_le_log_max
def polynomial_estimate_transfer_1 : Prop := binary_form_shear_laws → squarefree_polynomial_transform
def number_field_mv_polynomial_condition_1 : Prop := number_field_ideal_condition_3 → arithmetic_point_stability → polynomial_inverse_criterion
def ridout_polynomial_reduction_1 : Prop := binary_form_shear_laws → binary_eval_shear_invariance

end w_arith.ridout_form_condition
