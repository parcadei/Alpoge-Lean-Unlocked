import P.ShiftedCommutatorSandwichEqZero_M67629

noncomputable section
namespace w_arith.D
open NumberField Polynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

def specialization_height {F : Type} [Field F] [NumberField F] (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F) : ℝ :=
  1 + bivariate_coefficient_height G + AbcStatement_1.ht α + AbcStatement_1.ht β + hP_1 lam + Real.log |(discr F : ℝ)|

abbrev map_integral_polynomial {F : Type} [Field F] [NumberField F] (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (OrthogonalTripotentDecomposition F)[X] :=
  rational_matrix_algebra_extension_condition.map (MvPolynomial.map (algebraMap (𝓞 F) F))

abbrev witt_polynomial_map {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p))
    (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (OrthogonalTripotentDecomposition (padic_matrix_set_transform p))[X] :=
  (rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff_1)

def integral_house_bound (c1 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F), Data_1 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    1 ≤ d ∧ 1 ≤ specialization_height G α β lam ∧ 1 + Real.log |(discr F : ℝ)| ≤ specialization_height G α β lam ∧
    (AbcStatement_1.ht t ≤ c1 a N d * specialization_height G α β lam ∨
     ∃ (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_arg_5326 : MvPolynomial (Fin 2) (𝓞 F)) (m0 : 𝓞 F)
       (z : Fin 5 → 𝓞 F),
      WeightedMonicPolynomial a N rational_matrix_algebra_extension_condition ∧ Data_1 a N (map_integral_polynomial rational_matrix_algebra_extension_condition) (α₁ : F) (β₁ : F) (h_arg_5326.map (algebraMap (𝓞 F) F)) ∧
      (∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ c1 a N d * specialization_height G α β lam) ∧
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ c1 a N d * specialization_height G α β lam ∧
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ c1 a N d * specialization_height G α β lam ∧
      (∀ m, Real.log (max 1 (house ((h_arg_5326.coeff m : 𝓞 F) : F))) ≤ c1 a N d * specialization_height G α β lam) ∧
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ c1 a N d * specialization_height G α β lam ∧
      (∀ i, (lie_representation_of_adjoint_generation rational_matrix_algebra_extension_condition m0 i).totalDegree ≤ self_pairing_eq_one_of_not_isomorphic a N d ∧
        (∀ m, Real.log (max 1 (house (((lie_representation_of_adjoint_generation rational_matrix_algebra_extension_condition m0 i).coeff m : 𝓞 F) : F))) ≤ c1 a N d * specialization_height G α β lam) ∧
        MvPolynomial.eval z (lie_representation_of_adjoint_generation rational_matrix_algebra_extension_condition m0 i) = 0) ∧
      (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (AbcStatement_1.ht t + c1 a N d * specialization_height G α β lam)) ∧
      (d : ℝ) * (AbcStatement_1.ht t - c1 a N d * specialization_height G α β lam) ≤ derivation_finset_prod (Algebra.norm ℤ (z 0)) ∧
      derivation_finset_prod (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (AbcStatement_1.ht t + c1 a N d * specialization_height G α β lam) ∧
      m0 ≠ 0 ∧ z 0 ≠ 0 ∧
      MvPolynomial.eval ![0, 1] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 ∧
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0)

def rank_le_specialized_rank_away_from_exception : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (𝓞 F)) (l : ℝ), 0 ≤ l →
    (∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l) →
    ∃ E : ℤ, E ≠ 0 ∧ derivation_finset_prod E ≤ (d : ℝ) * (m + n) * (l + Real.log (m + n + 1)) ∧
      ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), (E : K) ≠ 0 →
        (A.map (algebraMap (𝓞 F) F)).rank ≤ (A.map φ).rank

def number_field_fiber_bound (curve_point_vanishing_of_fiber_hypotheses : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_arg_5326 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    WeightedMonicPolynomial a N rational_matrix_algebra_extension_condition → Data_1 a N (map_integral_polynomial rational_matrix_algebra_extension_condition) (α₁ : F) (β₁ : F) (h_arg_5326.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
    (∀ m, Real.log (max 1 (house ((h_arg_5326.coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ derivation_finset_prod E ≤ curve_point_vanishing_of_fiber_hypotheses a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)), ¬ (p : ℤ) ∣ E → self_pairing_eq_one_of_not_isomorphic a N d < p →
        SingularChartParameters a N (witt_polynomial_map σ rational_matrix_algebra_extension_condition) (witt_constant_coeff_1 (σ α₁)) (witt_constant_coeff_1 (σ β₁)) (h_arg_5326.map (witt_constant_coeff_1.comp σ))

def auxiliary_lie_span_condition (curve_point_bound_of_auxiliary_bounds : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (E₃ : ℤ) (Λ L : ℝ), 0 ≤ Λ → 0 ≤ L → E₃ ≠ 0 →
    WeightedMonicPolynomial a N rational_matrix_algebra_extension_condition → (∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ Λ →
    Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ L → Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ L →
    m0 ≠ 0 → z 0 ≠ 0 →
    MvPolynomial.eval ![0, 1] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 →
    MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 →
    (∀ q, MvPolynomial.eval z (lie_representation_of_adjoint_generation rational_matrix_algebra_extension_condition m0 q) = 0) →
    ∃ E : ℤ, E ≠ 0 ∧ E₃ ∣ E ∧ derivation_finset_prod E ≤ derivation_finset_prod E₃ + curve_point_bound_of_auxiliary_bounds a N d * (1 + Λ) + 2 * d * (a * N ^ 2 + 1) * L ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)), ¬ (p : ℤ) ∣ E →
        WeightedMonicPolynomial a N (rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)) ∧
        MvPolynomial.eval ![0, 1] (exists_residue_specialization (witt_polynomial_map σ rational_matrix_algebra_extension_condition) (derivative (witt_polynomial_map σ rational_matrix_algebra_extension_condition))) ≠ 0 ∧
        MvPolynomial.eval ![witt_constant_coeff_1 (σ (z 0)), witt_constant_coeff_1 (σ (z 2))] (exists_residue_specialization (witt_polynomial_map σ rational_matrix_algebra_extension_condition) (derivative (witt_polynomial_map σ rational_matrix_algebra_extension_condition))) ≠ 0 ∧
        witt_constant_coeff_1 (σ (z 0)) ≠ 0 ∧ witt_constant_coeff_1 (σ m0) ≠ 0 ∧
        ∀ q, MvPolynomial.eval (fun l => σ (z l)) (lie_representation_of_adjoint_generation (rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)) (σ m0) q) = 0


def bivariate_resultant_1 {R : Type} [CommRing R] (G H : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 2) R :=
  Algebra.norm (MvPolynomial (Fin 2) R) (AdjoinRoot.mk G H)

def bivariate_resultant_map : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G H : (MvPolynomial (Fin 2) R)[X]), G.Monic →
    MvPolynomial.map φ (bivariate_resultant_1 G H) = bivariate_resultant_1 (G.map (MvPolynomial.map φ)) (H.map (MvPolynomial.map φ))

def ternary_growth_condition (cr : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G H : (MvPolynomial (Fin 2) (𝓞 F))[X]) (L : ℝ), 0 ≤ L → WeightedMonicPolynomial a N G → H.natDegree ≤ N →
    (∀ i, (H.coeff i).totalDegree ≤ a * N) →
    (∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
    (∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
    ∀ m, Real.log (max 1 (house (((bivariate_resultant_1 G H).coeff m : 𝓞 F) : F))) ≤ cr a N d * (1 + L)

def polynomial_bound_transform {K : Type} [Field K] (u : K[X][X]) : K[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def polynomial_zero_locus_definable {K : Type} [Field K] (G u : K[X][X]) : K[X][X] := derivative G * polynomial_bound_transform u - polynomial_bound_transform G * derivative u

def number_field_polynomial_condition_32 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (G u : K[X][X]), G.Monic → Irreducible G →
    G ∣ derivative G * polynomial_zero_locus_definable G u - u * polynomial_zero_locus_definable G (derivative G) → ∃ c : K, G ∣ u - C (C c) * derivative G

def interpolation_bound_condition (ci : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_arg_5326 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    WeightedMonicPolynomial a N rational_matrix_algebra_extension_condition → Data_1 a N (map_integral_polynomial rational_matrix_algebra_extension_condition) (α₁ : F) (β₁ : F) (h_arg_5326.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ derivation_finset_prod E ≤ ci a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)), ¬ (p : ℤ) ∣ E → self_pairing_eq_one_of_not_isomorphic a N d < p →
        Irreducible (witt_polynomial_map σ rational_matrix_algebra_extension_condition)

def generator_bound_condition (cg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_arg_5326 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    WeightedMonicPolynomial a N rational_matrix_algebra_extension_condition → Data_1 a N (map_integral_polynomial rational_matrix_algebra_extension_condition) (α₁ : F) (β₁ : F) (h_arg_5326.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
    (∀ m, Real.log (max 1 (house ((h_arg_5326.coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ derivation_finset_prod E ≤ cg a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)), ¬ (p : ℤ) ∣ E → self_pairing_eq_one_of_not_isomorphic a N d < p →
        ∀ h : OrthogonalTripotentDecomposition (padic_matrix_set_transform p), h ∣ exists_residue_specialization (witt_polynomial_map σ rational_matrix_algebra_extension_condition) (derivative (witt_polynomial_map σ rational_matrix_algebra_extension_condition)) →
          h ∣ exists_residue_specialization (witt_polynomial_map σ rational_matrix_algebra_extension_condition) (specialize_bivariate_coeffs_2 (witt_polynomial_map σ rational_matrix_algebra_extension_condition) (witt_constant_coeff_1 (σ α₁)) (witt_constant_coeff_1 (σ β₁)) (h_arg_5326.map (witt_constant_coeff_1.comp σ))) →
          h.totalDegree + 2 * N < a * N * (N - 1)

def multiplicity_bound_condition (cm : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F), Data_1 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    AbcStatement_1.ht t ≤ cm a N d * specialization_height G α β lam ∨
    ∃ (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_arg_5326 : MvPolynomial (Fin 2) (𝓞 F)) (s' t' : F),
      WeightedMonicPolynomial a N rational_matrix_algebra_extension_condition ∧ Data_1 a N (map_integral_polynomial rational_matrix_algebra_extension_condition) (α₁ : F) (β₁ : F) (h_arg_5326.map (algebraMap (𝓞 F) F)) ∧
      (∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ cm a N d * specialization_height G α β lam) ∧
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ cm a N d * specialization_height G α β lam ∧
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ cm a N d * specialization_height G α β lam ∧
      (∀ m, Real.log (max 1 (house ((h_arg_5326.coeff m : 𝓞 F) : F))) ≤ cm a N d * specialization_height G α β lam) ∧
      MvPolynomial.eval ![0, 1] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 ∧
      MvPolynomial.eval ![1, t'] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 ∧
      (map_integral_polynomial rational_matrix_algebra_extension_condition).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧
      AbcStatement_1.ht t ≤ AbcStatement_1.ht t' + cm a N d * specialization_height G α β lam ∧
      AbcStatement_1.ht t' ≤ AbcStatement_1.ht t + cm a N d * specialization_height G α β lam ∧
      ∀ w : InfinitePlace F, w t' ≤ 2

def perfect_field_bound_condition (cartier_operator_of_perfect_field : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s' t' : F) (Λ : ℝ), 0 ≤ Λ → 1 ≤ a → 2 ≤ N → WeightedMonicPolynomial a N rational_matrix_algebra_extension_condition →
    (∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    MvPolynomial.eval ![0, 1] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 →
    MvPolynomial.eval ![1, t'] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 →
    (map_integral_polynomial rational_matrix_algebra_extension_condition).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 → (∀ w : InfinitePlace F, w t' ≤ 2) →
    ∃ (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F),
      (∀ i, (lie_representation_of_adjoint_generation rational_matrix_algebra_extension_condition m0 i).totalDegree ≤ self_pairing_eq_one_of_not_isomorphic a N d ∧
        (∀ m, Real.log (max 1 (house (((lie_representation_of_adjoint_generation rational_matrix_algebra_extension_condition m0 i).coeff m : 𝓞 F) : F))) ≤
          cartier_operator_of_perfect_field a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
        MvPolynomial.eval z (lie_representation_of_adjoint_generation rational_matrix_algebra_extension_condition m0 i) = 0) ∧
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ cartier_operator_of_perfect_field a N d * (1 + Λ + Real.log |(discr F : ℝ)|) ∧
      (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤
        wt a l * (AbcStatement_1.ht t' + cartier_operator_of_perfect_field a N d * (1 + Λ + Real.log |(discr F : ℝ)|))) ∧
      (d : ℝ) * (AbcStatement_1.ht t' - cartier_operator_of_perfect_field a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ≤ derivation_finset_prod (Algebra.norm ℤ (z 0)) ∧
      derivation_finset_prod (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (AbcStatement_1.ht t' + cartier_operator_of_perfect_field a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
      m0 ≠ 0 ∧ z 0 ≠ 0 ∧
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0

def combined_polynomial_bound_1 (c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := (c1 a N d + 1) * (curve_point_vanishing_of_fiber_hypotheses a N d + curve_point_bound_of_auxiliary_bounds a N d + 1) * (4 * degree_sum_le_cubic_bound a N + 4)

def joint_polynomial_bounds (c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ), 1 ≤ a → 2 ≤ N → 1 ≤ d → ∀ (X h lx lE : ℝ), 1 ≤ X →
    ((combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (J₀ + Q + 1) : ℕ) : ℝ) * X < h →
    (d : ℝ) * (h - c1 a N d * X) ≤ lx → lx ≤ (d : ℝ) * (h + c1 a N d * X) →
    lE ≤ (curve_point_vanishing_of_fiber_hypotheses a N d : ℝ) * (1 + c1 a N d * X) + curve_point_bound_of_auxiliary_bounds a N d * (1 + c1 a N d * X) +
      2 * d * (a * N ^ 2 + 1) * (h + c1 a N d * X) →
    0 < (10 * max a d : ℕ) * h ∧ (J₀ : ℝ) ≤ (10 * max a d : ℕ) * h ∧ (Q : ℝ) * X ≤ (10 * max a d : ℕ) * h ∧
    (Q : ℝ) * (c1 a N d * X) ≤ (10 * max a d : ℕ) * h ∧
    0 ≤ (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * ((10 * max a d : ℕ) * h) = h + c1 a N d * X ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ≤ 1 / 5 ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * a ≤ 1 / 5 ∧
    lx ≤ (10 * max a d : ℕ) * h / 5 ∧
    (d * degree_sum_le_cubic_bound a N * ((h + c1 a N d * X) / ((10 * max a d : ℕ) * h)) : ℝ) + 1 / self_pairing_eq_one_of_not_isomorphic a N d ≤
      (degree_sum_le_cubic_bound a N + 1 : ℕ) * (lx / ((10 * max a d : ℕ) * h)) ∧
    lE ≤ self_pairing_eq_one_of_not_isomorphic a N d * ((10 * max a d : ℕ) * h)


theorem house_bound_of_matrix_condition {cm cartier_operator_of_perfect_field cr cg ci c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds : ℕ → ℕ → ℕ → ℕ} (hm : multiplicity_bound_condition cm) (hq : perfect_field_bound_condition cartier_operator_of_perfect_field) (hr : bivariate_resultant_map)
    (hs : ternary_growth_condition cr)
    (h_loc_21736 : multiplicity_bound_condition cm → perfect_field_bound_condition cartier_operator_of_perfect_field → integral_house_bound c1) (h2 : rank_le_specialized_rank_away_from_exception) (hk : number_field_polynomial_condition_32)
    (hg : rank_le_specialized_rank_away_from_exception → bivariate_resultant_map → ternary_growth_condition cr → generator_bound_condition cg) (hw : prime_polynomial_condition_43)
    (hi : rank_le_specialized_rank_away_from_exception → bivariate_resultant_map → ternary_growth_condition cr → number_field_polynomial_condition_32 → prime_polynomial_condition_43 → interpolation_bound_condition ci)
    (h_loc_24669 : generator_bound_condition cg → interpolation_bound_condition ci → number_field_fiber_bound curve_point_vanishing_of_fiber_hypotheses) (h4 : joint_polynomial_bounds c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds)
    (h_le_825 : bivariate_resultant_map → ternary_growth_condition cr → auxiliary_lie_span_condition curve_point_bound_of_auxiliary_bounds) :
    uniform_triple_bound_condition (combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds) := by
  have h1 := h_loc_21736 hm hq
  have h3 := h_loc_24669 (hg h2 hr hs) (hi h2 hr hs hk hw)
  have h5 := h_le_825 hr hs
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst h_loc_15676
  obtain ⟨exists_normalized_moment_derivative, hX1, hXD, eval2_smul_of_is_homogeneous⟩ := h1 a N d F hd G α β lam hD s t hst
  have h_loc_13464 : ((combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (J₀ + Q + 1) : ℕ) : ℝ) * specialization_height G α β lam < AbcStatement_1.ht t := h_loc_15676
  have hle_103 : c1 a N d ≤ combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (J₀ + Q + 1) := by
    unfold combined_polynomial_bound_1
    calc c1 a N d ≤ c1 a N d + 1 := Nat.le_succ _
      _ ≤ (c1 a N d + 1) * ((curve_point_vanishing_of_fiber_hypotheses a N d + curve_point_bound_of_auxiliary_bounds a N d + 1) * (4 * degree_sum_le_cubic_bound a N + 4) * (J₀ + Q + 1)) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have hcR : (c1 a N d : ℝ) * specialization_height G α β lam ≤ ((combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (J₀ + Q + 1) : ℕ) : ℝ) * specialization_height G α β lam :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hle_103) (by linarith)
  rcases eval2_smul_of_is_homogeneous with h_loc_18716 | ⟨rational_matrix_algebra_extension_condition, α₁, β₁, h_arg_5326, m0, z, hne_107, h_mem_428, combine_polynomial_atlases, h_loc_20484, h_loc_17461, nonvanishing_on_closed_ball_of_frequently, commute_adjoin_of_commute_pow, hlo_150, hz, hlo, height_linear_forms_le, hm0, h_loc_8439,
    hei_103, hxz⟩
  · exfalso
    linarith
  have hΛ : 0 ≤ (c1 a N d : ℝ) * specialization_height G α β lam := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hL : 0 ≤ AbcStatement_1.ht t + c1 a N d * specialization_height G α β lam := by linarith
  obtain ⟨E₃, specialize_rename_eq_aeval, h_arg_5632, h_arg_7680⟩ := h3 a N d F hd rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326 _ hΛ hne_107 h_mem_428 hei_103 combine_polynomial_atlases h_loc_20484 h_loc_17461 nonvanishing_on_closed_ball_of_frequently
  have h_loc_8973 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ AbcStatement_1.ht t + c1 a N d * specialization_height G α β lam := by
    simpa [wt] using hz 0
  have h_loc_9725 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ AbcStatement_1.ht t + c1 a N d * specialization_height G α β lam := by
    simpa [wt] using hz 2
  obtain ⟨E, h_loc_1940, h_arg_3007, h_loc_1640, h_loc_16582⟩ := h5 a N d F hd rational_matrix_algebra_extension_condition m0 z E₃ _ _ hΛ hL specialize_rename_eq_aeval hne_107 combine_polynomial_atlases commute_adjoin_of_commute_pow h_loc_8973 h_loc_9725 hm0 h_loc_8439 hei_103 hxz
    (fun q => (hlo_150 q).2.2)
  obtain ⟨h_loc_7132, h_loc_16021, h_le_1874, one_sub_commutes_ad, h_le_4907, h_le_7537, h_loc_6533, h_loc_878, h_le_2154, h_loc_15008, h_arg_4865⟩ :=
    h4 a N d J₀ Q hD.a1 hD.N2 exists_normalized_moment_derivative (specialization_height G α β lam) (AbcStatement_1.ht t) (derivation_finset_prod (Algebra.norm ℤ (z 0))) (derivation_finset_prod E) hX1 h_loc_13464 hlo height_linear_forms_le
      (by linarith)
  generalize ((10 * max a d : ℕ) : ℝ) * AbcStatement_1.ht t = J at *
  generalize (AbcStatement_1.ht t + c1 a N d * specialization_height G α β lam) / J = τ at *
  refine ⟨J, rational_matrix_algebra_extension_condition, m0, z, τ, E, h_loc_16021, ?_, h_le_4907, ?_, ?_, h_le_2154, h_loc_15008, h_loc_1940, h_arg_4865, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)) h_le_1874
  · intro l
    constructor
    · calc Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (AbcStatement_1.ht t + c1 a N d * specialization_height G α β lam) := hz l
        _ = _ := by linear_combination (-(wt a l)) * h_le_7537
    · fin_cases l <;> simp [wt] <;> linarith
  · intro i
    refine ⟨(hlo_150 i).1, fun m => ?_, (hlo_150 i).2.2⟩
    exact le_trans (mul_le_mul_of_nonneg_left ((hlo_150 i).2.1 m) (Nat.cast_nonneg Q)) one_sub_commutes_ad
  · intro p _ σ h_loc_18412 hkp
    obtain ⟨h_loc_10291, h_ne_zero_1021, h_ne_zero_299, hx', hm', h_loc_22248⟩ := h_loc_16582 p σ h_loc_18412
    have hp3 : ¬ (p : ℤ) ∣ E₃ := fun h => h_loc_18412 (dvd_trans h h_arg_3007)
    exact ⟨_, _, _, h_loc_10291, h_arg_7680 p σ hp3 hkp, h_ne_zero_1021, h_ne_zero_299, hx', hm', h_loc_22248⟩

end w_arith.D
