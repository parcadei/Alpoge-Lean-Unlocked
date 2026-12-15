import P.StableLiftOfFibreAndHigh_M96925
import P.Value_M24014
import P.LogarithmicFieldHeight_M88203

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Polynomial Module Ari_102 w_arith.D translated_modular_norm
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

def local_polynomial_height {F : Type} [Field F] [NumberField F] (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F) : ℝ :=
  bivariate_coefficient_height G + AbcStatement_1.ht α + AbcStatement_1.ht β + hP_1 lam

def integral_parameter_bound (a N B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F), Data_1 a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 → AbcStatement_1.ht t ≤ B * local_polynomial_height G α β lam + recursive_complexity_bound B F

def uniform_integral_parameter_bound (B : ℕ → ℕ → ℕ) : Prop := ∀ a N, integral_parameter_bound a N (B a N)

def integral_bound_condition_3 (B : ℕ → ℕ) : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel_1.Alg_100) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → PlaneModel_1.HasLargeHeight_1 (MvPolynomial.map i G) → (∀ m, AbcStatement_1.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcStatement_1.ht (P j) ≤ B δ * H + recursive_complexity_bound (B δ) K

section Integral
variable {F : Type} [Field F] [NumberField F] (a N : ℕ) (Λ : ℝ) (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
structure IntegralCoefficientBounds : Prop where
  nonneg : 0 ≤ Λ
  form : WeightedMonicPolynomial a N G
  size : ∀ i m, lie_hom_of_commutator ((G.coeff i).coeff m) ≤ Λ
  lead : MvPolynomial.eval ![0, 1] (exists_residue_specialization (map_integral_polynomial G) (derivative (map_integral_polynomial G))) ≠ 0
structure IntegralSingularChart (α β : 𝓞 F) (lam : MvPolynomial (Fin 2) (𝓞 F)) : Prop extends IntegralCoefficientBounds a N Λ G where
  data : Data_1 a N (map_integral_polynomial G) (α : F) (β : F) (lam.map (algebraMap (𝓞 F) F))
  small : lie_hom_of_commutator α ≤ Λ ∧ lie_hom_of_commutator β ≤ Λ ∧ ∀ m, lie_hom_of_commutator (lam.coeff m) ≤ Λ
structure ArithmeticCoordinateBounds (h : ℝ) (m₀ : 𝓞 F) (z : Fin 5 → 𝓞 F) : Prop where
  rel : ∀ i, (lie_representation_of_adjoint_generation G m₀ i).totalDegree ≤ polynomial_degree_bound_1 a N ∧ (∀ m, lie_hom_of_commutator ((lie_representation_of_adjoint_generation G m₀ i).coeff m) ≤ Λ) ∧
    MvPolynomial.eval z (lie_representation_of_adjoint_generation G m₀ i) = 0
  negligible_height_of_weight_bound : lie_hom_of_commutator m₀ ≤ Λ
  size : ∀ l, lie_hom_of_commutator (z l) ≤ wt a l * (h + Λ)
  norm : h - Λ ≤ log_residue_norm (z 0)
  ne : m₀ ≠ 0 ∧ z 0 ≠ 0
  off : MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (exists_residue_specialization (map_integral_polynomial G) (derivative (map_integral_polynomial G))) ≠ 0
end Integral

def coefficient_growth_condition_2 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F) (Λ : ℝ), Data_1 a N G α β lam →
    Λ = c a N * (local_polynomial_height G α β lam + logarithmic_field_height F) → ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    AbcStatement_1.ht t ≤ Λ ∨ ∃ (G' : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α' β' : 𝓞 F) (h_loc_24045 : MvPolynomial (Fin 2) (𝓞 F)) (s' t' : F),
      IntegralSingularChart a N Λ G' α' β' h_loc_24045 ∧
      MvPolynomial.eval ![1, t'] (exists_residue_specialization (map_integral_polynomial G') (derivative (map_integral_polynomial G'))) ≠ 0 ∧
      (map_integral_polynomial G').eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧ AbcStatement_1.ht t ≤ AbcStatement_1.ht t' + Λ ∧
      ∀ w : InfinitePlace F, w t' ≤ 2

def WeierstrassLevelStructure (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s t : F) (Λ : ℝ), 1 ≤ a → 2 ≤ N →
    IntegralCoefficientBounds a N Λ G → MvPolynomial.eval ![1, t] (exists_residue_specialization (map_integral_polynomial G) (derivative (map_integral_polynomial G))) ≠ 0 →
    (map_integral_polynomial G).eval₂ (MvPolynomial.eval ![1, t]) s = 0 → (∀ w : InfinitePlace F, w t ≤ 2) →
    ∃ m₀ z, ArithmeticCoordinateBounds a N (c a N * (Λ + logarithmic_field_height F)) G (AbcStatement_1.ht t) m₀ z

def uniform_integrality_condition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m n : ℕ) (A : Matrix (Fin m) (Fin n) (𝓞 F)) (l : ℝ), 0 ≤ l → (∀ i j, lie_hom_of_commutator (A i j) ≤ l) →
    ∃ E : 𝓞 F, E ≠ 0 ∧ lie_hom_of_commutator E ≤ (m + n) * (l + Real.log (m + n + 1)) ∧
      ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), φ E ≠ 0 → (A.map (algebraMap (𝓞 F) F)).rank ≤ (A.map φ).rank

def uniform_decomposition_condition (c : ℕ → ℕ → ℕ)
    (Q : ℕ → ℕ → ∀ (p : ℕ) [Fact p.Prime], (OrthogonalTripotentDecomposition (padic_matrix_set_transform p))[X] → padic_matrix_set_transform p → padic_matrix_set_transform p → OrthogonalTripotentDecomposition (padic_matrix_set_transform p) → Prop) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α β : 𝓞 F)
    (lam : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), IntegralSingularChart a N Λ G α β lam →
    ∃ E : 𝓞 F, E ≠ 0 ∧ lie_hom_of_commutator E ≤ c a N * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* witt_vector_ring p), IsUnit (σ E) → polynomial_degree_bound_1 a N < p →
      Q a N p (witt_polynomial_map σ G) (witt_constant_coeff_1 (σ α)) (witt_constant_coeff_1 (σ β)) (lam.map (witt_constant_coeff_1.comp σ))

def uniform_integral_bound (c : ℕ → ℕ → ℕ) : Prop := uniform_decomposition_condition c fun _ _ _ _ G _ _ _ => Irreducible G
def uniform_local_bound_1 (c : ℕ → ℕ → ℕ) : Prop := uniform_decomposition_condition c fun a N _ _ G α β lam =>
  ∀ h, h ∣ exists_residue_specialization G (derivative G) → h ∣ exists_residue_specialization G (specialize_bivariate_coeffs_2 G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)
def integral_coefficient_bound (c : ℕ → ℕ → ℕ) : Prop := uniform_decomposition_condition c fun a N _ _ G α β lam => SingularChartParameters a N G α β lam

def bounded_exceptional_element_for_witt_reduction (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ h : ℝ) (m₀ : 𝓞 F)
    (z : Fin 5 → 𝓞 F), IntegralCoefficientBounds a N Λ G → ArithmeticCoordinateBounds a N Λ G h m₀ z →
    ∃ E : 𝓞 F, E ≠ 0 ∧ lie_hom_of_commutator E ≤ c a N * (1 + Λ) + 2 * (a * N ^ 2 + 1) * (h + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* witt_vector_ring p), IsUnit (σ E) → WeightedMonicPolynomial a N (G.map (MvPolynomial.map σ)) ∧
        MvPolynomial.eval ![0, 1] (exists_residue_specialization (witt_polynomial_map σ G) (derivative (witt_polynomial_map σ G))) ≠ 0 ∧
        MvPolynomial.eval ![witt_constant_coeff_1 (σ (z 0)), witt_constant_coeff_1 (σ (z 2))] (exists_residue_specialization (witt_polynomial_map σ G) (derivative (witt_polynomial_map σ G))) ≠ 0 ∧
        witt_constant_coeff_1 (σ (z 0)) ≠ 0 ∧ witt_constant_coeff_1 (σ m₀) ≠ 0

def weierstrass_integral_model_condition_1 : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel_1.Alg_100) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → PlaneModel_1.HasLargeHeight_1 (MvPolynomial.map i G) → (∀ m, AbcStatement_1.ht (G.coeff m) ≤ H) →
    ∃ (M : PlaneModel_1.ProjectiveImageCriterion K δ ((δ + 2) ^ 16 * (H + logarithmic_field_height K))) (Ω : Type) (_ : Field Ω) (_ : Algebra PlaneModel_1.Alg_100 Ω)
      (C : PlaneModel_1.FixedPairDecomposition Ω) (y : Ω) (g : ℕ), M.DifferentialCoordinateSystem i C y ∧ C.place_t_eq_exp_one_of_one_lt ∧ 2 ≤ g ∧ PlaneModel_1.Genus_1 Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcStatement_1.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, PlaneModel_1.value_1 (RingHom.id K) t₀ y₀ M.g = 0 ∧ AbcStatement_1.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + AbcStatement_1.ht t₀)

def weierstrass_integral_extension_condition : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel_1.Alg_100) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → PlaneModel_1.HasLargeHeight_1 (MvPolynomial.map i G) → (∀ m, AbcStatement_1.ht (G.coeff m) ≤ H) →
    ∃ N ≤ δ, ∃ (G' : (OrthogonalTripotentDecomposition K)[X]) (α β : K) (lam : OrthogonalTripotentDecomposition K), Data_1 (28 * δ ^ 9) N G' α β lam ∧
      local_polynomial_height G' α β lam ≤ (δ + 2) ^ 210 * (H + logarithmic_field_height K) ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcStatement_1.ht (P j) ≤ (δ + 2) ^ 210 * (H + logarithmic_field_height K) ∨
        ∃ s t : K, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ AbcStatement_1.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + AbcStatement_1.ht t)
end w_arith.AllDegreesForm_1

namespace w_arith.AllDegreesForm_1
open w_arith.D
def stable_lift_of_fibre_and_high (cm cartier_operator_of_perfect_field cd cp : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (a N : ℕ) : ℕ :=
  8 * polynomial_degree_bound_1 a N * (cm a N + 1) * (cartier_operator_of_perfect_field a N + 1) * (cd a N + cp a N + 1) * (B (polynomial_degree_bound_1 a N) + 1)
def diagonal_growth_bound_3 (B : ℕ → ℕ → ℕ) (δ : ℕ) : ℕ := 4 * (δ + 2) ^ 216 * (∑ N ∈ Finset.range (δ + 1), B (28 * δ ^ 9) N + 1)

def weierstrass_integral_basis_condition : Prop := ∀ ci cg, uniform_integral_bound ci → uniform_local_bound_1 cg → integral_coefficient_bound fun a N => ci a N + cg a N
def integral_element_condition_3 : Prop := ∀ cm cartier_operator_of_perfect_field cd cp B, dedekind_factorial_bound_context_condition → coefficient_growth_condition_2 cm → WeierstrassLevelStructure cartier_operator_of_perfect_field → integral_coefficient_bound cd →
  bounded_exceptional_element_for_witt_reduction cp → witt_polynomial_nonvanishing_condition → polynomial_height_bound_5 B → uniform_integral_parameter_bound (stable_lift_of_fibre_and_high cm cartier_operator_of_perfect_field cd cp B)
def number_field_integrality_condition_4 : Prop := ∀ B, complexity_le_factorial_discriminant_bound → uniform_integral_parameter_bound B →
  independent_sum_pair_condition fun a N _ => 9 * B a N * (B a N).factorial
def integral_height_condition_6 : Prop := weierstrass_integral_model_condition_1 → PlaneModel_1.placewise_absolute_value_bound → PlaneModel_1.tower_height_condition →
  PlaneModel_1.height_le_or_exists_specialized_root → PlaneModel_1.number_field_extension_condition → PlaneModel_1.power_monomial_condition → weierstrass_integral_extension_condition
def uniform_integrality_condition_1 : Prop := ∀ B, dedekind_factorial_bound_context_condition → weierstrass_integral_extension_condition → uniform_integral_parameter_bound B → integral_bound_condition_3 (diagonal_growth_bound_3 B)
end w_arith.AllDegreesForm_1
