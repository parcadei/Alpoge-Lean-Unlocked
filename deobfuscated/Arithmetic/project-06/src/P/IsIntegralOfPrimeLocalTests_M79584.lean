import P.TripleSubOneMulEqZero_M98518
import P.PolynomialBoundTransform_M43338
import P.ExistsIntegralAdjointSeparator_M63849

noncomputable section
namespace w_arith.IntegralPoints_1
open NumberField Polynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2 IsDedekindDomain
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open D (not_independent_of_single_generator witt_constant_coeff_1 self_pairing_eq_one_of_not_isomorphic)

section
variable {R : Type} [CommRing R]
structure ValuativeRankOneBounds (a N : ℕ) (G : R[X][X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  wt : ∀ i, (G.coeff i).natDegree ≤ a * (N - i)
def isi_100 (G H : R[X][X]) : R[X] := Algebra.norm R[X] (AdjoinRoot.mk G H)
def ternary_polynomial_lift (a N : ℕ) (G : R[X][X]) : MvPolynomial (Fin 3) R :=
  G.sum fun i c => c.sum fun j k => MvPolynomial.C k * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
    MvPolynomial.X 2 ^ (2 * N * (a * N - a * i - j))
def lie_representation_of_adjoint_generation (a N : ℕ) (G : R[X][X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![MvPolynomial.rename ![(0 : Fin 5), 1, 2] (ternary_polynomial_lift a N G),
    MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]
end

structure Data_1 {K : Type} [Field K] (a N l : ℕ) (G : K[X][X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  shape : ValuativeRankOneBounds a N G
  ne : isi_100 G (derivative G) ≠ 0
  R : ∀ h : K[X], h ∣ isi_100 G (derivative G) → h ∣ isi_100 G ((l : K[X][X]) * derivative G - D.det_eq_vandermonde_sum G) →
    h.natDegree + N < (isi_100 G (derivative G)).natDegree

def cross_ratios_in_subfield (a N : ℕ) : ℕ := 16 * a * N ^ 2
def degree_sum_le_cubic_bound (a N : ℕ) : ℕ := cross_ratios_in_subfield a N * (a * N * (N - 1) + a + 2) + 2 * a * (N - 1)
def galois_double_theta_translate (a N : ℕ) : ℕ := cross_ratios_in_subfield a N * (a * N * (N - 1)) + degree_sum_le_cubic_bound a N
def polynomial_degree_bound_1 (a N : ℕ) : ℕ := 300 * a ^ 2 * N ^ 5
def wt (a N : ℕ) : Fin 5 → ℝ := ![1, a, 1 / (2 * N), 1, 1]

def witt_polynomial_coordinate_condition (a N p : ℕ) [Fact p.Prime] (G : (WittVector p (padic_matrix_set_transform p))[X][X]) (m0 : WittVector p (padic_matrix_set_transform p))
    (ζ : Fin 5 → WittVector p (padic_matrix_set_transform p)) : Prop :=
  ∃ P : Pol_101 (padic_matrix_set_transform p) not_independent_of_single_generator, P ∈ weight_filtration_1 p not_independent_of_single_generator (padic_matrix_set_transform p) 1 (polynomial_degree_bound_1 a N) ∧ P ∈ weight_filtration_1 p not_independent_of_single_generator (padic_matrix_set_transform p) (wt a N) (galois_double_theta_translate a N) ∧
    P ∈ (Submodule.span (padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p not_independent_of_single_generator (padic_matrix_set_transform p) (MvPolynomial.X 0) ^ (galois_double_theta_translate a N + 1)} ⊔
        associated_submodule_2 p (padic_matrix_set_transform p) 2 (polynomial_degree_bound_1 a N)
          (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (exists_universal_support_polynomial p not_independent_of_single_generator (padic_matrix_set_transform p)) (lie_representation_of_adjoint_generation a N G m0 q))) *
      weight_filtration_1 p not_independent_of_single_generator (padic_matrix_set_transform p) 1 (polynomial_degree_bound_1 a N) ∧
    ev (padic_matrix_set_transform p) not_independent_of_single_generator ζ P ≠ 0

structure Num_100 (a N l p : ℕ) [Fact p.Prime] (G : (WittVector p (padic_matrix_set_transform p))[X][X]) (m0 : WittVector p (padic_matrix_set_transform p))
    (ζ : Fin 5 → WittVector p (padic_matrix_set_transform p)) : Prop where
  shape : ValuativeRankOneBounds a N G
  data : Data_1 a N l (G.map (mapRingHom witt_constant_coeff_1))
  minimal_relation_of_independent_eval : Irreducible (G.map (mapRingHom (witt_constant_coeff_1 (p := p) (K := padic_matrix_set_transform p))))
  scaled_ball_mean_le_integral : (isi_100 (G.map (mapRingHom witt_constant_coeff_1)) (derivative (G.map (mapRingHom witt_constant_coeff_1)))).eval
    (witt_constant_coeff_1 (ζ 0) / witt_constant_coeff_1 (ζ 2) ^ (2 * N)) ≠ 0
  x0 : witt_constant_coeff_1 (ζ 0) ≠ 0
  wei_121 : witt_constant_coeff_1 (ζ 2) ≠ 0
  m0' : witt_constant_coeff_1 m0 ≠ 0
  rel : ∀ q, MvPolynomial.eval ζ (lie_representation_of_adjoint_generation a N G m0 q) = 0

def witt_polynomial_nonvanishing_condition : Prop := ∀ (a N l p : ℕ) [Fact p.Prime], polynomial_degree_bound_1 a N < p →
  ∀ (G : (WittVector p (padic_matrix_set_transform p))[X][X]) (m0 : WittVector p (padic_matrix_set_transform p)) (ζ : Fin 5 → WittVector p (padic_matrix_set_transform p)),
    Num_100 a N l p G m0 ζ → witt_polynomial_coordinate_condition a N p G m0 ζ

def bivariate_height {F : Type} [Field F] [NumberField F] (G : F[X][X]) : ℝ := ∑ i ∈ G.support, D.hU_1 (G.coeff i)

def weighted_submodule_criterion : Prop := ∀ (a N l d : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X])
  (S : Finset (HeightOneSpectrum (𝓞 F))) (s t : F), Module.finrank ℚ F = d → Data_1 a N l G →
    Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → D.aeval_section_eq_inv_smul G t s = 0 →
    (∀ v ∉ S, v.valuation F t ≤ 1) →
    AbcStatement_1.ht t ≤ (30 * a * N ^ 2 * d : ℝ) ^ (17 * 10 ^ 7 * d) *
        (1 + bivariate_height G + Real.log (l + 1) + Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) +
      (30 * a * N ^ 2 * d : ℝ) ^ (31 * 10 ^ 14 * d)
def weighted_submodule_condition : Prop := witt_polynomial_nonvanishing_condition → weighted_submodule_criterion

end w_arith.IntegralPoints_1
