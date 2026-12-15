import P.ExistsMonicDivisionDegreeBound_M40876
import P.VanishingOfOppositeLinearForms_M23309

noncomputable section
namespace w_arith.D
open NumberField Polynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section
variable {R : Type} [CommRing R]
def reindex_block_relation (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 5) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 5), 2]).toRingHom (MvPolynomial.X 1)
def lie_representation_of_adjoint_generation (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![reindex_block_relation G, MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]
end

structure WeightedMonicPolynomial {R : Type} [CommRing R] (a N : ℕ) (G : (MvPolynomial (Fin 2) R)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

structure SingularChartParameters {K : Type} [Field K] (a N : ℕ) (G : (OrthogonalTripotentDecomposition K)[X]) (α β : K) (lam : OrthogonalTripotentDecomposition K) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : CommonFormallyEtaleHypersurfaceChart a N G
  homogeneous_pred : lam.IsHomogeneous (a - 1)
  minimal_relation_of_independent_eval : Irreducible G
  R : ∀ h : OrthogonalTripotentDecomposition K, h ∣ exists_residue_specialization G (derivative G) → h ∣ exists_residue_specialization G (specialize_bivariate_coeffs_2 G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def cross_ratios_in_subfield (a N : ℕ) : ℕ := 8 * a * N ^ 2
def degree_sum_le_cubic_bound (a N : ℕ) : ℕ := cross_ratios_in_subfield a N * (a * N + 2) + 2 * a * (N - 1)
def polynomial_degree_bound_1 (a N : ℕ) : ℕ := degree_sum_le_cubic_bound a N + 100 * a ^ 2 * N ^ 4 + 5
def self_pairing_eq_one_of_not_isomorphic (a N d : ℕ) : ℕ := 2 * (d + 1) * polynomial_degree_bound_1 a N
def wt (a : ℕ) : Fin 5 → ℝ := ![1, a, 1, 1, 1]
abbrev not_independent_of_single_generator : Fin 5 → ℕ := fun _ => 2
def witt_constant_coeff_1 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K := WittVector.constantCoeff

def witt_polynomial_nonvanishing_condition : Prop :=
  ∀ (a N p : ℕ) [Fact p.Prime], polynomial_degree_bound_1 a N < p →
  ∀ (G : (MvPolynomial (Fin 2) (WittVector p (padic_matrix_set_transform p)))[X]) (m0 : WittVector p (padic_matrix_set_transform p)) (ζ : Fin 5 → WittVector p (padic_matrix_set_transform p))
    (α β : padic_matrix_set_transform p) (lam : OrthogonalTripotentDecomposition (padic_matrix_set_transform p)), WeightedMonicPolynomial a N G →
    SingularChartParameters a N (G.map (MvPolynomial.map witt_constant_coeff_1)) α β lam →
    MvPolynomial.eval ![0, 1] (exists_residue_specialization (G.map (MvPolynomial.map witt_constant_coeff_1)) (derivative (G.map (MvPolynomial.map witt_constant_coeff_1)))) ≠ 0 →
    MvPolynomial.eval ![witt_constant_coeff_1 (ζ 0), witt_constant_coeff_1 (ζ 2)]
      (exists_residue_specialization (G.map (MvPolynomial.map witt_constant_coeff_1)) (derivative (G.map (MvPolynomial.map witt_constant_coeff_1)))) ≠ 0 →
    witt_constant_coeff_1 (ζ 0) ≠ 0 → witt_constant_coeff_1 m0 ≠ 0 →
    (∀ q, MvPolynomial.eval ζ (lie_representation_of_adjoint_generation G m0 q) = 0) →
    ∃ P : Pol_101 (padic_matrix_set_transform p) not_independent_of_single_generator, P ∈ weight_filtration_1 p not_independent_of_single_generator (padic_matrix_set_transform p) 1 (polynomial_degree_bound_1 a N) ∧ P ∈ weight_filtration_1 p not_independent_of_single_generator (padic_matrix_set_transform p) (wt a) (degree_sum_le_cubic_bound a N) ∧
      P ∈ (Submodule.span (padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p not_independent_of_single_generator (padic_matrix_set_transform p) (MvPolynomial.X 0) ^ (degree_sum_le_cubic_bound a N + 1)} ⊔
          associated_submodule_2 p (padic_matrix_set_transform p) 2 (polynomial_degree_bound_1 a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (exists_universal_support_polynomial p not_independent_of_single_generator (padic_matrix_set_transform p)) (lie_representation_of_adjoint_generation G m0 q))) *
        weight_filtration_1 p not_independent_of_single_generator (padic_matrix_set_transform p) 1 (polynomial_degree_bound_1 a N) ∧
      ev (padic_matrix_set_transform p) not_independent_of_single_generator ζ P ≠ 0

def analytic_domain_condition_1 : Prop :=
  ∀ (a N d k p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (σ : Fin d → (R →+* WittVector p (padic_matrix_set_transform p)))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (z : Fin 5 → R) (h_loc_20110 : ℝ), 0 ≤ h_loc_20110 → 2 * d * polynomial_degree_bound_1 a N ≤ k →
    (∀ i, ∃ P : Pol_101 (padic_matrix_set_transform p) not_independent_of_single_generator, P ∈ weight_filtration_1 p not_independent_of_single_generator (padic_matrix_set_transform p) 1 (polynomial_degree_bound_1 a N) ∧ P ∈ weight_filtration_1 p not_independent_of_single_generator (padic_matrix_set_transform p) (wt a) (degree_sum_le_cubic_bound a N) ∧
      P ∈ (Submodule.span (padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p not_independent_of_single_generator (padic_matrix_set_transform p) (MvPolynomial.X 0) ^ (degree_sum_le_cubic_bound a N + 1)} ⊔
          associated_submodule_2 p (padic_matrix_set_transform p) 2 (polynomial_degree_bound_1 a N) (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (exists_universal_support_polynomial p not_independent_of_single_generator (padic_matrix_set_transform p))
            (lie_representation_of_adjoint_generation (G.map (MvPolynomial.map (σ i))) (σ i m0) q))) *
        weight_filtration_1 p not_independent_of_single_generator (padic_matrix_set_transform p) 1 (polynomial_degree_bound_1 a N) ∧
      ev (padic_matrix_set_transform p) not_independent_of_single_generator (fun l => σ i (z l)) P ≠ 0) →
    ∃ PairedRepresentationBounds ∈ null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (padic_matrix_set_transform p) 2 k
        (fun q => MvPolynomial.eval₂ ((WittVector.map MvPolynomial.C).comp (σ q.2))
          (fun l => exists_universal_support_polynomial p (fun _ : Fin 5 × Fin d => 2) (padic_matrix_set_transform p) (l, q.2)) (lie_representation_of_adjoint_generation G m0 q.1))
        (fun q => (fun l => h_loc_20110 * wt a l) q.1) (fun _ => d * degree_sum_le_cubic_bound a N * h_loc_20110)
        (fun j _ => (∏ i, disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.X ((fun _ : ℕ => (0 : Fin 5)) j, i))) ^ (fun _ : ℕ => degree_sum_le_cubic_bound a N + 1) j) 1,
      ev (padic_matrix_set_transform p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) PairedRepresentationBounds ≠ 0

def uniform_triple_bound_condition (continuous_dbar_norm_sq_sum : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F), Data_1 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((continuous_dbar_norm_sq_sum a N d * (J₀ + Q + 1) : ℕ) : ℝ) *
        (1 + bivariate_coefficient_height G + AbcStatement_1.ht α + AbcStatement_1.ht β + hP_1 lam + Real.log |(discr F : ℝ)|) < AbcStatement_1.ht t →
    ∃ (J : ℝ) (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (h_loc_20110 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ h_loc_20110 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ h_loc_20110 * wt a l * J ∧ h_loc_20110 * wt a l ≤ 1 / 5) ∧
      (∀ i, (lie_representation_of_adjoint_generation rational_matrix_algebra_extension_condition m0 i).totalDegree ≤ self_pairing_eq_one_of_not_isomorphic a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((lie_representation_of_adjoint_generation rational_matrix_algebra_extension_condition m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (lie_representation_of_adjoint_generation rational_matrix_algebra_extension_condition m0 i) = 0) ∧
      derivation_finset_prod (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * degree_sum_le_cubic_bound a N * h_loc_20110 : ℝ) + 1 / self_pairing_eq_one_of_not_isomorphic a N d ≤ (degree_sum_le_cubic_bound a N + 1 : ℕ) * (derivation_finset_prod (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ derivation_finset_prod M ≤ self_pairing_eq_one_of_not_isomorphic a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)), ¬ (p : ℤ) ∣ M → self_pairing_eq_one_of_not_isomorphic a N d < p →
        ∃ (α' β' : padic_matrix_set_transform p) (h_loc_24045 : OrthogonalTripotentDecomposition (padic_matrix_set_transform p)), WeightedMonicPolynomial a N (rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)) ∧
          SingularChartParameters a N ((rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff_1)) α' β' h_loc_24045 ∧
          MvPolynomial.eval ![0, 1] (exists_residue_specialization ((rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff_1))
            (derivative ((rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff_1)))) ≠ 0 ∧
          MvPolynomial.eval ![witt_constant_coeff_1 (σ (z 0)), witt_constant_coeff_1 (σ (z 2))]
            (exists_residue_specialization ((rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff_1))
              (derivative ((rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff_1)))) ≠ 0 ∧
          witt_constant_coeff_1 (σ (z 0)) ≠ 0 ∧ witt_constant_coeff_1 (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l)) (lie_representation_of_adjoint_generation (rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)) (σ m0) q) = 0

end w_arith.D
