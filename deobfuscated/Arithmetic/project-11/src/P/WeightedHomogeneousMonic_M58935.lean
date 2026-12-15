import P.AdjointRelationOfTraceSqEq_M13756
import P.DisjointAverageNormDistBounds_M58801
import P.ExistsMonicDivisionDegreeBound_M40876
import P.AffineRelationSystem_M56484
import P.ExistsBoundedIntEvalNeZero_M71008
import P.MatrixListProdBound_M52671

noncomputable section
namespace ExplicitBounds_1.Curves_1
open NumberField Polynomial Ari_102 w_arith.D Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section
variable {R : Type} [CommRing R]

def expand_to_five_variables (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 5) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 5), 2]).toRingHom (MvPolynomial.X 1)

def auxiliary_polynomial_pair (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![expand_to_five_variables G,
    MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]

end

structure WeightedHomogeneousMonic {R : Type} [CommRing R] (a N : ℕ) (G : (MvPolynomial (Fin 2) R)[X]) :
    Prop where
  monic : G.Monic
  natDegree_eq : G.natDegree = N
  coeff_is_homogeneous : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

structure PointedSingularEtaleChart {K : Type} [Field K] (a N : ℕ) (G : (OrthogonalTripotentDecomposition K)[X]) (α β : K)
    (lam : OrthogonalTripotentDecomposition K) : Prop where
  one_le : 1 ≤ a
  two_le : 2 ≤ N
  singular_etale_chart_2 : CommonFormallyEtaleHypersurfaceChart a N G
  lambda_homogeneous : lam.IsHomogeneous (a - 1)
  irreducible : Irreducible G
  exists_polynomials_for_divisors : ∀ h : OrthogonalTripotentDecomposition K, h ∣ exists_residue_specialization G (derivative G) →
    h ∣ exists_residue_specialization G (specialize_bivariate_coeffs_2 G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def polynomial_size_bound_1 (a N : ℕ) : ℕ := 8 * a * N ^ 2

def bidegree_bound (a N : ℕ) : ℕ := polynomial_size_bound_1 a N * (a * N + 2) + 2 * a * (N - 1)

def augmented_bidegree_bound (a N : ℕ) : ℕ := bidegree_bound a N + 100 * a ^ 2 * N ^ 4 + 5

def polynomial_size_bound_by_degree (a N d : ℕ) : ℕ := 2 * (d + 1) * augmented_bidegree_bound a N

def weight_vector (a : ℕ) : Fin 5 → ℝ := ![1, a, 1, 1, 1]

abbrev five_variable_exponents : Fin 5 → ℕ := fun _ => 2

def witt_constant_coeff {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K :=
  WittVector.constantCoeff

def number_field_uniformity : Prop :=
  ∀ (a N p : ℕ) [Fact p.Prime], augmented_bidegree_bound a N < p →
  ∀ (G : (MvPolynomial (Fin 2) (WittVector p (padic_matrix_set_transform p)))[X]) (m0 : WittVector p (padic_matrix_set_transform p))
    (ζ : Fin 5 → WittVector p (padic_matrix_set_transform p)) (α β : padic_matrix_set_transform p) (lam : OrthogonalTripotentDecomposition (padic_matrix_set_transform p)),
    WeightedHomogeneousMonic a N G →
    PointedSingularEtaleChart a N (G.map (MvPolynomial.map witt_constant_coeff)) α β lam →
    MvPolynomial.eval ![0, 1] (exists_residue_specialization (G.map (MvPolynomial.map witt_constant_coeff))
      (derivative (G.map (MvPolynomial.map witt_constant_coeff)))) ≠ 0 →
    MvPolynomial.eval ![witt_constant_coeff (ζ 0), witt_constant_coeff (ζ 2)]
      (exists_residue_specialization (G.map (MvPolynomial.map witt_constant_coeff))
        (derivative (G.map (MvPolynomial.map witt_constant_coeff)))) ≠ 0 →
    witt_constant_coeff (ζ 0) ≠ 0 → witt_constant_coeff m0 ≠ 0 →
    (∀ q, MvPolynomial.eval ζ (auxiliary_polynomial_pair G m0 q) = 0) →
    ∃ P : Pol_101 (padic_matrix_set_transform p) five_variable_exponents, P ∈ weight_filtration_1 p five_variable_exponents (padic_matrix_set_transform p) 1 (augmented_bidegree_bound a N) ∧
      P ∈ weight_filtration_1 p five_variable_exponents (padic_matrix_set_transform p) (weight_vector a) (bidegree_bound a N) ∧
      P ∈ (Submodule.span (padic_matrix_set_transform p)
            {disjoint_average_norm_dist_bounds p five_variable_exponents (padic_matrix_set_transform p) (MvPolynomial.X 0) ^ (bidegree_bound a N + 1)} ⊔
          w_arith.associated_submodule_2 p (padic_matrix_set_transform p) 2 (augmented_bidegree_bound a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (exists_universal_support_polynomial p five_variable_exponents (padic_matrix_set_transform p))
              (auxiliary_polynomial_pair G m0 q))) *
        weight_filtration_1 p five_variable_exponents (padic_matrix_set_transform p) 1 (augmented_bidegree_bound a N) ∧
      ev (padic_matrix_set_transform p) five_variable_exponents ζ P ≠ 0

def exists_nonvanishing_witt_evaluation : Prop :=
  ∀ (a N d k p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (σ : Fin d → (R →+* WittVector p (padic_matrix_set_transform p)))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (z : Fin 5 → R) (h_loc_20110 : ℝ), 0 ≤ h_loc_20110 →
    2 * d * augmented_bidegree_bound a N ≤ k →
    (∀ i, ∃ P : Pol_101 (padic_matrix_set_transform p) five_variable_exponents, P ∈ weight_filtration_1 p five_variable_exponents (padic_matrix_set_transform p) 1 (augmented_bidegree_bound a N) ∧
      P ∈ weight_filtration_1 p five_variable_exponents (padic_matrix_set_transform p) (weight_vector a) (bidegree_bound a N) ∧
      P ∈ (Submodule.span (padic_matrix_set_transform p)
            {disjoint_average_norm_dist_bounds p five_variable_exponents (padic_matrix_set_transform p) (MvPolynomial.X 0) ^ (bidegree_bound a N + 1)} ⊔
          w_arith.associated_submodule_2 p (padic_matrix_set_transform p) 2 (augmented_bidegree_bound a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (exists_universal_support_polynomial p five_variable_exponents (padic_matrix_set_transform p))
              (auxiliary_polynomial_pair (G.map (MvPolynomial.map (σ i))) (σ i m0) q))) *
        weight_filtration_1 p five_variable_exponents (padic_matrix_set_transform p) 1 (augmented_bidegree_bound a N) ∧
      ev (padic_matrix_set_transform p) five_variable_exponents (fun l => σ i (z l)) P ≠ 0) →
    ∃ PairedRepresentationBounds ∈ w_arith.null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (padic_matrix_set_transform p) 2 k
        (fun q => MvPolynomial.eval₂ ((WittVector.map MvPolynomial.C).comp (σ q.2))
          (fun l => exists_universal_support_polynomial p (fun _ : Fin 5 × Fin d => 2) (padic_matrix_set_transform p) (l, q.2)) (auxiliary_polynomial_pair G m0 q.1))
        (fun q => (fun l => h_loc_20110 * weight_vector a l) q.1) (fun _ => d * bidegree_bound a N * h_loc_20110)
        (fun j _ => (∏ i, disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.X ((fun _ : ℕ => (0 : Fin 5)) j, i))) ^
          (fun _ : ℕ => bidegree_bound a N + 1) j) 1,
      ev (padic_matrix_set_transform p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) PairedRepresentationBounds ≠ 0

def number_field_bound_spec (continuous_dbar_norm_sq_sum : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F), Data_1 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((continuous_dbar_norm_sq_sum a N d * (J₀ + Q + 1) : ℕ) : ℝ) *
        (1 + bivariate_coefficient_height G + AbcStatement_1.ht α + AbcStatement_1.ht β + hP_1 lam +
          Real.log |(discr F : ℝ)|) < AbcStatement_1.ht t →
    ∃ (J : ℝ) (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (h_loc_20110 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ h_loc_20110 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ h_loc_20110 * weight_vector a l * J ∧
        h_loc_20110 * weight_vector a l ≤ 1 / 5) ∧
      (∀ i, (auxiliary_polynomial_pair rational_matrix_algebra_extension_condition m0 i).totalDegree ≤ polynomial_size_bound_by_degree a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((auxiliary_polynomial_pair rational_matrix_algebra_extension_condition m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (auxiliary_polynomial_pair rational_matrix_algebra_extension_condition m0 i) = 0) ∧
      w_arith.derivation_finset_prod (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * bidegree_bound a N * h_loc_20110 : ℝ) + 1 / polynomial_size_bound_by_degree a N d ≤
        (bidegree_bound a N + 1 : ℕ) * (w_arith.derivation_finset_prod (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ w_arith.derivation_finset_prod M ≤ polynomial_size_bound_by_degree a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)), ¬ (p : ℤ) ∣ M →
        polynomial_size_bound_by_degree a N d < p →
        ∃ (α' β' : padic_matrix_set_transform p) (h_loc_24045 : OrthogonalTripotentDecomposition (padic_matrix_set_transform p)),
          WeightedHomogeneousMonic a N (rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)) ∧
          PointedSingularEtaleChart a N ((rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff))
            α' β' h_loc_24045 ∧
          MvPolynomial.eval ![0, 1]
            (exists_residue_specialization ((rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff))
              (derivative ((rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff))))
                ≠ 0 ∧
          MvPolynomial.eval ![witt_constant_coeff (σ (z 0)), witt_constant_coeff (σ (z 2))]
            (exists_residue_specialization ((rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff))
              (derivative ((rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff))))
                ≠ 0 ∧
          witt_constant_coeff (σ (z 0)) ≠ 0 ∧ witt_constant_coeff (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l))
            (auxiliary_polynomial_pair (rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)) (σ m0) q) = 0

def arithmetic_bound_with_constant (cS : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N m a : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → 3 ≤ a * (N - 1) →
    (m = a * N ∨ m + 1 = a * N) → ∀ f : F[X], Squarefree f → f.natDegree = m →
      ∃ (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F), Data_1 a N G α β lam ∧
        bivariate_coefficient_height G + AbcStatement_1.ht α + AbcStatement_1.ht β + hP_1 lam ≤
          cS N m * (1 + hU_1 f) ∧
        ∀ s t : F, s ^ N = f.eval t → G.eval₂ (MvPolynomial.eval ![1, t]) s = 0

def scaled_observable_condition (scaled_observable_family : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 4 ≤ N → ∀ G : MvPolynomial (Fin 3) F,
    Smooth_1 N G →
    ∃ (G' : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F), Data_1 1 N G' α β lam ∧
      bivariate_coefficient_height G' + AbcStatement_1.ht α + AbcStatement_1.ht β + hP_1 lam ≤
        scaled_observable_family N * (1 + hP_1 G) ∧
      ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
        AbcStatement_1.ht (P j / P i) ≤ scaled_observable_family N * (1 + hP_1 G) ∨
        ∃ s t : F, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧
          AbcStatement_1.ht (P j / P i) ≤ scaled_observable_family N * (1 + hP_1 G + AbcStatement_1.ht t)

end ExplicitBounds_1.Curves_1
