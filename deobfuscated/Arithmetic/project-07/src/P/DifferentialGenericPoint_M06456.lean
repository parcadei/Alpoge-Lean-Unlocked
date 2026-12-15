module
public import P.CommonFormallyEtaleHypersurfaceChart_M18985
public import P.AnalyticCoordinateData_M99312

@[expose] public section

noncomputable section
namespace w_arith.V.local_taylor_congruence
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.ArithmeticReduction
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion MonicPlaneModel)
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData GrowthDualityHypotheses)

def DifferentialGenericPoint {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : ProjectiveImageCriterion γ s Φ B) (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S) :
    Prop := IsUnit (eval_nested_mv_polynomial c T 𝓜.dl) ∧ eval_polynomial_mv_polynomial c T Θ 𝓜.W = 0 ∧ ∀ f, eval_nested_mv_polynomial c T 𝓜.dl * v f = eval_polynomial_mv_polynomial c T Θ (𝓜.el f)

def support_coeff_mem_filtration : Prop := ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν] [Fintype κ] [DecidableEq κ]
  (Φ : MultivariatePolynomial_2.Mri_100 S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
  (∀ i a, MultivariatePolynomial_2.witt_coefficient_condition Φ c m ((N i).coeff a)) →
  (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
    ∃ η : WittCoordinateLift p ν (Pol_101 S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
      (η i).coeff j ∈ weighted_polynomial_submodule_1 p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
      (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (exists_ring_maps_with_nilpotent_images p J k : ℤ))) ∧
      (η i - eval₂ (WittVector.map C) (Sum.elim η (exists_universal_support_polynomial p _ S)) (N i)).coeff j ∈ weighted_polynomial_submodule_1 p _ S 1 t

def intermediate_field_integrality_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
  (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → MonicPlaneModel n (g.eval θ) 0 →
  IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ MonicPlaneModel n θ' θ

def mv_polynomial_degree_condition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ] (n k : ℕ)
  (R : AnalyticCoordinateData K n ζ), 0 < n → R ∈ weight_filtration_1 p _ K 1 k → ∃ R' : AnalyticCoordinateData K n (Option ζ), R' ∈ weighted_polynomial_subspace p _ K 1 (n * k : ℕ) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : WittCoordinateLift p ζ S),
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' = (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def polynomial_interpolation_condition_3 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  projective_ideal_condition 𝓜 I → projective_ideal_condition_1 𝓜 I → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → graded_configuration_bound I c → ∃ ρ : WittCoordinateLift p Φ (Pol_101 (AnalyticCoordinateData K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J, ((ρ f).coeff j).coeff J ∈ weight_filtration_1 p _ K 1 (N * finrank_adjoin_le_card_of_galois_labels p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : WittCoordinateLift p (Fin s) A) (Θ : WittVector p A) (v : WittCoordinateLift p Φ A),
        DifferentialGenericPoint 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : Mat_100 fun _ : Fin s => n, t ≤ finrank_adjoin_le_card_of_galois_labels p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (scale_eq_1 : WittVector p A) (v' : WittCoordinateLift p Φ A),
          DifferentialGenericPoint 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) scale_eq_1 v' ∧ ∀ f, MonicPlaneModel n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def polynomial_degree_condition_4 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  projective_ideal_condition 𝓜 I → projective_ideal_condition_1 𝓜 I → ∀ n t : ℕ, 0 < n → ∃ D' : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)), graded_configuration_bound I c → ∀ (κ : AdmissiblePolynomialFamily Φ B s) (l E k : ℕ) Q R,
    R ∈ weight_filtration_1 p _ _ 1 k → κ.CommonFormallyEtaleHypersurfaceChart 𝓜 l E p n c Q R → ∀ J, finrank_adjoin_le_card_of_galois_labels p 1 J ≤ t →
      ∃ R', R' ∈ weight_filtration_1 p _ _ 1 (k + D' : ℕ) ∧ κ.CommonFormallyEtaleHypersurfaceChart 𝓜 l (E + D') p n c (D p _ J Q) R'

def polynomial_degree_bound_5 : Prop := ∀ s n k : ℕ, 0 < n → ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : AnalyticCoordinateData K n (Fin s)), Q ≠ 0 → Q ∈ weight_filtration_1 p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → Mat_100 fun _ : Fin s => n) (A : Fin m → AnalyticCoordinateData K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ disjoint_average_norm_dist_bounds p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, finrank_adjoin_le_card_of_galois_labels p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ weight_filtration_1 p _ K 1 e

def exists_filtered_scaled_etale_chart : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  projective_ideal_condition 𝓜 I → projective_ideal_condition_1 𝓜 I → ∀ n : ℕ, 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p), graded_configuration_bound I c → ∀ Q₀ : AnalyticCoordinateData (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Fin s), Q₀ ≠ 0 →
    Q₀ ∈ weight_filtration_1 p _ _ 1 k → ∃ (m : ℕ) (Q A : Fin m → AnalyticCoordinateData (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Fin s))
      (h : MvPolynomial (Fin s) (PrimeLocalAnalysis.padic_matrix_set_transform p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ disjoint_average_norm_dist_bounds p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ weight_filtration_1 p _ _ 1 e ∧ ∀ (κ : AdmissiblePolynomialFamily Φ B s) (l E : ℕ) R₀, R₀ ∈ weight_filtration_1 p _ _ 1 k → κ.CommonFormallyEtaleHypersurfaceChart 𝓜 l E p n c Q₀ R₀ →
        ∃ R, R ∈ weight_filtration_1 p _ _ 1 e ∧ AdmissiblePolynomialFamily.CommonFormallyEtaleHypersurfaceChart 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def polynomial_degree_of_growth_duality : Prop := GrowthDualityHypotheses → mv_polynomial_degree_condition_3
def polynomial_interpolation_of_integral_filtration : Prop := support_coeff_mem_filtration → intermediate_field_integrality_condition → polynomial_interpolation_condition_3
def degree_condition_of_interpolation_and_degree : Prop := polynomial_interpolation_condition_3 → mv_polynomial_degree_condition_3 → polynomial_degree_condition_4
def polynomial_degree_bound_of_degree_condition : Prop := mv_polynomial_degree_condition_3 → polynomial_degree_bound_5
def polynomial_domain_condition : Prop := polynomial_degree_condition_4 → polynomial_degree_bound_5 → exists_filtered_scaled_etale_chart

theorem polynomial_property_of_compatible_family (growth_duality_hypotheses_of_size_bounds : GrowthDualityHypotheses) (fixed : support_coeff_mem_filtration) (lift : intermediate_field_integrality_condition) (clear : polynomial_degree_of_growth_duality)
    (witt_polynomial_lift_2 : polynomial_interpolation_of_integral_filtration) (taylor : degree_condition_of_interpolation_and_degree) (effective_form_of_lift : polynomial_degree_bound_of_degree_condition) (family : polynomial_domain_condition) :
    exists_filtered_scaled_etale_chart := family (taylor (witt_polynomial_lift_2 fixed lift) (clear growth_duality_hypotheses_of_size_bounds)) (effective_form_of_lift (clear growth_duality_hypotheses_of_size_bounds))

end w_arith.V.local_taylor_congruence
