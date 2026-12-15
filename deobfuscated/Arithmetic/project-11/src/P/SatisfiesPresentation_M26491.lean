import P.TorusApproximationOfLinearMaps_M47533
import P.CommonFormallyEtaleHypersurfaceChart_M56347

noncomputable section

namespace ExplicitBounds_1.PolynomialDifferential_3
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def satisfies_presentation_1 {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B) (c : γ →
    S)
    (T : Fin s → S) (Θ : S) (v : Φ → S) : Prop :=
  IsUnit (eval_sum_vars c T 𝓜.dl) ∧ eval_parameter_polynomial c T Θ 𝓜.W = 0 ∧
    ∀ f, eval_sum_vars c T 𝓜.dl * v f = eval_parameter_polynomial c T Θ (𝓜.el f)

def polynomial_filtration_condition_7 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν] [Fintype κ] [DecidableEq κ]
    (Φ : MultivariatePolynomial_2.Mri_100 S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
    (∀ i a, MultivariatePolynomial_2.witt_coefficient_condition Φ c m ((N i).coeff a)) →
    (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
      ∃ η : WittCoordinateLift p ν (Pol_101 S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
        (η i).coeff j ∈ weighted_polynomial_submodule_1 p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
        (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (exists_ring_maps_with_nilpotent_images p J k : ℤ))) ∧
        (η i - eval₂ (WittVector.map C) (Sum.elim η (exists_universal_support_polynomial p _ S)) (N i)).coeff j ∈ weighted_polynomial_submodule_1 p _ S 1 t

def bivariate_height_condition_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
    (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → IntegralPolynomialModel.witt_congruent n (g.eval θ) 0
        →
    IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ IntegralPolynomialModel.witt_congruent n
        θ' θ

def polynomial_model_principle : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ] (n k : ℕ)
    (R : IntegralPolynomialModel.polynomial_coordinate_index K n ζ), 0 < n → R ∈ weight_filtration_1 p _ K 1 k → ∃ R' : IntegralPolynomialModel.polynomial_coordinate_index K
        n (Option ζ),
      R' ∈ weighted_polynomial_subspace p _ K 1 (n * k : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : WittCoordinateLift p ζ S),
        ev K _ (fun o : Option ζ => o.elim 1 y * x) R' =
          (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def polynomial_extension_condition_14 : Prop :=
  ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B) (I : Ideal (MvPolynomial γ
      ℤ)),
    presentation_ideal_condition_1 𝓜 I → presentation_ideal_condition 𝓜 I → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type)
        [Field K]
      [CharP K p] (n t : ℕ) (c : γ → WittVector p K), 0 < n → vanishes_on_ideal I c →
      ∃ ρ : WittCoordinateLift p Φ (Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n Φ) fun _ : Fin s => n),
        (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
          ∀ J, ((ρ f).coeff j).coeff J ∈ weight_filtration_1 p _ K 1 (N * finrank_adjoin_le_card_of_galois_labels p 1 J)) ∧
        ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : WittCoordinateLift p (Fin s) A) (Θ : WittVector p A)
          (v : WittCoordinateLift p Φ A),
          satisfies_presentation_1 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
          (∀ J : Mat_100 fun _ : Fin s => n, t ≤ finrank_adjoin_le_card_of_galois_labels p 1 J → ev K _ ε (monomial J 1) = 0) →
          ∃ (scale_eq_1 : WittVector p A) (v' : WittCoordinateLift p Φ A),
            satisfies_presentation_1 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) scale_eq_1 v' ∧
            ∀ f, IntegralPolynomialModel.witt_congruent n (v' f) (v f *
              (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2)
                (ρ f)))

def witt_polynomial_weight_bound : Prop :=
  ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B) (I : Ideal (MvPolynomial γ
      ℤ)),
    presentation_ideal_condition_1 𝓜 I → presentation_ideal_condition 𝓜 I → ∀ n : ℕ, 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p), vanishes_on_ideal I c →
      ∀ Q₀ : IntegralPolynomialModel.polynomial_coordinate_index (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Fin s), Q₀ ≠ 0 → Q₀ ∈ weight_filtration_1 p _ _ 1 k →
        ∃ (m : ℕ) (Q A : Fin m → IntegralPolynomialModel.polynomial_coordinate_index (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Fin s))
          (h : MvPolynomial (Fin s) (PrimeLocalAnalysis.padic_matrix_set_transform p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
          disjoint_average_norm_dist_bounds p _ _ h = ∑ i, A i * Q i ∧
          ∀ i, A i ∈ weight_filtration_1 p _ _ 1 e ∧ ∀ (κ : height_bound_with_error.FramedExponentData Φ B s) (l E : ℕ) R₀, R₀ ∈ weight_filtration_1 p _ _ 1 k
              →
            κ.CommonFormallyEtaleHypersurfaceChart 𝓜 l E p n c Q₀ R₀ →
            ∃ R, R ∈ weight_filtration_1 p _ _ 1 e ∧
              height_bound_with_error.FramedExponentData.CommonFormallyEtaleHypersurfaceChart 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

end ExplicitBounds_1.PolynomialDifferential_3
