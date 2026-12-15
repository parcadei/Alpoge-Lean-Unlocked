module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M98485
public import P.WeightedNormMulLe_M44174

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc
open Polynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.Core

def polynomial_saturation_condition_2 : Prop :=
  ∀ (B : Type) [CommRing B] (m a : B[X]), m.Monic → ∃ (t : B) (g : B[X]), g.natDegree ≤ m.natDegree ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] (χ : B →+* R) (ι : Type) [Fintype ι] (ρ : ι → R),
      Function.Injective ρ → m.map χ = ∏ i, (X - C (ρ i)) →
      χ t = ∑ i, a.eval₂ χ (ρ i) ∧ g.map χ = ∏ i, (X - C (a.eval₂ χ (ρ i)))) ∧
    ∀ (R : Type) [CommRing R] (χ : B →+* R), IsUnit (χ (g.coeff 0)) → IsCoprime (m.map χ) (a.map χ)

structure RootEnumerationCertificate (R η ζ A : Type) (E : ζ → Type) where
  s : ∀ i, A → E i
  exists_rational_intertwiner_of_weight_vanishing : ∀ i, E i → R
  ep' : ∀ i, E i → R
  z : ∀ i, E i → R
  f670928 : A → R
  be : A → R
  le_pow_of_exponent_le : A → R
  y : η → A → R
  ia : ζ → A → R
  ib : ζ → A → R
  vp : R
  β : R
  integral_field_realization_norm_of_coords : R

namespace RootEnumerationCertificate
variable {R η ζ A : Type} {E : ζ → Type} [CommRing R] [Fintype η] [Fintype ζ] [Fintype A]
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (T : RootEnumerationCertificate R η ζ A E)

def g' (i : ζ) (σ : E i) : R := ∏ σ' ∈ Finset.univ.erase σ, (T.exists_rational_intertwiner_of_weight_vanishing i σ - T.exists_rational_intertwiner_of_weight_vanishing i σ')

def polynomial_growth_and_local_extension (i : ζ) (a : E i → R) : R[X] := ∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (T.exists_rational_intertwiner_of_weight_vanishing i σ'))

def analytic_jet_coordinates : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → R := fun j a => T.f670928 a *
  j.elim ![1, T.vp, T.le_pow_of_exponent_le a] (Sum.elim (T.y · a) fun v => ![T.exists_rational_intertwiner_of_weight_vanishing v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)

def AffineRelationSystem (k₁ k₂ : ℕ) : Prop :=
  (∀ i a, T.ia i a * T.g' i (T.s i a) = T.vp ∧ T.ib i a * (T.ep' i (T.s i a) * T.g' i (T.s i a)) = T.vp) ∧
    (∀ a, T.le_pow_of_exponent_le a * T.β * T.vp ^ (k₁ + 1) = T.be a) ∧ T.integral_field_realization_norm_of_coords * ∑ a, T.f670928 a ^ k₂ = T.vp

def filtered_piece_le_homogeneous_image : Set R :=
  {t | t = T.integral_field_realization_norm_of_coords ∨
    (∃ i k, t = (∏ σ, (X - C (T.exists_rational_intertwiner_of_weight_vanishing i σ))).coeff k ∨ t = (T.polynomial_growth_and_local_extension i (T.ep' i)).coeff k ∨
      t = (T.polynomial_growth_and_local_extension i (T.ep' i * T.z i)).coeff k) ∨
    (∃ j k, t = (∏ a, (X - C (T.analytic_jet_coordinates j a))).coeff k) ∨
    ∃ μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ, (∀ j, μ j < Fintype.card A) ∧ t = ∑ a, ∏ j, T.analytic_jet_coordinates j a ^ μ j}
end RootEnumerationCertificate

def polynomial_fiber_hypothesis : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] [DecidableEq ι] (θ a : ι → R) (i : ι),
    (∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (θ σ'))).eval (θ i) =
      a i * ∏ σ' ∈ Finset.univ.erase i, (θ i - θ σ')

def scaled_value_mem_witt_evaluation_submodule : Prop :=
  ∀ (K S : Type) [Field K] [CommRing S] [Algebra K S] (ProductCoordinateModel : ℕ → Submodule K S) (η ι : Type) [Fintype η] [Fintype ι]
    (y : η → ι → S), Monotone ProductCoordinateModel → (1 : S) ∈ ProductCoordinateModel 0 → (∀ a b, ProductCoordinateModel a * ProductCoordinateModel b ≤ ProductCoordinateModel (a + b)) →
    (∀ a k, (∏ i, (X - C (y a i))).coeff k ∈ ProductCoordinateModel 1) →
    (∀ μ : η → ℕ, (∀ a, μ a < Fintype.card ι) → ∑ i, ∏ a, y a i ^ μ a ∈ ProductCoordinateModel 1) →
    ∀ (b : S) (k : ℕ) (μ : η → ℕ), b ∈ ProductCoordinateModel k → ∑ i, b * ∏ a, y a i ^ μ a ∈ ProductCoordinateModel (k + ∑ a, μ a + 1)

def mul_106 (c infinite_place_bounds_1 k : ℕ) : ℕ := 2 * c * (k + infinite_place_bounds_1) + 1

def polynomial_relation_condition_27 : Prop :=
  ∀ δ n : ℕ, ∃ isa_101 : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharP K p] [Field Ω] [Algebra K Ω] (infinite_place_bounds_1 k : ℕ) (η ζ A η' : Type)
    (E : ζ → Type) [Fintype η] [Fintype ζ] [Fintype A] [Nonempty A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (T : RootEnumerationCertificate (WittVector p Ω) η ζ A E) (r : η' → WittVector p Ω) (c₀ : Ω) (R : Pol_101 K fun _ : η ⊕ ζ => n),
    0 < n → (∀ i, Fintype.card (E i) ≤ δ) → T.AffineRelationSystem (isa_101 * infinite_place_bounds_1) (mul_106 isa_101 infinite_place_bounds_1 k) → T.vp.coeff 0 ≠ 0 →
    T.filtered_piece_le_homogeneous_image ⊆ Set.range r → R ∈ weight_filtration_1 p _ K 1 k → R ∈ weight_filtration_1 p _ K (Sum.elim 0 1) infinite_place_bounds_1 →
    (∀ a, c₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) →
    ∃ c₁ ∈ w_arith.V.SeparatingFormFamily.witt_evaluation_submodule p K n r (2 * mul_106 isa_101 infinite_place_bounds_1 k + 2 : ℕ), c₀ = T.β.coeff 0 ^ p ^ (n - 1) * c₁

def cyclotomic_coordinate_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n) (R : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ζ => n) (Ω : Type) [Field Ω]
    [Algebra (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) Ω] (j : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : σ ⊕ ν => n) →ₐ[Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p] Ω)
    (y : WittCoordinateLift p ζ Ω), 0 < n → Function.Injective j →
    (MvPolynomial.aeval (WittCoordinateLift.map j.toRingHom (exists_universal_support_polynomial p _ _)) D).coeff 0 = 0 ∨
      ((∀ w, MvPolynomial.aeval (WittCoordinateLift.map j.toRingHom (exists_universal_support_polynomial p _ _)) D * y w =
          MvPolynomial.aeval (WittCoordinateLift.map j.toRingHom (exists_universal_support_polynomial p _ _)) (b w)) ∧
        ev _ _ (fun l => WittCoordinateLift.map j.toRingHom (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => n) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) (.inl l)) Q₀ =
          (WittCoordinateLift.map j.toRingHom (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => n) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) (.inr i)).coeff 0 ^ p ^ (n - 1) *
            ev _ _ y R) →
    local_atlas_condition p n D b i Q₀ R

end w_arith.exists_symplectic_action_with_shift.Loc
