module
public import P.ExistsScaledComparisonMaps_M41403

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def graded_vanishing_condition {R : Type} [CommRing R] [Algebra K R] {s m : ℕ} (V : Submodule K R) (κ : ℕ) (q : GradedVanishingFiltration R s m)
    (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ configuration_set : MvPolynomial (polynomial_index_family_2 s m) R, (∀ a, configuration_set.coeff a ∈ V) ∧ weighted_polynomial_relation_1 (indexed_monomial_value p) κ configuration_set ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (x u' : Fin s → WittVector p A) (u : WittVector p A)
      (x' t : Fin s → A), (∀ i, (x i).coeff 0 * x' i = 1) → IsUnit (u.coeff 0) →
      (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j) →
      u.coeff 0 ^ N * eval₂ f.toRingHom (fun v => (x v.1).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q =
        eval₂ f.toRingHom (witt_coordinate_assignment p u u' t) configuration_set

def matrix_action_condition_1 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : GradedVanishingFiltration R s m),
  (∀ b, q.coeff b ∈ V) → weighted_polynomial_relation_1 (siegel_family_bound p) W q → graded_vanishing_condition p K V (2 * W) q 0 0 0

def polynomial_order_transfer : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : GradedVanishingFiltration R s m),
  (∀ b, q.coeff b ∈ V) → weighted_polynomial_relation_1 (siegel_family_bound p) W q → ∀ (e : Fin s → ℤ) (i₀ : Fin s) (N : ℕ), ¬ (p : ℤ) ∣ e i₀ →
    weighted_polynomial_relation_1 (block_coordinate_index p i₀) N (graded_coordinate_endomorphism p R m e i₀ q) → graded_vanishing_condition p K V (4 * W) q e 0 (min N W)

def scalar_extension_condition_2 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : GradedVanishingFiltration R s m),
  (∀ b, q.coeff b ∈ V) → weighted_polynomial_relation_1 (siegel_family_bound p) W q → ∀ e : Fin s → ℤ, graded_vanishing_condition p K V (2 * W) q e 1 W

def witt_normalized_pow_mod_prime_pow : Prop := ∀ (A : Type) [CommRing A] [CharP A p] (m : ℕ) (e : ℤ) (x u u' : WittVector p A) (x' a : A),
  x.coeff 0 * x' = 1 → u.coeff 0 * a = 1 → (∀ j ≤ m, (x * u ^ (-e).toNat).coeff j = (u ^ e.toNat * u').coeff j) →
  ∀ j ≤ m, (WittVector.teichmuller p x' * x).coeff j =
    ((WittVector.teichmuller p a * u) ^ (e % (p : ℤ) ^ m).toNat *
      (WittVector.teichmuller p (x' * u.coeff 0 ^ e.toNat * a ^ (-e).toNat) * u')).coeff j

def weighted_homogenization_eval2_identity : Prop := ∀ (R A ι κ : Type) [CommRing R] [CommRing A] (f : R →+* A) (d : ι → ℕ) (N : ℕ)
  (q : MvPolynomial ι R) (y : ι → A) (G : ι → MvPolynomial κ R) (z : κ → A) (i₀ : κ), weighted_polynomial_relation_1 d N q →
  (∀ v, z i₀ ^ d v * y v = eval₂ f z (G v)) →
  z i₀ ^ N * eval₂ f y q = eval₂ f z (∑ b ∈ q.support, C (q.coeff b) * X i₀ ^ (N - Finsupp.weight d b) *
    ∏ v ∈ b.support, G v ^ b v)

def polynomial_system_condition_1 : Prop := ∀ (s g ρ : ℕ) (R G : Type) [CommRing R] [Algebra K R] (T : Fin s → R) (gen : G → R)
  (δ : MvPolynomial (Fin s) K) (ω : Fin (ρ + 1) → R), ω 0 = 1 → IsUnit (aeval T δ) → δ.totalDegree ≤ g → 0 < g →
  (∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) K, (∀ b, (μ b).totalDegree ≤ g) ∧
    aeval T δ * gen x * ω a = ∑ b, aeval T (μ b) * ω b) →
  ∃ Φ : PolynomialGrowthFiltration K R s ((ρ + 1) * g ^ s), ∀ D, Φ.F D = (restrictTotalDegree G K D).map (aeval gen).toLinearMap

def specialization_of_order_transfer_and_extension : Prop := witt_lift_polynomial_condition p K → matrix_action_condition_1 p K → polynomial_order_transfer p K → scalar_extension_condition_2 p K →
  polynomial_system_condition_1 K → comparison_map_specialization_condition p K

def matrix_action_of_polynomial_relation : Prop := weighted_homogenization_eval2_identity → matrix_action_condition_1 p K

def weighted_polynomial_condition_13 : Prop := witt_normalized_pow_mod_prime_pow p → weighted_homogenization_eval2_identity → polynomial_order_transfer p K

def scalar_extension_of_support_and_relation : Prop := witt_normalized_pow_mod_prime_pow p → weighted_homogenization_eval2_identity → scalar_extension_condition_2 p K

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness
