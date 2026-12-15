module
public import P.WittCoordinateLift_M07304
public import Q.ArithmeticAction_M31110

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def filtered_witt_bound {S : Type} [CommRing S] (Φ : Mri_100 S) (α : ℕ) (γ : ℤ) (m : ℕ) (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F ((γ + α * j) * (p : ℤ) ^ j)

def polynomial_relation_hypothesis : Prop := ∀ (S : Type) [CommRing S] [CharP S p] (Φ : Mri_100 S) (α m : ℕ), Monotone Φ.F →
  (∃ Ψ : Mri_100 (WittVector p S), Monotone Ψ.F ∧ ∀ γ a, a ∈ Ψ.F γ ↔ filtered_witt_bound p Φ α γ m a) ∧
  (∀ γ a, witt_coefficient_condition Φ γ m a → filtered_witt_bound p Φ α γ m a ∧ (a.coeff 0 = 0 → filtered_witt_bound p Φ α (γ - α) m a)) ∧
  ∀ γ (ι : Type) (t : Finset ι) (a : ι → WittVector p S), (∀ i ∈ t, filtered_witt_bound p Φ α γ m (a i)) →
    ∀ j, 1 ≤ j → j ≤ m →
      (∑ i ∈ t, a i).coeff j - ∑ i ∈ t, (a i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j)

def polynomial_substitution_condition_26 : Prop := ∀ (Λ W σ : Type) [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ] (c : Λ →+* W)
  (Ψ : Mri_100 W) (κ δ g : ℕ) (a h : σ → W) (P : MvPolynomial σ Λ), Monotone Ψ.F → (∀ x, c x ∈ Ψ.F 0) →
  (∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) → P.totalDegree ≤ g →
  eval₂ c a P ∈ Ψ.F ((κ * g : ℕ) : ℤ) ∧
    eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i ∈ Ψ.F ((κ * g : ℕ) - 2 * (δ : ℤ))

def witt_eval_coefficient_formula : Prop := ∀ (Λ S σ : Type) [CommRing Λ] [CommRing S] [CharP S p] [Fintype σ] [DecidableEq σ]
  (c : Λ →+* WittVector p S) (a : σ → WittVector p S) (P : MvPolynomial σ Λ) (j : ℕ),
  (eval₂ c a P).coeff (j + 1) = ∑ i, (eval₂ c a (pderiv i P)).coeff 0 ^ p ^ (j + 1) * (a i).coeff (j + 1) +
    (eval₂ c (fun i => OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j (a i)) P).coeff (j + 1)

def polynomial_iteration_condition_2 : Prop := polynomial_substitution_condition_26 → witt_eval_coefficient_formula p

def relative_degree_index {s : ℕ} (g : ℕ) (i₀ i : Fin s) : ℕ := if i = i₀ then 4 * g else 8 * g

def multiindex_coefficient_1 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (b : Fin s × Fin m →₀ ℕ) : ℤ :=
  x - α * Finsupp.weight (siegel_family_bound p) b + ∑ i, (relative_degree_index g i₀ i : ℤ) * Finsupp.weight (block_coordinate_index p i) b

def filtered_coordinate_coefficients {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialGrowthFiltration K R s H) {m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ)
    (Q : GradedVanishingFiltration R s m) : Prop :=
  ∀ b, (multiindex_coefficient_1 p g α i₀ x b < 0 → Q.coeff b = 0) ∧ Q.coeff b ∈ Φ.F (multiindex_coefficient_1 p g α i₀ x b).toNat

def polynomial_degree_condition_21 : Prop := ∀ (s H m g α : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : PolynomialGrowthFiltration K R s H) (i₀ : Fin s),
  ∃ Ψ : Mri_100 (GradedVanishingFiltration R s m), Monotone Ψ.F ∧ (∀ x Q, Q ∈ Ψ.F x ↔ filtered_coordinate_coefficients p K Φ g α i₀ x Q) ∧
    (∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D) ∧
    ∀ v : Fin s × Fin m, X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - relative_degree_index g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))

def polynomial_degree_condition_3 : Prop := ∀ (s g H m : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : PolynomialGrowthFiltration K R s H) (y : R)
  (ξ : Fin s → R) (E : WittPolynomialWitness p K Φ g y ξ), 0 < g → ∃ η : Fin m → GradedVanishingFiltration R s m,
    (∀ α ≥ 8 * g, ∀ j : Fin m, filtered_coordinate_coefficients p K Φ g α E.i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (E.M' ^ p ^ ((j : ℕ) + 1)) * η j)) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A),
      Y.coeff 0 = f y → (∀ i, (x i).coeff 0 = f (ξ i)) →
      (∀ j ≤ m, (witt_polynomial_eval p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η j)

def has_polynomial_relation : Prop := polynomial_relation_hypothesis p → polynomial_substitution_condition_26 → witt_eval_coefficient_formula p → polynomial_degree_condition_21 p K → polynomial_degree_condition_3 p K

def admissible_bidegree {s m : ℕ} (l y w₀ : ℕ) (b : Fin s × Fin m →₀ ℕ) : Prop :=
  (∀ i, |(Finsupp.weight (block_coordinate_index p i) b : ℤ) - l * p ^ m| ≤ y * p ^ m) ∧
    Finsupp.weight (siegel_family_bound p) b ≤ w₀ ∧ w₀ ≤ Finsupp.weight (siegel_family_bound p) b + y * p ^ m

def pair_cost_le_of_minimal {R : Type} [CommRing R] {s m : ℕ} (i₀ : Fin s) (η : Fin m → GradedVanishingFiltration R s m) (M' : R) (N : ℕ)
    (Q : GradedVanishingFiltration R s m) : GradedVanishingFiltration R s m :=
  C (M' ^ N) * aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) Q

def frame_polynomial_condition : Prop := ∀ (s H m g l c w₀ D : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : PolynomialGrowthFiltration K R s H)
  (i₀ : Fin s) (M M' : R) (η : Fin m → GradedVanishingFiltration R s m) (Q : GradedVanishingFiltration R s m), M * M' = 1 → M ∈ Φ.F g → M' ∈ Φ.F g →
  (∀ α ≥ 8 * g, ∀ j : Fin m, filtered_coordinate_coefficients p K Φ g α i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
    (C (M' ^ p ^ ((j : ℕ) + 1)) * η j)) →
  (∀ b ∈ Q.support, admissible_bidegree p l c w₀ b) → (∀ b, Q.coeff b ∈ Φ.F D) →
  weighted_polynomial_relation_1 (siegel_family_bound p) w₀ (pair_cost_le_of_minimal i₀ η M' (l * p ^ m) Q) ∧
    ∀ y ≥ c, ∀ b, admissible_bidegree p l y w₀ b → (pair_cost_le_of_minimal i₀ η M' (l * p ^ m) Q).coeff b ∈ Φ.F (D + 25 * g * s * y * p ^ m)

def polynomial_frame_bound : Prop := polynomial_degree_condition_21 p K → frame_polynomial_condition p K

def polynomial_coordinate_transform_1 {R : Type} [CommRing R] {s m : ℕ} (ξ coordinate_values : Fin s → R) (N : ℕ) (Q : GradedVanishingFiltration R s m) : GradedVanishingFiltration R s m :=
  C ((∏ i, coordinate_values i) ^ N) * aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q

def eval_scaled_variables_identity : Prop := ∀ (s H m l c w₀ D : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : PolynomialGrowthFiltration K R s H)
  (ξ coordinate_values : Fin s → R) (Q : GradedVanishingFiltration R s m),
  (∀ i, ξ i * coordinate_values i = 1 ∧ ξ i ∈ Φ.F 1 ∧ coordinate_values i ∈ Φ.F 1) → (∀ b ∈ Q.support, admissible_bidegree p l c w₀ b) →
  (∀ b, Q.coeff b ∈ Φ.F D) →
  weighted_polynomial_relation_1 (siegel_family_bound p) w₀ (polynomial_coordinate_transform_1 p ξ coordinate_values (l * p ^ m) Q) ∧
    (∀ b, (polynomial_coordinate_transform_1 p ξ coordinate_values (l * p ^ m) Q).coeff b ∈ Φ.F (D + s * c * p ^ m)) ∧
    ∀ (A : Type) [CommRing A] (f : R →+* A) (x : Fin s × Fin m → A), eval₂ f x Q =
      f (∏ i, ξ i) ^ (l * p ^ m) *
        eval₂ f (fun v => x v * f (coordinate_values v.1) ^ p ^ ((v.2 : ℕ) + 1)) (polynomial_coordinate_transform_1 p ξ coordinate_values (l * p ^ m) Q)

def prime_characteristic_field_condition : Prop := ∀ (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s) (Q : GradedVanishingFiltration R s m),
  (∀ N, weighted_polynomial_relation_1 (siegel_family_bound p) N Q → weighted_polynomial_relation_1 (siegel_family_bound p) N (graded_coordinate_endomorphism p R m e i₀ Q)) ∧
  (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) → ∀ b, (graded_coordinate_endomorphism p R m e i₀ Q).coeff b ∈ V) ∧
  ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A), eval₂ f v' (graded_coordinate_endomorphism p R m e i₀ Q) =
    eval₂ f (fun v => ((exi_110 p 1 (fun j => v' (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
      (if v.1 = i₀ then 1 else exi_110 p 1 fun j => v' (v.1, j)) : WittVector p A)).coeff ((v.2 : ℕ) + 1)) Q

open Classical in
def monomial_weight_sum {s m : ℕ} (x : ENNReal) (A : (Fin s × Fin m →₀ ℕ) → Prop) : ENNReal :=
  ∑' b, if A b then x ^ Finsupp.weight (siegel_family_bound p) b else 0

def exists_finite_nonzero_monomial_weight_sum : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
  monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧ monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤

def monomial_weight_sum_tail_bound : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * monomial_weight_sum p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (block_coordinate_index p i) b) ≤
      4 * monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True)

def pair_cost_specialization_condition : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ y * monomial_weight_sum p (m := 2 ^ l) x (fun b => Finsupp.weight (block_coordinate_index p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True)

def monomial_weight_sum_inequality : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
  monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧ monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤ ∧
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * monomial_weight_sum p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (block_coordinate_index p i) b) ≤
      4 * monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
    2 ^ y * monomial_weight_sum p (m := 2 ^ l) x (fun b => Finsupp.weight (block_coordinate_index p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True)

def weighted_frame_condition : Prop := ∀ (s g n₀ l c' : ℕ), 0 < s → 0 < g → 0 < n₀ → 2 * 2 ^ l ≤ p →
  100 * n₀ * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
  let m := 2 ^ l; let c := 4 * c'
  ∃ w₀ : ℕ, n₀ * ((∑ᶠ (y : ℕ) (_ : c < y), {b : Fin s × Fin m →₀ ℕ | admissible_bidegree p l y w₀ b ∧ ¬ admissible_bidegree p l (y - 1) w₀ b}.ncard *
        (52 * g * s ^ 2 * y * p ^ m) ^ s) +
      ∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s), {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (siegel_family_bound p) b ≤ w₀ ∧
        (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (block_coordinate_index p i₀) b}.ncard * (52 * g * s ^ 2 * c * p ^ m) ^ s) <
    {b : Fin s × Fin m →₀ ℕ | admissible_bidegree p l c w₀ b}.ncard * (p ^ m + 1) ^ s

def polynomial_family_compatibility : Prop := monomial_weight_sum_inequality p → weighted_frame_condition p

def polynomial_system_condition_53 : Prop := ∀ (U R ι : Type) [AddCommGroup U] [Module K U] [Module.Finite K U] [AddCommGroup R]
  [Module K R] [Fintype ι] (st : ι → ℕ) (f : ι → U →ₗ[K] R) (W : ι → Submodule K R), (∀ n, Module.Finite K (W n)) →
  (∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) →
  ∑ n, Module.finrank K (W n) < Module.finrank K U → ∃ u ≠ 0, ∀ n, f n u = 0

def iterate_frame_filtration {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ} {Φ : PolynomialGrowthFiltration K R s H} {B : Type}
    [DecidableEq B] (𝒯 : FramePoleData p K Φ g B) (η : B → Fin m → GradedVanishingFiltration R s m) (N : ℕ) (Q₀ : GradedVanishingFiltration R s m) :
    ℕ → B → GradedVanishingFiltration R s m
  | 0, _ => Q₀
  | n + 1, β => if h : β = 𝒯.root then Q₀ else
      pair_cost_le_of_minimal (𝒯.pos β) (η β) (𝒯.E β h).M' N (iterate_frame_filtration 𝒯 η N Q₀ n (𝒯.par β))

def eval_jacobian_power_identity : Prop := ∀ (s g H m N : ℕ) (B R : Type) [DecidableEq B] [CommRing R] [Algebra K R]
  (Φ : PolynomialGrowthFiltration K R s H) (𝒯 : FramePoleData p K Φ g B) (η : B → Fin m → GradedVanishingFiltration R s m),
  (∀ β (h : β ≠ 𝒯.root) (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A)
      (x : Fin s → WittVector p A), Y.coeff 0 = f (𝒯.ξ (𝒯.par β) (𝒯.pos β)) → (∀ i, (x i).coeff 0 = f (𝒯.ξ β i)) →
      (∀ j ≤ m, (witt_polynomial_eval p K (fun o : Option (Fin s) => o.elim Y x) (𝒯.E β h).P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η β j)) →
  ∀ (Q₀ : GradedVanishingFiltration R s m) (A : Type) [CommRing A] [Algebra K A] (z : 𝒯.WittCoordinateLift p K m A) (β : B),
    eval₂ z.f.toRingHom (fun v => (z.x 𝒯.root v.1).coeff ((v.2 : ℕ) + 1)) Q₀ =
      z.f (𝒯.jac β) ^ N *
        eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1)) (iterate_frame_filtration p K 𝒯 η N Q₀ (𝒯.rk β) β)

def multivariate_polynomial_of_frame_conditions : Prop := polynomial_degree_condition_3 p K → frame_polynomial_condition p K → eval_scaled_variables_identity p K → prime_characteristic_field_condition p K →
  weighted_frame_condition p → polynomial_system_condition_53 K → eval_jacobian_power_identity p K → witt_lift_polynomial_condition p K

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
