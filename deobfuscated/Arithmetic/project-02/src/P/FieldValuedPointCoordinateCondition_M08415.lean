import P.WittComponentTransform_M08000

noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
open Ari_102.Pri_101.PolynomialElimination_2 Ari_102.Pri_101.PolynomialElimination_2.PolynomialExpansion
  Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents MvPolynomial

def polynomial_atlas_condition_14 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (A : Type) [CommRing A], (p : A) = 0 → ∀ (z : WittCoordinateLift p ι A) (l : ι) (i : ℕ) (x : A),
    ev A dep z (factorial_mem_prime_of_log_norm_bound p dep c l i x) = witt_coordinate_eval_1 c (dep l) (witt_component_transform p i (z l)) x

def polynomial_zero_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ), residue_character dep c K (integer_witt_lift p K z) = integer_weight_polynomial p dep c K z

def constant_coeff_residue_character_eq_one : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [CommRing K] (y : WittCoordinateLift p ι K), c 0 = 1 → constantCoeff (residue_character dep c K y) = 1

def gen_residue_character_eq_eval_prod : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (ν : ι → ℕ → A) (M : ℕ),
    c 0 = 1 → (∀ l i, dep l ≤ i → ν l i = 0) → (∀ l, dep l ≤ M) → ∀ y : WittCoordinateLift p ι K,
      gen dep K ν (residue_character dep c K y) =
        ev A dep (WittCoordinateLift.map (algebraMap K A) y) (∏ l, ∏ i ∈ Finset.range M, factorial_mem_prime_of_log_norm_bound p dep c l i (ν l i))

def exists_residue_character_linear_transfer : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (K : Type) [Field K] [CharP K p] [Infinite K] (c : ℕ → ℕ), WittExponentialCoefficients p c → ∀ N : ℝ, N ≤ p →
    ∃ π : Pol_101 K dep →ₗ[K] height_parameter_space p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : Mat_100 dep | S (exists_valuation_between_finsets p a)}).map π =
        exists_bounded_integral_polynomial p dep K N (restrictSupport K {a : Mat_100 dep | ¬ S (exists_ring_maps_with_nilpotent_images p a)})) ∧
      ∀ (y : WittCoordinateLift p ι K) (B M : Submodule K (Pol_101 K dep)), B.map π = exists_bounded_integral_polynomial p dep K N M →
        (B.map (LinearMap.mulLeft K (residue_character dep c K y))).map π =
          exists_bounded_integral_polynomial p dep K N (M.comap (trdeg_of_independent_coordinate_polynomials dep K y).toLinearMap)

def polynomial_nonvanishing_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] [Infinite K] (A E : Type) [CommRing A] [Algebra K A] [Ring E]
  [Algebra K E] (D : ℕ) (t : Mat_100 (relation_term_degree dep) →₀ E) (ht : PeriodicSubmodule p K t) (f : A →ₐ[K] E) (T : Pol_101 A (relation_term_degree dep)),
    WittExponentialCoefficients p c → (∀ I (β : RelationTerm dep), p ^ (D + β.1.2 + 1) ≤ exists_ring_maps_with_nilpotent_images p I β → t I = 0) → Function.Injective f →
    WittCharacter p T → (∀ I, f (T.coeff I) = t I) →
    (∀ y : WittCoordinateLift p (RelationTerm dep) K, f (ev A (relation_term_degree dep) (WittCoordinateLift.map (algebraMap K A) y) T) = val t y) →
    ∃ (n : RelationTerm dep → ℕ → A) (M : ℕ), FilteredNilpotentGenerators p (pro_100 ht f) D n ∧ (∀ β : RelationTerm dep, D + β.1.2 + 1 ≤ M) ∧
      ∀ x : WittCoordinateLift p (RelationTerm dep) K, val t x =
        f (∏ β, ∏ i ∈ Finset.range M, witt_coordinate_eval_1 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (witt_component_transform p i (x β))) (n β i))

def witt_relation_value_mem_filtration : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (F : Inv_100 K A (RelationTerm dep → ℕ)) (D : ℕ)
  (n : RelationTerm dep → ℕ → A), FilteredNilpotentGenerators p F D n → WittExponentialCoefficients p c → ∀ (β : RelationTerm dep) (ξ : WittVector p K),
    witt_relation_value c D n β ξ ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0

def witt_relation_value_product_formula : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (F : Inv_100 K A (RelationTerm dep → ℕ)) (D : ℕ)
  (n : RelationTerm dep → ℕ → A), FilteredNilpotentGenerators p F D n → WittExponentialCoefficients p c → ∀ (β : RelationTerm dep) (ξ : WittVector p K) (M : ℕ),
    D + β.1.2 + 1 ≤ M →
    (∏ i ∈ Finset.range M, witt_coordinate_eval_1 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (witt_component_transform p i ξ)) (n β i)) *
        witt_relation_value c D n β ξ =
      ∏ k ∈ Finset.range (β.1.2 + 1),
        witt_coordinate_eval_1 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (witt_component_transform p (D + k) ξ)) (n β (D + k))

def polynomial_vanishing_condition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] [PerfectRing K p] (A : Type) [CommRing A] [Algebra K A]
  (F : Inv_100 K A (RelationTerm dep → ℕ)) (D : ℕ) (n : RelationTerm dep → ℕ → A), FilteredNilpotentGenerators p F D n → WittExponentialCoefficients p c →
    ∀ (y : WittCoordinateLift p ι K) (x : WittCoordinateLift p (RelationTerm dep) K),
      (∀ β : RelationTerm dep, witt_component_transform p (D + β.1.2) (x β) = witt_component_transform p (dep β.1.1 - 1) (y β.1.1)) →
      ev A dep (WittCoordinateLift.map (algebraMap K A) y) (exists_galois_equivariant_injection p c D n) =
        ∏ β : RelationTerm dep, ∏ k ∈ Finset.range (β.1.2 + 1),
          witt_coordinate_eval_1 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (witt_component_transform p (D + k) (x β))) (n β (D + k))

def field_valued_point_coordinate_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A]
  (F : Inv_100 K A (RelationTerm dep → ℕ)) (D : ℕ) (n : RelationTerm dep → ℕ → A) (M : ℕ) (ν : ι → ℕ → A),
    FilteredNilpotentSystem p c F D n M ν → FilteredNilpotentGenerators p F D n → WittExponentialCoefficients p c → ∀ y : WittCoordinateLift p ι K,
      ∏ β : RelationTerm dep, witt_coordinate_eval_1 c (dep β.1.1) (WittVector.map (algebraMap K A) (witt_component_transform p (dep β.1.1 - 1 - β.1.2) (y β.1.1)))
          (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) - ev A dep (WittCoordinateLift.map (algebraMap K A) y) (exists_galois_equivariant_injection p c D n) ∈
        F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)

def polynomial_multiplicity_condition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (K : Type) [Field K] [CharP K p] [Infinite K] [PerfectRing K p] (c : ℕ → ℕ), WittExponentialCoefficients p c →
  ∀ (E : Type) [Ring E] [Algebra K E] (D : ℕ) (t : Mat_100 (relation_term_degree dep) →₀ E), PeriodicSubmodule p K t →
    (∀ I (β : RelationTerm dep), p ^ (D + β.1.2 + 1) ≤ exists_ring_maps_with_nilpotent_images p I β → t I = 0) →
    ∃ (ϱ : Pol_101 K dep →ₐ[K] E) (ν : RelationTerm dep → E), Lift p K D t (integer_weight_polynomial p dep c K) ϱ ν ∧
      ∀ (x : WittCoordinateLift p (RelationTerm dep) K) (y : WittCoordinateLift p ι K),
        (∀ β : RelationTerm dep, witt_component_transform p (D + β.1.2) (x β) = witt_component_transform p (dep β.1.1 - 1) (y β.1.1)) →
        ∃ J ∈ local_sq_error_cutoff_estimate p K t (fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2)),
          ϱ (residue_character dep c K y) - val t x * J ∈ local_sq_error_cutoff_estimate p K t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)

end w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
