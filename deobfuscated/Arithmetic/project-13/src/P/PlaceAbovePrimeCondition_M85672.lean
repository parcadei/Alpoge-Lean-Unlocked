import P.IndependentTriple_M91498

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.IntegralZeroSetBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel

def residue_lifting_condition_2 : Prop :=
  ∀ {Γ : Type} (E : characteristic_locus → Γ) (I K K' : Finset prime_measure_index) (g : configuration_permutation_subgroup), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K : Finset prime_measure_index) : Set prime_measure_index) → PrimeLocalAnalysis.residue_index_sets_compatible g K K' →
        Indep E (PrimeLocalAnalysis.fin_110 I) →
    Indep (prime_power_lift_condition_reindex g E) E ∧ Indep (PrimeLocalAnalysis.exi_114 (prime_power_lift_condition_reindex g E) E) (PrimeLocalAnalysis.fin_110 I)

def prime_place_residue_matrix_condition : Prop :=
  ∀ {X : Type} [MetricSpace X] [MulAction configuration_permutation_subgroup X] [IsIsometricSMul configuration_permutation_subgroup X] {Γ : Type} (E : characteristic_locus → Γ)
      (w : X) (g g' : configuration_permutation_subgroup),
    (∀ h : configuration_permutation_subgroup, prime_power_lift_condition_reindex h E = E → h • w = w) → Indep (prime_power_lift_condition_reindex g E) E → Indep (prime_power_lift_condition_reindex g' E) E → dist w (g • w) =
        dist w (g' • w)

def residue_estimate_condition_1 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} (y : A.M.F), A.type_a_weight_parity_condition y → ∀ N : Finset prime_measure_index, ∃ (g : configuration_permutation_subgroup) (N' : Finset prime_measure_index),
      Disjoint N N' ∧
    dist y (g • y) ^ 2 = 2 * isi_100 y.exists_maximal_ideal_of_valuation ^ 2 ∧
    ∀ {Γ : Type} (E : characteristic_locus → Γ), DependsOn E (N : Set prime_measure_index) → DependsOn (prime_power_lift_condition_reindex g E) (N' : Set prime_measure_index)

def orbit_sum_and_distance_bounds : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (I : Finset prime_measure_index) (y : A.M.F) (e m : ℝ),
    S.wit_100 y → mem_valuation_relation_of_basis_power S I y e m → 0 ≤ e → m + 2 * S.prime_density_constant < S.W.card →
    ∃ g : configuration_permutation_subgroup, permutation_support_condition I g ∧ isi_100 (y ⊞₂ g • y).exists_maximal_ideal_of_valuation ≤ Real.sqrt 2 * isi_100 y.exists_maximal_ideal_of_valuation + (4 * e + S.trdeg_of_independent_coordinate_polynomials) ∧
      mem_valuation_relation_of_basis_power S I (y ⊞₂ g • y) (2 * e + S.trdeg_of_independent_coordinate_polynomials) (m + S.prime_density_constant)

def place_above_prime_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (I : Finset prime_measure_index) (Φ : A.M.F → ℝ) (a a' μ : ℝ),
    ApproximateInvariantBounds S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.prime_density_constant →
    ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D e m : ℝ), A.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y ρ → d.D y ≤ D →
        2 ^ j * ρ ≤ S.ThetaAdditionLaw →
      2 ^ j * (D + 2 * S.c₀ * (S.ThetaAdditionLaw : ℝ) ^ 2) ≤ S.auxiliary_matrix_minor → mem_valuation_relation_of_basis_power S I y e m → 0 ≤ e →
          m + 2 * j * S.prime_density_constant < S.W.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + 2 * a') * isi_100 y.exists_maximal_ideal_of_valuation + 4 * j * (a + 2 * a') * (e + S.trdeg_of_independent_coordinate_polynomials) + μ

def residue_class_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (I : Finset prime_measure_index) (y : A.M.F) (e m e' m' : ℝ),
    mem_valuation_relation_of_basis_power S I y e m → e ≤ e' → m ≤ m' → mem_valuation_relation_of_basis_power S I y e' m'

def exists_independent_modular_observables : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → augmented_index_sum) (I I' : Finset prime_measure_index)
      (E₀ : σ → characteristic_locus → ZMod q)
    (p : ℝ), (∀ α, DependsOn (V α) (I' : Set prime_measure_index)) → Disjoint I I' → modular_observable_condition q V E₀ p →
    ∃ E : σ → characteristic_locus → ZMod q, modular_observable_condition q V E p ∧ Indep (fun ω α => E α ω) (PrimeLocalAnalysis.fin_110 I)

def prime_residue_property_2 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (I : Finset prime_measure_index) (F : σ → augmented_index_sum)
    (g : configuration_permutation_subgroup) (y : A.M.F) (e p m m' : ℝ), algebraic_coordinate_polynomial_condition S F y e p m → IndependentTriple S I F g p m' →
        mem_valuation_relation_of_basis_power S I (g⁻¹ • y) e (m + m')

def modular_orbit_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ]
    (F : σ → augmented_index_sum) (Z : τ → augmented_index_sum) (w : rational_place_family A n τ) (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    backward_orbit_bound_1 S Z w y e p m → is_equivariant_submodule_map S w →
    S.hol_101 m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (F α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Z β ω : ZMod ((P : ℕ) ^ n))) →
    algebraic_coordinate_polynomial_condition S F y e p (m + m')

def prime_reduction_condition_19 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → augmented_index_sum) (y y' : A.M.F)
    (e e' p m m' : ℝ), algebraic_coordinate_polynomial_condition S F y e p m → algebraic_coordinate_polynomial_condition S F y' e' p m' → S.wit_100 y → S.wit_100 y' →
    algebraic_coordinate_polynomial_condition S F (y ⊞₂ y') (e + e' + S.trdeg_of_independent_coordinate_polynomials) p (m + m' + S.prime_density_constant)

def algebraic_coordinate_condition_smul : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → augmented_index_sum) (y : A.M.F)
    (e p m : ℝ) (ξ : ℝ≥0), algebraic_coordinate_polynomial_condition S F y e p m → algebraic_coordinate_polynomial_condition S F (ξ • y) (ξ * e) p m

def algebraic_coordinate_condition_of_dist_le : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → augmented_index_sum) (y y' : A.M.F)
    (e e' p m : ℝ), algebraic_coordinate_polynomial_condition S F y e p m → dist y' y ≤ e' → algebraic_coordinate_polynomial_condition S F y' (e + e') p m

def algebraic_coordinate_condition_mono : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → augmented_index_sum) (y : A.M.F)
    (e p m e' p' m' : ℝ), algebraic_coordinate_polynomial_condition S F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → algebraic_coordinate_polynomial_condition S F y e' p' m'

def modular_compatibility_condition_1 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → augmented_index_sum) (y : A.M.F)
    (e p m : ℝ) (φ : ℝ → ℝ) (hφ : Ari_102.Mri_100.ThresholdIndexedPath φ), LipschitzWith 1 φ →
    algebraic_coordinate_polynomial_condition S F y e p m → algebraic_coordinate_polynomial_condition S F (Ari_102.Mri_100.comp φ hφ y) e p m

def prime_congruence_condition_19 : Prop :=
  residue_lifting_condition_2 ∧ prime_place_residue_matrix_condition ∧ residue_estimate_condition_1 ∧ orbit_sum_and_distance_bounds ∧ place_above_prime_condition ∧ residue_class_condition ∧
  exists_independent_modular_observables ∧ prime_residue_property_2 ∧ modular_orbit_condition ∧ prime_reduction_condition_19 ∧ algebraic_coordinate_condition_smul ∧ algebraic_coordinate_condition_of_dist_le ∧ algebraic_coordinate_condition_mono ∧
      modular_compatibility_condition_1

end w_arith.E.IntegralZeroSetBounds
