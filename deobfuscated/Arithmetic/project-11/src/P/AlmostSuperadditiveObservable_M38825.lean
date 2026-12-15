import P.SmoothHomogeneousFamily_M18426

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.PrimeConfigurations
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ}

def prime_measure_permutation_condition (I : Finset prime_measure_index) (g : configuration_permutation_subgroup) : Prop := ∃ K : Finset prime_measure_index, Disjoint I K ∧ Renaming g.1 K

def prime_cutoff_condition_1 (S : PrimeCutoffData d n) (I : Finset prime_measure_index) (y : A.M.F) (e m : ℝ) : Prop :=
  S.prime_interval_estimate m fun P => ∃ (Γ : Type) (E : characteristic_locus → Γ) (w : (A.res P).M.F), Indep E (PrimeLocalAnalysis.fin_110 I) ∧
    (∀ h : configuration_permutation_subgroup, prime_power_lift_condition_reindex h E = E → h • w = w) ∧ dist (A.map_105 P y) w ≤ e

def algebraic_coordinate_polynomial_condition (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → residue_measure) (y :
    A.M.F)
    (e p m : ℝ) : Prop :=
  S.prime_interval_estimate m fun P => ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), modular_event_bound ((P : ℕ) ^ n) F E p →
    ∃ w : (A.res P).M.F, (∀ h : configuration_permutation_subgroup, (∀ α, prime_power_lift_condition_reindex h (E α) = E α) → h • w = w) ∧ dist (A.map_105 P y) w ≤ e

def residue_measure_comparison (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset prime_measure_index)
    (F : σ → residue_measure) (g : configuration_permutation_subgroup) (p m : ℝ) : Prop :=
  S.prime_interval_estimate m fun P => ∃ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), modular_event_bound ((P : ℕ) ^ n) F E p ∧
    Indep (fun ω α => prime_power_lift_condition_reindex g⁻¹ (E α) ω) (PrimeLocalAnalysis.fin_110 I)

structure AlmostSuperadditiveObservable (S : PrimeCutoffData d n) (I : Finset prime_measure_index) (Φ : A.M.F → ℝ) (a a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.ArithmeticComplexityBounds y → S.ArithmeticComplexityBounds z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : configuration_permutation_subgroup) (y : A.M.F), prime_measure_permutation_condition I g → S.ArithmeticComplexityBounds y → Φ y - a' * isi_100 y.exists_maximal_ideal_of_valuation ≤ Φ (g • y)
  le : ∀ y : A.M.F, S.ArithmeticComplexityBounds y → Φ y ≤ a * isi_100 y.exists_maximal_ideal_of_valuation

def residue_permutation_condition : Prop :=
  ∀ {Γ : Type} (E : characteristic_locus → Γ) (I K K' : Finset prime_measure_index) (g : configuration_permutation_subgroup), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K : Finset prime_measure_index) : Set prime_measure_index) → PrimeLocalAnalysis.residue_index_sets_compatible g K K' →
      Indep E (PrimeLocalAnalysis.fin_110 I) →
    Indep (prime_power_lift_condition_reindex g E) E ∧ Indep (PrimeLocalAnalysis.exi_114 (prime_power_lift_condition_reindex g E) E) (PrimeLocalAnalysis.fin_110 I)

def residue_mass_condition_1 : Prop :=
  ∀ {X : Type} [MetricSpace X] [MulAction configuration_permutation_subgroup X] [IsIsometricSMul configuration_permutation_subgroup X] {Γ : Type} (E : characteristic_locus → Γ)
    (w : X) (g g' : configuration_permutation_subgroup), (∀ h : configuration_permutation_subgroup, prime_power_lift_condition_reindex h E = E → h • w = w) → Indep (prime_power_lift_condition_reindex g E) E →
    Indep (prime_power_lift_condition_reindex g' E) E → dist w (g • w) = dist w (g' • w)

def prime_measure_condition_33 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} (y : A.M.F), A.type_a_weight_parity_condition y → ∀ N : Finset prime_measure_index, ∃ (g : configuration_permutation_subgroup)
    (N' : Finset prime_measure_index), Disjoint N N' ∧ dist y (g • y) ^ 2 = 2 * isi_100 y.exists_maximal_ideal_of_valuation ^ 2 ∧
    ∀ {Γ : Type} (E : characteristic_locus → Γ), DependsOn E (N : Set prime_measure_index) → DependsOn (prime_power_lift_condition_reindex g E) (N' : Set prime_measure_index)

def modular_comparison_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) (I : Finset prime_measure_index) (y : A.M.F) (e m : ℝ),
    S.ArithmeticComplexityBounds y → prime_cutoff_condition_1 S I y e m → 0 ≤ e → m + 2 * S.residue_scale < S.finite_place_sum_bound.card →
    ∃ g : configuration_permutation_subgroup, prime_measure_permutation_condition I g ∧ isi_100 (y ⊞₂ g • y).exists_maximal_ideal_of_valuation ≤ Real.sqrt 2 * isi_100 y.exists_maximal_ideal_of_valuation + (4 * e +
        S.residue_constant_2) ∧
      prime_cutoff_condition_1 S I (y ⊞₂ g • y) (2 * e + S.residue_constant_2) (m + S.residue_scale)

def prime_residue_hypothesis_8 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) (I : Finset prime_measure_index) (Φ : A.M.F → ℝ) (a a'
      μ : ℝ),
    AlmostSuperadditiveObservable S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.residue_scale → ∀ (j : ℕ) (y : A.M.F) (ρ :
        ℕ)
      (D e m : ℝ), A.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y ρ → d.D y ≤ D → 2 ^ j * ρ ≤ S.unimodular_lift_bound_2 →
      2 ^ j * (D + 2 * S.combined_degree_bound_4 * (S.unimodular_lift_bound_2 : ℝ) ^ 2) ≤ S.height_error_term → prime_cutoff_condition_1 S I y
          e m → 0 ≤ e →
      m + 2 * j * S.residue_scale < S.finite_place_sum_bound.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + 2 * a') * isi_100 y.exists_maximal_ideal_of_valuation + 4 * j * (a + 2 * a') * (e +
          S.residue_constant_2) + μ

def residue_distribution_condition_2 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) (I : Finset prime_measure_index) (y : A.M.F) (e m e' m'
      : ℝ),
    prime_cutoff_condition_1 S I y e m → e ≤ e' → m ≤ m' → prime_cutoff_condition_1 S I y e' m'

def finite_modular_condition : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → residue_measure) (I I' : Finset
      prime_measure_index)
    (E₀ : σ → characteristic_locus → ZMod q) (p : ℝ), (∀ α, DependsOn (V α) (I' : Set prime_measure_index)) → Disjoint I I' →
    modular_event_bound q V E₀ p →
      ∃ E : σ → characteristic_locus → ZMod q, modular_event_bound q V E p ∧ Indep (fun ω α => E α ω) (PrimeLocalAnalysis.fin_110 I)

def prime_residue_invariance : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (I : Finset prime_measure_index) (F : σ → residue_measure) (g : configuration_permutation_subgroup) (y : A.M.F) (e p m m' : ℝ), algebraic_coordinate_polynomial_condition S F y e p m
        →
    residue_measure_comparison S I F g p m' → prime_cutoff_condition_1 S I (g⁻¹ • y) e (m + m')

def modular_reduction_condition_6 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    {τ : Type} [Fintype τ] [DecidableEq τ] (F : σ → residue_measure) (Z : τ → residue_measure) (w :
        meromorphic_valuation_condition_2.rational_place_family_1 A n τ) (y : A.M.F)
      (e p m m' : ℝ) (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    meromorphic_valuation_condition_2.period_derivation_condition S Z w y e p m → meromorphic_valuation_condition_2.prime_cutoff_compatible S w → S.prime_interval_estimate m'
        (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (F α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Z β ω : ZMod ((P : ℕ) ^ n))) →
    algebraic_coordinate_polynomial_condition S F y e p (m + m')

def modular_measure_bound : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → residue_measure) (y y' : A.M.F) (e e' p m m' : ℝ), algebraic_coordinate_polynomial_condition S F y e p m → algebraic_coordinate_polynomial_condition S F y' e' p
        m' →
    S.ArithmeticComplexityBounds y → S.ArithmeticComplexityBounds y' → algebraic_coordinate_polynomial_condition S F (y ⊞₂ y') (e + e' + S.residue_constant_2) p (m + m' +
        S.residue_scale)

def algebraic_coordinate_condition_smul : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → residue_measure) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0), algebraic_coordinate_polynomial_condition S F y e p m →
    algebraic_coordinate_polynomial_condition S F (ξ • y) (ξ * e) p m

def algebraic_coordinate_condition_of_dist_le : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → residue_measure) (y y' : A.M.F) (e e' p m : ℝ), algebraic_coordinate_polynomial_condition S F y e p m → dist y' y ≤ e' →
    algebraic_coordinate_polynomial_condition S F y' (e + e') p m

def algebraic_coordinate_condition_mono : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → residue_measure) (y : A.M.F) (e p m e' p' m' : ℝ), algebraic_coordinate_polynomial_condition S F y e p m → e ≤ e' → p' ≤ p → m
        ≤ m' →
    algebraic_coordinate_polynomial_condition S F y e' p' m'

def modular_compatibility_condition_1 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → residue_measure) (y : A.M.F) (e p m : ℝ) (φ : ℝ → ℝ) (hφ : Ari_102.Mri_100.ThresholdIndexedPath φ), LipschitzWith 1
        φ →
    algebraic_coordinate_polynomial_condition S F y e p m → algebraic_coordinate_polynomial_condition S F (Ari_102.Mri_100.comp φ hφ y) e p m

def residue_configuration_condition : Prop :=
  residue_permutation_condition ∧ residue_mass_condition_1 ∧ prime_measure_condition_33 ∧ modular_comparison_condition ∧ prime_residue_hypothesis_8 ∧ residue_distribution_condition_2 ∧
    finite_modular_condition ∧ prime_residue_invariance ∧ modular_reduction_condition_6 ∧ modular_measure_bound ∧ algebraic_coordinate_condition_smul ∧ algebraic_coordinate_condition_of_dist_le ∧
    algebraic_coordinate_condition_mono ∧ modular_compatibility_condition_1

end ExplicitBounds_1.PrimeConfigurations
