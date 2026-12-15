import P.ExistsFiniteFiberOffExceptionalSet_M82468

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.ResidueIndices
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel

def mordell_prime_power_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → augmented_index_sum) (z : σ → ℝ) (α γ : σ) (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π : ℝ),
    CharZeroCoordinateData Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y ρ →
    Nonempty (ApproximateRootTranslations Z α γ y ρ k N H (2 * π + 2 * H * Real.exp (z γ - z α)))

def nonempty_approximate_root_translations : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → augmented_index_sum) (α γ : σ) (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π' : ℝ),
    (∀ δ, Loc (Z δ)) → 0 ≤ π' → (∀ v, valuation_bound_weighted_family (exists_computable_theta_level Z) (exists_computable_theta_level (update_index_pair Z α γ 1 (N v))) ≤ π') → Function.Injective N →
    (∀ v, |N v| ≤ H) → 1 ≤ H → A.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y ρ → Nonempty (ApproximateRootTranslations Z α γ y ρ k N H π')

def valuation_bound_update_index_pair : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → augmented_index_sum) (α γ : σ) (I I' : Finset prime_measure_index) (x c π : ℝ) (χ : ℤ),
    α ≠ γ → DisjointConjugateSupports (fun _ : Unit => Z α) (fun _ => x) I' → Disjoint I I' → (∀ δ, δ ≠ α → DependsOn (Z δ) (I : Set prime_measure_index)) →
    thi_100 (fun ω => Real.exp c < |(Z γ ω : ℝ)|) ≤ π → valuation_bound_weighted_family (exists_computable_theta_level Z) (exists_computable_theta_level (update_index_pair Z α γ 1 χ)) ≤ π + 2 * |(χ : ℝ)| * Real.exp (c - x)

def prime_reduction_condition_1 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → augmented_index_sum} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : ApproximateRootTranslations Z α γ y ρ k N H π') (s : ℤ × ℤ), F.AffineRelationSystem s → F.E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin s)

def modular_congruence_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → augmented_index_sum} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : ApproximateRootTranslations Z α γ y ρ k N H π') {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (s : ℤ × ℤ),
    A.type_a_weight_parity_condition y → F.AffineRelationSystem s → A.type_a_weight_parity_condition (F.exi_113 s) ∧ weighted_atlas_transform.is_bounded_integral_filtration (F.exi_113 s) (k * ρ) ∧ (F.exi_113 s).mul_volume_ball_le_lintegral_of_circle_average = k * y.mul_volume_ball_le_lintegral_of_circle_average ∧
      d.D (F.exi_113 s) ≤ F.norm_sum_le_homogeneous_card S + (k * ρ : ℝ) ^ 2 * ht s

def local_test_eq_of_affine_relations : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → augmented_index_sum} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : ApproximateRootTranslations Z α γ y ρ k N H π') (s s' : ℤ × ℤ), F.AffineRelationSystem s → F.AffineRelationSystem s' → isi_100 (F.exi_113 s).exists_maximal_ideal_of_valuation = isi_100 (F.exi_113 s').exists_maximal_ideal_of_valuation

def residue_weight_bounds_1 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → augmented_index_sum} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : ApproximateRootTranslations Z α γ y ρ k N H π') {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (s : ℤ × ℤ) (a : σ × Fin n → ℝ≥0) (e p m T : ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.type_a_weight_parity_condition y → PeriodicSubmodule S Z a y e p m →
    weight_vector_condition (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2 * k + 8 ≤ S.pmin ∧ 2 * H < S.pmin → F.AffineRelationSystem s →
    ht s + Real.log (H + 1) ≤ T →
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := paired_integrals_eq_diagonal n S.κ (fun j => a (α, j)) - paired_integrals_eq_diagonal n S.κ (fun j => a (γ, j)) + S.residue_map k (∑ x, (a x : ℝ))
    let m' := m + 4 * (k * ρ) * F.norm_sum_le_homogeneous_card S / S.η + 2 * (k + 1) * T
    PeriodicSubmodule S (update_index_pair Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.exi_113 s) (δ / k + √(2 * μ / k)) (p - π') m' ∧
      ∀ m'', Inv_100 S Z (p - π') m'' → m' + m'' < S.W.card →
        k * g_of_lefschetz_and_symmetric_operators S a 0 ^ 2 - μ - δ * g_of_lefschetz_and_symmetric_operators S a 0 ≤ isi_100 (F.exi_113 s).exists_maximal_ideal_of_valuation * g_of_lefschetz_and_symmetric_operators S a 0 ∧ isi_100 (F.exi_113 s).exists_maximal_ideal_of_valuation ≤ k * g_of_lefschetz_and_symmetric_operators S a 0 + δ

def sharp_mordell_bound_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n) (κ κ₁ : ℝ) (l : ℝ≥0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e e₀ b : ℝ)
    (E : σ → characteristic_locus → ZMod (p ^ n)) (N : Fin k → ℤ) (s₁ s₂ : ℤ) (u : Fin k → W.M.F) (x : W.M.F),
    IndependentSumAdditivity ζ κ κ₁ l → independent_sum_pair_condition ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → siegel_uniformization_1 (fun ω α => E α ω) →
    Function.Injective (fun v => (N v : ZMod p)) → ¬ (p : ℤ) ∣ s₂ →
    (∀ v, dist (u v) (ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a) ≤ e₀) →
    dist x (perfect_field_interpolant (K := AlgebraicClosure (ZMod p)) p (fun v => residue_point_over_closure (N v : ZMod p)) u (residue_point_over_closure ((s₁ : ZMod p) / s₂))) ≤ b →
    let adjoin_complex_parameters := Function.update E α fun ω => (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω
    let r := isi_100 (ζ E a)
    let δ := k * e₀ + b
    let μ := paired_integrals_eq_diagonal n κ (fun j => a (α, j)) - paired_integrals_eq_diagonal n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ matrix_family_bilinear_form x (ζ adjoin_complex_parameters a) ∧ dist ((k : ℝ≥0)⁻¹ • x) (ζ adjoin_complex_parameters a) ≤ δ / k + √(2 * μ / k) ∧
      isi_100 x ≤ k * r + δ

def residue_mod_prime_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → augmented_index_sum} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : ApproximateRootTranslations Z α γ y ρ k N H π') {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (s : ℤ × ℤ) (T : ℝ),
    F.AffineRelationSystem s → 2 * H < S.pmin → ht s + Real.log (H + 1) ≤ T →
    S.hol_101 (4 * (k * ρ) * F.norm_sum_le_homogeneous_card S / S.η + 2 * (k + 1) * T) fun P =>
      ¬ ((P : ℕ) : ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v : ZMod P)) ∧
      (∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0) ∧
      dist (A.map_105 P (F.exi_113 s)) (perfect_field_interpolant (K := AlgebraicClosure (ZMod P)) P (fun v => residue_point_over_closure (N v : ZMod P))
        (fun v => A.map_105 P (F.E.z v)) (residue_point_over_closure ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η)

def prime_weighted_distance_estimate : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → augmented_index_sum} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : ApproximateRootTranslations Z α γ y ρ k N H π') {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n),
    A.type_a_weight_parity_condition y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.norm_sum_le_homogeneous_card S) ∧
      ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u →
        let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (m • (k : ℝ≥0)⁻¹ • F.exi_113 (0, 1))) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (m • (k : ℝ≥0)⁻¹ • F.exi_113 ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (isi_100 (F.exi_113 (0, 1)).exists_maximal_ideal_of_valuation / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)

def mordell_prime_residue_condition : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0), 0 ≤ κ → weight_vector_condition a a' →
    0 ≤ paired_integrals_eq_diagonal n κ a - paired_integrals_eq_diagonal n κ a' ∧ paired_integrals_eq_diagonal n κ a - paired_integrals_eq_diagonal n κ a' ≤ n * κ

def sharp_mordell_and_prime_conditions : Prop := sharp_mordell_bound_1 ∧ residue_mod_prime_condition ∧ nonempty_approximate_root_translations ∧ valuation_bound_update_index_pair ∧ mordell_prime_power_condition ∧ prime_reduction_condition_1 ∧ modular_congruence_condition ∧ local_test_eq_of_affine_relations ∧ residue_weight_bounds_1 ∧ prime_weighted_distance_estimate ∧ mordell_prime_residue_condition

def modular_prime_condition_6 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → augmented_index_sum} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : ApproximateRootTranslations Z α γ y ρ k N H π') {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (b C : ℕ) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    FiniteScaleParameters S b J t → ContainsSpecialLinear_1 n b C S.c₀ J t → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.type_a_weight_parity_condition y → PeriodicSubmodule S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → weight_vector_condition (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k : ℝ) ≤ t ^ 9 → (H : ℝ) ≤ t ^ 10 → (ρ : ℝ) ≤ t ^ (b + 16) →
    d.D y ≤ J ^ (5 / 4 : ℝ) → F.AffineRelationSystem s → ht s ≤ J ^ (3 / 2 : ℝ) →
    F.norm_sum_le_homogeneous_card S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.exi_113 s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      PeriodicSubmodule S (update_index_pair Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.exi_113 s) (e + 1 + S.lam * √(n / k)) (p - π') (m + J ^ 5)

def prime_residue_property : Prop := sharp_mordell_bound_1 ∧ residue_mod_prime_condition ∧ mordell_prime_power_condition ∧ prime_reduction_condition_1 ∧ modular_congruence_condition ∧ local_test_eq_of_affine_relations ∧ residue_weight_bounds_1 ∧ prime_weighted_distance_estimate ∧ mordell_prime_residue_condition

def modular_generating_condition : Prop := modular_prime_condition_6

end w_arith.E.ResidueIndices
