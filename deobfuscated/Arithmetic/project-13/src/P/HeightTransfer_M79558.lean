import P.InvariantSiegelFamily_M52416

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.SubmoduleLimitModel
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

def siegel_family_of_coordinate_data : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → augmented_index_sum) (z : σ → ℝ) (π : ℝ),
    CharZeroCoordinateData Z z π → Inv_100 S Z (π + ∑ α, 2 * Real.exp (n * S.residue_polynomial_1 - z α)) 0

def siegel_family_update_pair : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → augmented_index_sum) (p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    Inv_100 S Z p m → α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T → Inv_100 S (update_index_pair Z α γ β χ) p (m + 2 * T)

def siegel_family_matrix_transform : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → augmented_index_sum) (p m m' : ℝ) (M : Matrix τ σ ℤ),
    Inv_100 S Z p m → S.hol_101 m' (fun P => Function.Surjective
            (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVec) →
    Inv_100 S (fun β ω => ∑ α, M β α * Z α ω) p (m + m')

def HeightTransfer_1 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (y y' : A.M.F), S.wit_100 y → S.wit_100 y' →
    S.hol_101 S.prime_density_constant fun P => A.homogeneous_gradient_estimate P y y' ≤ S.η ∧
      dist (A.map_105 P (y ⊞₂ y')) (A.map_105 P y ⊞₂ A.map_105 P y') ≤ S.trdeg_of_independent_coordinate_polynomials ∧
      dist y y' ≤ dist (A.map_105 P y) (A.map_105 P y') + S.trdeg_of_independent_coordinate_polynomials ∧
      matrix_family_bilinear_form (A.map_105 P y) (A.map_105 P y') ≤ matrix_family_bilinear_form y y' + S.trdeg_of_independent_coordinate_polynomials ^ 2 / 2

def height_transfer_prime_residue_bound : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      augmented_index_sum) (P : Nat.Primes) (E E' : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (p p' : ℝ) (a : σ × Fin n → ℝ≥0),
    P ∈ S.W → modular_observable_condition ((P : ℕ) ^ n) Z E p → modular_observable_condition ((P : ℕ) ^ n) Z E' p' → p + p' ≤ 1 / 2 →
    dist (S.ζ P E a) (S.ζ P E' a) ≤ (∑ x, (a x : ℝ)) * S.exists_uniform_approximation_exponent (p + p')

def zeta_distance_and_bilinear_identities : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (P : Nat.Primes) (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (a b : σ × Fin n → ℝ≥0),
    P ∈ S.W → siegel_uniformization_1 (fun ω α => E α ω) →
    dist (S.ζ P E a) (S.ζ P E b) = g_of_lefschetz_and_symmetric_operators S a b ∧ isi_100 (S.ζ P E a) = g_of_lefschetz_and_symmetric_operators S a 0 ∧
      matrix_family_bilinear_form (S.ζ P E a) (S.ζ P E b) = map_111 S (fun x => (a x : ℝ)) fun x => (b x : ℝ)

def valued_derivation_sq_bound : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a b : σ × Fin n → ℝ≥0),
    g_of_lefschetz_and_symmetric_operators S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2

def prime_power_coordinate_dist_bound : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → augmented_index_sum) (z : σ → ℝ) (π p : ℝ) (α : σ) (j : Fin n) (ξ : ℝ≥0),
    z α ∈ S.sizes → Sized_1 (Z α) (z α) π → S.weight_eq_inv_fourth + π + p ≤ 1 / 2 →
    ∃ y, A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y (⌈(ξ : ℝ) * S.residue_parameter_eq⌉₊ + 1) ∧
      d.D y ≤ ξ * ((1 + S.hL) * ((j : ℕ) + 1) * S.κ * z α + S.galois_integral_label) ∧
      ∀ P ∈ S.W, ∀ E, modular_observable_condition ((P : ℕ) ^ n) Z E p →
        dist (A.map_105 P y) (S.ζ P E (Pi.single (α, j) ξ)) ≤ ξ * (S.eL + S.exists_uniform_approximation_exponent (S.weight_eq_inv_fourth + π + p)) + 2

def exists_bounded_backward_orbit_witness : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → augmented_index_sum) (z : σ → ℝ) (π p : ℝ) (a : σ × Fin n → ℝ≥0) (r : ℕ),
    (∀ α, z α ∈ S.sizes ∧ Sized_1 (Z α) (z α) π) → (∀ x, ⌈(a x : ℝ) * S.residue_parameter_eq⌉₊ + 1 ≤ r) →
    Fintype.card (σ × Fin n) * r ≤ S.ThetaAdditionLaw → S.weight_eq_inv_fourth + π + p ≤ 1 / 2 →
    ∃ y, A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y (Fintype.card (σ × Fin n) * r) ∧ d.D y ≤ backward_orbit_weight_2 S z a ∧
      PeriodicSubmodule S Z a y ((∑ x, (a x : ℝ)) * (S.eL + S.exists_uniform_approximation_exponent (S.weight_eq_inv_fourth + π + p)) + Fintype.card (σ × Fin n) *
          (2 + S.trdeg_of_independent_coordinate_polynomials)) p
        (2 * backward_orbit_weight_2 S z a / S.η)

def paired_weight_condition_1 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a : σ × Fin n → ℝ≥0), is_equivariant_submodule_map S (fun P E => S.ζ P E a) ∧ is_equivariant_submodule_map S fun P E => S.ζ' P E a

def modular_action_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → augmented_index_sum) (w : rational_place_family A n σ) (y : A.M.F) (e p m : ℝ) (e' p' m' : ℝ), backward_orbit_bound_1 S Z w y e p m → e ≤
          e' → p' ≤ p → m ≤ m' → backward_orbit_bound_1 S Z w y e' p' m'

def backward_orbit_bound_pointwise_transfer : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → augmented_index_sum) (w : rational_place_family A n σ) (y : A.M.F) (e p m : ℝ), backward_orbit_bound_1 S Z w y e p m →
          backward_orbit_bound_1 S Z (fun P E => (w P E).exists_maximal_ideal_of_valuation) y.exists_maximal_ideal_of_valuation e p m

def prime_residue_condition_33 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → augmented_index_sum) (w : rational_place_family A n σ) (y : A.M.F) (e p m : ℝ), backward_orbit_bound_1 S Z w y e p m → is_equivariant_submodule_map S w →
          (∀ α, Loc (Z α)) →
    S.hol_101 m fun P => ∀ (g : configuration_permutation_subgroup) E, modular_observable_condition ((P : ℕ) ^ n) (permute_configuration g Z) E p →
        dist (A.map_105 P (g • y)) (w P E) ≤ e

def backward_orbit_bound_permute : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → augmented_index_sum) (w : rational_place_family A n σ) (y : A.M.F) (e p m : ℝ) (g : configuration_permutation_subgroup), backward_orbit_bound_1 S Z w y e p m →
          is_equivariant_submodule_map S w → (∀ α, Loc (Z α)) → backward_orbit_bound_1 S (permute_configuration g Z) w (g • y) e p m

def prime_residue_condition_50 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → augmented_index_sum) (w : rational_place_family A n σ) (y : A.M.F) (e p m : ℝ) (Z' : σ → augmented_index_sum) (π : ℝ),
          backward_orbit_bound_1 S Z w y e p m → uniform_polynomial_criterion Z Z' π → backward_orbit_bound_1 S Z' w y e (p - π) m

def prime_residue_bound_13 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → augmented_index_sum) (w : rational_place_family A n σ) (y : A.M.F) (e p m : ℝ) (y' : A.M.F) (e' : ℝ),
          backward_orbit_bound_1 S Z w y e p m → dist y' y ≤ e' → backward_orbit_bound_1 S Z w y' (e + e') p m

def prime_residue_hypothesis_4 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      augmented_index_sum) (w : rational_place_family A n σ) (y : A.M.F) (e p m : ℝ) (w' : rational_place_family A n σ) (e' : ℝ), backward_orbit_bound_1 S Z w y e p m →
    (∀ P ∈ S.W, ∀ E, siegel_uniformization_1 (fun ω α => E α ω) → dist (w P E) (w' P E) ≤ e') →
        backward_orbit_bound_1 S Z w' y (e + e') p m

def backward_orbit_bound_of_composition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → augmented_index_sum) (Y : τ → augmented_index_sum) (v : rational_place_family A n τ)
      (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    backward_orbit_bound_1 S Y v y e p m →
    S.hol_101 m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (Z α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Y β ω : ZMod ((P : ℕ) ^ n))) →
    backward_orbit_bound_1 S Z (fun P E => v P fun β ω => Φ P (fun α => E α ω) β) y e p (m + m')

def weight_sum_estimate : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      augmented_index_sum) (w : rational_place_family A n σ) (y : A.M.F) (e p m : ℝ) (w' : rational_place_family A n σ) (y' : A.M.F) (e' m' : ℝ),
    backward_orbit_bound_1 S Z w y e p m → backward_orbit_bound_1 S Z w' y' e' p m' → S.wit_100 y → S.wit_100 y' →
    backward_orbit_bound_1 S Z (fun P E => w P E ⊞₂ w' P E) (y ⊞₂ y') (e + e' + S.trdeg_of_independent_coordinate_polynomials) p (m + m' + S.prime_density_constant)

def modular_relation_condition_3 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      augmented_index_sum) (w : rational_place_family A n σ) (y : A.M.F) (e p m : ℝ) (w' : rational_place_family A n σ) (y' : A.M.F) (e' m' m'' : ℝ),
    backward_orbit_bound_1 S Z w y e p m → backward_orbit_bound_1 S Z w' y' e' p m' → S.wit_100 y → S.wit_100 y' → Inv_100 S Z p m'' →
    m + m' + m'' + S.prime_density_constant < S.W.card →
    ∃ P ∈ S.W, ∃ E, siegel_uniformization_1 (fun ω α => E α ω) ∧ |dist y y' - dist (w P E) (w' P E)| ≤ e + e' + S.trdeg_of_independent_coordinate_polynomials

def periodic_submodule_parameter_transfer : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → augmented_index_sum) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    PeriodicSubmodule S Z a y e p m → PeriodicSubmodule S Z a y.exists_maximal_ideal_of_valuation e p m

def periodic_submodule_zero_extension : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ ↪ σ) (Z : σ → augmented_index_sum) (a : σ × Fin n → ℝ≥0)
      (y : A.M.F) (e p m : ℝ),
    PeriodicSubmodule S (Z ∘ i) (fun x => a (i x.1, x.2)) y e p m → (∀ x, x.1 ∉ Set.range i → a x = 0) →
        PeriodicSubmodule S Z a y e p m

def residue_class_condition_9 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → augmented_index_sum) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        (∀ l, norm_kronecker_eq_mul (fun j => a (α, j)) l ≤ norm_kronecker_eq_mul (fun j => a (γ, j)) l) →
    (PeriodicSubmodule S Z a y e p m → PeriodicSubmodule S (update_index_pair Z α γ β χ) a y e p (m + 2 * T)) ∧
      (PeriodicSubmodule S (update_index_pair Z α γ β χ) a y e p m → PeriodicSubmodule S Z a y e p (m + 2 * T))

def periodic_submodule_integer_scaling : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → augmented_index_sum) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (β : σ → ℤ) (T : ℝ),
    PeriodicSubmodule S Z a y e p m → ∏ α, β α ≠ 0 → |((∏ α, β α : ℤ) : ℝ)| ≤ Real.exp T →
    PeriodicSubmodule S (fun α ω => β α * Z α ω) a y e p (m + 2 * T)

def residue_compatibility_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → augmented_index_sum) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
    PeriodicSubmodule S Z a y e p m → PeriodicSubmodule S Z b y' e' p m' → S.wit_100 y → S.wit_100 y' →
    PeriodicSubmodule S Z (a + b) (y ⊞₂ y') (e + e' + S.trdeg_of_independent_coordinate_polynomials) p (m + m' + S.prime_density_constant)

def modular_growth_condition_1 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → augmented_index_sum) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0),
    PeriodicSubmodule S Z a y e p m → PeriodicSubmodule S Z (ξ • a) (ξ • y) (ξ * e) p m

def prime_modulus_condition_2 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → augmented_index_sum) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    PeriodicSubmodule S Z a y e p m → PeriodicSubmodule S Z b y' e' p m' → S.wit_100 y → S.wit_100 y' → Inv_100 S Z p m'' →
    m + m' + m'' + S.prime_density_constant < S.W.card →
    |dist y y' - g_of_lefschetz_and_symmetric_operators S a b| ≤ e + e' + S.trdeg_of_independent_coordinate_polynomials ∧
      |matrix_family_bilinear_form y y' - map_111 S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
               e * g_of_lefschetz_and_symmetric_operators S b 0 + e' * isi_100 y + S.trdeg_of_independent_coordinate_polynomials ^ 2 / 2

def backward_orbit_bound_map : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → augmented_index_sum) (w : rational_place_family A n σ) (y : A.M.F) (e p m : ℝ) (f : A.M.F → A.M.F)
      (semiring_polynomial : ∀ P : Nat.Primes, (A.res P).M.F → (A.res P).M.F),
    (∀ P ∈ S.W, LipschitzWith 1 (semiring_polynomial P)) → (∀ P ∈ S.W, ∀ x, A.map_105 P (f x) = semiring_polynomial P (A.map_105 P x)) →
    backward_orbit_bound_1 S Z w y e p m → backward_orbit_bound_1 S Z (fun P E => semiring_polynomial P (w P E)) (f y) e p m

def modular_solution_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → augmented_index_sum) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    PeriodicSubmodule S Z a y e p m → PeriodicSubmodule S Z b y' e' p m' → S.wit_100 y → S.wit_100 y' → Inv_100 S Z p m'' →
    m + m' + m'' + S.prime_density_constant < S.W.card →
    |matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation - map_111 S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
             e * g_of_lefschetz_and_symmetric_operators S b 0 + e' * isi_100 y + S.trdeg_of_independent_coordinate_polynomials ^ 2 / 2 + e * e'

def modular_reduction_condition_2 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → augmented_index_sum) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m m'' : ℝ),
    PeriodicSubmodule S Z a y e p m → Inv_100 S Z p m'' → m + m'' < S.W.card →
    |isi_100 y - g_of_lefschetz_and_symmetric_operators S a 0| ≤ e ∧ |isi_100 y.exists_maximal_ideal_of_valuation - g_of_lefschetz_and_symmetric_operators S a 0| ≤ e ∧ |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ e

def modular_bound_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → augmented_index_sum) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    PeriodicSubmodule S Z a y e p m → backward_orbit_bound_1 S Z (fun P E => S.ζ' P E a) y (e + S.residue_coordinate_1 * ∑ x, (a x : ℝ)) p m

def modular_counting_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (y : A.M.F) (R : ℕ) (g : configuration_permutation_subgroup), A.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y R →
    A.type_a_weight_parity_condition (g • y) ∧ weighted_atlas_transform.is_bounded_integral_filtration (g • y) R ∧ d.D (g • y) = d.D y

def prime_congruence_condition_10 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (y : A.M.F) (R k : ℕ), A.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y R →
    A.type_a_weight_parity_condition ((k : ℝ≥0) • y) ∧ weighted_atlas_transform.is_bounded_integral_filtration ((k : ℝ≥0) • y) (k * R) ∧ d.D ((k : ℝ≥0) • y) ≤ k * d.D y

def prime_residue_class_condition_1 : Prop :=
  siegel_family_of_coordinate_data ∧ siegel_family_update_pair ∧ siegel_family_matrix_transform ∧ HeightTransfer_1 ∧ height_transfer_prime_residue_bound ∧ zeta_distance_and_bilinear_identities ∧ valued_derivation_sq_bound ∧ prime_power_coordinate_dist_bound ∧ exists_bounded_backward_orbit_witness ∧ paired_weight_condition_1 ∧
  modular_action_condition ∧ backward_orbit_bound_pointwise_transfer ∧ prime_residue_condition_33 ∧ backward_orbit_bound_permute ∧ prime_residue_condition_50 ∧ prime_residue_bound_13 ∧ prime_residue_hypothesis_4 ∧ backward_orbit_bound_of_composition ∧ weight_sum_estimate ∧
      modular_relation_condition_3 ∧
  periodic_submodule_parameter_transfer ∧ periodic_submodule_zero_extension ∧ residue_class_condition_9 ∧ periodic_submodule_integer_scaling ∧ residue_compatibility_condition ∧ modular_growth_condition_1 ∧ prime_modulus_condition_2 ∧ modular_reduction_condition_2 ∧ modular_bound_condition ∧
      backward_orbit_bound_map ∧ modular_solution_condition ∧ modular_counting_condition ∧ prime_congruence_condition_10

def derivative_support_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → augmented_index_sum) (z : σ → ℝ) (π : ℝ),
    FiniteScaleParameters S b J t → ContainsSpecialLinear_1 n b C S.c₀ J t → CharZeroCoordinateData Z z π → (∀ α, t ^ 2 ≤ z α) → (Fintype.card σ : ℝ) ≤ J →
    Inv_100 S Z (π + J⁻¹) 0

def derivative_expansion_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → augmented_index_sum) (z : σ → ℝ) (π : ℝ) (a : σ × Fin n → ℝ≥0),
    FiniteScaleParameters S b J t → ContainsSpecialLinear_1 n b C S.c₀ J t → (∀ α, z α ∈ S.sizes ∧ Sized_1 (Z α) (z α) π) → π ≤
            J ^ (-1 / 2 : ℝ) →
    ((Fintype.card σ : ℝ) * n ≤ t ^ 7) → ∑ x, (a x : ℝ) ≤ t ^ 3 →
    ∃ y, A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y ⌊t ^ (b + 16)⌋₊ ∧ S.wit_100 y ∧
      d.D y ≤ (1 + 3 / √(t)) * ∑ α, paired_integrals_eq_diagonal n S.κ (fun j => a (α, j)) * z α +
          (S.lam : ℝ) ^ 2 * J / t ^ 13 ∧
      PeriodicSubmodule S Z a y (S.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5)

def derivative_support_and_expansion : Prop := derivative_support_condition ∧ derivative_expansion_condition

end w_arith.E.SubmoduleLimitModel
