import P.EvalWeightedHomogeneousScale_M62457
import P.TupleHeightWeight_M75772
import P.AbelianUniformizationData_M61882

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K is_dependent_over_set Matrix Eff_100 NumberField Height Module CategoryTheory

def local_function_family_bound {g : ℕ} {ι : Type} (F : ι → V (Fin g) → ℂ) (a : V (Fin g)) (η : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ι → L),
    is_etale_polynomial_presentation i y (F · (j • a)) → logHeight y ≤ finrank ℚ L * ((η + ε) * j ^ 2)

noncomputable def theta_series_summand {g : ℕ} (N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : FiniteRelationWitnesses (Fin g) N) (a : V (Fin g)) : ℂ :=
  exi_109 N Ω ((N : ℝ) • a) b

namespace ComplexTorusAction

variable {g k g' k' : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : ComplexTorusAction g k Γ)

noncomputable def period_subgroup_locus : AddSubgroup (V (Fin g)) := X.lattice.map matrix_to_period.toAddMonoidHom

def paired_label_condition (σ : Γ) (a a' : V (Fin g)) : Prop := ∀ r ≠ 0, Even r → ∃ κ : ℂ, κ ≠ 0 ∧ ∀ F F',
  period_function_condition_1 X.Ω X.lattice (r ^ 2) F → period_function_condition_1 X.Ω X.lattice (r ^ 2) F' →
    galois_period_compatibility σ.1 (X.action σ) F F' → σ.1 (F a) = κ * F' a'

def preserves_edge_data (a : V (Fin g)) : Prop := ∀ σ, X.paired_label_condition σ a a

def weighted_witt_matrix_condition (σ : Γ) {ι : Type} (F : ι → V (Fin g) → ℂ) : Prop :=
  ∃ d : ℂ, d ≠ 0 ∧ ∀ l, galois_period_compatibility σ.1 (X.action σ) (F l) (d • F l)

structure EvenThetaFamily (r : ℕ) {ι : Type} (F : ι → V (Fin g) → ℂ) : Prop where
  ne_zero : r ≠ 0
  even : Even r
  form : ∀ l, period_function_condition_1 X.Ω X.lattice (r ^ 2) (F l)
  the_104 : ∃ H : Subgroup Γ, H.index ≠ 0 ∧ ∀ σ ∈ H, X.weighted_witt_matrix_condition σ F

def period_value_model_condition (a : V (Fin g)) (η : ℝ) : Prop := 0 ≤ η ∧ ∀ (r : ℕ) (ι : Type) [Fintype ι] (F : ι → V (Fin g) → ℂ),
  X.EvenThetaFamily r F → local_function_family_bound F a (r ^ 2 * η)

structure Hom (Y : ComplexTorusAction g' k' Γ) (X : ComplexTorusAction g k Γ) where
  exists_bounded_rational_representation : auxiliary_index_type (Fin g') →ₗ[ℚ] auxiliary_index_type (Fin g)
  real : V (Fin g') →ₗ[ℝ] V (Fin g)
  real_reindex : ∀ a, real (chain_of_injective_reindexing a) = chain_of_injective_reindexing (exists_bounded_rational_representation a)
  linear : ∃ N : Matrix (Fin g) (Fin g') ℂ, ∀ a, eve_101 X.Ω (real a) = N *ᵥ eve_101 Y.Ω a
  lattice : ∀ a ∈ Y.lattice, exists_bounded_rational_representation a ∈ X.lattice
  action : ∀ σ (a a' : auxiliary_index_type (Fin g')), Y.action σ a = a' → X.action σ (exists_bounded_rational_representation a) = exists_bounded_rational_representation a'

variable {X} in
structure Hom.PolarizedTorusEmbedding {Y : ComplexTorusAction g' k' Γ} (φ : Hom Y X) : Prop where
  isometry : ∀ a b, sym (φ.real a) (φ.real b) = sym a b
  reflects : ∀ a, φ.exists_bounded_rational_representation a ∈ X.lattice → a ∈ Y.lattice

def vector_rank_condition (r : ℕ) (a : V (Fin g)) : Prop :=
  ∀ F, period_function_condition_1 X.Ω X.lattice (r ^ 2) F → (∀ j : ℕ, F (j • a) = 0) → F = 0

def prime_action_condition (σ : Γ) (p : ℕ) : Prop := ∀ (n : ℕ) y, ¬ p ∣ n → n • y = 0 → X.action σ y = y

def prime_action_outside_finset (S : Finset ℕ) : Prop := ∀ (e : Alg_100 →+* ℂ) (p : ℕ) [Fact p.Prime] (ι : Alg_100 →+* PadicAlgCl p) (σ : Γ)
  (γ : RingAut Alg_100), p ∉ S → (∀ z, σ.1 (e z) = e (γ z)) → padic_automorphism_condition ι 1 γ → X.prime_action_condition σ p

structure ArithmeticComplexityBounds (D : ℕ) (H : ℝ) : Prop where
  theta_coefficient : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L),
    is_etale_polynomial_presentation i y (theta_coefficient 8 X.Ω) ∧ finrank ℚ L ≤ D ∧ logHeight y ≤ H
  finite_place_sum_bound : ∃ S, X.prime_action_outside_finset S ∧ 1 + ∑ p ∈ S, Real.log p ≤ H

def directional_order_condition (a : V (Fin g)) (B : ℕ) (η : ℝ) : Prop := ∃ ν, 0 < ν ∧ ν ≤ B ∧ (ν • a ∈ X.period_subgroup_locus ∨ ∃ g' ≤ g, ∃ k' ≤ B,
  ∃ (Y : ComplexTorusAction g' k' Γ) (φ : Hom Y X) (b : _), φ.PolarizedTorusEmbedding ∧ ν • a - φ.real b ∈ X.period_subgroup_locus ∧ Y.ArithmeticComplexityBounds B (B * η))

end ComplexTorusAction

structure PeriodCoverData {K : Equ_100} {A : Abe_100 K} {σ : K →+* ℂ} {m g : ℕ} (c : AffineRatioCover A.X (Fin m))
    (u : (Fin g → ℂ) →+ WittCoordinateLift A σ) (k : ℕ) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  linear : Matrix (Fin g) (Fin g) ℂ
  cover : V (Fin g) →+ WittCoordinateLift A σ
  form : Fin m → V (Fin g) → ℂ
  exi_130 : Adj_101 Ω
  det_ne_zero : linear.det ≠ 0
  ne_zero : k ≠ 0
  coordinate_pow_eq_sum : ∀ a, cover a = u (linear *ᵥ eve_101 Ω a)
  kernel : ∀ a, cover a = 0 → ∃ l, a = exists_kernel_vector_or_bounded_multiplier l
  exponent : ∀ l, cover (k • exists_kernel_vector_or_bounded_multiplier l) = 0
  exists_derivation_test_family : ∀ a, c.represents_in_ratio_cover (cover a).derivation_compatibility_of_realizations (form · a)
  analytic_ball_subalgebra : ∀ i, DifferentiablePointGerm Ω 1 (form i)
  periodic : ∀ l, cover l = 0 → ∃ χ : ℂ, ∀ i, trdeg_of_independent_coordinate_polynomials 1 l (form i) = χ • form i

namespace PeriodCoverData

variable {K : Equ_100} {A : Abe_100 K} {e : Alg_100 →+* ℂ} {m g k : ℕ} {c : AffineRatioCover A.X (Fin m)}
  {u : (Fin g → ℂ) →+ WittCoordinateLift A (e.comp (algebraMap K Alg_100))} (Z : PeriodCoverData c u k)

def embedding_comparison_of_local_bounds (i : Fin 4 → Fin m) (a : V (Fin g)) : ℂ :=
  Z.form (i 0) a * Z.form (i 1) (-a) * (Z.form (i 2) a * Z.form (i 3) (-a))

def TranslatedFrame (σ : RingAut ℂ) (a a' : V (Fin g)) : Prop := (Z.cover a').derivation_compatibility_of_realizations = specMap_1 (σ : ℂ →+* ℂ) ≫ (Z.cover a).derivation_compatibility_of_realizations

structure RelativeSlopeMeasure (X : ComplexTorusAction g k (bou_100 (e '' K))) : Prop where
  period : X.Ω = Z.Ω
  periods : ∀ a, a ∈ X.period_subgroup_locus ↔ Z.cover a = 0
  action : ∀ σ (a a' : auxiliary_index_type (Fin g)), X.action σ a = a' ↔ Z.TranslatedFrame σ.1 (chain_of_injective_reindexing a) (chain_of_injective_reindexing a')

def witt_point_condition (P : WittCoordinateLift A (RingHom.id K)) (a : V (Fin g)) : Prop :=
  (Z.cover a).derivation_compatibility_of_realizations = specMap_1 (e.comp (algebraMap K Alg_100)) ≫ P.derivation_compatibility_of_realizations

end PeriodCoverData

section Bounds

open Finset

def polynomial_law_degree (g k d : ℕ) : ℕ := (d * integral_degree_bound_7 g k (2 * matrix_dimension_bound_1 g)).factorial

variable (e C : ℕ → ℕ → ℕ)

def translated_frame_prime_degree_bound (g N d : ℕ) : ℕ := ((List.range (d + 1)).map fun t => polynomial_complexity_bound_of_sequence (e t) g N (list_size_bound g N d)).sum +
  (1 + tuple_height_weight (3 ^ (1 + list_computation_bound e C g N d * 2 + 4 ^ g * d + d)))

def degree_threshold_2 (d t : ℕ) : ℕ := 2 * (∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  (translated_frame_prime_degree_bound e C g (2 * matrix_dimension_bound_1 g) (polynomial_law_degree g k d) + 2) * (2 * matrix_dimension_bound_1 g) ^ 2).factorial

def height_degree_bound (d t : ℕ) : ℕ := ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * matrix_dimension_bound_1 g
  let D := polynomial_law_degree g k d
  (list_complexity_bound_1 D + 2 * 64 ^ g + 2) * (((16 * (N * k) ^ 2) ^ g) ^ 2 + (4 ^ g * D + 2) * computation_limit e C g N D) *
    (D * N ^ 2) + D

def ridout_reduction_of_small_coordinates (d G : ℕ) (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let δ := (logarithmic_error_term (G + x.1 + degree_threshold_2 e C d (G + x.1))).factorial
  (x.1 * x.1 * δ, x.2.1 * δ, x.2.2 + x.1 + x.2.1 + x.2.1 ^ 2 * height_degree_bound e C d (G + x.1))

def weight_factor (G d : ℕ) : ℕ := ((ridout_reduction_of_small_coordinates e C d G)^[G + 1] (1, 1, 1)).2.2

def scaled_translated_frame_bound (g d : ℕ) : ℕ := 128 * (d + 1) * weight_factor e C (8 * g) d

end Bounds

end NumberFieldEmbeddings_1
