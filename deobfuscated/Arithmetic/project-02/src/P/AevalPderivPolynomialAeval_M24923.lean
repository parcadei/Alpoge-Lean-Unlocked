import P.FiberwiseBlockConditions_M72798
import P.SumPullbackEqOfBilinearFormEq_M12990
import P.ProjectiveImageCriterion_M76847
import P.DirectionalValuationData_M17190

noncomputable section

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

section
variable {g : ℕ} {A : Subalgebra ℂ ℂ⸨X⸩}

abbrev aev_100 (y : ℂ⸨X⸩) : ℂ⸨X⸩ := LaurentSeries.derivative ℂ y

def filtered_piece_le_homogeneous_image (A : Subalgebra ℂ ℂ⸨X⸩) : Set ℂ⸨X⸩ := {ω | (∀ n < 0, ω.coeff n = 0) ∧ ∀ y ∈ A, (y * ω).coeff (-1) = 0}

def localized_indicator_weight_sub_eq (C : FixedPairDecomposition ℂ g) (a : Fin g) : ℕ := Nat.nth (· ∈ C.card_mul_error_le) a

def weight_pairing_of_twisted_conjugacy (C : FixedPairDecomposition ℂ g) (a : Fin g) : ℂ⸨X⸩ := HahnSeries.ofPowerSeries ℤ ℂ
  (PowerSeries.mk fun n => (if n + 1 = localized_indicator_weight_sub_eq C a then 1 else 0) - (C.f (n + 1)).coeff (-(localized_indicator_weight_sub_eq C a : ℤ)))

def row_100 (C C' : FixedPairDecomposition ℂ g) : ℂ := (Matrix.of fun a b => (weight_pairing_of_twisted_conjugacy C a).coeff (localized_indicator_weight_sub_eq C' b - 1 : ℤ)).det

def PeriodicSubmodule (φ a : A) (D : ℂ[X]) (ω : ℂ⸨X⸩) : Prop := D ≠ 0 ∧ a.1 * aev_100 φ.1 = (aeval φ D).1 * ω

def lattice_weight_sum (φ a : A) (D : ℂ[X]) : ℝ≥0∞ := ∫⁻ T : ℂ, ∑' x : homogeneous_system_of_integral_extension φ T, ‖x.1 a / D.eval T‖ₑ ^ 2

def compatible_pair_matrix (C : FixedPairDecomposition ℂ g) (H : Matrix (Fin g) (Fin g) ℂ) : Prop := H.PosDef ∧ ∀ (c : Fin g → ℂ) (φ a : C.ring)
  (D : ℂ[X]), φ.1.order < 0 → PeriodicSubmodule φ a D (∑ i, c i • weight_pairing_of_twisted_conjugacy C i) → lattice_weight_sum φ a D = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re

end

def DifferentialExactnessHypotheses : Prop := ∀ (g : ℕ) (C : FixedPairDecomposition ℂ g), C.theta_value_entry_nonvanishing →
  (∀ a b, (weight_pairing_of_twisted_conjugacy C a).coeff (localized_indicator_weight_sub_eq C b - 1 : ℤ) = if a = b then 1 else 0) ∧
  (∀ ω : ℂ⸨X⸩, ω ∈ filtered_piece_le_homogeneous_image C.ring ↔ ω = ∑ a, ω.coeff (localized_indicator_weight_sub_eq C a - 1 : ℤ) • weight_pairing_of_twisted_conjugacy C a) ∧
  (∑ a, localized_indicator_weight_sub_eq C a = ∑ i ∈ C.card_mul_error_le, i ∧ StrictMono (localized_indicator_weight_sub_eq C) ∧ range (localized_indicator_weight_sub_eq C) = C.card_mul_error_le) ∧
  ∀ (C' : FixedPairDecomposition ℂ g) (μ : ℂˣ) Φ, C.OrderedFamilyIso C' μ Φ → (∀ y, aev_100 (Φ y) = Φ (aev_100 y) * aev_100 (Φ (HahnSeries.single 1 1))) ∧
    ∀ ω ∈ filtered_piece_le_homogeneous_image C.ring, Φ ω * aev_100 (Φ (HahnSeries.single 1 1)) ∈ filtered_piece_le_homogeneous_image C'.ring

def exists_fiber_sum_polynomial_with_residues : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f y : A), laurent_subalgebra_condition A γ → 0 < k → laurent_series_condition k φ.1 →
  laurent_series_condition (k + 1) f.1 → ∃ Q : ℂ[X], (∀ T, (homogeneous_system_of_integral_extension φ T).ncard = k → ∑ᶠ x ∈ homogeneous_system_of_integral_extension φ T, x y = Q.eval T) ∧
    ∀ n : ℤ, (y.1 * aev_100 φ.1 * φ.1 ^ (-n - 1)).coeff (-1) = if 0 ≤ n then -Q.coeff n.toNat else 0

def dedekind_arithmetic_condition : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f : A) (ω : ℂ⸨X⸩), laurent_subalgebra_condition A γ → 0 < k → laurent_series_condition k φ.1 →
  laurent_series_condition (k + 1) f.1 → ((∀ y ∈ A, (y * ω).coeff (-1) = 0) → (∀ D, pair_decomposition_condition k φ D → ∃ a, PeriodicSubmodule φ a D ω) ∧
    ∀ a D y, PeriodicSubmodule φ a D ω → ∃ Q : ℂ[X], Q.coeff 0 = -(y.1 * ω / φ.1).coeff (-1) ∧
      ∀ᶠ T in cofinite, ∑ᶠ x ∈ homogeneous_system_of_integral_extension φ T, x y * x a = D.eval T * Q.eval T) ∧
  ∀ a D, PeriodicSubmodule φ a D ω → (∀ y, ∃ Q : ℂ[X], ∀ᶠ T in cofinite, ∑ᶠ x ∈ homogeneous_system_of_integral_extension φ T, x y * x a = D.eval T * Q.eval T) →
    ∀ y ∈ A, (y * ω).coeff (-1) = 0

def counting_profile_condition : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k n : ℕ) (φ a : A), laurent_subalgebra_condition A γ → 0 < k → laurent_series_condition k φ.1 → a ≠ 0 →
  a.1.order = -n → ∃ c > (0 : ℝ), ∃ R, ∀ x : A →ₐ[ℂ] ℂ, R < ‖x φ‖ → c * ‖x φ‖ ^ n ≤ ‖x a‖ ^ k ∧ c * ‖x a‖ ^ k ≤ ‖x φ‖ ^ n

def analytic_differentiability_condition_10 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f a : A) (D : ℂ[X]) (ω : ℂ⸨X⸩), laurent_subalgebra_condition A γ → 0 < k →
  laurent_series_condition k φ.1 → laurent_series_condition (k + 1) f.1 → IsIntegrallyClosed A → PeriodicSubmodule φ a D ω → (lattice_weight_sum φ a D < ⊤ ↔ ω ∈ filtered_piece_le_homogeneous_image A)

def fraction_generator_specialization_condition : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ) (φ a φ' a' : A) (D D' : ℂ[X]) (ω : ℂ⸨X⸩), laurent_subalgebra_condition A γ →
  IsIntegrallyClosed A → φ.1.order < 0 → φ'.1.order < 0 → PeriodicSubmodule φ a D ω → PeriodicSubmodule φ' a' D' ω →
    lattice_weight_sum φ a D = lattice_weight_sum φ' a' D'

def PrimeFamilyEstimates : Prop := ∀ (g : ℕ) (C : FixedPairDecomposition ℂ g), C.theta_value_entry_nonvanishing → IsIntegrallyClosed C.ring → (∃ H, compatible_pair_matrix C H) ∧
  ∀ (C' : FixedPairDecomposition ℂ g) (μ : ℂˣ) Φ H H', C.BlockNormalForm → C'.theta_value_entry_nonvanishing → C.OrderedFamilyIso C' μ Φ → compatible_pair_matrix C H → compatible_pair_matrix C' H' →
    H.det.re * ‖row_100 C' C‖ ^ 2 = ‖(μ : ℂ)‖ ^ (2 * ∑ a, localized_indicator_weight_sub_eq C a) * H'.det.re

def pair_decomposition_family_condition {g : ℕ} (C : ℂ → FixedPairDecomposition ℂ g) : Prop := ∃ r > (0 : ℝ),
  (∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r)) ∧ ∀ s ∈ ball (0 : ℂ) r, (C s).card_mul_error_le = (C 0).card_mul_error_le ∧ (C s).theta_value_entry_nonvanishing

def eventual_det_re_lower_bound : Prop := ∀ (g : ℕ) (C : ℂ → FixedPairDecomposition ℂ g), 0 < g → pair_decomposition_family_condition C → ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ),
  ∀ H, compatible_pair_matrix (C s) H → c ≤ H.det.re

def leading_coordinate_height_bound : Prop := ∀ (g : ℕ) (C C' : ℂ → FixedPairDecomposition ℂ g) (μ : ℂ → ℂˣ) (j w : ℕ), 0 < g → pair_decomposition_family_condition C' →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (C s).theta_value_entry_nonvanishing ∧ (C s).BlockNormalForm ∧ (C s).RelatedMatrixImages ∧ (C s).card_mul_error_le = (C 0).card_mul_error_le ∧
    ∃ Φ, (C s).OrderedFamilyIso (C' s) (μ s) Φ) → AnalyticAt ℂ (fun s => row_100 (C' s) (C 0)) 0 ∧ ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      row_100 (C' s) (C 0) ≠ 0 ∧ ‖(μ s * row_100 (C' s) (C 0)) ^ w * (C s).c j w‖ ≤ M

def analytic_derivative_condition_1 : Prop := ∀ (g N : ℕ) (e : ℤ) (C C' : ℂ → FixedPairDecomposition ℂ g), 0 < g → IntegralProjectiveFamily C N e C' →
  (∀ s, (C s).theta_value_entry_nonvanishing ∧ (C s).BlockNormalForm ∧ (C s).RelatedMatrixImages ∧ (C s).card_mul_error_le = (C 0).card_mul_error_le ∧ IsIntegrallyClosed (C s).ring) →
  ∃ v ≥ (0 : ℝ), (∀ j w : ℕ, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C s).c j w‖ * ‖s‖ ^ (w * (e / N + v)) ≤ M) ∧
    ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ H, compatible_pair_matrix (C s) H →
      c * ‖s‖ ^ (2 * ((∑ a, localized_indicator_weight_sub_eq (C 0) a : ℕ) * (e / N) - v)) ≤ H.det.re

section
variable {B Y : Type}

def fiber_flags (C : BoundaryClosedFlags B 1) (T : BoundaryClosedFlags Y 2) (q : Y → B) (x : B) : BoundaryClosedFlags Y 1 :=
  ⟨{y ∈ T.Ω | q y = x}, fun y _ => T.p y 1, MvPolynomial.aeval ![MvPolynomial.C (C.p x 0), MvPolynomial.X 0] T.Δ⟩

def exists_joint_modular_model (F : BoundaryClosedFlags Y 1) (N : ℕ) : BoundaryClosedFlags (Fin N → Y) N :=
  ⟨{y | ∀ j, y j ∈ F.Ω}, fun y j => F.p (y j) 0, ∏ j, MvPolynomial.rename (fun _ => j) F.Δ⟩

def fiber_power_flags (C : BoundaryClosedFlags B 1) (T : BoundaryClosedFlags Y 2) (q : Y → B) (N : ℕ) : BoundaryClosedFlags (B × (Fin N → Y)) (N + 1) :=
  ⟨{z | z.1 ∈ C.Ω ∧ ∀ j, z.2 j ∈ T.Ω ∧ q (z.2 j) = z.1}, fun z => Fin.cons (C.p z.1 0) fun j => T.p (z.2 j) 1,
    MvPolynomial.rename (fun _ => 0) C.Δ * ∏ j : Fin N, MvPolynomial.rename ![0, j.succ] T.Δ⟩

def prod_linear_combinations_eq_det_smul {g l : ℕ} (F : (Fin (l * g) → Y) → ℂ) (y : Fin g → Y) : ℂ := ∑ σ : Fin l → Equiv.Perm (Fin g),
  (∏ m, (Equiv.Perm.sign (σ m) : ℂ)) * F fun j => y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)

variable [TopologicalSpace B] [TopologicalSpace Y]

def flag_matrix_condition {g : ℕ} (F : BoundaryClosedFlags Y 1) (h : Fin g → Y → ℂ) (H : Matrix (Fin g) (Fin g) ℂ) : Prop := H.PosDef ∧
  (∀ i, F.DifferentiablePointGerm (h i)) ∧ (∀ f ∈ F.exists_spanning_families_of_power_bound 0, ∃ c : Fin g → ℂ, ∀ y ∈ F.Ω, f y = ∑ i, c i * h i y) ∧
    ∀ c : Fin g → ℂ, F.paired_integrals_eq_diagonal (fun y => ‖∑ i, c i * h i y‖ₑ ^ 2) = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re

def boundary_flags_compatible (C : BoundaryClosedFlags B 1) (T : BoundaryClosedFlags Y 2) (q : Y → B) : Prop := C.radial_contraction_condition ∧ T.radial_contraction_condition ∧ ContinuousOn q T.Ω ∧
  (∀ y ∈ T.Ω, q y ∈ C.Ω ∧ T.p y 0 = C.p (q y) 0) ∧ ∀ x ∈ C.Ω, (fiber_flags C T q x).Δ ≠ 0

end

def analytic_germ_condition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (t : ℂ), U.radial_contraction_condition →
  (U.slice (Pi.single 0 t)).Δ ≠ 0 → ∀ f ∈ (U.slice (Pi.single 0 t)).exists_spanning_families_of_power_bound 0,
    ∃ F ∈ U.exists_spanning_families_of_power_bound fun x => 2 * Real.log (1 + ‖U.p x 0‖ ^ 2), EqOn F f (U.slice (Pi.single 0 t)).Ω

def fiber_power_contraction_and_integration : Prop := ∀ (N : ℕ) (B Y : Type) [TopologicalSpace B] [TopologicalSpace Y] (C : BoundaryClosedFlags B 1)
  (T : BoundaryClosedFlags Y 2) (q : Y → B), boundary_flags_compatible C T q → (fiber_power_flags C T q N).radial_contraction_condition ∧
  (∀ G : B × (Fin N → Y) → ℝ≥0∞, ContinuousOn G (fiber_power_flags C T q N).Ω →
    (fiber_power_flags C T q N).paired_integrals_eq_diagonal G = C.paired_integrals_eq_diagonal fun x => (exists_joint_modular_model (fiber_flags C T q x) N).paired_integrals_eq_diagonal fun y => G (x, y)) ∧
  ∀ x ∈ C.Ω, (fiber_flags C T q x).radial_contraction_condition ∧ (exists_joint_modular_model (fiber_flags C T q x) N).radial_contraction_condition ∧
    ((fiber_power_flags C T q N).slice (Pi.single 0 (C.p x 0))).Δ ≠ 0 ∧
    (∀ F, (fiber_power_flags C T q N).DifferentiablePointGerm F → (exists_joint_modular_model (fiber_flags C T q x) N).DifferentiablePointGerm fun y => F (x, y)) ∧
    ∀ G : B × (Fin N → Y) → ℝ≥0∞, ContinuousOn G (fiber_power_flags C T q N).Ω →
      ((fiber_power_flags C T q N).slice (Pi.single 0 (C.p x 0))).paired_integrals_eq_diagonal G =
        ∑' x' : C.exists_nearby_value_with_bounded_finset (C.p x), (exists_joint_modular_model (fiber_flags C T q x') N).paired_integrals_eq_diagonal fun y => G (x', y)

def abs_value_valuation_compatibility : Prop := ∀ (g N : ℕ) (Y : Type) [TopologicalSpace Y] (F : BoundaryClosedFlags Y 1) (h : Fin g → Y → ℂ), F.radial_contraction_condition →
  flag_matrix_condition F h 1 → (∀ d : (Fin N → Fin g) → ℂ, (exists_joint_modular_model F N).paired_integrals_eq_diagonal (fun y => ‖∑ I, d I * ∏ j, h (I j) (y j)‖ₑ ^ 2) =
    ENNReal.ofReal (exists_bounded_radical_certificate d)) ∧ ∀ G, (exists_joint_modular_model F N).DifferentiablePointGerm G → (exists_joint_modular_model F N).paired_integrals_eq_diagonal (fun y => ‖G y‖ₑ ^ 2) < ⊤ →
      ∃ d : (Fin N → Fin g) → ℂ, ∀ y ∈ (exists_joint_modular_model F N).Ω, G y = ∑ I, d I * ∏ j, h (I j) (y j)

def generator_analytic_extension_condition : Prop := ∀ (g l : ℕ) (Y : Type) [TopologicalSpace Y] (F : BoundaryClosedFlags Y 1) (h : Fin g → Y → ℂ) H, F.radial_contraction_condition →
  flag_matrix_condition F h H → (∃ y : Fin g → Y, (∀ j, y j ∈ F.Ω) ∧ (Matrix.of fun i j => h i (y j)).det ≠ 0) ∧
  (exists_joint_modular_model F (l * g)).paired_integrals_eq_diagonal (fun y => ‖∏ j, h (finProdFinEquiv.symm j).2 (y j)‖ₑ ^ 2) < ⊤ ∧
  ∀ G, (exists_joint_modular_model F (l * g)).DifferentiablePointGerm G → (exists_joint_modular_model F (l * g)).paired_integrals_eq_diagonal (fun y => ‖G y‖ₑ ^ 2) < ⊤ → ∃ ξ : ℂ,
    (∀ y : Fin g → Y, (∀ j, y j ∈ F.Ω) → prod_linear_combinations_eq_det_smul G y = ξ * (Matrix.of fun i j => h i (y j)).det ^ l) ∧
      ENNReal.ofReal (‖ξ‖ ^ 2 * H.det.re ^ l) ≤ g.factorial ^ l * (exists_joint_modular_model F (l * g)).paired_integrals_eq_diagonal fun y => ‖G y‖ₑ ^ 2

def analytic_function_property : Prop := ∀ (g l : ℕ) (B Y : Type) [TopologicalSpace B] [TopologicalSpace Y] (C : BoundaryClosedFlags B 1)
  (T : BoundaryClosedFlags Y 2) (q : Y → B) (h : Fin g → Y → ℂ) (H : B → Matrix (Fin g) (Fin g) ℂ), boundary_flags_compatible C T q →
  (∀ i, T.DifferentiablePointGerm (h i)) → (∀ x ∈ C.Ω, flag_matrix_condition (fiber_flags C T q x) h (H x)) → ∀ t, ∃ ξ, C.DifferentiablePointGerm ξ ∧ (∀ x ∈ C.exists_nearby_value_with_bounded_finset t, ξ x = 1) ∧
    C.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * (H x).det.re ^ l / (1 + exists_bounded_radical_certificate (C.p x)) ^ 2)) < ⊤

def point_family_bound : Prop := ∀ (B : Type) [TopologicalSpace B] (C : BoundaryClosedFlags B 1) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ)
  (σ : Fin k → ℂ → B) (r : ℝ) (G : B → ℝ) (a : Fin k → ℝ), C.radial_contraction_condition → C.boundary_chart_condition β e σ r →
  (∀ i, ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), c * ‖s‖ ^ (2 * a i) ≤ G (σ i s)) → (∀ (l : ℕ) t, ∃ ξ, C.DifferentiablePointGerm ξ ∧
    (∀ x ∈ C.exists_nearby_value_with_bounded_finset t, ξ x = 1) ∧ C.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * G x ^ l / (1 + exists_bounded_radical_certificate (C.p x)) ^ 2)) < ⊤) →
    0 ≤ ∑ i, a i

def analytic_graph_condition : Prop := ∀ (g k : ℕ) (C : FixedPairDecomposition ℂ g) (φ f : C.ring) (a : Fin g → C.ring) (D : ℂ[X]) H (Y : Type)
  [TopologicalSpace Y] (F : BoundaryClosedFlags Y 1) (x : Y → C.ring →ₐ[ℂ] ℂ) (h : Fin g → Y → ℂ), C.theta_value_entry_nonvanishing →
  IsIntegrallyClosed C.ring → 0 < k → laurent_series_condition k φ.1 → laurent_series_condition (k + 1) f.1 → (∀ i, PeriodicSubmodule φ (a i) D (weight_pairing_of_twisted_conjugacy C i)) →
  compatible_pair_matrix C H → F.radial_contraction_condition → (∀ T, MvPolynomial.eval T F.Δ ≠ 0 → BijOn x (F.exists_nearby_value_with_bounded_finset T) (homogeneous_system_of_integral_extension φ (T 0))) →
  F.is_differentiable_function (fun y => x y f) → (∀ i, F.DifferentiablePointGerm (h i) ∧ ∀ y ∈ F.Ω, h i y = x y (a i) / D.eval (F.p y 0)) → flag_matrix_condition F h H

def differentiable_germ_flag_compatibility : Prop := ∀ (g : ℕ) (B : Type) [TopologicalSpace B] (U : BoundaryClosedFlags B 1) (C : B → FixedPairDecomposition ℂ g) (G : Finset ℕ),
  0 < g → U.radial_contraction_condition → (∀ x, (C x).theta_value_entry_nonvanishing ∧ (C x).RelatedMatrixImages ∧ (C x).card_mul_error_le = G ∧ IsIntegrallyClosed (C x).ring) →
  (∀ j w, U.is_differentiable_function fun x => (C x).c j w) → ∃ (T : BoundaryClosedFlags (B × ℂ × ℂ) 2) (h : Fin g → B × ℂ × ℂ → ℂ),
    boundary_flags_compatible U T Prod.fst ∧ (∀ i, T.DifferentiablePointGerm (h i)) ∧ ∀ x ∈ U.Ω, ∀ H, compatible_pair_matrix (C x) H → flag_matrix_condition (fiber_flags U T Prod.fst x) h H

def generator_analytic_family_condition : Prop := ∀ (k d m : ℕ) (B : Type) [TopologicalSpace B] (U : BoundaryClosedFlags B 1) (u : B → GaloisEquivariantPlaneData k d)
  (E : Fin (m + 1) → B → ℂ), 0 < k → U.radial_contraction_condition → (∀ i, U.is_differentiable_function fun x => (u x).1 i) → (∀ i, U.is_differentiable_function (E i)) →
  (∀ x ∈ U.Ω, (∃ i, E i x ≠ 0) ∧ ∀ T : ℂ, ∑ i, E i x * T ^ (i : ℕ) ≠ 0 → ((u x).F T).Separable) →
  ∃ T : BoundaryClosedFlags (B × ℂ × ℂ) 2, boundary_flags_compatible U T Prod.fst ∧ (∀ z, T.p z = ![U.p z.1 0, z.2.1]) ∧ (T.is_differentiable_function fun z => z.2.2) ∧
    (∀ f, U.DifferentiablePointGerm f → T.DifferentiablePointGerm fun z => f z.1) ∧ (∀ z ∈ T.Ω, ∑ i, E i z.1 * z.2.1 ^ (i : ℕ) ≠ 0) ∧
    T.Ω = {z | z.1 ∈ U.Ω ∧ MvPolynomial.eval (T.p z) T.Δ ≠ 0 ∧ ((u z.1).F z.2.1).IsRoot z.2.2}

def analytic_coefficient_growth : Prop := ∀ (g : ℕ) (B : Type) [TopologicalSpace B] (U : BoundaryClosedFlags B 1) (C : B → FixedPairDecomposition ℂ g) (G : Finset ℕ)
  (ψ : B → ℝ) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → B) (r : ℝ), U.radial_contraction_condition →
  U.boundary_chart_condition β e σ r → FiberwiseBlockConditions U C G ψ → ∃ b v : Fin k → ℝ, ∑ i, v i ≤ (∑ i ∈ G, i : ℕ) * ∑ i, b i ∧ ∀ i, 0 ≤ v i ∧
    complex_pullback_growth_condition (σ i) ψ (-b i) ∧ ∀ j w : ℕ, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C (σ i s)).c j w‖ * ‖s‖ ^ (w * (b i + v i)) ≤ M

structure ArithmeticProductHypotheses : Prop where
  bounded_height_interpolation : ArithmeticProducts.Bou_101
  field_differential_condition : ArithmeticProducts.differential_field_hypothesis
  finite_coordinate_condition_8 : ArithmeticProducts.differential_field_condition
  differential_condition_2 : ArithmeticProducts.laurent_subalgebra_monic_polynomial_condition
  lattice : ArithmeticProducts.submodule_fg_of_finite_dimensional_containment
  intermediate_field_differential_condition_6 : ArithmeticProducts.differential_extension_condition_5
  family : ArithmeticProducts.witt_homogeneous_certificate
  differential_extension_1 : ArithmeticProducts.differential_extension_condition_3
  period_generator_1 : ArithmeticProducts.number_field_subfield_condition
  intermediate_field_differential_condition : ArithmeticProducts.differential_extension_condition_6
  submodule_eq_2 : Genus_1.mv_polynomial_absolute_value_condition_2
  root : Genus_1.LocalPeriodChart
  core_identity_2 : Genus_1.absolute_polynomial_bound
  normalForm : Genus_1.BoundedIntegralPolynomialData
  finite_integer_condition_3 : Genus_1.exists_unit_multiplier_extension
  polynomial_count_condition : Count_1.continuous_differential_condition_26
  count_continuity : Count_1.boundary_integrability_and_space_formula
  submodule_condition_of_data : valued_extension_condition_1.finrank_span_pow_bound_by_trdeg
  dual : valued_extension_condition_1.Dual
  differential_family_estimate_2 : meromorphic_continuity_condition_1

def polynomial_elimination_auxiliary_condition : Prop := ArithmeticProductHypotheses → DifferentialExactnessHypotheses

def generator_analytic_differential_condition : Prop := ArithmeticProductHypotheses → exists_fiber_sum_polynomial_with_residues

def admissibility_comparison_hypothesis : Prop := ArithmeticProductHypotheses → exists_fiber_sum_polynomial_with_residues → dedekind_arithmetic_condition

def counting_profile_of_arithmetic_product : Prop := ArithmeticProductHypotheses → counting_profile_condition

def differentiable_germ_condition_1 : Prop := EquivariantRadialContraction → ArithmeticProductHypotheses → dedekind_arithmetic_condition → counting_profile_condition → analytic_differentiability_condition_10

def witt_coordinate_ring_condition : Prop := EquivariantRadialContraction → ArithmeticProductHypotheses → fraction_generator_specialization_condition

def structural_condition_12 : Prop := EquivariantRadialContraction → ArithmeticProductHypotheses → DifferentialExactnessHypotheses → dedekind_arithmetic_condition → analytic_differentiability_condition_10 → fraction_generator_specialization_condition → PrimeFamilyEstimates

def det_re_bound_of_differential_exactness : Prop := EquivariantRadialContraction → ArithmeticProductHypotheses → DifferentialExactnessHypotheses → dedekind_arithmetic_condition → eventual_det_re_lower_bound

def polynomial_complexity_condition_6 : Prop := ArithmeticProductHypotheses → DifferentialExactnessHypotheses → leading_coordinate_height_bound

def analytic_map_regularity_condition : Prop := PrimeFamilyEstimates → eventual_det_re_lower_bound → leading_coordinate_height_bound → analytic_derivative_condition_1

def analytic_volume_condition : Prop := EquivariantRadialContraction → GermEmbedding → analytic_germ_condition

def fiber_power_formula_of_radial_contraction : Prop := EquivariantRadialContraction → fiber_power_contraction_and_integration

def abs_valuation_compat_of_radial_contraction : Prop := EquivariantRadialContraction → abs_value_valuation_compatibility

def generator_analytic_differential_hypothesis : Prop := EquivariantRadialContraction → abs_value_valuation_compatibility → generator_analytic_extension_condition

def differentiable_extension_condition_2 : Prop := EquivariantRadialContraction → analytic_germ_condition → fiber_power_contraction_and_integration → generator_analytic_extension_condition → analytic_function_property

def generator_differentiable_family_condition : Prop := EquivariantRadialContraction → point_family_bound

def generator_analytic_coordinate_condition : Prop := EquivariantRadialContraction → ArithmeticProductHypotheses → DifferentialExactnessHypotheses → analytic_differentiability_condition_10 → analytic_graph_condition

def generator_analytic_derivative_condition : Prop := EquivariantRadialContraction → generator_analytic_family_condition

def generator_analytic_germ_condition : Prop := EquivariantRadialContraction → ArithmeticProductHypotheses → DifferentialExactnessHypotheses → dedekind_arithmetic_condition → fiber_power_contraction_and_integration → analytic_graph_condition → generator_analytic_family_condition → differentiable_germ_flag_compatibility

def analytic_coeff_growth_of_prime_estimates : Prop := EquivariantRadialContraction → DifferentialExactnessHypotheses → PrimeFamilyEstimates → analytic_derivative_condition_1 → analytic_function_property → point_family_bound → differentiable_germ_flag_compatibility → analytic_coefficient_growth

def generator_analytic_derivative_hypothesis : Prop := EquivariantRadialContraction → ArithmeticProductHypotheses → analytic_coefficient_growth → finite_integrality_condition_1

def finite_integral_of_contraction_and_growth : Prop := EquivariantRadialContraction → analytic_coefficient_growth → finite_integral_condition

structure ModelLiftingPrinciples : Prop where
  structural_condition_14 : polynomial_elimination_auxiliary_condition
  analytic_regularity_9 : generator_analytic_differential_condition
  dual_intermediate_field_bound : admissibility_comparison_hypothesis
  finrank_span_aeval_le : counting_profile_of_arithmetic_product
  analytic_differential_condition_49 : differentiable_germ_condition_1
  intermediate_field_valuation_spec : witt_coordinate_ring_condition
  regularity_condition_1 : structural_condition_12
  analytic_differential_condition_90 : det_re_bound_of_differential_exactness
  number_field_polynomial_condition_220 : polynomial_complexity_condition_6
  polynomial_level_bound_1 : analytic_map_regularity_condition
  differential_compatibility_1 : analytic_volume_condition
  analytic_regularity_6 : fiber_power_formula_of_radial_contraction
  tensor : abs_valuation_compat_of_radial_contraction
  analytic_bound_2 : generator_analytic_differential_hypothesis
  analytic_derivative_condition_15 : differentiable_extension_condition_2
  positive : generator_differentiable_family_condition
  adjoin_basis : generator_analytic_coordinate_condition
  derivative_bound : generator_analytic_derivative_condition
  coordinate_frame_of_jacobian_ne_zero : generator_analytic_germ_condition
  exists_large_parameter_threshold : analytic_coeff_growth_of_prime_estimates
  analytic_derivative_condition_5 : generator_analytic_derivative_hypothesis
  analytic_differentiability_10 : finite_integral_of_contraction_and_growth

theorem ModelLiftingPrinciples.top (s : ModelLiftingPrinciples) (l : EquivariantRadialContraction) (e : ArithmeticProductHypotheses) (x : GermEmbedding) :
    finite_integrality_condition_1 ∧ finite_integral_condition := by
  have structural_condition_14 := s.structural_condition_14 e
  have analytic_regularity_9 := s.analytic_regularity_9 e
  have dual_intermediate_field_bound := s.dual_intermediate_field_bound e analytic_regularity_9
  have finrank_span_aeval_le := s.finrank_span_aeval_le e
  have analytic_differential_condition_49 := s.analytic_differential_condition_49 l e dual_intermediate_field_bound finrank_span_aeval_le
  have intermediate_field_valuation_spec := s.intermediate_field_valuation_spec l e
  have regularity_condition_1 := s.regularity_condition_1 l e structural_condition_14 dual_intermediate_field_bound analytic_differential_condition_49 intermediate_field_valuation_spec
  have analytic_differential_condition_90 := s.analytic_differential_condition_90 l e structural_condition_14 dual_intermediate_field_bound
  have number_field_polynomial_condition_220 := s.number_field_polynomial_condition_220 e structural_condition_14
  have polynomial_level_bound_1 := s.polynomial_level_bound_1 regularity_condition_1 analytic_differential_condition_90 number_field_polynomial_condition_220
  have differential_compatibility_1 := s.differential_compatibility_1 l x
  have analytic_regularity_6 := s.analytic_regularity_6 l
  have tensor := s.tensor l
  have analytic_bound_2 := s.analytic_bound_2 l tensor
  have analytic_derivative_condition_15 := s.analytic_derivative_condition_15 l differential_compatibility_1 analytic_regularity_6 analytic_bound_2
  have positive := s.positive l
  have adjoin_basis := s.adjoin_basis l e structural_condition_14 analytic_differential_condition_49
  have derivative_bound := s.derivative_bound l
  have coordinate_frame_of_jacobian_ne_zero := s.coordinate_frame_of_jacobian_ne_zero l e structural_condition_14 dual_intermediate_field_bound analytic_regularity_6 adjoin_basis derivative_bound
  have exists_large_parameter_threshold := s.exists_large_parameter_threshold l structural_condition_14 regularity_condition_1 polynomial_level_bound_1 analytic_derivative_condition_15 positive coordinate_frame_of_jacobian_ne_zero
  have analytic_derivative_condition_5 := s.analytic_derivative_condition_5 l e exists_large_parameter_threshold
  have analytic_differentiability_10 := s.analytic_differentiability_10 l exists_large_parameter_threshold
  exact ⟨analytic_derivative_condition_5, analytic_differentiability_10⟩

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
