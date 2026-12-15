import P.SubmodulePreorder_M60356
import P.LiftedBasisScaleColumn_M14970
import P.MatrixBoundsOfEntrywiseApprox_M33362

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ}

def residue_basis_matrix (y : witt_vector_ring p) : Matrix Unit Bool (witt_vector_ring p) := Matrix.of fun _ b => if b then y else 1

def binary_residue_family (Z X : characteristic_locus → ZMod (p ^ n)) (z : ZMod (p ^ n)) : Bool → characteristic_locus → ZMod (p ^ n) :=
  fun b ω => if b then X ω else Z ω + z * X ω

def signed_level_realization_condition_2 (ξ : local_measure_index W n) (V : Bool → characteristic_locus → ZMod (p ^ n))
    (L : ZMod (p ^ n) → Sig_100 W.M) : Prop :=
  ∀ (z : ZMod (p ^ n)) (t : (padic_matrix_set_transform p)ˣ) (y : witt_vector_ring p) (a : Unit × Fin n → ℝ≥0),
    filtration_converges_at_prime p (fun D => unit_action_hom ((L z).tor p D (transform_padic_unit D t)) • ξ V (residue_basis_matrix y) a)
      (ξ V (residue_basis_matrix ((z.val : witt_vector_ring p) + WittVector.teichmuller p ((t⁻¹ : (padic_matrix_set_transform p)ˣ) : padic_matrix_set_transform p) *
          (y - (z.val : witt_vector_ring p)))) a)

def signed_level_realization_condition_1 (ξ : local_measure_index W n) (V : Bool → characteristic_locus → ZMod (p ^ n))
    (L : ZMod (p ^ n) → Sig_100 W.M) : Prop :=
  ∀ (w : ZMod (p ^ n)) (t : padic_matrix_set_transform p) (y : witt_vector_ring p) (a : Unit × Fin n → ℝ≥0),
    filtration_converges_at_prime p (fun D => unit_action_hom (residue_unit L D w (pam_100 D t)) • ξ V (residue_basis_matrix y) a)
      (ξ V (residue_basis_matrix (y + WittVector.teichmuller p t * (w.val : witt_vector_ring p))) a)

def theta_measure_condition_1 {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) (U : Set ℝ) (lam : ℝ≥0) : Prop :=
  ∀ (o : ℕ) (ξ : local_measure_index W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p))
      (X : EquivariantPrimeFamily o Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)))
    (φ : Ω.toint_102.Hom W.M.toint_102) (hφ : Fin_101.is_measure_preserving φ), local_index_and_sum_pullback S U lam o ξ →
    (∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) → ∀ z : witt_vector_ring p, ∃ c : ℝ,
        ∀ᶠ D in atTop,
      ∀ x : witt_vector_ring p, (WittVector.frobenius)^[D + o] x = z →
        SquareCornerBounds (unit_action_hom (lie_weight_condition_of_integral_eigenvalues (fun y => (X.energy_gap_le_perturbed_norm_sq y).map hφ) D x) • ((X.energy_gap_le_perturbed_norm_sq 0).map hφ).up)
          (ξ (binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) 0) (residue_basis_matrix z)
              (Pi.single ((), Fin.last o) 1))
          (c / (p : ℝ) ^ D)

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

def last_coordinate_identity : Prop := even_theta_bound_1 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : local_measure_index W (m + 1)) (coordinate_values : local_measure_index W (o + 1)),
      local_index_and_sum_pullback S U lam m ξ →
    local_index_and_sum_pullback S U lam o coordinate_values → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → characteristic_locus → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (witt_vector_ring p)), siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w →
      (∀ k, ∃ r : ℤ, (p : witt_vector_ring p) ^ (o + 1) ∣ w () k - r) →
      coordinate_values (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
        ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def even_theta_residue_shift_bound : Prop := even_theta_bound_1 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (t : (padic_matrix_set_transform p)ˣ) (coordinate_coefficient_family : characteristic_locus → ZMod (p ^ (m + 1)))
      (N N' : Sig_100 W.M), c ≤ o →
    (fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω)) = exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o) →
    siegel_uniformization_1 (fun ω b => binary_residue_family coordinate_coefficient_family (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 b ω) →
    N.up = S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) → N.exi_145 =
        S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p m) 1) →
    N'.up = S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) → N'.exi_145 =
        S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p o) 0) →
    ∃ C : ℝ, ∀ᶠ D in atTop,
      SquareCornerBounds (unit_action_hom (N'.tor p D (transform_padic_unit D t⁻¹)) •
          S.G (recursive_weight_bound U) (o + 1) (o + 1) (fun ω =>
              PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω + (p : ZMod (p ^ (m + 1))) ^ c *
            exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) ω)))
        (unit_action_hom (N.tor p D (transform_padic_unit D t)) •
          S.G (recursive_weight_bound U) (o + 1) (o + 1) (fun ω =>
              PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω + (p : ZMod (p ^ (m + 1))) ^ c *
            exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) ω)))
        (C / (p : ℝ) ^ D)

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ}

def witt_row_matrix {A : Type} (r : A → witt_vector_ring p) : Matrix Unit A (witt_vector_ring p) := Matrix.of fun _ => r

def indexed_witt_coefficients {A L : Type} [Fintype L] [DecidableEq A] (k : L → A) (c : L → ℕ) (t : L → padic_matrix_set_transform p) : A →
    witt_vector_ring p :=
  ∑ l, Pi.single (k l) ((p : witt_vector_ring p) ^ c l * WittVector.teichmuller p (t l))

def local_residue_sum (ξ : local_measure_index W n) {A L N : Type} [Fintype A] [Fintype L] [Fintype N] [DecidableEq A]
    [DecidableEq L]
    [DecidableEq N] (Z : A → characteristic_locus → ZMod (p ^ n)) (V : N × L → characteristic_locus → ZMod (p ^ n)) (k : L → A)
        (c : L → ℕ)
    (t : L → padic_matrix_set_transform p) (j : Fin n) (i : N) : W.M.F :=
  ξ (Sum.elim Z V) (witt_row_matrix (Sum.elim 0 fun q => if q.1 = i then 1 else 0))
      (Pi.single ((), j) 1) ⊞₂
    PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum Finset.univ fun l => ξ (Sum.elim Z V)
      (witt_row_matrix (Sum.elim (Pi.single (k l) ((p : witt_vector_ring p) ^ c l * WittVector.teichmuller p (t l)))
          (Pi.single (i, l) 1)))
      (Pi.single ((), j) 1)

def is_prime_residue : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n) (ξ : local_measure_index W n)
      (κ : ℝ),
    SumPullbackCompatibility ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n))
        (N L : ℕ)
      (V : Fin (N + 1) × Fin L → characteristic_locus → ZMod (p ^ n)) (k : Fin L → A) (c : Fin L → ℕ)
      (t : Fin L → padic_matrix_set_transform p) (j : Fin n),
      siegel_uniformization_1 (fun ω α => Sum.elim Z V α ω) → IntegralDifferentialBasis (witt_row_matrix (indexed_witt_coefficients k c t)) →
      dist (ξ Z (witt_row_matrix (indexed_witt_coefficients k c t)) (Pi.single ((), j) 1))
          (PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum Finset.univ fun i =>
              ((N + 1 : ℕ) : ℝ≥0)⁻¹ • local_residue_sum ξ Z V k c t j i) ^ 2 ≤
        L * ((j : ℝ) + 1) * κ / (N + 1)

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

def modular_subset_condition : Prop := even_theta_bound_1 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : local_measure_index W (m + 1)) (coordinate_values : local_measure_index W (o + 1)) (ι : ℕ ↪ ℕ)
    (coordinate_coefficient_family : characteristic_locus → ZMod (p ^ (m + 1))), local_index_and_sum_pullback S U lam m ξ → local_index_and_sum_pullback S U lam o coordinate_values →
    (fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω)) = exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o) →
    (∃ I : Finset prime_measure_index, signed_matrix_term p m ι 1 ∉ I ∧ DependsOn coordinate_coefficient_family (I : Set prime_measure_index)) →
    siegel_uniformization_1 (fun ω b => binary_residue_family coordinate_coefficient_family (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 b ω) →
    (∃ N : Sig_100 W.M, level_set_compatibility (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1)) ξ
        (binary_residue_family coordinate_coefficient_family (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0) true N ∧
      N.up = S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) ∧ N.exi_145 =
          S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p m) 1)) ∧
    ∃ N' : Sig_100 W.M, level_set_compatibility (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (o + 1)) coordinate_values
        (fun b ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (binary_residue_family coordinate_coefficient_family (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 b ω)) false N' ∧
      N'.up = S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) ∧ N'.exi_145 =
          S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p o) 0)

def modular_truncation_step : Prop := prime_power_residue_action_compatibility → block_witt_lift_support_condition → modular_subset_condition

def modular_cardinality_condition : Prop := even_theta_bound_1 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : local_measure_index W (m + 1)) (coordinate_values : local_measure_index W (o + 1)) (ι : ℕ ↪ ℕ)
    (coordinate_coefficient_family : characteristic_locus → ZMod (p ^ (m + 1))) (c : ℕ) (t : padic_matrix_set_transform p), local_index_and_sum_pullback S U lam m ξ →
             local_index_and_sum_pullback S U lam o coordinate_values →
    (fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω)) = exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o) →
    (∃ I : Finset prime_measure_index, signed_matrix_term p m ι 1 ∉ I ∧ DependsOn coordinate_coefficient_family (I : Set prime_measure_index)) →
    siegel_uniformization_1 (fun ω b => binary_residue_family coordinate_coefficient_family (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 b ω) →
    coordinate_values (fun b ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (binary_residue_family coordinate_coefficient_family (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 b ω))
             (residue_basis_matrix ((p : witt_vector_ring p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (binary_residue_family coordinate_coefficient_family (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0)
          (residue_basis_matrix ((p : witt_vector_ring p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def modular_family_condition_1 : Prop := prime_measure_square_corner_bounds → last_coordinate_identity → modular_subset_condition → even_theta_residue_shift_bound →
    modular_cardinality_condition

def modular_parameter_reduction : Prop := modular_cardinality_condition → even_theta_bound_1 fun S U lam m =>
    witt_test_condition S U lam m IndependentDerivationEstimates

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

def has_bounded_residue_weight : Prop := even_theta_bound_1 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (N N' : Sig_100 W.M),
    N.up = S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) → N.exi_145 =
        S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p m) 1) →
    N'.up = S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) → N'.exi_145 =
        S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p o) 0) →
    Mri_100.Pai_100 (fun b : Bool => if b then N.up else N'.up) (fun b => if b then N.exi_145 else N'.exi_145)

def residue_scale_condition : Prop := even_theta_bound_1 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (coordinate_coefficient_family : characteristic_locus → ZMod (p ^ (m + 1)))
      (N N' : Sig_100 W.M), c ≤ o →
    (fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω)) = exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o) →
    siegel_uniformization_1 (fun ω b => binary_residue_family coordinate_coefficient_family (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 b ω) →
    N.up = S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) → N.exi_145 =
        S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p m) 1) →
    N'.up = S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) → N'.exi_145 =
        S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p o) 0) →
    Mri_100.weighted_witt_matrix_condition (N'.up ⊞₂ N.up) (N'.exi_145 ⊞₂ N.exi_145)
      (S.G (recursive_weight_bound U) (o + 1) (o + 1) (fun ω =>
          PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω + (p : ZMod (p ^ (m + 1))) ^ c *
        exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) ω)))

def has_residue_weight : Prop := even_theta_bound_1 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (coordinate_coefficient_family : characteristic_locus → ZMod (p ^ (m + 1)))
      (N' : Sig_100 W.M), c ≤ o →
    (fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω)) = exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o) →
    siegel_uniformization_1 (fun ω b => binary_residue_family coordinate_coefficient_family (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 b ω) →
    N'.up = S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) → N'.exi_145 =
        S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p o) 0) →
    ∃ c' : ℝ, ∀ᶠ D in atTop, N'.local_approximation_bound p D c'
      (S.G (recursive_weight_bound U) (o + 1) (o + 1) (fun ω =>
          PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω + (p : ZMod (p ^ (m + 1))) ^ c *
        exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) ω)))

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1

namespace PrimeMeasure_18
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem weighted_matrix_condition_direct_sum {p D : ℕ} (hp : p ≠ 0) {N₁ N₂ : Sig_100 M}
    (hC : Mri_100.Pai_100 (fun b : Bool => if b then N₂.up else N₁.up)
        (fun b => if b then N₂.exi_145 else N₁.exi_145))
    {y : M.F} (hk : Mri_100.weighted_witt_matrix_condition (N₁.up ⊞₂ N₂.up) (N₁.exi_145 ⊞₂ N₂.exi_145) y) {c : ℝ} (hF : N₁.local_approximation_bound p D c y)
    (t : Kˣ) :
    SquareCornerBounds (unit_action_hom (N₁.tor p D t⁻¹) • y) (unit_action_hom (N₂.tor p D t) • y) ((c + c) / (p : ℝ) ^ D) := by
  obtain ⟨C, coord, -⟩ := hC.exists_cell_measure_of_steps
  have H₁ : SquareIntegrableCellFunction C fun q => q false :=
    ⟨measurable_pi_apply _, ExtendedMeasureBounds.square_integrable_of_level_cells C (measurable_pi_apply _) fun a =>
        (coord false a).1⟩
  have H₂ : SquareIntegrableCellFunction C fun q => q true :=
    ⟨measurable_pi_apply _, ExtendedMeasureBounds.square_integrable_of_level_cells C (measurable_pi_apply _) fun a =>
        (coord true a).1⟩
  have e₁ : sig_101 H₁ = N₁ := sig_105 H₁ (fun a => (coord false a).1) fun a => (coord false a).2
  have e₂ : sig_101 H₂ = N₂ := sig_105 H₂ (fun a => (coord true a).1) fun a => (coord true a).2
  have eL : (H₁.add H₂).mem.toLp (fun q => q false + q true) = H₁.mem.toLp _ + H₂.mem.toLp _ :=
    H₁.mem.toLp_add H₂.mem
  have up : (sig_101 (H₁.add H₂)).up = N₁.up ⊞₂ N₂.up := by
    rw [← e₁, ← e₂]
    show C.norm_kronecker_eq_mul _ = C.norm_kronecker_eq_mul _ ⊞₂ C.norm_kronecker_eq_mul _
    rw [← C.second_derivative_add]
    exact congrArg C.norm_kronecker_eq_mul eL
  have exi_145 : (sig_101 (H₁.add H₂)).exi_145 = N₁.exi_145 ⊞₂ N₂.exi_145 := by
    rw [← e₁, ← e₂]
    show C.norm_kronecker_eq_mul _ = C.norm_kronecker_eq_mul _ ⊞₂ C.norm_kronecker_eq_mul _
    rw [← C.second_derivative_add, ← neg_add]
    exact congrArg (fun f => C.norm_kronecker_eq_mul (-f)) eL
  have the_104 : (sig_101 (H₁.add H₂)).weighted_witt_matrix_condition y := by
    show Mri_100.weighted_witt_matrix_condition _ _ y
    rw [up, exi_145]
    exact hk
  have F₀ : (sig_101 (H₁.add H₂)).local_approximation_bound p D 0 y := Sig_100.local_approximation_bound.prime_condition_of_weighted_matrix the_104
  have F₁ : (sig_101 H₁).local_approximation_bound p D c y := e₁ ▸ hF
  have F₂ : (sig_101 H₂).local_approximation_bound p D c y := by
    intro f hf hper
    have back : ∀ a, f (a - 1 / (p : ℝ) ^ D) = f a := fun a => by
      rw [← hper (a - 1 / (p : ℝ) ^ D), sub_add_cancel]
    have sh := transfer_scaling_of_sections H₁ (H₁.add H₂) F₁ F₀ (φ := fun q : ℝ × ℝ => f (q.2 - q.1))
      (hf.comp (measurable_snd.sub measurable_fst))
      (fun b a => by simp only; rw [sub_add_eq_sub_sub, back])
      (fun a b => by simp only; rw [add_sub_right_comm, hper])
    rw [add_zero] at sh
    rw [loc_108 H₂ hf]
    convert sh using 2
    funext q
    simp
  have fix : unit_action_hom ((sig_101 (H₁.add H₂)).tor p D t) • y = y :=
    uni_112 fun a => by rw [Sig_100.tor_fst]; exact Sig_100.sta_104 (the_104 a) _
  have mab_100 := torus_product_dist_bound H₁ H₂ hp F₁ F₂ t
  rw [fix, e₁, e₂, map_mul, mul_smul] at mab_100
  have := mab_100.symm.smul (unit_action_hom (N₁.tor p D t))⁻¹
  rw [inv_smul_smul, ← map_inv, ← map_inv] at this
  exact this.symm

end PrimeMeasure_18
end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open Filter
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1

theorem residue_class_condition_of_residue_weight (comm : has_bounded_residue_weight) (the_104 : residue_scale_condition) (exists_integral_tuple_of_valuation_bound : has_residue_weight) :
    even_theta_residue_shift_bound := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c t coordinate_coefficient_family N N' hc h_loc_10644 hunif h_le_634 h_loc_1758 h_le_3876 h_arg_7687
  obtain ⟨c', hc'⟩ := exists_integral_tuple_of_valuation_bound p W Dg S U lam m hU hI ok o ho ι c coordinate_coefficient_family N' hc h_loc_10644 hunif h_le_3876 h_arg_7687
  have hC := comm p W Dg S U lam m hU hI ok o ho ι N N' h_le_634 h_loc_1758 h_le_3876 h_arg_7687
  have hk := the_104 p W Dg S U lam m hU hI ok o ho ι c coordinate_coefficient_family N N' hc h_loc_10644 hunif h_le_634 h_loc_1758 h_le_3876 h_arg_7687
  refine ⟨c' + c', hc'.mono fun D hD => ?_⟩
  have e : transform_padic_unit D t⁻¹ = (transform_padic_unit D t)⁻¹ := by simp [transform_padic_unit]
  rw [e]
  exact PrimeMeasure_18.weighted_matrix_condition_direct_sum (Fact.out : p.Prime).ne_zero hC hk hD (transform_padic_unit D t)

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1

theorem prime_residue_condition_of_congruence (exists_complementary_rank_minor : last_coordinate_identity) (levels : modular_truncation_step)
    (comm : has_bounded_residue_weight)
    (the_104 : residue_scale_condition) (exists_integral_tuple_of_valuation_bound : has_residue_weight) (complex_matrix_reduction_consequences : modular_family_condition_1)
    (standard : modular_parameter_reduction)
    (move : prime_power_residue_action_compatibility) (prime_congruence : block_witt_lift_support_condition) : modular_prime_condition_14 :=
  fun lim => standard (complex_matrix_reduction_consequences lim exists_complementary_rank_minor (levels move prime_congruence) (residue_class_condition_of_residue_weight comm the_104 exists_integral_tuple_of_valuation_bound))

end w_arith.AllDegreesForm_1.ExactFibreBounds

end
