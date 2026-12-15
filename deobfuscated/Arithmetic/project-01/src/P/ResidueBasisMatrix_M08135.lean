import P.SubmodulePreorder_M78562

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

def signed_level_realization_condition_2 (ξ : local_measure_index W n) (V : Bool → characteristic_locus → ZMod (p ^ n)) (L : ZMod (p ^ n) → Sig_100 W.M) : Prop :=
  ∀ (z : ZMod (p ^ n)) (t : (padic_matrix_set_transform p)ˣ) (y : witt_vector_ring p) (a : Unit × Fin n → ℝ≥0),
    filtration_converges_at_prime p (fun D => unit_action_hom ((L z).tor p D (transform_padic_unit D t)) • ξ V (residue_basis_matrix y) a)
      (ξ V (residue_basis_matrix ((z.val : witt_vector_ring p) + WittVector.teichmuller p ((t⁻¹ : (padic_matrix_set_transform p)ˣ) : padic_matrix_set_transform p) * (y - (z.val : witt_vector_ring p)))) a)

def signed_level_realization_condition_1 (ξ : local_measure_index W n) (V : Bool → characteristic_locus → ZMod (p ^ n)) (L : ZMod (p ^ n) → Sig_100 W.M) : Prop :=
  ∀ (w : ZMod (p ^ n)) (t : padic_matrix_set_transform p) (y : witt_vector_ring p) (a : Unit × Fin n → ℝ≥0),
    filtration_converges_at_prime p (fun D => unit_action_hom (residue_unit L D w (pam_100 D t)) • ξ V (residue_basis_matrix y) a)
      (ξ V (residue_basis_matrix (y + WittVector.teichmuller p t * (w.val : witt_vector_ring p))) a)

def theta_measure_condition_1 {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) (U : Set ℝ) (lam : ℝ≥0) : Prop :=
  ∀ (o : ℕ) (ξ : local_measure_index W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (X : EquivariantPrimeFamily o Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)))
    (φ : Ω.toint_102.Hom W.M.toint_102) (hφ : Fin_101.is_measure_preserving φ), local_index_and_sum_pullback S U lam o ξ →
    (∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) → ∀ z : witt_vector_ring p, ∃ c : ℝ, ∀ᶠ D in atTop,
      ∀ x : witt_vector_ring p, (WittVector.frobenius)^[D + o] x = z →
        SquareCornerBounds (unit_action_hom (lie_weight_condition_of_integral_eigenvalues (fun y => (X.energy_gap_le_perturbed_norm_sq y).map hφ) D x) • ((X.energy_gap_le_perturbed_norm_sq 0).map hφ).up)
          (ξ (binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) 0) (residue_basis_matrix z) (Pi.single ((), Fin.last o) 1))
          (c / (p : ℝ) ^ D)

end w_arith.AllDegreesForm_1.ExactFibreBounds
