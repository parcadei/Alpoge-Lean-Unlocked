import P.AdmissibleVertexLabels_M47063
import P.EncodingSizeBounds_M89925

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField ConstantTuple_1
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

section h_arg_10059
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
  (y : V → ι → witt_vector_ring p)

def local_weight_index : SevenIndexConstraint ι V → Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N)
  | .t z T θ => (weight_filtration_submodule dep _ (y z) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ * N)).comap (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype
  | .c ω γ => (weight_filtration p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype

def dual_lattice_submodule_1 : BoundedLatticePairs (SevenIndexConstraint ι V) → Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N)
  | .atom a => local_weight_index p dep N y a
  | .sup x x' => dual_lattice_submodule_1 x ⊓ dual_lattice_submodule_1 x'
  | .inf x x' => dual_lattice_submodule_1 x ⊔ dual_lattice_submodule_1 x'

def lattice_pair_distance_1 (x x' : BoundedLatticePairs (SevenIndexConstraint ι V)) : ℝ :=
  ((Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (dual_lattice_submodule_1 p dep N y x') : ℝ) -
    Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (dual_lattice_submodule_1 p dep N y x ⊓ dual_lattice_submodule_1 p dep N y x' : Submodule _ _)) /
    Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (height_parameter_space p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N)

def lattice_polynomial_condition (w : BoundedLatticePairs (SevenIndexConstraint ι V)) (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep) : Prop :=
  ∃ h : Q ∈ uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N, (⟨Q, h⟩ : uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N) ∈ dual_lattice_submodule_1 p dep N y w
end h_arg_10059

def witt_polynomial_lift (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) :
    WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) :=
  fun c => eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ c)

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ} {p : ℕ} [Fact p.Prime]

open Classical in
def witt_level_entries (n : ℕ) (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι) :
    analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ Unit s → witt_vector_ring p
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => z (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : witt_vector_ring p)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : witt_vector_ring p)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : witt_vector_ring p)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : witt_vector_ring p) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def witt_operator_eval (n : ℕ) (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι)
    (v : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k)) : CompatibleLevelOperators ι κ Unit s → witt_vector_ring p :=
  WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - summand_degree ι κ Unit n s l) (witt_level_entries (s := s) (k := k) n z ρ pl v)
end values

section polynomial_parts
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ}

open Classical in
def level_operator_entry_1 (n : ℕ) (y : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (pl : ℕ → ι) :
    analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ Unit s → 𝓞 F
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => y (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : 𝓞 F)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : 𝓞 F)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : 𝓞 F)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : 𝓞 F) else 0
    | .inr (.inr (.inr (.inr _))) => 0

open Classical in
def level_exponent (n : ℕ) (e : ι → ℕ) (pl : ℕ → ι) : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ Unit s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => e (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end polynomial_parts

end w_arith.AllDegreesForm_1.DifferentialHypotheses
