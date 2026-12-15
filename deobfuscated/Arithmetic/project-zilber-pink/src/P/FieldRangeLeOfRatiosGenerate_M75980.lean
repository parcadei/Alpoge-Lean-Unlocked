module

public import P.Core_M84332

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

def IsCompleteFiltration.adjoint_sub_eq_smul_imaginary_unit {L : Type*} [CompleteValuedLattice L] {f : ℝ → L} (h : IsCompleteFiltration f) : Mri_100 L := Mri_100.reindex_bounded_family f h
@[simp] theorem IsCompleteFiltration.step_eq_1 {L : Type*} [CompleteValuedLattice L] {f : ℝ → L} (h : IsCompleteFiltration f) (a : ℝ) :
    h.adjoint_sub_eq_smul_imaginary_unit.step a = f a := rfl
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

open Classical in
def deriv_eq_sum_of_weighted_sum {J : Type} [Fintype J] (A : J → M.Sub Unit) : M.Sub J :=
  ⨅ j, (A j).exi_108 fun (_ : Unit) i => if i = j then 1 else 0
def is_bounded_integral_filtration (z : M.F) (R : ℕ) : Prop :=
  (∀ a, z.step a = z.step (⌈a⌉ : ℤ)) ∧ z.step (-R) = ⊤ ∧ z.step (R + 1) = ⊥
def filtration_eq_self_of_bounded (R : ℕ) (z : M.F) : M.F := (z.prime_weight_bound_of_uniform_estimate R).modular_transition 1 0 one_pos

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
def matrix_row_polynomial (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : A[X] := C (g i 0) * X + C (g i 1)
def symmetric_power_matrix (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : Matrix (Fin e) (Fin e) A :=
  fun i j =>
  (matrix_row_polynomial g 0 ^ (j : ℕ) * matrix_row_polynomial g 1 ^ (e - 1 - j)).coeff i
def binary_monomial_row (p : A × A) (e : ℕ) : Matrix Unit (Fin e) A :=
  fun _ i => p.1 ^ (i : ℕ) * p.2 ^ (e - 1 - i)
def rectangular_polynomial_matrix (q : A[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) A :=
  fun r i => (q * X ^ (i : ℕ)).coeff r
def linear_form_mul_matrix (α β : A) (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) A := fun i j =>
  (if (i : ℕ) = j + 1 then α else 0) + if (i : ℕ) = j then β else 0
def trunc (A : Type) [CommRing A] (q e : ℕ) : Matrix (Fin q) (Fin e) A :=
  fun i j => if (i : ℕ) = j then 1 else 0
def exists_geometric_bound_of_generators (A : Type) [CommRing A] (e i : ℕ) : Matrix Unit (Fin e) A :=
  fun _ j => if (j : ℕ) = i then 1 else 0
end Ring
def matrix_coordinate_pair (g : Matrix (Fin 2) (Fin 2) K) : K × K := (-g 0 1, g 0 0)
def projective_point_matrix (s : OnePoint K) : Matrix (Fin 2) (Fin 2) K :=
  s.elim !![0, 1; -1, 0] fun a => !![1, -a; 0, 1]
def field_range_le_of_ratios_generate (s : OnePoint K) : K × K := s.elim (1, 0) fun a => (a, 1)

def induced_rectangular_matrix (g : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin e) K :=
  trunc K q e * (symmetric_power_matrix g e)⁻¹

structure ThresholdIndexedPath (K : Type) [Field K] where
  q : ℕ
  q_pos : 0 < q
  φ : K ≃+* K
  residue_field_map_factorization_1 : ∀ x, φ x = x ^ q
  poly : ∀ s, (X - C s) ^ q = X ^ q - C (φ s)
namespace ThresholdIndexedPath
def tendsto_of_flat_valuation_transfer (K : Type) [Field K] : ThresholdIndexedPath K := ⟨1, one_pos, RingEquiv.refl K, by simp, by simp⟩
def frobenius_scaling_of_pow_mem_subring (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] : ThresholdIndexedPath K :=
  ⟨p, (Fact.out : p.Prime).pos, frobeniusEquiv K p, fun _ => rfl, fun s => by
    rw [sub_pow_char, ← C_pow]; rfl⟩
variable (Λ : ThresholdIndexedPath K)
def Q (f : ℕ) : ℝ≥0 := (Λ.q ^ f : ℕ)
def up (f : ℕ) : OnePoint K → OnePoint K := OnePoint.map Λ.φ^[f]
def coordinate_derivative_of_simple_root (f : ℕ) : OnePoint K → OnePoint K := OnePoint.map Λ.φ.symm^[f]
theorem re_quadratic_form_pos (f : ℕ) : 0 < Λ.Q f :=
  Nat.cast_pos.2 (pow_pos Λ.q_pos f)
@[simp] theorem valuation_model_weight_one (f : ℕ) : (tendsto_of_flat_valuation_transfer K).Q f = 1 := by
  simp [Q, tendsto_of_flat_valuation_transfer]
end ThresholdIndexedPath

end weighted_atlas_transform
end Ari_102
