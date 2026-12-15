module
public import P.AuxiliarySizeBounds_M77306

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field.IntegralBasisPrimeParameters.ArithmeticGaloisAction_1
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

def exists_common_coordinate_indexing (k : ℕ) : Fin k ⊕ Fin (G.n - k) → ℕ := Sum.elim (fun a => a) (fun j => k + 1 + j)

abbrev split_index_type (k : ℕ) : Type := (a : {i : Fin G.n // (i : ℕ) < k}) → mem_of_coordinate_extension D (G.MonotoneOrbitBounds a.1)

abbrev split_fiber_type (k : ℕ) : Type :=
  ((a : {i : Fin G.n // k < (i : ℕ)}) → mem_of_coordinate_extension D (G.MonotoneOrbitBounds a.1)) × mem_of_coordinate_extension D G.B₀ × mem_of_coordinate_extension D G.is_conjugate_at_level

def low (k : ℕ) (ω : characteristic_locus) : split_index_type G k := fun a => G.X a.1 ω

def high (k : ℕ) (ω : characteristic_locus) : split_fiber_type G k := (fun a => G.X a.1 ω, G.Z ω, G.R ω)

def split_coordinate_depth (k : ℕ) : Fin k ⊕ Fin (G.n - k) → ℕ := Sum.elim (fun a => G.MonotoneOrbitBounds a) (fun j => G.M (k + 1 + j))

instance ne_zero_split_coordinate_depth (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : NeZero (split_coordinate_depth G k γ) := by
  rcases γ with a | j
  · exact G.orbit_bound_ne_zero _
  · exact G.inst_ne_zero_modulus _

def split_residue_coordinates (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : characteristic_locus → mem_of_coordinate_extension D (split_coordinate_depth G k γ) :=
  fun ω => basis_coordinates_mod b (split_coordinate_depth G k γ) (G.integral_coordinate_family k (exists_common_coordinate_indexing G k γ) ω)

def split_index (k : ℕ) : Fin k ⊕ Fin (G.n - k) → ℕ :=
  Sum.elim (fun a => G.MonotoneOrbitBounds a) (fun j => if k + 1 + (j : ℕ) < G.n then G.MonotoneOrbitBounds (k + 1 + j) else G.is_conjugate_at_level)

instance ne_zero_split_index (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : NeZero (split_index G k γ) := by
  rcases γ with a | j
  · exact G.orbit_bound_ne_zero _
  · simp only [split_index, Sum.elim_inr]
    split_ifs
    · exact G.orbit_bound_ne_zero _
    · exact G.level_ne_zero

def split_integral_residue_coordinates (c₀ : ℤ) (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : characteristic_locus → mem_of_coordinate_extension D (split_index G k γ) :=
  fun ω => basis_coordinates_mod b (split_index G k γ) (G.integral_prime_coordinate c₀ k (exists_common_coordinate_indexing G k γ) ω)

end com_125.Field.IntegralBasisPrimeParameters.ArithmeticGaloisAction_1
