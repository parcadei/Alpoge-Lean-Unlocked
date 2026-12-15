module
public import P.ExistsUniformAdjointResidualBound_M22030
public import P.EventFunctionalMono_M01722

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field
open Ari_102 PrimeLocalAnalysis

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

def basis_coordinates_mod (b : Module.Basis D ℤ O) (q : ℕ) (t : O) : mem_of_coordinate_extension D q := fun j => ((b.repr t j : ℤ) : ZMod q)

def translate_coordinates (b : Module.Basis D ℤ O) {q : ℕ} (x : mem_of_coordinate_extension D q) (t : O) : mem_of_coordinate_extension D q := x + basis_coordinates_mod b q t

def basis_coordinate_size (b : Module.Basis D ℤ O) (t : O) : ℕ := Finset.univ.sup fun j => (b.repr t j).natAbs

def optional_coordinate_row {q : ℕ} (Ω : ℕ) (x : mem_of_coordinate_extension D q) : D → ℕ := fun j => (x j).val / Ω

end com_125.Field
