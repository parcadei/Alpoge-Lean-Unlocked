module
public import P.ExistsRightInverseMinorBound_M08549

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field.NumberFieldResidues
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

def lam : characteristic_locus → 𝓞 L := fun ω => ∑ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * exists_uniform_adjoint_residual_bound b (G.X k ω)

def top (j : ℕ) : characteristic_locus → mem_of_coordinate_extension D (G.M 0) := fun ω =>
  basis_coordinates_mod b (G.M 0) (lam G ω + G.loc_100 * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω) + (G.S : 𝓞 L) * exists_uniform_adjoint_residual_bound b (G.hypersurface_coefficient_family j ω))

end com_125.Field.NumberFieldResidues
