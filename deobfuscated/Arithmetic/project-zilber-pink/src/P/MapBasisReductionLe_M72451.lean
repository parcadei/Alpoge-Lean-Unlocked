module
public import P.IndependentDescentMono_M39298

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

def integral_basis_reduction {P : Nat.Primes} (ι : 𝓞 L →+* prime_field_alg_closure P) (S : h.W.M.Sub κ) : (h.A.res P).M.Sub κ :=
  (h.A.red P (h.e κ S)).map (basis_image_matrix h.ω ι κ)

variable {P : Nat.Primes} (ι : 𝓞 L →+* prime_field_alg_closure P)

theorem integral_reduction_sum_index (hP : Num_100 L P) (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.integral_basis_reduction ι (S.sum_index_submodule S') = (h.integral_basis_reduction ι S).sum_index_submodule (h.integral_basis_reduction ι S') :=
  h.scalar_extension_subspace_comparison P hP ι S S'

theorem map_basis_reduction_le (hP : Num_100 L P) (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.integral_basis_reduction ι S).map (t.map ι) ≤ h.integral_basis_reduction ι (S.map (toF t)) :=
  h.relation_bound_map_int_matrix P hP ι t S

end Ext

end com_125.Field
