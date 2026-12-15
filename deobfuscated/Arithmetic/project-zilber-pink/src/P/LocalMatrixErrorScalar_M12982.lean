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

theorem local_matrix_error_scalar (ℓ : Nat.Primes) (S : h.W.M.Sub κ) (a : 𝓞 L) (ha : a ≠ 0) :
    h.A.local_matrix_error ℓ (derivation_frame_base_change h.ω (a • (1 : Matrix κ κ (𝓞 L)))) (h.e κ S) =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (Fin_101.eta_100 S) :=
  h.scalar ℓ S a ha

end Ext

end com_125.Field
