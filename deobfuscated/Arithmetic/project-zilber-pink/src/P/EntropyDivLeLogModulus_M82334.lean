module
public import P.FlatUltrafilterModel_M04735
public import P.EntropyLeLogCardOfLoc_M03106

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem entropy_div_le_log_modulus {q : ℕ} [NeZero q] {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) (d : ℕ) :
    H (fun ω => (X ω).val / d) ≤ Real.log q := by
  have hL : Loc X := hX.1
  have h1 : H (fun ω => (X ω).val / d) ≤ H X := entropy_le_of_observable hL (by intro ω ω' h; simp only [h])
  have h2 : H X ≤ Real.log (Fintype.card (ZMod q)) := entropy_le_log_card_of_loc hL
  rw [ZMod.card] at h2
  exact h1.trans h2

end com_125
