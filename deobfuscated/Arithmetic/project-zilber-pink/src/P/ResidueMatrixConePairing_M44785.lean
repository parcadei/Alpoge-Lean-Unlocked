module
public import P.WeightedFiberDistanceBound_M57983
public import P.PrimePowerLiftConditionReindex_M74183
public import P.EventFunctionalMono_M01722

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone Ari_102.PrimeLocalAnalysis.FiniteMeasureModels Ari_102.PrimeLocalAnalysis.ResidueSums

def coordinate_extension_equiv_1 (Ω v : ℕ) [NeZero Ω] [NeZero v] : ZMod (Ω * v) ≃ ZMod Ω × Fin v where
  toFun x := (((x.val % Ω : ℕ) : ZMod Ω), ⟨x.val / Ω, Nat.div_lt_of_lt_mul (ZMod.val_lt x)⟩)
  invFun p := ((p.1.val + Ω * p.2.val : ℕ) : ZMod (Ω * v))
  left_inv x := by
    simp only [ZMod.val_natCast, Nat.mod_mod]
    rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv p := by
    have h_mem_2487 : 0 < Ω := Nat.pos_of_ne_zero (NeZero.ne Ω)
    have h1 : p.1.val < Ω := ZMod.val_lt p.1
    have hlt : p.1.val + Ω * p.2.val < Ω * v := by
      have h2 : p.2.val + 1 ≤ v := p.2.isLt
      nlinarith
    simp only [ZMod.val_cast_of_lt hlt]
    ext
    · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, ZMod.natCast_zmod_val]
    · simp only [Nat.add_mul_div_left _ _ h_mem_2487, Nat.div_eq_of_lt h1, zero_add]

variable {Ω v : ℕ} [NeZero Ω] [NeZero v]

theorem indep_coordinate_extension_components {X : characteristic_locus → ZMod (Ω * v)} (hX : siegel_uniformization_1 X) :
    siegel_uniformization_1 (fun ω => (coordinate_extension_equiv_1 Ω v (X ω)).1) ∧ siegel_uniformization_1 (fun ω => (coordinate_extension_equiv_1 Ω v (X ω)).2) ∧
      Indep (fun ω => (coordinate_extension_equiv_1 Ω v (X ω)).1) (fun ω => (coordinate_extension_equiv_1 Ω v (X ω)).2) :=
  uniform_pair_iff.mp (siegel_uniformization_comp_equiv hX (coordinate_extension_equiv_1 Ω v))

variable (w : FlatUltrafilterModel)

theorem FlatUltrafilterModel.residue_matrix_cone_pairing (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a)
    {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) {Γ : Type} {Z : characteristic_locus → Γ} (h_subset_72 : Indep E Z) :
    matrix_family_bilinear_form (witt_lift_matrix_condition (w.A.res P) Z) (w.con_100 P n a E) = 0 := by
  unfold FlatUltrafilterModel.con_100
  split_ifs with h
  · rw [← (w.core P).map_valuation_matrix_of_loc h_subset_72.2.1, ((w.core P).preserves_pairing_and_invariant _ _).1, matrix_family_pairing_comm]
    have h_loc_22590 := com_125.Cone.equivariant_sum_filtration_increments (w.sys P h) ha
    exact bilinear_form_eq_zero_of_indep h_subset_72 (h_loc_22590.preserved_under_nonneg_shift E hE) (h_loc_22590.eqv.exists_base_coordinates_of_galois_stable_line hE) (bounded_parameter_set_of_loc h_subset_72.2.1)
  · simp

end com_125
