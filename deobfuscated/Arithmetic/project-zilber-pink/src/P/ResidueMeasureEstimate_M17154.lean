module
public import P.FieldRangeLeOfRatiosGenerate_M51399

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.subspace_bound_condition.ArchimedeanMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : PadicComplexValuation L}

theorem residue_measure_estimate (D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p) (m : 𝓞 L) (definable_is_homogeneous : D.integer_index_set.τ • m ∈ D.F)
    (hm0 : p.1.ι (D.integer_index_set.τ • m) = 0) (hh : Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2)
    (V₀ V₁ : characteristic_locus → 𝓞 L) (h_ne_zero_1096 : Loc V₀) (hV₁ : Loc V₁)
    (h₀ : thi_100 (fun o => V₀ o ≠ D.integer_index_set.V none o) ≤ sc.τ / 4)
    (h₁ : thi_100 (fun o => V₁ o ≠ D.integer_index_set.V none o + m * D.integer_index_set.V (some (.inr ())) o) ≤ sc.τ / 4) (x x' : w.W.M.F)
    (hx : w.galois_approximation_condition sc D.integer_index_set.a (fun α => α.elim V₀ fun γ => w.conjugate_integer_family 1 (D.integer_index_set.U γ)) x)
    (hx' : w.galois_approximation_condition sc D.integer_index_set.a (fun α => α.elim V₁ fun γ => w.conjugate_integer_family 1 (D.integer_index_set.U γ)) x') :
    dist (w.map_105 p x') (w.map_105 p x) ≤ 2 * D.residue_measure_scale := by
  have hz : p.1.ι (D.integer_index_set.τ • m) = p.1.ι (D.integer_index_set.τ • D.ul D.c₀) := by
    rw [hm0, D.vanishes_at_base, _root_.smul_zero, map_zero]
  have h_loc_8439 : p.1.ι (D.integer_index_set.τ • (0 : 𝓞 L)) = p.1.ι (D.integer_index_set.τ • D.ul D.c₀) := by
    rw [D.vanishes_at_base]
  have hum : ∀ v', D.integer_index_set.τ • m ≠ (D.cur.cN v' : 𝓞 L) := by
    intro v' h
    exact D.cur.placewise_bound v' (h ▸ definable_is_homogeneous)
  have hu0 : ∀ v', D.integer_index_set.τ • (0 : 𝓞 L) ≠ (D.cur.cN v' : 𝓞 L) := by
    intro v' h
    rw [_root_.smul_zero] at h
    have h1 := (D.cur.place_bounds v').2
    have h2 : D.cur.cN v' = 0 := by exact_mod_cast h.symm
    omega
  have log_height_linear_family : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]
    positivity
  have e₁ := D.integral_coordinate_compatibility m hum hh D.c₀ hz V₁ hV₁ h₁ x' hx'
  have e₀ := D.integral_coordinate_compatibility 0 hu0 log_height_linear_family D.c₀ h_loc_8439 V₀ h_ne_zero_1096 (by simpa using h₀) x hx
  calc dist (w.map_105 p x') (w.map_105 p x)
      ≤ dist (D.coordinate_derivation.exi_113 (D.field_range_le_of_ratios_generate D.c₀)) (w.map_105 p x') + dist (D.coordinate_derivation.exi_113 (D.field_range_le_of_ratios_generate D.c₀)) (w.map_105 p x) :=
        dist_triangle_left _ _ _
    _ ≤ D.residue_measure_scale + D.residue_measure_scale := add_le_add e₁ e₀
    _ = 2 * D.residue_measure_scale := by ring

end com_125.Field.Quantitative_1.subspace_bound_condition.ArchimedeanMeasure
