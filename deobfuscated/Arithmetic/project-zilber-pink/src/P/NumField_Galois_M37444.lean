module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.PadicComplexValuation_M73159

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace MaskedCoefficientBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem small (p : PadicComplexValuation L) (y : h.W.M.F) (n : (h.A.res p.1.P).M.F) (hn : mem_polar_cone_1 n) :
    isi_100 (exi_148 y) ≤ dist (h.map_105 p y) n := by
  have hK := isc_100 (X := h.W.M.F)
  have hK' := isc_100 (X := (h.A.res p.1.P).M.F)
  have hpc := closed_cone_projection_spec hK.1 hK.2 y
  have hθ : admissible_point (exi_148 y) := hpc.1
  have hinv : admissible_point (h.map_105 p (exi_148 y)) := fun g => by
    rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, ← h.residue_map_permute, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, hθ g]
  have hny := (h.residue_map_preserves_invariants p y).2
  have h_loc_10444 := (h.residue_map_preserves_invariants p (exi_148 y)).2
  have hd := h.dist_map_to_residue_field_le p y (exi_148 y)
  have h2 : matrix_family_bilinear_form y (exi_148 y) ≤ matrix_family_bilinear_form (h.map_105 p y) (h.map_105 p (exi_148 y)) := by
    unfold matrix_family_bilinear_form
    rw [hny, h_loc_10444]
    have := pow_le_pow_left₀ dist_nonneg hd 2
    linarith
  have h1 : matrix_family_bilinear_form y (exi_148 y) = isi_100 (exi_148 y) ^ 2 := hpc.2.1
  have h_cont_29 := closed_cone_projection_spec hK'.1 hK'.2 (h.map_105 p y)
  have h3 : matrix_family_bilinear_form (h.map_105 p y) (h.map_105 p (exi_148 y)) ≤ matrix_family_bilinear_form (exi_148 (h.map_105 p y)) (h.map_105 p (exi_148 y)) :=
    h_cont_29.2.2.1 _ hinv
  have h4 : ∀ a b : (h.A.res p.1.P).M.F, matrix_family_bilinear_form a b ≤ isi_100 a * isi_100 b := fun a b => by
    have hab : |isi_100 a - isi_100 b| ≤ dist a b := abs_dist_sub_le a b 0
    have hsq : (isi_100 a - isi_100 b) ^ 2 ≤ dist a b ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    unfold matrix_family_bilinear_form
    nlinarith
  have h5 : isi_100 (exi_148 (h.map_105 p y)) ≤ dist (h.map_105 p y) n := by
    have form_nonneg_of_mem : exi_148 n = 0 := (mem_polar_cone_iff_pairing_eq_zero n).1 hn
    have hl := (Had_100.lipschitz_with_proj (hK'.1.clo_100 hK'.2)).dist_le_mul (h.map_105 p y) n
    simp only [NNReal.coe_one, one_mul] at hl
    calc isi_100 (exi_148 (h.map_105 p y)) = dist (exi_148 (h.map_105 p y)) (exi_148 n) := by rw [form_nonneg_of_mem]; rfl
      _ ≤ dist (h.map_105 p y) n := hl
  have ha : 0 ≤ isi_100 (exi_148 y) := dist_nonneg
  have hb : 0 ≤ isi_100 (exi_148 (h.map_105 p y)) := dist_nonneg
  have h_loc_3471 : isi_100 (exi_148 y) ^ 2 ≤ isi_100 (exi_148 (h.map_105 p y)) * isi_100 (exi_148 y) := by
    have := h4 (exi_148 (h.map_105 p y)) (h.map_105 p (exi_148 y))
    rw [h_loc_10444] at this
    linarith
  have hle : isi_100 (exi_148 y) ≤ isi_100 (exi_148 (h.map_105 p y)) := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact hle.trans h5

end MaskedCoefficientBounds

end com_125.Field
