module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

theorem Matrix.commutant_eq_span {F : Type*} [Field F]
    {A M : Matrix (Fin 2) (Fin 2) F} (hA : ∀ s : F, A ≠ s • 1) (h : Commute M A) :
    ∃ a b : F, M = a • 1 + b • A := by
  have e : ∀ i j, (M * A) i j = (A * M) i j := fun i j => by rw [h.eq]
  have h_loc_19828 := e 0 0
  have hei_103 := e 0 1
  have hlo_156 := e 1 0
  have h_loc_5274 := e 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h_loc_19828 hei_103 hlo_156 h_loc_5274
  by_cases hb : A 0 1 = 0
  · by_cases hc : A 1 0 = 0
    · have eventually_det_norm_controls_sum : A 0 0 - A 1 1 ≠ 0 := by
        intro eventually_det_norm_controls_sum
        refine hA (A 0 0) ?_
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hb, hc, sub_eq_zero.mp eventually_det_norm_controls_sum]
      have hy : M 0 1 * (A 0 0 - A 1 1) = 0 := by
        linear_combination (-1 : F) * hei_103 + M 0 0 * hb - M 1 1 * hb
      have hz : M 1 0 * (A 0 0 - A 1 1) = 0 := by
        linear_combination hlo_156 - M 1 1 * hc + M 0 0 * hc
      have hy' := (mul_eq_zero.mp hy).resolve_right eventually_det_norm_controls_sum
      have hz' := (mul_eq_zero.mp hz).resolve_right eventually_det_norm_controls_sum
      refine ⟨M 0 0 - (M 0 0 - M 1 1) / (A 0 0 - A 1 1) * A 0 0,
        (M 0 0 - M 1 1) / (A 0 0 - A 1 1), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb, hc, hy', hz']
      field_simp
      ring
    · refine ⟨M 0 0 - M 1 0 / A 1 0 * A 0 0, M 1 0 / A 1 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · field_simp
        linear_combination -h_loc_5274
      · field_simp
      · field_simp
        linear_combination hlo_156
  · refine ⟨M 0 0 - M 0 1 / A 0 1 * A 0 0, M 0 1 / A 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · field_simp
    · field_simp
      linear_combination -h_loc_19828
    · field_simp
      linear_combination -hei_103
