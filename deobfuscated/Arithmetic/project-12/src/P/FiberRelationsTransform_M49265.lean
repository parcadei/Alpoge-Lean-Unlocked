import P.NormalizedMinorEqDivSquare_M29773

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem wronskian_twist_formula (a : Fin 4 → F) (ζ : F) (hc : D ζ = 0) (i j : Fin 4) :
    exi_101 D ![a 0, ζ * a 3, a 2, ζ * a 1] i j = ![1, ζ, 1, ζ] i * ![1, ζ, 1, ζ] j * exi_101 D a (![0, 3, 2, 1] i) (![0, 3, 2, 1] j) := by
  fin_cases i <;> fin_cases j <;> simp [exi_101, Derivation.leibniz, hc] <;> ring

theorem fiber_relations_swap {a : Fin 4 → F} (s : ExtValProp.Com_101 D a) : ExtValProp.Com_101 D ![a 0, a 2, a 1, a 3] := by
  obtain ⟨e, n, ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩, m⟩ := s
  refine ⟨?_, fun k => ?_, ⟨ist_100, def_101, ?_⟩, fun k l exists_compatible_local_transform => ?_⟩
  · simp; linear_combination e
  · fin_cases k <;> simp [n]
  · simpa using matrix_criterion_of_valuation_reduction
  · have : exi_101 D ![a 0, a 2, a 1, a 3] k l = exi_101 D a (![0, 2, 1, 3] k) (![0, 2, 1, 3] l) := by
      fin_cases k <;> fin_cases l <;> simp [exi_101]
    rw [this]; apply m
    fin_cases k <;> fin_cases l <;> simp_all

theorem fiber_relations_twist {a : Fin 4 → F} {ζ : F} (hz : ζ ^ 8 = -1) (hc : D ζ = 0) (s : ExtValProp.Com_101 D a) :
    ExtValProp.Com_101 D ![a 0, ζ * a 3, a 2, ζ * a 1] := by
  obtain ⟨e, n, ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩, m⟩ := s
  have h_loc_8439 : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have differential_control_of_integrality : ∀ x : F, (ζ * x) ^ 8 = -x ^ 8 := fun x => by rw [mul_pow, hz]; ring
  refine ⟨?_, fun k => ?_, ⟨?_, by simpa using ist_100, ?_⟩, fun k l exists_compatible_local_transform => ?_⟩
  · simp [differential_control_of_integrality]; linear_combination e
  · fin_cases k <;> simp [n, h_loc_8439]
  · simp [differential_control_of_integrality]; intro h; exact matrix_criterion_of_valuation_reduction (by linear_combination h)
  · simp [differential_control_of_integrality]; intro h; exact def_101 (by linear_combination h)
  · rw [wronskian_twist_formula a ζ hc]
    have wed_100 : ∀ k : Fin 4, ![1, ζ, 1, ζ] k ≠ 0 := fun k => by fin_cases k <;> simp [h_loc_8439]
    refine mul_ne_zero (mul_ne_zero (wed_100 k) (wed_100 l)) (m _ _ ?_)
    fin_cases k <;> fin_cases l <;> simp_all

theorem fiber_relations_transform {a : Fin 4 → F} {ζ : F} (hz : ζ ^ 8 = -1) (hc : D ζ = 0) (s : ExtValProp.Com_101 D a) (i : Fin 3) :
    ExtValProp.Com_101 D (ExtValProp.pro_100 ζ i a) := by
  fin_cases i
  · exact s
  · exact fiber_relations_swap s
  · exact fiber_relations_twist hz hc s

theorem regular_derivation_tuple_condition [CharZero K] {a : Fin 4 → F} (hf : RegularDerivation D) (w : ExtValProp.wronskian_product_span_inclusion) (s : ExtValProp.Com_101 D a) :
    ExtValProp.quartic_coordinate_condition K a := by
  obtain ⟨e, n, ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩, m⟩ := s
  have h := w K F D ![1, -1, -1, 1] a hf (fun i => ⟨by fin_cases i <;> simp, n i⟩)
    (by simp [Fin.sum_univ_four]; linear_combination e)
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      all_goals first
        | exact fun h => def_101 (by linear_combination h)
        | exact fun h => ist_100 (by linear_combination h)
        | exact fun h => matrix_criterion_of_valuation_reduction (by linear_combination h)
        | exact fun h => def_101 (by linear_combination -h)
        | exact fun h => ist_100 (by linear_combination -h)
        | exact fun h => matrix_criterion_of_valuation_reduction (by linear_combination -h)
        | exact fun h => def_101 (by linear_combination e + h)
        | exact fun h => ist_100 (by linear_combination e + h)
        | exact fun h => matrix_criterion_of_valuation_reduction (by linear_combination e + h)
        | exact fun h => def_101 (by linear_combination h - e)
        | exact fun h => ist_100 (by linear_combination h - e)
        | exact fun h => matrix_criterion_of_valuation_reduction (by linear_combination h - e)
        | exact fun h => def_101 (by linear_combination -h - e)
        | exact fun h => ist_100 (by linear_combination -h - e)
        | exact fun h => matrix_criterion_of_valuation_reduction (by linear_combination -h - e)
        | exact fun h => def_101 (by linear_combination e - h)
        | exact fun h => ist_100 (by linear_combination e - h)
        | exact fun h => matrix_criterion_of_valuation_reduction (by linear_combination e - h))
    ⟨0, 1, m 0 1 (by decide)⟩
  exact h.2.1

end
end w_arith.ValueGroupArithmetic
