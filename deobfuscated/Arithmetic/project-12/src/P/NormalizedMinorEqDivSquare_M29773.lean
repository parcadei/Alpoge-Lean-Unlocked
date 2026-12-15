import P.GradedOperatorExpansion_M88889

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem normalized_minor_eq_div_square (a : Fin 4 → F) (h : a 3 ≠ 0) (i j : Fin 4) :
    exi_101 D (fun k => a k / a 3) i j = exi_101 D a i j / a 3 ^ 2 := by
  simp only [exi_101, Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem generic_relations_div_last {a : Fin 4 → F} (s : ExtValProp.Com_101 D a) : ExtValProp.Com_101 D (fun k => a k / a 3) := by
  have h3 := s.ne 3
  refine ⟨?_, fun i => div_ne_zero (s.ne i) h3, ?_, fun i j hij => ?_⟩
  · simp only [div_pow]
    rw [← add_div, ← add_div, s.eq]
  · obtain ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩ := s.off
    refine ⟨?_, ?_, ?_⟩
    · simp only [div_pow]; intro e; exact def_101 (by field_simp at e; linear_combination e)
    · simp only [div_pow]; intro e; exact ist_100 (by field_simp at e; linear_combination e)
    · simp only [div_pow]; rw [← add_div]; exact div_ne_zero matrix_criterion_of_valuation_reduction (pow_ne_zero _ h3)
  · rw [normalized_minor_eq_div_square a h3]; exact div_ne_zero (s.mat_109 i j hij) (pow_ne_zero _ h3)

theorem derivation_minor_smul (a : Fin 4 → F) (z : K) (c : Fin 4 → K) (i j : Fin 4) :
    exi_101 D (fun k => algebraMap K F (c k) * a k) i j = algebraMap K F (c i * c j) * exi_101 D a i j := by
  simp only [exi_101, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, map_mul]
  ring

end
end w_arith.ValueGroupArithmetic
