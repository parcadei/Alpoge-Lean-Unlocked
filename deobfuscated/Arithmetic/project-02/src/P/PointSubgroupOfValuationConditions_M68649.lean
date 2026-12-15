import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

theorem point_subgroup_of_valuation_conditions_1 : field_dimension_bound := by
  intro matrix_submodule_structure wedge decompose L K _ _ _ _ p m ω f hX hind exh_100
  have : CharZero L := (algebraMap L ℂ).charZero
  obtain ⟨eva_108, g, hg, hgi⟩ := hind
  have hT : (PiTensorProduct.tprod K fun _ : Fin m => ω : V.SchemeSetting_1.PluriForm_1 L K p m) ≠ 0 ∧
      f 0 ≠ 0 := by
    have h0 := eva_108
    simp only [exists_branched_fibers_and_pullback] at h0
    exact ⟨right_ne_zero_of_smul h0, left_ne_zero_of_smul h0⟩
  have hgf : ∀ i, f i.succ = g i * f 0 := by
    intro i
    have h := hgi i
    simp only [exists_branched_fibers_and_pullback] at h
    rw [smul_smul] at h
    exact smul_left_injective K hT.1 h
  have hs : (fun i => f i.succ / f 0) = g := funext fun i => by
    rw [hgf, mul_div_cancel_right₀ (g i) hT.2]
  obtain ⟨t, c, y, rfl⟩ := (matrix_submodule_structure L K p).1 ω
  have hw : ∀ i, gram_form_eq_quadratic_of_sum L c (fun a => (Fin.cons (g i) (y a) : Fin (p + 1) → K)) = 0 := fun i =>
    wedge L K p m t c y (f 0) (g i) hX hT.2 fun O hO =>
      ⟨exh_100 0 O hO, by rw [← hgf]; exact exh_100 i.succ O hO⟩
  obtain ⟨a, ha⟩ := (decompose L K p t c y hX).1 g hg hw
  exact ⟨a, by rw [hs]; exact ha⟩

end w_arith.uniform_bombieri_lang
