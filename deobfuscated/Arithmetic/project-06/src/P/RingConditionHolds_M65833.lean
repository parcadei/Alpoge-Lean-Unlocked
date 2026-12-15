module
public import P.LevelLeOfParameterSubset_M89751
public import P.SublatticeShiftAndTailConditions_M90049
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.DerivationAevalOption_M94691

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.MonotoneChainCompleteness w_arith.polynomial_submodule_integrality_condition w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition

namespace lang_silverman_bound_of_witt_and_ideal_data

theorem field_point_condition_mono {a g g' : ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : tuple_complexity_condition a g z) : tuple_complexity_condition a g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn, s, hs, w, fun l => alg_111 h (hw l), hgen⟩

end lang_silverman_bound_of_witt_and_ideal_data

open w_arith.polynomial_submodule_integrality_condition.lang_silverman_bound_of_witt_and_ideal_data in
theorem ring_condition_holds_1 : lang_silverman_bound_of_witt_and_ideal_data := by
  intro h_mem_130 h_finite_24 a G G' h_loc_22189 h_arg_12653 hSA g K _ _ O n z D c hlo_136 hD hz hc hcs h_le_1258 h_loc_6437
  have hG : SublatticeShiftAndTailConditions a G := h_loc_22189.1
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_mem_1351⟩ := hcs
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = optionEquivLeft ℤ (Fin n) H := ⟨_, rfl⟩
  have h_ne_zero_368 : Q ≠ 0 := by
    rw [hQ]
    exact fun h => h_ne_zero_173 ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_loc_20420, -⟩ := bombieri_lang_height_conjecture_holds_1 (Fin n) (Fin n) g g 0 0
  have h_loc_2021 : Bounded_1 g Q.trailingCoeff := hQ ▸ (h_loc_20420 H h_loc_24104).2 _
  have hc0 : Q.trailingCoeff ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.mp h_ne_zero_368
  have h_loc_20168 := root_coefficient_valuation_bound hz hc h_le_1258 (hQ ▸ (aeval_option_eq_eval_two z c H).symm.trans h_mem_1351)
  obtain ⟨p, i, hpb, -, h_loc_17970, hpu⟩ := h_mem_130 K O n g z Q.trailingCoeff hz hc0 h_loc_2021 h_loc_20168
  obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := bombieri_lang_height_conjecture_holds_1 (Fin n) (Fin n) (g * g + g) (g * g + g) p 0
  obtain ⟨z', hz'⟩ : ∃ z', z' = Function.update z i (aeval z p) := ⟨_, rfl⟩
  have h_loc_2086 : exists_section_derivative_matrix D z' = aeval z (pderiv i p) := by rw [hz', (h_finite_24 K n D z).1 hD i, derivation_aeval_option hD]
  have h_loc_20536 : O.valuation (exists_section_derivative_matrix D z') = 1 := h_loc_2086 ▸ hpu
  have h_ne_zero_968 : exists_section_derivative_matrix D z' ≠ 0 := fun h => by rw [h, map_zero] at h_loc_20536; exact zero_ne_one h_loc_20536
  obtain ⟨h_arg_2161, D', hD', hchain⟩ := (h_finite_24 K n D z').2 h_ne_zero_968
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, g₁ = 2 * (g * g + g) + 3 := ⟨_, rfl⟩
  have h_le_5052 : g₁ ≤ G g := by
    have h4 : 4 * (g * g + g + g + 1) ≤ G g :=
      hG.add_mul_le_iterate (i := 0) (show g ≤ a + g by omega) (show g ≤ a + g by omega)
    omega
  have h_le_7762 : g₁ ≤ G' g := h_le_5052.trans (show G^[1] g ≤ G' g from h_loc_22189.le (by norm_num) le_rfl)
  have h_loc_15676 : G (G (G g₁)) ≤ G' g :=
    (hG.mono (hG.mono (hG.mono h_le_5052))).trans (show G^[4] g ≤ G' g from h_loc_22189.le (by norm_num) le_rfl)
  have hpz : Alg_102 g₁ z (aeval z p) := alg_111 (by omega) (alg_of_size_aeval z hpb)
  have h_lt_573 : Alg_102 g₁ z (aeval z (pderiv i p)) := alg_111 (by omega) (alg_of_size_aeval z (hpd hpb i))
  have h_loc_18213 : ∀ l, Alg_102 g₁ z (z l) := fun l => alg_111 (by omega) (alg_of_size_coordinate z l)
  have h_loc_18429 : ∀ l, Alg_102 g₁ z (z' l) := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using hpz
    · simpa [hz', Function.update_apply, hl] using h_loc_18213 l
  have h_mem_991 : ∀ l, z' l ∈ O := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using aeval_mem_of_integral_coeffs hz p
    · simpa [hz', Function.update_apply, hl] using hz.2 l
  obtain ⟨h_loc_12334, twisted_real_part_cosine_bound⟩ := h_arg_12653 g₁ K n z z' (lang_silverman_bound_of_witt_and_ideal_data.field_point_condition_mono (by omega) hlo_136) h_arg_2161 h_loc_18429
  have h_loc_12503 : ∀ x ∈ O, Alg_102 (G (G g₁)) z' x → ∀ j, D' j x ∈ O := by
    intro x hx hxs j
    have hxz : Alg_102 (G (G (G g₁))) z x := (twisted_real_part_cosine_bound (G (G g₁)) (hG.le_iterate_of_growth 2 g₁) x).2 hxs
    have h_loc_576 : ∀ l, Function.update z' j x l ∈ O ∧ Alg_102 (G' g) z (Function.update z' j x l) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using ⟨hx, alg_111 h_loc_15676 hxz⟩
      · simpa [Function.update_apply, hl] using ⟨h_mem_991 l, alg_111 h_le_7762 (h_loc_18429 l)⟩
    have hmem : exists_section_derivative_matrix D (Function.update z' j x) ∈ O := integral_derivation_section D fun l k => h_loc_6437 _ (h_loc_576 l).1 (h_loc_576 l).2 k
    have hinv : (exists_section_derivative_matrix D z')⁻¹ ∈ O := (O.valuation_le_one_iff _).mp (by rw [map_inv₀, h_loc_20536, inv_one])
    have h3 : D' j x = exists_section_derivative_matrix D (Function.update z' j x) * (exists_section_derivative_matrix D z')⁻¹ := by
      rw [← (h_finite_24 K n D' z').1 hD' j x, hchain, mul_inv_cancel_right₀ h_ne_zero_968]
    rw [h3]
    exact mul_mem hmem hinv
  have h_lt_916 : O.valuation (z' i) < 1 := by simpa [hz'] using h_loc_17970
  obtain ⟨O', height_ratio_le, hstab, hdom⟩ := hSA (G g₁) K O n z' D' i h_loc_12334 hD' ⟨hz.1, h_mem_991⟩ h_lt_916 h_loc_12503
  have hto : ∀ x, Alg_102 g₁ z x → Alg_102 (G g₁) z' x := fun x hx => (twisted_real_part_cosine_bound g₁ le_rfl x).1 hx
  refine ⟨O', height_ratio_le, fun j x hx => ?_, fun x hx => hdom x (hto x (alg_111 (by omega) hx))⟩
  have h_mem_659 : ∀ l, z l ∈ O' := fun l => (hdom (z l) (hto _ (h_loc_18213 l))).1 (hz.2 l)
  have h_loc_576 : ∀ l, Function.update z j x l ∈ O' := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simpa using hx
    · simpa [Function.update_apply, hl] using h_mem_659 l
  have hmem : exists_section_derivative_matrix D' (Function.update z j x) ∈ O' := integral_derivation_section D' fun l k => hstab k _ (h_loc_576 l)
  have h_mem_86 : exists_section_derivative_matrix D z' ∈ O' := by rw [h_loc_2086]; exact (hdom _ (hto _ h_lt_573)).1 (aeval_mem_of_integral_coeffs hz _)
  rw [← (h_finite_24 K n D z).1 hD j x, hchain]
  exact mul_mem hmem h_mem_86

end w_arith.LogarithmicHeights_1
