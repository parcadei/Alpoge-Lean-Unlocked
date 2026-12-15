import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ResidueMeasureTheorem_M77512

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration DisjointConjugateSupports)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

namespace lift_of_scaled_weights

variable {𝒜 : Type}

def germ_linear_substitution (u : ℕ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 → ℤ := fun α => v (.inl α) + u * v (.inr α)

theorem germ_substitution_row_condition (u : ℕ) : matrix_row_condition (germ_linear_substitution (𝒜 := 𝒜) u) := by
  refine ⟨fun v v' => ?_, fun v => ⟨Sum.elim v 0, ?_⟩⟩
  · funext α
    simp only [germ_linear_substitution, Pi.add_apply]
    ring
  · funext α
    simp [germ_linear_substitution]

theorem germ_substitution_constant_family [Fintype 𝒜] {R : Type} [CommRing R] (u : ℕ) (w : 𝒜 → R) :
    weight_map_compatible (germ_linear_substitution u) (fun _ : Unit => w) fun _ : Unit => Sum.elim w fun l => u * w l := by
  refine ⟨germ_substitution_row_condition u, fun _ v => ?_⟩
  simp only [gram_form_eq_quadratic_of_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, germ_linear_substitution,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring

theorem coordinate_data_zero {β : Type} [Fintype β] {V : β → augmented_index_sum} {w : β → ℝ} {I : Finset prime_measure_index}
    (h : DisjointConjugateSupports V w I) : CharZeroCoordinateData V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, weighted_family_self])⟩

end lift_of_scaled_weights

open lift_of_scaled_weights in
theorem finite_number_field_criterion_1 : scaled_weight_lift_of_prime_decomposition := by
  intro arithmetic_bound_condition_2 scale_condition_6 scale_condition_1 height_control finish A n L hL 𝒜 _ _ z z₁ w a u D c h_loc_2816 hu hz hlift
    Z int_109
  obtain ⟨-, -, -, -, -, -, -, finite_measure_condition_holds, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    finite_residue_measure_property, -, -, -, finite_type_condition_holds⟩ := w_arith.E.residue_measure_theorem
  set z₂ : 𝒜 ⊕ 𝒜 → ℝ := Sum.elim z₁ fun α => z α - Real.log u with hz₂
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.hundred_le_u_of_scale_separation.1
  have ten_101 : (100 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    hU.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hcard : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast h_loc_2816.card
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-L.x) ≤ Real.exp (n * L.S.residue_polynomial_1 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [hL.analytic_component_size.2.2.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have h_loc_7596 := hL.analytic_component_size.2.2.1
  have h_le_1152 : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) = 2 * Fintype.card 𝒜 := by
    rw [Fintype.card_sum]; push_cast; ring
  have lie_103 : (0 : ℝ) ≤ L.N := le_trans (Nat.cast_nonneg _) hcard
  have he0 := (Real.exp_pos (n * L.S.residue_polynomial_1 - L.x)).le
  have h_loc_18716 : 20 * (Fintype.card 𝒜 : ℝ) * Real.exp (-L.x) ≤ L.π := by
    have h1 : 20 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
    calc _ ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.residue_polynomial_1 - L.x) :=
          mul_le_mul h1 parabolic_lie_automorphism_exp_of_nilpotent_ad (Real.exp_pos _).le (by positivity)
      _ ≤ L.π := h_loc_7596
  have h_loc_23949 : 2 * (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) * Real.exp (n * L.S.residue_polynomial_1 - L.x) ≤ L.π := by
    refine le_trans ?_ h_loc_7596
    exact mul_le_mul_of_nonneg_right (by nlinarith) he0
  have blo_104 : 0 ≤ L.J := by
    have := hL.size.1
    have : 0 ≤ L.H + L.x := by
      linarith [hL.size.2.2.1, hL.size.2.2.2, (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]
    nlinarith [pow_nonneg (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U) 36]
  have hh : 0 ≤ L.h := by unfold ArithmeticScaleData.h; positivity
  have hε : 0 ≤ L.ε := by unfold ArithmeticScaleData.ε; positivity
  have hμ : 0 ≤ L.μ₁ := le_trans (by positivity) hL.prime_density_constant.2.2.1
  obtain ⟨V, I, -, hV⟩ := finite_measure_condition_holds (∅ : Finset prime_measure_index) z₂
  have hVc : CharZeroCoordinateData V z₂ 0 := coordinate_data_zero hV
  obtain ⟨y, hy, h_loc_4497⟩ := hlift V hVc
  have height_bound_scaled_monomial := height_control V z z₁ u L.x hu (by linarith [hL.size.2.2.1, hL.size.2.2.2,
    (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]) hVc hz
  have happ : cont_diff_at_complex_linear_apply (fun v α => v (.inl α) + u * v (.inr α)) V = cont_diff_at_complex_linear_apply (germ_linear_substitution u) V := rfl
  rw [happ] at height_bound_scaled_monomial
  obtain ⟨g, hg⟩ := finite_type_condition_holds _ Z z _ 0 height_bound_scaled_monomial int_109
  have hoff : uniform_polynomial_criterion (permute_configuration g (cont_diff_at_complex_linear_apply (germ_linear_substitution u) V)) Z L.π := by
    unfold uniform_polynomial_criterion at hg ⊢
    linarith
  have extended_function_family : L.S.Inv_100 V L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := (scale_condition_1 V z₂ L.x hVc).1 L.S h_loc_2816.exi_138 P hP
    exact ⟨E, finite_residue_measure_property _ V E _ _ hE h_loc_23949⟩
  have hrep : L.S.PeriodicSubmodule V (fun _ : Unit => Sum.elim w fun l => u * w l) ((1 : ℝ≥0) • a) y
      (1 * (c * L.ε)) (90 * L.π) (c * L.μ₁) := by
    rw [one_smul, one_mul]
    refine (arithmetic_bound_condition_2 L.S).mono h_loc_4497 le_rfl fun P hP hq => ?_
    exact (scale_condition_6 L.S P V _ a y _ _ hP hq).mab_100 y _ _ (by rw [dist_self, zero_add])
      (by linarith [hL.analytic_component_size.1])
  have hD : A.D y ≤ (1 : ℝ≥0) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [hy.2.2]
  obtain ⟨y', hy', h_arg_3028⟩ :=
    finish L hL V Z (germ_linear_substitution u) _ (fun _ : Unit => w) a y g 1 _ _ _ one_pos
    hy.1 hD hrep extended_function_family (fun α => hVc.1 α) hoff (germ_substitution_constant_family u w)
    (by have := h_loc_2816.card; rw [Fintype.card_sum] at this; omega) h_loc_2816.sum
  refine ⟨y', hy', (arithmetic_bound_condition_2 L.S).mono h_arg_3028 ?_ fun P hP hq => ?_⟩
  · push_cast
    nlinarith
  · refine (scale_condition_6 L.S P Z _ a y' _ _ hP hq).mab_100 y' _ _ ?_ le_rfl
    rw [dist_self, zero_add]
    push_cast
    linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
