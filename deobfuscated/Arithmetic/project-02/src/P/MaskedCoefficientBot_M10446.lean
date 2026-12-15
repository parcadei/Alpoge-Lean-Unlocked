import P.SharpPairingEstimates_M04220

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 MetricCone w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace sharp_pairing_number_field_ideal_condition

theorem masked_coefficient_bot (A : MaskedCoefficientBounds) (q : Nat.Primes) (n : A.X q) : A.B.local_subspace_mass q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [PrimeLocalModels.local_subspace_mass, A.B.pointwise_eq, (A.exi_101 q).local_image_bot, Closed_1.measure_bot_eq_zero n.pt.2]

theorem top_coeff_eq_zero_of_density_eq_zero (A : MaskedCoefficientBounds) (q : Nat.Primes) {n : A.X q} (hn : (A.exi_101 q).compact_chart_density_gluing n = 0) :
    A.B.local_subspace_mass q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed_1.measure_pow_eq_card_mul (ι := Unit) n.pt.2
  rw [Closed_1.pow_unit_1] at top
  rw [PrimeLocalModels.local_subspace_mass, A.B.pointwise_eq, (A.exi_101 q).image_top_eq_power, top]
  exact mul_eq_zero_of_right _ hn

theorem masked_weight_bot (A : MaskedCoefficientBounds) (q : Nat.Primes) (n : A.X q) : masked_submodule_weight A q n (⊥ : A.M.Sub Unit) = 0 := by
  rw [masked_submodule_weight, masked_coefficient_bot A q n, mul_zero, add_zero]
  exact A.degree_bound_of_coordinates_mem

theorem masked_weight_top_of_density_zero (A : MaskedCoefficientBounds) (q : Nat.Primes) {n : A.X q} (hn : (A.exi_101 q).compact_chart_density_gluing n = 0) :
    masked_submodule_weight A q n (⊤ : A.M.Sub Unit) = 0 := by
  rw [masked_submodule_weight, top_coeff_eq_zero_of_density_eq_zero A q hn, mul_zero, add_zero]
  exact A.degree_top_1

theorem local_weight_eq_neg_integral (A : MaskedCoefficientBounds) (q : Nat.Primes) {n : A.X q} {y : A.M.F} (hn : (A.exi_101 q).compact_chart_density_gluing n = 0)
    (hy : A.type_a_weight_parity_condition y) : A.prime_local_weight_1 q n y = -∫ a, masked_submodule_weight A q n (y.step a) := by
  have hb : Integrable fun a => Real.log q * A.B.local_subspace_mass q (y.step a) n :=
    (Mri_100.integrable_comp_step_1 hy.1 (fun S => A.B.local_subspace_mass q S n) (masked_coefficient_bot A q n) (top_coeff_eq_zero_of_density_eq_zero A q hn)).const_mul _
  have h_loc_18740 : (A.exi_101 q).b y n = ∫ a, A.B.local_subspace_mass q (y.step a) n := by
    simp only [(A.exi_101 q).coefficient_eq_step_integral y hy.1 n hn, PrimeLocalModels.local_subspace_mass, A.B.pointwise_eq]
  have hd : Integrable fun a => A.dg.deg (y.step a) := A.integrable_step_of_parity hy
  simp only [MaskedCoefficientBounds.prime_local_weight_1, MaskedCoefficientBounds.D, masked_submodule_weight, h_loc_18740]
  rw [integral_add hd hb, integral_const_mul]
  simp only [MaskedCoefficientBounds.finrank_adjoin_le_card_of_galois_labels]
  ring

theorem sum_integer_interval_eq_range (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f ((R : ℝ) - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro j hj
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have h : (((R : ℤ) - i).toNat : ℝ) = (R : ℝ) - i := by
      have e : ((((R : ℤ) - i).toNat : ℤ) : ℝ) = (((R : ℤ) - i : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at e
      exact e
    rw [h, sub_sub_cancel]

end sharp_pairing_number_field_ideal_condition

open sharp_pairing_number_field_ideal_condition in
theorem number_field_ideal_condition_holds_3 : sharp_pairing_number_field_ideal_condition := by
  intro A q n y R hn hy hR
  rw [local_weight_eq_neg_integral A q hn hy,
    hR.integral_step_eq_sum_1 (masked_submodule_weight A q n) (masked_weight_bot A q n) (masked_weight_top_of_density_zero A q hn),
    sum_integer_interval_eq_range R fun a => masked_submodule_weight A q n (y.step a)]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
