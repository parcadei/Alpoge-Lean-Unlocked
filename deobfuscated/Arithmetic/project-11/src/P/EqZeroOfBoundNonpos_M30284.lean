import P.MeasureBoundOfPrimeDecomposition_M57609
import P.MemIffSupportWeightLe_M28137

noncomputable section
namespace w_arith.PrimeSumEstimates
open MvPolynomial
open Ari_102.Pri_101.prime_power_bound_condition (preserves_product_and_polynomial)
open Ari_102.Pri_101.PolynomialElimination_2

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

private theorem eq_zero_of_bound_nonpos {I : Mat_100 dep} (h : finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Finset.univ) I ≤ 0) :
    I = 0 := by
  by_contra hI
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hpos : ∀ v : RelationTerm dep, 0 < coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Finset.univ v.1.1 * exists_monic_division_degree_bound p v := fun v => by
    simp only [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, Finset.mem_univ, ↓reduceIte, one_mul, exists_monic_division_degree_bound]
    exact div_pos (pow_pos hp _) (pow_pos hp _)
  have hsum : 0 < ∑ v ∈ I.support, (I v : ℝ) * (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Finset.univ v.1.1 * exists_monic_division_degree_bound p v) :=
    Finset.sum_pos (fun v wed_100 => mul_pos
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 wed_100))) (hpos v))
      (Finsupp.support_nonempty_iff.2 hI)
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] at h
  linarith

private theorem polynomial_product_estimate {z : ι → ℤ} {F : Pol_101 (preserves_product_and_polynomial p) dep}
    (h : ev (preserves_product_and_polynomial p) dep (integer_witt_lift p (preserves_product_and_polynomial p) z) F = 0) :
    F ∈ weight_filtration_submodule dep (preserves_product_and_polynomial p) (integer_witt_lift p (preserves_product_and_polynomial p) z) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Finset.univ) 0 := by
  rw [eval_derivative_eq_zero]
  intro I hI
  rw [eq_zero_of_bound_nonpos hI, degree_zero_1, Module.End.one_apply, h]

theorem prime_finset_bound : mem_filtration_sup_of_eval_vanishing := by
  intro p _ ι _ _ dep π E hD N x z ws T _ h_lt_359 hz
  set S := ⨆ w ∈ ws, (weighted_filtration p dep (preserves_product_and_polynomial p) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) x).map (LinearMap.mulLeft (preserves_product_and_polynomial p) (E w)) with hS
  suffices h : π N (E z) ∈ S.map (π N) by
    obtain ⟨s, hs, hs'⟩ := h
    have hk : E z - s ∈ weight_filtration_submodule_1 p dep (preserves_product_and_polynomial p) 1 N := by
      rw [← hD.ker N h_lt_359, LinearMap.mem_ker, map_sub, hs', sub_self]
    simpa using Submodule.add_mem_sup hs hk
  simp only [hS, Submodule.map_iSup, hD.finite_set_estimate_10 N h_lt_359]
  set b := ⨆ w ∈ ws, exists_bounded_integral_polynomial p dep (preserves_product_and_polynomial p) N (weight_filtration_submodule dep (preserves_product_and_polynomial p) (integer_witt_lift p (preserves_product_and_polynomial p) w) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) x)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := b), Submodule.mem_dualAnnihilator]
  intro v wed_100
  have hw : ∀ w ∈ ws, v.1 ∈ weight_filtration_submodule dep (preserves_product_and_polynomial p) (integer_witt_lift p (preserves_product_and_polynomial p) w) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) x := fun w hw => by
    have hle : exists_bounded_integral_polynomial p dep (preserves_product_and_polynomial p) N (weight_filtration_submodule dep (preserves_product_and_polynomial p) (integer_witt_lift p (preserves_product_and_polynomial p) w) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) x) ≤ b :=
      le_iSup₂_of_le w hw le_rfl
    have := Submodule.dualCoannihilator_anti hle wed_100
    rwa [exists_bounded_integral_polynomial, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.mem_comap] at this
  have bounded_field_representation_one :
      E z ∈ (weighted_filtration p dep (preserves_product_and_polynomial p) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Finset.univ) 0).map (LinearMap.mulLeft (preserves_product_and_polynomial p) (E z)) := by
    classical
    refine ⟨1, ?_, mul_one _⟩
    rw [SetLike.mem_coe, weighted_filtration, ← C_1, mem_restrictSupport_iff]
    intro a ha
    simp only [support_C, one_ne_zero, ↓reduceIte, Finset.coe_singleton,
      Set.mem_singleton_iff] at ha
    subst ha
    change weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Finset.univ) 0 ≤ 0
    rw [weighted_span_value, map_zero]
  have h_loc_15940 := Submodule.mem_map_of_mem (f := π N) bounded_field_representation_one
  rw [hD.finite_set_estimate_10 N h_lt_359, exists_bounded_integral_polynomial, Submodule.mem_dualAnnihilator] at h_loc_15940
  exact h_loc_15940 v (polynomial_product_estimate (hz v.1 v.2 hw))

end w_arith.PrimeSumEstimates
