import P.Core_M30414

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Val.FieldProduct

open IntermediateFieldIndependence_2
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K]

theorem sum_residues_eq_zero (hC : Bou_101) (X : Frame k K) (f : K) (U : Finset (Place_1 k K))
    (hU : ∀ P ∉ U, X.exists_residue_specialization P f = 0) : ∑ P ∈ U, X.exists_residue_specialization P f = 0 := by
  obtain ⟨S, hS0, hS⟩ := hC.finite_field_subset_condition_1 k K X f
  have h1 : ∑ P ∈ U, X.exists_residue_specialization P f = ∑ P ∈ U ∪ S, X.exists_residue_specialization P f :=
    Finset.sum_subset Finset.subset_union_left fun P _ h_loc_16544 => hU P h_loc_16544
  have h2 : ∑ P ∈ S, X.exists_residue_specialization P f = ∑ P ∈ U ∪ S, X.exists_residue_specialization P f :=
    Finset.sum_subset Finset.subset_union_right fun P _ h_loc_14536 => hS0 P h_loc_14536
  rw [h1, ← h2, hS]

theorem local_bound_of_frame_membership (hC : Bou_101) (X : Frame k K) {η : K} (hη : η ∈ X.R 2 0) (P : Place_1 k K) :
    P.finrank_le_sum_local_contributions (-(2 * X.K P)) η := by
  have h := (hC.algebraic_extension_condition_1 k K _ η).mp hη P
  simpa using h

omit [IsCurveFunctionField k K] in
theorem transcendental_sub_scalar_ne_zero {x : K} (hx : Transcendental k x) (c : k) : x - algebraMap k K c ≠ 0 :=
  sub_ne_zero.mpr fun h => hx (h ▸ isAlgebraic_algebraMap c)

variable (X : Frame k K) {s : ℕ} (b : Fin s → k)

def exists_nearby_value_with_bounded_finset (c : k) : Set (Place_1 k K) := {y | y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c)}

theorem residue_quotient_eq_zero (hC : Bou_101) (hO : ideal_growth_bound) (hb : PolynomialIdentityWitness X b) {η : K} (hη : η ∈ X.R 2 0)
    (P : Place_1 k K) (hP : ∀ i, P ∉ exists_nearby_value_with_bounded_finset X (b i)) : X.exists_residue_specialization P η = 0 := by
  obtain ⟨-, -, -, -, h_loc_11950⟩ := hO k K X s b hb
  apply hC.polynomial_algebra_condition_6 k K X P η
  have hg := local_bound_of_frame_membership hC X hη P
  by_cases h0 : P.finrank_le_sum_local_contributions 0 X.x
  · have h1 := P.vanishing_order_sub_value hC h0
    have hc : P.val X.x ∉ Set.range b := by
      rintro ⟨i, hi⟩
      exact hP i (by rw [← hi] at h1; exact h1)
    have hK := ((h_loc_11950 P).2 _ h1).2.2.2.1 hc
    rw [hK] at hg ⊢
    simpa using hg
  · have hK := ((h_loc_11950 P).1 h0).1
    rw [hK] at hg ⊢
    exact P.place_order_antitone (by norm_num) hg

theorem residue_div_eq_zero (hC : Bou_101) (hO : ideal_growth_bound) (hb : PolynomialIdentityWitness X b) {η : K} (hη : η ∈ X.R 2 0)
    (c : k) (P : Place_1 k K) (hPc : P ∉ exists_nearby_value_with_bounded_finset X c) (hP : ∀ i, P ∉ exists_nearby_value_with_bounded_finset X (b i)) :
    X.exists_residue_specialization P (η / (X.x - algebraMap k K c)) = 0 := by
  obtain ⟨trace_bound_of_entry_bounds, -, -, -, h_loc_11950⟩ := hO k K X s b hb
  have hx := transcendental_sub_scalar_ne_zero trace_bound_of_entry_bounds c
  apply hC.polynomial_algebra_condition_6 k K X P
  have hg := local_bound_of_frame_membership hC X hη P
  rw [div_eq_mul_inv]
  by_cases h0 : P.finrank_le_sum_local_contributions 0 X.x
  · have h1 := P.vanishing_order_sub_value hC h0
    have hc : P.val X.x ∉ Set.range b := by
      rintro ⟨i, hi⟩
      exact hP i (by rw [← hi] at h1; exact h1)
    have eva_108 : c ≠ P.val X.x := by
      rintro rfl
      exact hPc h1
    have hK := ((h_loc_11950 P).2 _ h1).2.2.2.1 hc
    have hz := ((h_loc_11950 P).2 _ h1).2.2.2.2 c eva_108
    have hi := P.inverse_local_contribution hC hx hz
    rw [hK] at hg ⊢
    have := P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 hg hi
    simpa using this
  · obtain ⟨hK, hz⟩ := (h_loc_11950 P).1 h0
    have hi : P.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c)⁻¹ :=
      Or.inr (by rw [P.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 hx, hz c]; rfl)
    rw [hK] at hg ⊢
    exact P.place_order_antitone (by norm_num) (P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 hg hi)

theorem residue_div_eq_residue_div (hC : Bou_101) (hO : ideal_growth_bound) (hb : PolynomialIdentityWitness X b) {η : K} (hη : η ∈ X.R 2 0)
    (c : k) (i : Fin s) (hci : c ≠ b i) (P : Place_1 k K) (hP : P ∈ exists_nearby_value_with_bounded_finset X (b i)) :
    X.exists_residue_specialization P (η / (X.x - algebraMap k K c)) = X.exists_residue_specialization P η / (b i - c) := by
  obtain ⟨trace_bound_of_entry_bounds, -, -, -, h_loc_11950⟩ := hO k K X s b hb
  have hx := transcendental_sub_scalar_ne_zero trace_bound_of_entry_bounds c
  have hxd := transcendental_sub_scalar_ne_zero trace_bound_of_entry_bounds (b i)
  have hdc : b i - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hci)
  have hcd : c - b i ≠ 0 := sub_ne_zero.mpr hci
  set g : K := (X.x - algebraMap k K c)⁻¹ * algebraMap k K (c - b i)⁻¹ with h_arg_11927
  have heq : η / (X.x - algebraMap k K c) =
      algebraMap k K (b i - c)⁻¹ * η + η * (X.x - algebraMap k K (b i)) * g := by
    have h_loc_2609 : algebraMap k K (b i) - algebraMap k K c ≠ 0 := by
      rw [← map_sub]; exact (map_ne_zero _).mpr hdc
    have h_le_2114 : algebraMap k K c - algebraMap k K (b i) ≠ 0 := by
      rw [← map_sub]; exact (map_ne_zero _).mpr hcd
    rw [h_arg_11927, map_inv₀, map_inv₀, map_sub, map_sub]
    field_simp
    ring
  have hP' : P.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K (b i)) := hP
  have hspec := (h_loc_11950 P).2 _ hP'
  have hK := hspec.2.2.1
  have hz := hspec.2.2.2.2 c hci
  have hg0 : P.finrank_le_sum_local_contributions 0 g := by
    have := P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (P.inverse_local_contribution hC hx hz) (P.constant_regular_at_place hC.field_algebra_condition (c - b i)⁻¹)
    rw [zero_add] at this
    exact this
  have hd : P.finrank_le_sum_local_contributions (X.K P + 1) (X.x - algebraMap k K (b i)) := Or.inr (by rw [hK]; omega)
  have hreg : X.exists_residue_specialization P (η * (X.x - algebraMap k K (b i)) * g) = 0 := by
    apply hC.polynomial_algebra_condition_6 k K X P
    have := P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (local_bound_of_frame_membership hC X hη P) hd) hg0
    exact P.place_order_antitone (by omega) this
  have log_height_add_le_of_finrank_le := (hC.field_algebra_condition_23 k K X P (algebraMap k K (b i - c)⁻¹ * η)
    (η * (X.x - algebraMap k K (b i)) * g) 0).1
  have aeval_smul_of_homogeneous_2 := (hC.field_algebra_condition_23 k K X P η 0 (b i - c)⁻¹).2
  rw [heq, log_height_add_le_of_finrank_le, hreg, aeval_smul_of_homogeneous_2, add_zero, div_eq_inv_mul]

theorem residue_div_eq_value (hC : Bou_101) (hO : ideal_growth_bound) (hb : PolynomialIdentityWitness X b) {η : K} (hη : η ∈ X.R 2 0)
    (c : k) (hc : c ∉ Set.range b) (P : Place_1 k K) (hP : P ∈ exists_nearby_value_with_bounded_finset X c) :
    X.exists_residue_specialization P (η / (X.x - algebraMap k K c)) = P.val η := by
  obtain ⟨trace_bound_of_entry_bounds, -, -, -, h_loc_11950⟩ := hO k K X s b hb
  have hx := transcendental_sub_scalar_ne_zero trace_bound_of_entry_bounds c
  have hP' : P.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c) := hP
  have hspec := (h_loc_11950 P).2 _ hP'
  have hK0 := hspec.2.2.2.1 hc
  have hz : P.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap k K c) = 1 := by
    have := hspec.2.2.1
    omega
  have hD : X.D (X.x - algebraMap k K c) = 1 := by
    rw [map_sub, X.hD, Derivation.map_algebraMap, sub_zero]
  have has_independent_restrictions : P.finrank_le_sum_local_contributions (-(X.K P) - 1) (η / (X.x - algebraMap k K c)) := by
    have hg := local_bound_of_frame_membership hC X hη P
    have hi : P.finrank_le_sum_local_contributions (-1) (X.x - algebraMap k K c)⁻¹ :=
      Or.inr (by rw [P.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 hx, hz])
    rw [hK0] at hg ⊢
    rw [div_eq_mul_inv]
    have := P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 hg hi
    simpa using this
  rw [hC.algebra_condition_2 k K X P _ _ hz has_independent_restrictions, hD, div_one, div_mul_cancel₀ _ hx]

end w_arith.ValuedFieldExtensions_5.Val.FieldProduct
