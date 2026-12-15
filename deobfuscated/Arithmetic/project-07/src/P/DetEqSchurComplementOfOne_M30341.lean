module
public import P.NumberFieldTowerCondition_M35896

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.admissible_support_index

open Classical in
private theorem double_sum_le_of_fiber_card {β : Type*} (T : Finset β) (P : β → β → Prop) (u : β → ℝ)
    (hu : ∀ x, 0 ≤ u x) (K : ℝ) (h : ∀ x ∈ T, ((T.filter (P x)).card : ℝ) ≤ K) :
    ∑ x ∈ T, ∑ y ∈ T, (if P x y then u x else 0) ≤ K * ∑ x ∈ T, u x := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h x hx) (hu x)

private theorem sum_pair_norm_sq_eq_square (d n : ℕ) (a : (Fin d → ℤ) → ℂ) :
    ∑ x ∈ integer_box d n ×ˢ integer_box d n, ‖a x.1‖ ^ 2 * ‖a x.2‖ ^ 2 = lattice_coefficient_functional d n a ^ 2 := by
  rw [Finset.sum_product, lattice_coefficient_functional, sq (∑ x ∈ integer_box d n, ‖a x‖ ^ 2), Finset.sum_mul_sum]

open Classical in
private theorem ncard_box_pairs_eq_filter_card (d n : ℕ) (Q : (Fin d → ℤ) × (Fin d → ℤ) → Prop) :
    {derivation_residue_set : (Fin d → ℤ) × (Fin d → ℤ) | derivation_residue_set.1 ∈ integer_box d n ∧ derivation_residue_set.2 ∈ integer_box d n ∧ Q derivation_residue_set}.ncard =
      ((integer_box d n ×ˢ integer_box d n).filter Q).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext derivation_residue_set
  simp [Finset.mem_product, and_assoc]

open Classical in
private theorem quartic_relation_sum_bound (d n : ℕ)
    (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop) (a : (Fin d → ℤ) → ℂ) :
    quartic_relation_sum d n R a = ∑ x ∈ integer_box d n ×ˢ integer_box d n, ∑ y ∈ integer_box d n ×ˢ integer_box d n,
      (if R x.1 x.2 y.1 y.2 then ‖a x.1‖ * ‖a x.2‖ * ‖a y.1‖ * ‖a y.2‖ else 0) := by
  simp only [quartic_relation_sum, Finset.sum_product]

theorem det_eq_schur_complement_of_one : number_field_tower_condition := by
  classical
  intro d n R K a h₁ h₂
  set T := integer_box d n ×ˢ integer_box d n
  set u : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun x => ‖a x.1‖ ^ 2 * ‖a x.2‖ ^ 2
  have hu : ∀ x, 0 ≤ u x := fun x => by positivity
  have hsum : ∑ x ∈ T, u x = lattice_coefficient_functional d n a ^ 2 := sum_pair_norm_sq_eq_square d n a
  have h_loc_15793 : ∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u x else 0) ≤ K * lattice_coefficient_functional d n a ^ 2 := by
    rw [← hsum]
    refine double_sum_le_of_fiber_card T (fun x y => R x.1 x.2 y.1 y.2) u hu K fun x hx => ?_
    rw [Finset.mem_product] at hx
    have hx' := h₁ x.1 hx.1 x.2 hx.2
    simpa only [ncard_box_pairs_eq_filter_card] using hx'
  have h_loc_13279 : ∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u y else 0) ≤ K * lattice_coefficient_functional d n a ^ 2 := by
    rw [Finset.sum_comm, ← hsum]
    refine double_sum_le_of_fiber_card T (fun y x => R x.1 x.2 y.1 y.2) u hu K fun y hy => ?_
    rw [Finset.mem_product] at hy
    have hy' := h₂ y.1 hy.1 y.2 hy.2
    simpa only [ncard_box_pairs_eq_filter_card] using hy'
  rw [quartic_relation_sum_bound]
  calc ∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then ‖a x.1‖ * ‖a x.2‖ * ‖a y.1‖ * ‖a y.2‖ else 0)
      ≤ ∑ x ∈ T, ∑ y ∈ T, (2⁻¹ * (if R x.1 x.2 y.1 y.2 then u x else 0) +
          2⁻¹ * (if R x.1 x.2 y.1 y.2 then u y else 0)) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs
        · nlinarith [two_mul_le_add_sq (‖a x.1‖ * ‖a x.2‖) (‖a y.1‖ * ‖a y.2‖)]
        · simp
    _ = 2⁻¹ * (∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u x else 0)) +
          2⁻¹ * (∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u y else 0)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2⁻¹ * (K * lattice_coefficient_functional d n a ^ 2) + 2⁻¹ * (K * lattice_coefficient_functional d n a ^ 2) := by gcongr
    _ = K * lattice_coefficient_functional d n a ^ 2 := by ring

end w_arith.PolynomialMeasure_10.admissible_support_index
