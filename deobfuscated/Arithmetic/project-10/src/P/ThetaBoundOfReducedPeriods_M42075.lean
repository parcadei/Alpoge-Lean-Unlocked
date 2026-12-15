module
public import P.PermutedDensityOperator_M02563
public import P.ValuationEqOneIffExponentZero_M89840

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith w_arith.exists_symplectic_action_with_shift.Core NumberField IsDedekindDomain

namespace NumberFieldPrimeFactorization
variable {L : Type} [Field L] [NumberField L] {w : IntegralFieldRealization L} {q : ℕ}

theorem local_order_mul (hw : Over w q) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) : exists_invariant_of_bounded_degree w q (y * y') = exists_invariant_of_bounded_degree w q y + exists_invariant_of_bounded_degree w q y' :=
  (DifferentialExactness.rational_field_property_2 L w q hw).2.1 y y' hy hy'

theorem invariant_sub (hw : Over w q) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) : exists_invariant_of_bounded_degree w q (y / y') = exists_invariant_of_bounded_degree w q y - exists_invariant_of_bounded_degree w q y' := by
  rw [eq_sub_iff_add_eq, ← local_order_mul hw (div_ne_zero hy hy') hy', div_mul_cancel₀ _ hy']

theorem invariant_le_of_extension (hw : Over w q) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) (h : w.valuation L y ≤ w.valuation L y') :
    exists_invariant_of_bounded_degree w q y' ≤ exists_invariant_of_bounded_degree w q y := by
  rw [← sub_nonneg, ← invariant_sub hw hy hy', ← ((DifferentialExactness.rational_field_property_2 L w q hw).2.2 _ (div_ne_zero hy hy')).1, map_div₀]
  exact div_le_one_of_le₀ h zero_le

theorem local_weight_prod (hw : Over w q) {ι : Type} (s : Finset ι) {y : ι → L} (hy : ∀ i, y i ≠ 0) :
    exists_invariant_of_bounded_degree w q (∏ i ∈ s, y i) = ∑ i ∈ s, exists_invariant_of_bounded_degree w q (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ((DifferentialExactness.rational_field_property_2 L w q hw).2.2 1 one_ne_zero).2.1 (map_one _)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, local_order_mul hw (hy a) (Finset.prod_ne_zero_iff.2 fun i _ => hy i), ih]

theorem factorial_invariant_eq_zero (hw : Over w q) {d : ℕ} (hd : d < q) : exists_invariant_of_bounded_degree w q (d.factorial : L) = 0 := by
  rw [exists_invariant_of_bounded_degree, DifferentialExactness.submodule_exponent_eq_zero_of_not_dvd hw fun h => (hw.1.dvd_factorial.1 h).not_gt hd]
  simp

omit [NumberField L] in
theorem det_smul_rows {s : ℕ} (c : Fin s → L) (r : Fin s → Fin s → L) :
    (Matrix.of fun a => c a • r a).det = (∏ a, c a) * (Matrix.of r).det := Matrix.det_mul_column c (Matrix.of r)

omit [NumberField L] in
theorem coordinate_pair_ne_zero {y : L} (h : y ≠ 0 ∧ y ≠ 1) (u : Fin 3) : coordinate_transform_triple u y ≠ 0 ∧ triple_transform u y ≠ 0 := by
  fin_cases u <;> simp [coordinate_transform_triple, triple_transform, h.1, sub_ne_zero, h.2.symm]

theorem map_coordinate_triple (γ : L ≃ₐ[ℚ] L) (u : Fin 3) (y : L) : coordinate_transform_triple u (γ y) = γ (coordinate_transform_triple u y) := by
  fin_cases u <;> simp [coordinate_transform_triple]

theorem theta_bound_of_reduced_periods {d : ℕ} {ζ : L} {x : Fin d → L} {γ : L ≃ₐ[ℚ] L} {π : Equiv.Perm (Fin d)} (h : ContinuousAutomorphismLift ζ x γ π) (i : Fin d)
    (j : ℕ) : x ((π ^ j) i) = (γ ^ j) (x i) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, AlgEquiv.mul_apply, ← ih, h.2]

theorem valuation_aut_pow_eq {γ : L ≃ₐ[ℚ] L} (h : ∀ y, w.valuation L (γ y) = w.valuation L y) (j : ℕ) (y : L) :
    w.valuation L ((γ ^ j) y) = w.valuation L y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, h, ih]

end NumberFieldPrimeFactorization
open NumberFieldPrimeFactorization

theorem dedekind_invariant_condition : number_field_place_condition_20 := by
  classical
  intro h_loc_7245 h_arg_2340 h_exists_5 h_loc_23824 h_arg_8988 h_loc_17295 L _ _ _ d s ζ x g A w q γ π e hgen hw hd hγ hact he dif_105
  choose u hu1 hu2 hu3 using fun a => h_arg_8988 L w q (x (A a)) (hgen.ne _).1 (hgen.ne _).2 hw
  have is_compatible_lie_extension : (d.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have valuation_bound_of_finset_bound := fun a => coordinate_pair_ne_zero (hgen.ne (A a)) (u a)
  have hsum : (Matrix.of fun a => ∑ k, (permuted_density_operator π (u a) (A a) k).prime_factors_at_chart ζ x g).det =
      (∏ a, (d.factorial : L) * triple_transform (u a) (x (A a))) * (Matrix.of fun a => g (A a)).det := by
    simp only [fun a => (h_arg_2340 L ζ x g π (u a) (A a) hgen.prim).2, smul_smul]
    exact det_smul_rows _ _
  have p0 : ∀ a, (d.factorial : L) * triple_transform (u a) (x (A a)) ≠ 0 := fun a => mul_ne_zero is_compatible_lie_extension (valuation_bound_of_finset_bound a).2
  have P0 := Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ Finset.univ) => p0 a
  obtain ⟨κ, hG, wed_100⟩ := h_loc_23824 L w (fun a k => (permuted_density_operator π (u a) (A a) k).prime_factors_at_chart ζ x g) (hsum ▸ mul_ne_zero P0 dif_105)
  set H : Fin s → TensorDensityOperator d := fun a => permuted_density_operator π (u a) (A a) (κ a) with hH
  have exi_122 : ∀ a, (H a).exists_valuation_adapted_coordinates ζ x ≠ 0 := fun a => hgen.adapted_coordinates_ne_zero _ fun h =>
    hG (Matrix.det_eq_zero_of_row_eq_zero a fun j => congrFun h j)
  have tendsto_inv_pow_at_top_zero : ∀ a, (d.factorial : L) / (H a).exists_valuation_adapted_coordinates ζ x ≠ 0 := fun a => div_ne_zero is_compatible_lie_extension (exi_122 a)
  have local_pair_relation := Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ Finset.univ) => tendsto_inv_pow_at_top_zero a
  have h_loc_2086 : complement_jacobian ζ x g H = (∏ a, (d.factorial : L) / (H a).exists_valuation_adapted_coordinates ζ x) * (Matrix.of fun a => (H a).prime_factors_at_chart ζ x g).det :=
    det_smul_rows _ _
  refine ⟨H, fun a => ⟨rfl, fun h => Bool.noConfusion h⟩, h_loc_2086 ▸ mul_ne_zero local_pair_relation hG, ?_⟩
  have h1 := invariant_le_of_extension hw (hsum ▸ mul_ne_zero P0 dif_105) hG wed_100
  rw [hsum, local_order_mul hw P0 dif_105, local_weight_prod hw _ p0] at h1
  rw [h_loc_2086, local_order_mul hw local_pair_relation hG, local_weight_prod hw _ tendsto_inv_pow_at_top_zero]
  simp only [fun a => local_order_mul hw is_compatible_lie_extension (valuation_bound_of_finset_bound a).2, fun a => invariant_sub hw is_compatible_lie_extension (exi_122 a), factorial_invariant_eq_zero hw hd, zero_add, zero_sub,
    Finset.sum_neg_distrib, hu2] at h1 ⊢
  have mem_of_iterate_smul_relation : ∀ a j, w.valuation L (coordinate_transform_triple (u a) (x ((π ^ j) (A a)))) = w.valuation L (coordinate_transform_triple (u a) (x (A a))) :=
    fun a j => by rw [theta_bound_of_reduced_periods hact, map_coordinate_triple, valuation_aut_pow_eq (h_loc_7245 L w γ hγ.1)]
  have h_le_5534 : w.valuation L ζ ≤ 1 :=
    (pow_le_one_iff d.factorial_ne_zero).1 (by rw [← map_pow, hgen.prim.pow_eq_one, map_one])
  have vb : ∀ a, w.valuation L ((H a).exists_valuation_adapted_coordinates ζ x) ≤ w.valuation L (coordinate_transform_triple (u a) (x (A a))) := fun a => by
    simp only [hH, TensorDensityOperator.exists_valuation_adapted_coordinates, permuted_density_operator, Bool.false_eq_true, ite_false, add_zero]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul, map_pow, mem_of_iterate_smul_relation]
    exact mul_le_of_le_one_left' (pow_le_one' h_le_5534 _)
  have e1 : ∀ a, 1 / (e (A a) : ℝ) ≤ 1 := fun a =>
    (div_le_one (Nat.cast_pos.2 (he _).1)).2 (Nat.one_le_cast.2 (he _).1)
  set etale_solution_of_coarsening : Fin s → ℝ := fun a => exists_invariant_of_bounded_degree w q ((H a).exists_valuation_adapted_coordinates ζ x) - exists_invariant_of_bounded_degree w q (coordinate_transform_triple (u a) (x (A a))) +
    if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then 1 - 1 / (e (A a) : ℝ) else 1 with h_le_5782
  have s0 : ∀ a, 0 ≤ etale_solution_of_coarsening a := fun a => by
    refine add_nonneg (sub_nonneg.2 (invariant_le_of_extension hw (exi_122 a) (valuation_bound_of_finset_bound a).1 (vb a))) ?_
    split_ifs
    exacts [sub_nonneg.2 (e1 a), zero_le_one]
  have s1 : ∀ a, w.valuation L ((H a).exists_valuation_adapted_coordinates ζ x) ≠ 1 → 1 ≤ etale_solution_of_coarsening a := fun a ha => by
    have low := invariant_le_of_extension hw (exi_122 a) (valuation_bound_of_finset_bound a).1 (vb a)
    simp only [h_le_5782]
    split_ifs with hc
    · rw [hu3 a hc] at low ⊢
      obtain ⟨isolate_weight_component, exi_138⟩ := h_exists_5 h_loc_17295 L ζ x w q γ π (u a) (A a) (κ a) (e (A a)) hgen.prim hact
      suffices 1 / (e (A a) : ℝ) ≤ exists_invariant_of_bounded_degree w q ((H a).exists_valuation_adapted_coordinates ζ x) by linarith
      by_cases hk : (κ a : ℕ) = 0
      · rw [hk, pow_zero, one_mul] at isolate_weight_component
        have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H a).exists_valuation_adapted_coordinates ζ x) := isolate_weight_component
        obtain ⟨n, hn⟩ := h_loc_17295 L w q _ hw fun h hh => (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
        have pos : 0 < exists_invariant_of_bounded_degree w q ((H a).exists_valuation_adapted_coordinates ζ x) :=
          low.lt_of_ne fun h => ha (((DifferentialExactness.rational_field_property_2 L w q hw).2.2 _ (exi_122 a)).2.2 h.symm)
        rw [hn] at pos ⊢
        exact (e1 a).trans (by exact_mod_cast pos)
      · refine exi_138 hw hd hγ hk (he _).1 (fun j => ?_) (fun j => (mem_of_iterate_smul_relation a j).trans_le (hu1 a)) (exi_122 a)
        rw [theta_bound_of_reduced_periods hact, ← AlgEquiv.mul_apply, pow_mul_comm, AlgEquiv.mul_apply, (he _).2]
    · linarith
  have key : local_tensor_height ζ x w H ≤ ∑ a, etale_solution_of_coarsening a := by
    rw [local_tensor_height]
    split_ifs with szp_100
    · exact Finset.sum_nonneg fun a _ => s0 a
    · obtain ⟨a, ha⟩ := not_forall.1 szp_100
      exact (s1 a ha).trans (Finset.single_le_sum (fun a _ => s0 a) (Finset.mem_univ a))
  simp only [h_le_5782, Finset.sum_add_distrib, Finset.sum_sub_distrib] at key ⊢
  linarith

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
