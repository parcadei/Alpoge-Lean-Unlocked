import P.SumByAntidiagonals_M60700

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open Module
open scoped Classical

theorem h_arg_1061.sum_range_split {k : Type} [Field k] (N : ℕ) (φ : ℤ → k) (M : ℕ) :
    ∑ l ∈ Finset.Ico (-(M : ℤ)) N, φ l = ∑ i ∈ Finset.range M, φ (polynomial_family_relation_of_det_bound i) + ∑ l ∈ Finset.range N, φ l := by
  rw [← Finset.Ico_union_Ico_eq_Ico (b := 0) (by omega) (by omega), Finset.sum_union
    (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
  congr 1
  · refine (Finset.sum_nbij polynomial_family_relation_of_det_bound (fun i => by simp [polynomial_family_relation_of_det_bound]; omega) (fun i _ j _ => by simp [polynomial_family_relation_of_det_bound])
      (fun l hl => ⟨(-l - 1).toNat, ?_, ?_⟩) fun _ _ => rfl).symm <;> simp [polynomial_family_relation_of_det_bound] at hl ⊢ <;> omega
  · refine (Finset.sum_nbij Nat.cast (fun i => by simp) (fun i _ j _ => by simp)
      (fun l hl => ⟨l.toNat, ?_, ?_⟩) fun _ _ => rfl).symm <;> simp at hl ⊢ <;> omega

theorem number_field_local_condition_holds : analytic_derivative_of_normal_level_subgroup := by
  intro fl definable_coordinate_bounds block_diagonal_adjoint k A B _ _ _ Y s T T' D N hs hT hT'
  obtain ⟨low, add, indicator_transform_at_six⟩ := block_diagonal_adjoint k A B Y
  have out : ∀ {U}, Y.SupportedCountingFunction U D N → ∀ y ∉ D ×ˢ Finset.range N, ∀ f, Y.G y.1 0 f → Y.c y.1 (polynomial_family_relation_of_det_bound y.2) (U f) = 0 :=
    fun hU y hy f hf => by
      by_cases c : y.1 ∈ D
      · exact hU.1 _ _ _ hf _ (by simp [c] at hy; rw [polynomial_family_relation_of_det_bound]; omega)
      · exact hU.2 _ c _ hf _ (by rw [polynomial_family_relation_of_det_bound]; omega)
  have fin : ∀ {U}, Y.SupportedCountingFunction U D N → linear_map_condition (Y.cont_diff_and_polynomial_of_linear_generators ∘ₗ U - Y.eval_sum_elim_eq_algebra_map_mul U ∘ₗ Y.cont_diff_and_polynomial_of_linear_generators) := fun {U} hU =>
    have : Module.Finite k (Finsupp.supported k k (↑(D ×ˢ Finset.range N) : Set (B × ℕ))) :=
      .equiv (Finsupp.supportedEquivFinsupp _).symm
    Submodule.finiteDimensional_of_le (S₂ := Finsupp.supported k k ↑(D ×ˢ Finset.range N)) (by
      rintro _ ⟨f, rfl⟩
      exact (Finsupp.mem_supported' _ _).2 fun y hy => sub_eq_zero.2 ((indicator_transform_at_six U D N hU).2.2.2 f _ _ (out hU y hy)))
  obtain ⟨r1, r2, add_le_mul_add_div, -⟩ := definable_coordinate_bounds k A _ Y.cont_diff_and_polynomial_of_linear_generators s T T' _ _ hs (fin hT) (fin hT')
  refine ⟨by rw [DerivationEmbeddingInvariance.local_component_lifting, add, add_le_mul_add_div]; rfl, ?_⟩
  have one : ∀ (U : End k A) x y,
      Y.eval_sum_elim_eq_algebra_map_mul U (.single x 1) y = if y.1 = x.1 then Y.m U x.1 (polynomial_family_relation_of_det_bound y.2) (polynomial_family_relation_of_det_bound x.2) else 0 := fun U x y => by
    rw [DerivationEmbeddingInvariance.eval_sum_elim_eq_algebra_map_mul, Finsupp.linearCombination_single, one_smul, Finsupp.filter_apply]
    split_ifs with h
    exacts [by rw [DerivationEmbeddingInvariance.coordinate_apply_eq_c, h, DerivationEmbeddingInvariance.m], rfl]
  have two : ∀ {U U'}, Y.SupportedCountingFunction U D N → ∀ x y, Y.eval_sum_elim_eq_algebra_map_mul U (Y.eval_sum_elim_eq_algebra_map_mul U' (.single x 1)) y = Y.eval_sum_elim_eq_algebra_map_mul (U * U') (.single x 1) y -
      if y.1 = x.1 then ∑ l ∈ Finset.range N, Y.m U x.1 (polynomial_family_relation_of_det_bound y.2) l * Y.m U' x.1 l (polynomial_family_relation_of_det_bound x.2) else 0 := by
    intro U U' hU x y
    obtain ⟨i, hi⟩ := low x.1 (U' (Y.t x.1 (polynomial_family_relation_of_det_bound x.2)))
    have e : Y.eval_sum_elim_eq_algebra_map_mul U' (.single x 1) =
        ∑ l ∈ Finset.range i.natAbs, Y.m U' x.1 (polynomial_family_relation_of_det_bound l) (polynomial_family_relation_of_det_bound x.2) • Finsupp.single (x.1, l) 1 := by
      ext ⟨β, j⟩
      simp only [one, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, Prod.mk.injEq, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      by_cases c : β = x.1
      · simp only [c, true_and, Finset.sum_ite_eq', Finset.mem_range, if_true]
        split_ifs with h
        exacts [rfl, hi _ (by rw [polynomial_family_relation_of_det_bound]; omega)]
      · simp [c, Ne.symm c]
    rw [e, map_sum, Finsupp.finsetSum_apply, one]
    simp only [map_smul, Finsupp.smul_apply, one, smul_eq_mul]
    split_ifs with h
    · have := hU.exists_dual_tangent_expansion (j := polynomial_family_relation_of_det_bound y.2) (lo := -(i.natAbs : ℕ)) (hi := N) (fun l hl => hi l (by omega))
        (by rw [polynomial_family_relation_of_det_bound]; omega)
      rw [h_arg_1061.sum_range_split] at this
      exact eq_sub_of_add_eq ((congrArg (· + _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)).trans this.symm)
    · simp
  have sub : Y.eval_sum_elim_eq_algebra_map_mul (T * T' - T' * T) = Y.eval_sum_elim_eq_algebra_map_mul (T * T') - Y.eval_sum_elim_eq_algebra_map_mul (T' * T) := by
    rw [eq_sub_iff_add_eq, ← add, sub_add_cancel]
  have exists_uniform_residue_bound : ∀ x y, (Y.eval_sum_elim_eq_algebra_map_mul T * Y.eval_sum_elim_eq_algebra_map_mul T' - Y.eval_sum_elim_eq_algebra_map_mul T' * Y.eval_sum_elim_eq_algebra_map_mul T - Y.eval_sum_elim_eq_algebra_map_mul (T * T' - T' * T)) (.single x 1) y =
      if y.1 = x.1 then ∑ l ∈ Finset.range N, (Y.m T' x.1 (polynomial_family_relation_of_det_bound y.2) l * Y.m T x.1 l (polynomial_family_relation_of_det_bound x.2) -
        Y.m T x.1 (polynomial_family_relation_of_det_bound y.2) l * Y.m T' x.1 l (polynomial_family_relation_of_det_bound x.2)) else 0 := fun x y => by
    simp only [sub, LinearMap.sub_apply, End.mul_apply, Finsupp.sub_apply, two hT, two hT', Finset.sum_sub_distrib]
    split_ifs <;> ring
  obtain ⟨f1, f2⟩ := (fl k A A).2.2.2.2.2 _ (D ×ˢ Finset.range N)
    (Y.eval_sum_elim_eq_algebra_map_mul T * Y.eval_sum_elim_eq_algebra_map_mul T' - Y.eval_sum_elim_eq_algebra_map_mul T' * Y.eval_sum_elim_eq_algebra_map_mul T - Y.eval_sum_elim_eq_algebra_map_mul (T * T' - T' * T)) fun v y hy => by
      by_contra c
      refine Finsupp.mem_support_iff.1 hy ?_
      clear hy
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v w h h' => rw [map_add, Finsupp.add_apply, h, h', add_zero]
      | single x a =>
        rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, exists_uniform_residue_bound]
        split_ifs with h
        · have g : ∀ l : ℕ, Y.G y.1 0 (Y.t y.1 l) := fun l j hj => by rw [Y.dual, if_neg (by omega)]
          simp [← h, DerivationEmbeddingInvariance.m, out hT y c _ (g _), out hT' y c _ (g _)]
        · simp
  rw [DerivationEmbeddingInvariance.local_component_lifting, (definable_coordinate_bounds k A _ Y.cont_diff_and_polynomial_of_linear_generators s _ _ _ _ hs r2 r2).2.2.2 _ f1, r1, zero_add, f2, Finset.sum_product]
  simp only [exists_uniform_residue_bound, if_true]

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
