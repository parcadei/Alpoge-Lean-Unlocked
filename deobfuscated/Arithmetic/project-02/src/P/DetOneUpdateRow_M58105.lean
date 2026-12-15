import P.NumberFieldCoordinateConditions_M54823

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
namespace valuation_matrix_property
open NumberField IsDedekindDomain

set_option linter.unusedSectionVars false

variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

theorem minor_family_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) E) (s : Fin n → K) :
    exists_complementary_rank_minor (A * B) s = fun i => ∑ k, A i k • exists_complementary_rank_minor B s k := by
  funext i
  simp only [exists_complementary_rank_minor, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem det_one_update_row {n : ℕ} (i0 : Fin n) (w : Fin n → E) :
    ((1 : Matrix (Fin n) (Fin n) E).updateRow i0 w).det = w i0 := by
  have h : (∑ k, w k • (1 : Matrix (Fin n) (Fin n) E) k) = w := by
    funext j; simp [Finset.sum_apply, Matrix.one_apply]
  have := Matrix.det_updateRow_sum (1 : Matrix (Fin n) (Fin n) E) i0 w
  rw [h, Matrix.det_one, smul_eq_mul, mul_one] at this
  exact this

theorem minor_family_update_row {n : ℕ} (constantZero_1 : Matrix (Fin n) (Fin n) E) (s : Fin n → K) (i0 : Fin n) (w : Fin n → E)
    (m : K) (hm : ∑ k, w k • exists_complementary_rank_minor constantZero_1 s k = m) :
    exists_complementary_rank_minor (((1 : Matrix (Fin n) (Fin n) E).updateRow i0 w) * constantZero_1) s = Function.update (exists_complementary_rank_minor constantZero_1 s) i0 m := by
  rw [minor_family_mul]
  funext i
  by_cases hi : i = i0
  · rw [hi]; simp [Matrix.updateRow_self, hm]
  · simp [Matrix.one_apply, hi]

theorem prime_power_window_matrix_reduction (P : HeightOneSpectrum (𝓞 E)) {n : ℕ} (s : Fin n → K) (M0 : Submodule (𝓞 E) K) (m : K)
    (hm : m ∉ M0) (hP : ∀ a ∈ P.asIdeal, a • m ∈ M0) (constantZero_1 : Matrix (Fin n) (Fin n) E)
    (h0 : Num_100 (FinitePlace.mk P) M0 s constantZero_1) :
    ∃ B, Num_100 (FinitePlace.mk P) (M0 ⊔ Submodule.span (𝓞 E) {m}) s B ∧
      FinitePlace.mk P B.det = FinitePlace.mk P constantZero_1.det * Ideal.absNorm P.asIdeal := by
  have h_le_1884 := finite_place_span_membership P M0 m hm hP
  obtain ⟨π, h_loc_16092, uniformizer_valuation_lt_one⟩ := valuation_power_cofinality P
  set v := FinitePlace.mk P with h_arg_12360
  set p : E := algebraMap (𝓞 E) E π with hp
  have hN : (0 : ℝ) < Ideal.absNorm P.asIdeal := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm P
    exact_mod_cast (zero_lt_one.trans this)
  have hp0 : p ≠ 0 := by
    intro h; rw [h, map_zero] at uniformizer_valuation_lt_one; exact (inv_pos.mpr hN).ne' uniformizer_valuation_lt_one.symm
  have h2 : p • m ∈ Submodule.span (exists_ball_differentiable_scaled_chart v) (Set.range (exists_complementary_rank_minor constantZero_1 s)) := by
    rw [h0.2, ← integers_smul_eq]; exact Submodule.subset_span (hP π h_loc_16092)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h2
  set c' : Fin n → E := fun i => (c i : E) with h_arg_2002
  have hc' : ∑ i, c' i • exists_complementary_rank_minor constantZero_1 s i = p • m := by
    rw [← hc]; simp only [h_arg_2002, subring_smul_eq]
  have h_le_1258 : ∀ i, v (c' i) ≤ 1 := fun i => (dedekind_arithmetic_condition_holds_2.mem_place_ideal_iff v _).mp (c i).2
  have map_ad_mul_transform : ∑ i, (c' i / p) • exists_complementary_rank_minor constantZero_1 s i = m := by
    have e : ∀ i, (c' i / p) • exists_complementary_rank_minor constantZero_1 s i = p⁻¹ • (c' i • exists_complementary_rank_minor constantZero_1 s i) := fun i => by
      rw [div_eq_inv_mul, mul_smul]
    rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.smul_sum, hc', smul_smul, inv_mul_cancel₀ hp0, one_smul]
  obtain ⟨i0, mul_vec_mem_kernel⟩ : ∃ i0, v (c' i0) = 1 := by
    by_contra hno
    apply h_le_1884
    rw [← h0.2, ← map_ad_mul_transform]
    refine Submodule.sum_mem _ fun i _ => smul_mem_integral_differential_span ?_ (Submodule.subset_span ⟨i, rfl⟩)
    rw [dedekind_arithmetic_condition_holds_2.mem_place_ideal_iff, map_div₀, uniformizer_valuation_lt_one, div_inv_eq_mul]
    have hlt : v (c' i) < 1 := lt_of_le_of_ne (h_le_1258 i) (fun h => hno ⟨i, h⟩)
    have := valuation_le_uniformizer_1 P hlt
    calc v (c' i) * (Ideal.absNorm P.asIdeal : ℝ)
        ≤ (Ideal.absNorm P.asIdeal : ℝ)⁻¹ * Ideal.absNorm P.asIdeal :=
          mul_le_mul_of_nonneg_right this hN.le
      _ = 1 := inv_mul_cancel₀ hN.ne'
  have hc0 : c' i0 ≠ 0 := fun h => by rw [h, map_zero] at mul_vec_mem_kernel; exact zero_ne_one mul_vec_mem_kernel
  refine ⟨(1 : Matrix (Fin n) (Fin n) E).updateRow i0 (fun i => c' i / p) * constantZero_1, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.det_mul, det_one_update_row]
    exact mul_ne_zero (div_ne_zero hc0 hp0) h0.1
  · rw [minor_family_update_row constantZero_1 s i0 _ m map_ad_mul_transform]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = i0
      · rw [hi, Function.update_self]
        exact Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_span_singleton_self m))
      · have hri : Function.update (exists_complementary_rank_minor constantZero_1 s) i0 m i = exists_complementary_rank_minor constantZero_1 s i := by simp [hi]
        rw [hri]
        have : exists_complementary_rank_minor constantZero_1 s i ∈ Submodule.span (exists_ball_differentiable_scaled_chart v) (M0 : Set K) := by
          rw [← h0.2]; exact Submodule.subset_span ⟨i, rfl⟩
        exact Submodule.span_mono (SetLike.coe_subset_coe.mpr le_sup_left)                 this
    · set S := Submodule.span (exists_ball_differentiable_scaled_chart v) (Set.range (Function.update (exists_complementary_rank_minor constantZero_1 s) i0 m)) with hS
      have h_loc_8925 : m ∈ S := Submodule.subset_span ⟨i0, by simp⟩
      have h_mem_592 : ∀ i, i ≠ i0 → exists_complementary_rank_minor constantZero_1 s i ∈ S := fun i hi =>
        Submodule.subset_span ⟨i, by simp [hi]⟩
      have hsplit : c' i0 • exists_complementary_rank_minor constantZero_1 s i0 + ∑ k ∈ Finset.univ.erase i0, c' k • exists_complementary_rank_minor constantZero_1 s k = p • m := by
        rw [← hc']; exact Finset.add_sum_erase Finset.univ (fun k => c' k • exists_complementary_rank_minor constantZero_1 s k) (Finset.mem_univ i0)
      have e : exists_complementary_rank_minor constantZero_1 s i0 = (c' i0)⁻¹ • (p • m - ∑ k ∈ Finset.univ.erase i0, c' k • exists_complementary_rank_minor constantZero_1 s k) := by
        rw [← hsplit, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      have hr0 : exists_complementary_rank_minor constantZero_1 s i0 ∈ S := by
        rw [e]
        refine smul_mem_integral_differential_span (inv_mem_of_valuation_one mul_vec_mem_kernel) (sub_mem (smul_mem_integral_differential_span (integer_mem_finite_place_ring v π) h_loc_8925)
          (Submodule.sum_mem _ fun k hk => smul_mem_integral_differential_span (c k).2 (h_mem_592 k (Finset.ne_of_mem_erase hk))))
      have hr : ∀ i, exists_complementary_rank_minor constantZero_1 s i ∈ S := fun i => by
        by_cases hi : i = i0
        · rw [hi]; exact hr0
        · exact h_mem_592 i hi
      have first_period_eq : Submodule.span (exists_ball_differentiable_scaled_chart v) (M0 : Set K) ≤ S := by
        rw [← h0.2, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hr i
      rw [Submodule.span_le]
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
      refine add_mem (first_period_eq (Submodule.subset_span hy)) ?_
      rw [integers_smul_eq]; exact smul_mem_integral_differential_span (integer_mem_finite_place_ring v r) h_loc_8925
  · rw [Matrix.det_mul, det_one_update_row]
    simp only [map_mul, map_div₀, mul_vec_mem_kernel, uniformizer_valuation_lt_one, one_div, inv_inv]
    ring

end valuation_matrix_property
end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
