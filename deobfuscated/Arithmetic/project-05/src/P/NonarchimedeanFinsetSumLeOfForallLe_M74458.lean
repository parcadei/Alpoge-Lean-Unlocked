import P.SpecializedRootHeightBound_M67267

noncomputable section
namespace w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition

namespace nonarchimedean_det_bound

theorem nonarchimedean_finset_sum_le_of_forall_le {F ι : Type} [Field F] (v : AbsoluteValue F ℝ) (wed_100 : IsNonarchimedean v) (s : Finset ι)
    (f : ι → F) (c : ℝ) (hc : 0 ≤ c) (hf : ∀ i ∈ s, v (f i) ≤ c) : v (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (wed_100 _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem abs_perm_sign {F : Type} [Field F] (v : AbsoluteValue F ℝ) {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    v ((Equiv.Perm.sign σ : ℤ) : F) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end nonarchimedean_det_bound

open nonarchimedean_det_bound in
theorem nonarchimedean_det_bound_1 : nonarchimedean_det_bound := by
  intro F _ v m M x wed_100 hx hM
  rw [Matrix.det_apply']
  refine nonarchimedean_finset_sum_le_of_forall_le v wed_100 _ _ _ (pow_nonneg (zero_le_one.trans hx) m) fun σ _ => ?_
  rw [map_mul, abs_perm_sign, one_mul, map_prod]
  calc ∏ i, v (M (σ i) i) ≤ ∏ _i : Fin m, x := by
        gcongr with i
        exact hM _ _
    _ = x ^ m := by simp

end w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition
