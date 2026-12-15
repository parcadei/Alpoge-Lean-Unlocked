module
public import P.DirectionalDerivativeNonnegCriterion_M94209

@[expose] public section

noncomputable section

namespace w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

open MvPolynomial

private lemma homogeneous_exponent_injective (q N : ℕ) : Function.Injective (polynomial_bound_data_1.homogeneous_exponent (q := q) (N := N)) := by
  intro μ ν h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have := congrArg (fun f : Fin q →₀ ℕ => f i) h
  simpa [polynomial_bound_data_1.homogeneous_exponent] using this

private lemma abs_coeff_le_polynomial_size {K : Type} [Field K] (v : AbsoluteValue K ℝ) (q N : ℕ)
    (p : MvPolynomial (Fin q) K) : ∑ μ : polynomial_bound_data_1 q N, v (p.coeff μ.homogeneous_exponent) ≤ mvp_100 v p := by
  classical
  rw [← Finset.sum_image (f := fun m => v (p.coeff m)) (fun μ _ ν _ h => homogeneous_exponent_injective q N h),
    ← Finset.sum_filter_of_ne (p := fun m => m ∈ p.support)]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => (Finset.mem_filter.1 hm).2)
      (fun _ _ _ => v.nonneg _)
  · intro m _ hm
    rw [mem_support_iff]
    intro h0
    exact hm (by simp [h0])

private lemma abs_coeff_le_coefficient_norm_1 {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) (p : MvPolynomial σ K)
    (m : σ →₀ ℕ) : v (p.coeff m) ≤ coefficient_norm v p := by
  by_cases hm : m ∈ p.support
  · exact le_ciSup (f := fun μ : p.support => v (p.coeff μ)) (Set.finite_range _).bddAbove ⟨m, hm⟩
  · rw [notMem_support_iff.1 hm, map_zero]
    exact Real.iSup_nonneg fun _ => v.nonneg _

private lemma abs_sum_le_of_forall_le_1 {K ι : Type} [Field K] (v : AbsoluteValue K ℝ) (wed_100 : IsNonarchimedean v)
    (s : Finset ι) (g : ι → K) {B : ℝ} (hB : 0 ≤ B) (hg : ∀ i ∈ s, v (g i) ≤ B) : v (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (wed_100 _ _).trans (max_le (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi)))

private lemma abs_signed_prod_eq_prod {K n : Type} [Field K] [Fintype n] [DecidableEq n] (v : AbsoluteValue K ℝ)
    (M : Matrix n n K) (σ : Equiv.Perm n) :
    v (Equiv.Perm.sign σ • ∏ i, M (σ i) i) = ∏ i, v (M (σ i) i) := by
  rw [← v.map_prod]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem mv_polynomial_absolute_value_condition_1 : absolute_value_bound_condition_12 := by
  classical
  intro K _ v q N e
  set M := monomial_coeff_matrix e
  have dif_105 : M.det = ∑ σ : Equiv.Perm (polynomial_bound_data_1 q N), Equiv.Perm.sign σ • ∏ k, M (σ k) k :=
    Matrix.det_apply M
  refine ⟨?_, fun wed_100 => ?_⟩
  · calc v M.det ≤ ∑ σ : Equiv.Perm (polynomial_bound_data_1 q N), ∏ k, v (M (σ k) k) := by
          rw [dif_105]
          refine (v.sum_le _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun σ _ => abs_signed_prod_eq_prod v M σ
      _ = ∑ f ∈ Finset.univ.map ⟨fun σ : Equiv.Perm (polynomial_bound_data_1 q N) => (σ : polynomial_bound_data_1 q N → polynomial_bound_data_1 q N),
            DFunLike.coe_injective⟩, ∏ k, v (M (f k) k) := by rw [Finset.sum_map]; rfl
      _ ≤ ∑ f : polynomial_bound_data_1 q N → polynomial_bound_data_1 q N, ∏ k, v (M (f k) k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Finset.prod_nonneg fun _ _ => v.nonneg _)
      _ = ∏ k, ∑ μ : polynomial_bound_data_1 q N, v (M μ k) := by
          rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      _ ≤ ∏ k, mvp_100 v (e k) :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => v.nonneg _)
            (fun k _ => abs_coeff_le_polynomial_size v q N (e k))
  · rw [dif_105]
    refine abs_sum_le_of_forall_le_1 v wed_100 _ _ (Finset.prod_nonneg fun k _ =>
      (v.nonneg _).trans (abs_coeff_le_coefficient_norm_1 v (e k) 0)) fun σ _ => ?_
    rw [abs_signed_prod_eq_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun k _ => abs_coeff_le_coefficient_norm_1 v (e k) _

end w_arith.witt_homogeneous_certificate.polynomial_height_condition_1
