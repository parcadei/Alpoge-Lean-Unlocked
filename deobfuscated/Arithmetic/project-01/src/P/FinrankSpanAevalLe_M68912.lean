import P.PlaceVanishingImplication_M52821
import P.RankLeCardOfMinor_M66688

namespace E291425
open MvPolynomial NumberField Height Filter
variable {N : ℕ}

structure DistinctProjectiveOrbit (f : DifferentialLieComparison base_field N) where
  two_le : 2 ≤ f.d
  x : ℕ → Fin (N + 1) → base_field
  step : ∀ n, x (n + 1) = f.cont_diff_at_complex_linear_apply (x n)
  pairwise_not_smul : ∀ m n, m ≠ n → ∀ c : base_field, x m ≠ c • x n

namespace DistinctProjectiveOrbit
variable {f : DifferentialLieComparison base_field N} (o : DistinctProjectiveOrbit f)

theorem root_subgroup_add (m n : ℕ) : o.x (m + n) = (f.pow n).cont_diff_at_complex_linear_apply (o.x m) := by
  rw [DifferentialLieComparison.pow_apply_eq_iterate_1]
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc, o.step, ih, Function.iterate_succ_apply']

theorem exists_common_field_of_definition : ∃ K : Subfield base_field, NumberField K ∧ (∀ n i, o.x n i ∈ K) ∧ ∀ i α, (f.F i).coeff α ∈ K := by
  classical
  obtain ⟨K, h1, h2⟩ := exi_120 (Finset.univ.image (o.x 0) ∪ Finset.univ.biUnion fun i => (f.F i).coeffs)
  have h3 : ∀ i α, (f.F i).coeff α ∈ K := fun i α => by
    by_cases h : (f.F i).coeff α = 0
    · exact h ▸ K.zero_mem
    · exact h2 _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, coeff_mem_coeffs α h⟩))
  refine ⟨K, h1, fun n => ?_, h3⟩
  induction n with
  | zero => exact fun i => h2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  | succ n ih => exact fun i => o.step n ▸ eval_mem (fun α _ => h3 i α) ih

theorem finrank_span_aeval_le (K : Subfield base_field) [NumberField K] (hx : ∀ n i, o.x n i ∈ K) (hF : ∀ i α, (f.F i).coeff α ∈ K) :
    ∃ a b : ℝ, 0 < a ∧ (∀ n, logHeight (fun i => exists_prime_le_of_derivative_det_not_mem K (o.x n i)) ≤ b * f.d ^ n) ∧
      ∀ᶠ n in atTop, a * f.d ^ n ≤ logHeight fun i => exists_prime_le_of_derivative_det_not_mem K (o.x n i) := by
  choose F e1 e2 using fun i => exists_common_number_field K (f.F i) (hF i)
  obtain ⟨C, hC⟩ := exists_homogeneous_height_bound (k := base_field) F f.d (fun i => e2 i _ (f.hom i)) fun y h => f.common_zero_eq_zero y fun i => by
    rw [← e1, eval_map]; exact h i
  have h1 : ∀ n, K.subtype ∘ (fun i => exists_prime_le_of_derivative_det_not_mem K (o.x n i)) = o.x n := fun n => funext fun i => coe_descend_eq (hx n i)
  refine exists_projective_height_growth_bounds (fun n i => exists_prime_le_of_derivative_det_not_mem K (o.x n i)) f.d o.two_le C (fun n => ?_) fun m n h c e =>
    o.pairwise_not_smul m n h c (by rw [← h1 m, ← h1 n, e]; rfl)
  rw [show (fun i => exists_prime_le_of_derivative_det_not_mem K (o.x (n + 1) i)) = fun i => eval (fun j => exists_prime_le_of_derivative_det_not_mem K (o.x n j)) (F i) from funext fun i =>
    K.subtype.injective (by rw [map_eval, h1, e1]; exact (coe_descend_eq (hx _ i)).trans (congrFun (o.step n) i))]
  exact hC _

theorem eventually_not_smul (p : Fin (N + 1) → base_field) : ∀ᶠ n in atTop, ∀ c : base_field, o.x n ≠ c • p := by
  by_cases h : ∃ (m : ℕ) (c : base_field), o.x m = c • p
  · obtain ⟨m, c, h⟩ := h
    have hc : c ≠ 0 := fun e => o.pairwise_not_smul m (m + 1) (by omega) 0 (by rw [h, e, zero_smul, zero_smul])
    filter_upwards [eventually_gt_atTop m] with n hn c' e
    exact o.pairwise_not_smul n m hn.ne' (c' / c) (by rw [e, h, smul_smul, div_mul_cancel₀ _ hc])
  · exact Eventually.of_forall fun n c e => h ⟨n, c, e⟩

end DistinctProjectiveOrbit
end E291425
