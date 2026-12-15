module

public import P.ThetaCoordinateValuePowFourTransform_M72910
import P.TendstoOfFlatValuationTransfer_M69398

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSumIntegrals
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (Ξ v)] {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ) (y : V → double_block_equiv)

private theorem indexed_block_value_extend (q : V → Fin m) (v : V) :
    indexed_block_value y (extend_label_at q v, v) = ∑ u, (((q u : ℕ) : ℝ) + 1) • y u := by
  have h (u : V) : (((q u : ℕ) : ℝ) + 1) • y u = ((extend_label_at q v u : ℕ) : ℝ) • y u + if u = v then y u else 0 := by
    unfold extend_label_at
    split_ifs <;> simp [add_smul]
  simp [indexed_block_value, h, sum_add_distrib]

private def configuration_weight_sum (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  ∏ t, G t fun v => w (t, v)

private theorem configuration_sum_value_le_sum (F : Flat) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (hG : ∀ t, G t ≠ 0) :
    F.val (is_term_eval_section (configuration_weight_sum G) (indexed_block_value y)) ≤ ∑ t, F.val (is_term_eval_section (G t) y) := by
  let B (t : V → Fin (m + 1)) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ := G t fun v => w (t, v)
  have hB (t) : B t ≠ 0 := by
    obtain ⟨w, hw⟩ := Function.ne_iff.1 (hG t)
    exact Function.ne_iff.2 ⟨fun s => w s.2, hw⟩
  refine (F.exists_residue_specialization (T := family_comparison_of_pointwise B) (BasedComparisonFamily.sub' (fun _ a _ => a) fun _ => rfl) _).trans ?_
  rw [F.family_comparison_of_pointwise B hB]
  refine sum_le_sum fun t _ => ?_
  refine le_trans (F.weighted_pullback_factorization (fun v => (t, v)) (B t) (G t) (fun _ _ => 1) (fun _ a => a) (by simp [B]) _) ?_
  rw [← F.base_estimate_of_norm_transform (is_term_eval_section (G t) y) (∑ u, ((t u : ℕ) : ℝ) • y u)]
  exact (congrArg (fun p => F.val (is_term_eval_section (G t) p)) (funext fun v => add_comm ..)).le

open Classical in
private def kernel (x : ∀ s : IndependentTriple V m, Ξ s.1.2) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  (∏ s : IndependentTriple V m, if w s.1 = x s then 1 else 0) *
    ∏ q, ∑ a, θ q a * if ∀ v, w (extend_label_at q v, v) = r q a v then 1 else 0

private theorem indexed_block_kernel_compatibility : FiniteEnumeration_16.Loc (fun s : IndependentTriple V m => indexed_block_value y s.1) (indexed_block_value y) (kernel r θ) := by
  classical
  unfold kernel
  refine FiniteEnumeration_16.Loc.mul (FiniteEnumeration_16.Loc.witt_filtration_finset_prod _ fun s _ => FiniteEnumeration_16.block_kernel_compatibility.exists_column_choice_for_det_product (p := indexed_block_value y s.1) fun x x' w w' hx hw => ?_)
    (FiniteEnumeration_16.Loc.witt_filtration_finset_prod _ fun q _ => FiniteEnumeration_16.block_kernel_compatibility.exists_column_choice_for_det_product (p := ∑ u, (((q u : ℕ) : ℝ) + 1) • y u) fun x x' w w' _ hw => ?_)
  · rw [hx s rfl, hw s.1 rfl]
  · refine sum_congr rfl fun a _ => congrArg _ (if_congr (forall_congr' fun v => ?_) rfl rfl)
    rw [hw (extend_label_at q v, v) (indexed_block_value_extend y q v)]

private theorem exists_common_label_extension (z : (V → Fin m) → A) (x : ∀ s : IndependentTriple V m, Ξ s.1.2)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : (w = fun s : _ × V => extend_coloring_value r z x s.1 s.2) ↔
      (∀ s : IndependentTriple V m, w s.1 = x s) ∧ ∀ q v, w (extend_label_at q v, v) = r q (z q) v := by
  constructor
  · rintro rfl
    exact ⟨extend_coloring_value_apply r z x, extended_coloring_at_vertex r z x⟩
  · rintro ⟨h1, h2⟩
    funext ⟨t, v⟩
    by_cases ht : ∃ q : V → Fin m, extend_label_at q v = t
    · obtain ⟨q, rfl⟩ := ht
      rw [h2, extended_coloring_at_vertex]
    · exact (h1 ⟨(t, v), ht⟩).trans (extend_coloring_value_apply r z x ⟨(t, v), ht⟩).symm

private theorem transform_eq_kernel_apply_sum (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) :
    theta_coordinate_value_pow_four_transform r θ G = FiniteEnumeration_16.kernel_apply_1 (kernel r θ) (configuration_weight_sum G) := by
  classical
  have hK (x w) : kernel r θ x w =
      ∑ z : (V → Fin m) → A, (∏ q, θ q (z q)) * if w = fun s : _ × V => extend_coloring_value r z x s.1 s.2 then 1 else 0 := by
    rw [kernel, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [prod_mul_distrib, mul_left_comm]
    simp only [exists_common_label_extension, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one]
  funext x
  simp only [FiniteEnumeration_16.kernel_apply_1, hK, sum_mul]
  rw [sum_comm]
  simp [theta_coordinate_value_pow_four_transform, configuration_weight_sum]

theorem flat_block_transform_le_sum (F : Flat) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} (h : theta_coordinate_value_pow_four_transform r θ G ≠ 0) :
    F.val (is_term_eval_section (theta_coordinate_value_pow_four_transform r θ G) fun s => indexed_block_value y s.1) ≤ ∑ t, F.val (is_term_eval_section (G t) y) := by
  refine le_trans ?_ (configuration_sum_value_le_sum y F G (ne_zero_of_det_transform_ne_zero r θ h))
  rw [transform_eq_kernel_apply_sum]
  exact FiniteEnumeration_16.val_kernel_section_le F.toMonotoneTensorFunctional (indexed_block_kernel_compatibility r θ y) _

end Ari_102.FiniteConfigurations.FiniteSumIntegrals
