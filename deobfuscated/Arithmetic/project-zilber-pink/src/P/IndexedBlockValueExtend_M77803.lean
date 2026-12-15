module

public import P.ThetaCoordinateValuePowFourTransform_M72910
import P.TendstoOfFlatValuationTransfer_M69398

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSumIntegrals
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (Ξ v)]
  {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ) (y : V → double_block_equiv)

private theorem indexed_block_value_extend (q : V → Fin m) (v : V) :
    indexed_block_value y (extend_label_at q v, v) = ∑ u, (((q u : ℕ) : ℝ) + 1) • y u := by
  have h : ∀ u, ((extend_label_at q v u : ℕ) : ℝ) • y u = (((q u : ℕ) : ℝ) + 1) • y u -
      if u = v then y u else 0 := by
    intro u
    by_cases hu : u = v <;> simp [extend_label_at, hu, add_smul]
  simp [indexed_block_value, h, sum_sub_distrib]

private def configuration_weight_sum (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  ∏ t, G t fun v => w (t, v)

private theorem configuration_sum_value_le_sum (F : Flat) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (hG : ∀ t, G t ≠ 0) :
    F.val (is_term_eval_section (configuration_weight_sum G) (indexed_block_value y)) ≤ ∑ t, F.val (is_term_eval_section (G t) y) := by
  have hr : BasedComparisonFamily (configuration_weight_sum G)
      (family_comparison_of_pointwise fun t (z : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) => G t fun v => z (t, v)) :=
    BasedComparisonFamily.sub' (fun _ a _ => a) fun _ => rfl
  refine (F.exists_residue_specialization hr _).trans ?_
  rw [F.toMonotoneTensorFunctional.family_comparison_of_pointwise _ (fun t e => hG t (funext fun x => by simpa using congrFun e fun s => x s.2))]
  refine sum_le_sum fun t _ =>
    (F.weighted_pullback_factorization (fun v => (t, v)) _ (G t) (fun _ _ => 1) (fun _ a => a) (fun _ => by simp)
      _).trans_eq ?_
  convert F.base_estimate_of_norm_transform (is_term_eval_section (G t) y) (∑ u, ((t u : ℕ) : ℝ) • y u) using 3
  funext v
  simp [indexed_block_value, add_comm]

open Classical in
private def kernel (x : ∀ s : IndependentTriple V m, Ξ s.1.2) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) :
    ℚ :=
  (∏ s : IndependentTriple V m, if w s.1 = x s then 1 else 0) *
    ∏ q, ∑ a, θ q a * if ∀ v, w (extend_label_at q v, v) = r q a v then 1 else 0

private theorem indexed_block_kernel_compatibility :
    FiniteEnumeration_16.Loc (fun s : IndependentTriple V m => indexed_block_value y s.1) (indexed_block_value y) (kernel r θ) := by
  classical
  refine (FiniteEnumeration_16.Loc.mul (FiniteEnumeration_16.Loc.witt_filtration_finset_prod univ fun s _ =>
    FiniteEnumeration_16.block_kernel_compatibility.exists_column_choice_for_det_product (p := indexed_block_value y s.1) ?_) (FiniteEnumeration_16.Loc.witt_filtration_finset_prod univ fun q _ =>
    FiniteEnumeration_16.block_kernel_compatibility.exists_column_choice_for_det_product (p := ∑ u, (((q u : ℕ) : ℝ) + 1) • y u) ?_)).congr fun _ _ => rfl
  · exact fun a a' b b' ha hb => by rw [ha s rfl, hb s.1 rfl]
  · intro a a' b b' _ hb
    have e : ∀ v, b (extend_label_at q v, v) = b' (extend_label_at q v, v) := fun v => hb _ (indexed_block_value_extend y q v)
    simp only [e]

private theorem exists_common_label_extension (z : (V → Fin m) → A) (x : ∀ s : IndependentTriple V m, Ξ s.1.2)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) :
    (w = fun s : _ × V => extend_coloring_value r z x s.1 s.2) ↔
      (∀ s : IndependentTriple V m, w s.1 = x s) ∧ ∀ q v, w (extend_label_at q v, v) = r q (z q) v := by
  constructor
  · rintro rfl
    exact ⟨extend_coloring_value_apply r z x, fun q v => extended_coloring_at_vertex r z x q v⟩
  · rintro ⟨h1, h2⟩
    funext ⟨t, v⟩
    by_cases h : ∃ q, extend_label_at q v = t
    · obtain ⟨q, rfl⟩ := h
      rw [h2, extended_coloring_at_vertex]
    · exact (h1 ⟨(t, v), h⟩).trans (extend_coloring_value_apply r z x ⟨(t, v), h⟩).symm

private theorem transform_eq_kernel_apply_sum (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) :
    theta_coordinate_value_pow_four_transform r θ G = FiniteEnumeration_16.kernel_apply_1 (kernel r θ) (configuration_weight_sum G) := by
  classical
  funext x
  have hk : ∀ w, kernel r θ x w = ∑ z : (V → Fin m) → A,
      (∏ q, θ q (z q)) * if w = (fun s : _ × V => extend_coloring_value r z x s.1 s.2) then 1 else 0 := by
    intro w
    rw [kernel, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [prod_mul_distrib, Fintype.prod_boole, exists_common_label_extension]
    split_ifs <;> simp_all
  simp only [FiniteEnumeration_16.kernel_apply_1, hk, sum_mul, mul_assoc, ite_mul, one_mul, zero_mul, mul_ite,
    mul_zero]
  rw [sum_comm]
  simp [theta_coordinate_value_pow_four_transform, configuration_weight_sum]

theorem flat_block_transform_le_sum (F : Flat) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ}
    (h : theta_coordinate_value_pow_four_transform r θ G ≠ 0) :
    F.val (is_term_eval_section (theta_coordinate_value_pow_four_transform r θ G) fun s => indexed_block_value y s.1) ≤ ∑ t, F.val (is_term_eval_section (G t) y) := by
  rw [transform_eq_kernel_apply_sum]
  exact (FiniteEnumeration_16.val_kernel_section_le F.toMonotoneTensorFunctional (indexed_block_kernel_compatibility r θ y) _).trans
    (configuration_sum_value_le_sum y F G (ne_zero_of_det_transform_ne_zero r θ h))

end Ari_102.FiniteConfigurations.FiniteSumIntegrals
