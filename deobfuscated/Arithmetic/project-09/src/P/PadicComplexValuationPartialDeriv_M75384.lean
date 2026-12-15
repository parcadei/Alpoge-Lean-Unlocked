module

public import P.IteCongrOfIff_M13000

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteEnumeration_16
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable {P₀ J : Type} [Fintype J]

def padic_complex_valuation_partial_deriv (p₀ : P₀) (y : V → P₀ ⊕ J) (v : V) : P₀ := (y v).elim id fun _ => p₀

theorem left_coordinate_of_inl (p₀ : P₀) {y : V → P₀ ⊕ J} {v : V} {p : P₀} (h : y v = .inl p) : padic_complex_valuation_partial_deriv p₀ y v = p := by
  rw [padic_complex_valuation_partial_deriv, h]; rfl

open Classical in
theorem weighted_value_eq_kernel_apply (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    weighted_configuration_value y φ S = kernel_apply_1 (fun x x' => (∏ v, if (y v).isLeft → x' v = x v then 1 else 0) * ∏ j, φ j x') S := by
  funext x
  refine sum_congr rfl fun x' _ => ?_
  simp only [prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_mul, one_mul, zero_mul]

theorem weighted_configuration_relation (p₀ : P₀) {y : V → P₀ ⊕ J} {φ : J → (∀ v, X v) → ℚ} (hφ : rational_label_condition y φ)
    (S : (∀ v, X v) → ℚ) :
    labelled_configuration_relation (Inv_100.siegel_family_of_rat_function B (weighted_configuration_value y φ S)) (Sum.inl ∘ padic_complex_valuation_partial_deriv p₀ y) (Inv_100.siegel_family_of_rat_function B S) y := by
  classical
  rw [weighted_value_eq_kernel_apply]
  refine labelled_configuration_relation.configuration_relation_of_loc (T := Inv_100.siegel_family_of_rat_function B S) (Loc.mul (Loc.witt_filtration_finset_prod _ fun v _ => block_kernel_compatibility.exists_column_choice_for_det_product (p := y v) ?_)
    (Loc.witt_filtration_finset_prod _ fun j _ => block_kernel_compatibility.exists_column_choice_for_det_product (p := .inr j) fun _ _ b b' _ hb => hφ j b b' hb))
  intro a a' b b' ha hb
  refine ite_congr_of_iff (imp_congr_right fun wed_100 => ?_)
  obtain ⟨p, hp⟩ := Sum.isLeft_iff.1 wed_100
  rw [hb v rfl, ha v (by rw [Function.comp, left_coordinate_of_inl p₀ hp, hp])]

theorem exists_local_kernel_factorization (p₀ : P₀) {y' : V' → P₀} {y : V → P₀ ⊕ J} {K : (∀ v, X' v) → (∀ v, X v) → ℚ}
    (hK : Loc (Sum.inl ∘ y') y K) (a₀ : ∀ v, X' v) (x₀ : ∀ v, X v) :
    ∃ φ K', rational_label_condition y φ ∧ Loc y' (padic_complex_valuation_partial_deriv p₀ y) K' ∧ ∀ S, kernel_apply_1 K S = kernel_apply_1 K' (weighted_configuration_value y φ S) := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := hK.exists_finite_kernel_factorization (univ.image Sum.inr)
  have hr : s.toRight = univ := eq_univ_of_forall fun j => mem_toRight.2 (hs (mem_image_of_mem _ (mem_univ j)))
  refine ⟨fun j => k (.inr j) a₀, fun a b => (∏ p ∈ s.toLeft, k (.inl p) a b) *
    ∏ v, if ¬(y v).isLeft → b v = x₀ v then 1 else 0, fun j x x' h => hk _ _ _ _ _ (fun _ _ => rfl) h,
    Loc.mul (Loc.witt_filtration_finset_prod _ fun p _ => block_kernel_compatibility.exists_column_choice_for_det_product (p := p) fun a a' b b' ha hb => ?_)
      (Loc.witt_filtration_finset_prod _ fun v _ => block_kernel_compatibility.exists_column_choice_for_det_product (p := padic_complex_valuation_partial_deriv p₀ y v) fun _ _ b b' _ hb => by simp only [hb v rfl]),
    fun S => funext fun a => ?_⟩
  · exact hk _ _ _ _ _ (fun v wed_100 => ha v (Sum.inl_injective wed_100)) fun v wed_100 => hb v (left_coordinate_of_inl p₀ wed_100)
  simp only [kernel_apply_1, weighted_configuration_value, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (fun v => if (y v).isLeft then x v else x₀ v) (fun b _ hb => ?_) (by simp)]
  · rw [ite_eq_left fun v wed_100 => (ite_eq_left wed_100).symm, prod_eq_one (s := univ) fun v _ =>
      ite_eq_left fun wed_100 => ite_eq_right wed_100, mul_one, hK s subset_rfl,
      prod_sum_eq_prod_toLeft_mul_prod_toRight, hr, mul_assoc]
    congr 1
    · exact prod_congr rfl fun p _ => hk _ _ _ _ _ (fun _ _ => rfl) fun v wed_100 => by simp [wed_100]
    · congr 1
      exact prod_congr rfl fun j _ => hk _ _ _ _ _ (fun v wed_100 => absurd wed_100 Sum.inl_ne_inr) fun _ _ => rfl
  · obtain ⟨v, wed_100⟩ := Function.ne_iff.1 hb
    by_cases h : (y v).isLeft
    · rw [ite_eq_right fun H => wed_100 (by rw [ite_eq_left h, H v h]), mul_zero]
    · rw [prod_eq_zero (mem_univ v) (ite_eq_right fun H => wed_100 (by rw [ite_eq_right h, H h])), mul_zero, zero_mul]

theorem exists_weighted_configuration (F : MonotoneTensorFunctional P₀) (p₀ : P₀) {R : (∀ v, X' v) → ℚ} {y' : V' → P₀} {T : Inv_100 B Z W V X}
    {y : V → P₀ ⊕ J} (h : labelled_configuration_relation (Inv_100.siegel_family_of_rat_function B R) (Sum.inl ∘ y') T y) (h0 : R ≠ 0) :
    ∃ u θ φ, rational_label_condition y φ ∧ weighted_configuration_value y φ (T.differential_family_estimate u θ) ≠ 0 ∧
      F.val (is_term_eval_section R y') ≤ F.val (is_term_eval_section (weighted_configuration_value y φ (T.differential_family_estimate u θ)) (padic_complex_valuation_partial_deriv p₀ y)) := by
  obtain ⟨-, -, x₀, -⟩ := family_ne_zero_iff.1 (h.local_factor_congruence (siegel_family_ne_zero_iff.2 h0))
  obtain ⟨a₀, -⟩ := Function.ne_iff.1 h0
  obtain ⟨f, κ, c, K, hK, h⟩ := h.resolve_left (siegel_family_ne_zero_iff.2 h0)
  obtain ⟨φ, K', hφ, hK', H⟩ := exists_local_kernel_factorization p₀ hK a₀ x₀
  rw [reindex_weighted_family_unit] at h
  have hR : R = _ := (congrFun (congrFun h default) default).trans (H _)
  refine ⟨_, _, φ, hφ, fun hz => h0 ?_, (congrArg (fun R => F.val (is_term_eval_section R y')) hR).trans_le (val_kernel_section_le F hK' _)⟩
  rw [hR]
  exact (congrArg (kernel_apply_1 K') hz).trans (kernel_apply_zero _)

theorem restrict_compatible_weights {self_adjoint_projection_unit : V' → P₀} {y : V → P₀ ⊕ J} {φ : J → (∀ p, transformed_pair_mem X' X p) → ℚ}
    (hφ : rational_label_condition (Sum.elim (Sum.inl ∘ self_adjoint_projection_unit) y) φ) (a₀ : ∀ v, X' v) (U : (∀ v, X' v) → ℚ) (S : (∀ v, X v) → ℚ) :
    weighted_configuration_value (Sum.elim (Sum.inl ∘ self_adjoint_projection_unit) y) φ (sum_bilinear_columns_mul_transpose U S) = sum_bilinear_columns_mul_transpose U (weighted_configuration_value y (fun j x => φ j (flat_bound_of_surjective_tests a₀ x)) S) := by
  classical
  funext x
  simp only [weighted_configuration_value, sum_bilinear_columns_mul_transpose, sum_transformed_pairs, mul_sum]
  rw [sum_eq_single (fun v => x (.inl v)) (fun a _ ha => sum_eq_zero fun b _ => ?_) (by simp)]
  · refine sum_congr rfl fun b _ => ?_
    have e : ∀ j, φ j (flat_bound_of_surjective_tests (fun v => x (.inl v)) b) = φ j (flat_bound_of_surjective_tests a₀ b) := fun j => hφ j _ _ fun v wed_100 => by
      rcases v with v | v
      exacts [absurd wed_100 Sum.inl_ne_inr, rfl]
    simp only [e, sum_family_inl, sum_family_inr, Sum.forall, implies_true, true_and, Sum.elim_inr, mul_ite, mul_zero]
    rw [mul_left_comm]
  · exact ite_eq_right fun h => ha (funext fun v => h (.inl v) rfl)

theorem val_block_section_add (F : MonotoneTensorFunctional P) {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (y : V → P)
    (y' : V' → P) : F.val (is_term_eval_section (sum_bilinear_columns_mul_transpose S T) (Sum.elim y y')) = F.val (is_term_eval_section S y) + F.val (is_term_eval_section T y') :=
  F.tensor_sum_comparison (W := transformed_pair_mem X X') S T hS hT (fun _ => .refl _) (fun _ => .refl _) (Sum.elim y y')

theorem weighted_tensor_comparison (F : MonotoneTensorFunctional P₀) (p₀ : P₀) {E : Type} {Y : E → Type} [Fintype E] [DecidableEq E]
    [∀ v, Fintype (Y v)] {R : (∀ v, Y v) → ℚ} {yR : E → P₀} {U : (∀ v, X' v) → ℚ} {self_adjoint_projection_unit : V' → P₀}
    {T : Inv_100 B Z W V X} {y : V → P₀ ⊕ J}
    (h : labelled_configuration_relation (Inv_100.siegel_family_of_rat_function B R) (Sum.inl ∘ yR) (siegel_family_prod (Inv_100.siegel_family_of_rat_function B U) T) (Sum.elim (Sum.inl ∘ self_adjoint_projection_unit) y)) (h0 : R ≠ 0) :
    ∃ R' : (∀ v, X v) → ℚ, R' ≠ 0 ∧ labelled_configuration_relation (Inv_100.siegel_family_of_rat_function B R') (Sum.inl ∘ padic_complex_valuation_partial_deriv p₀ y) T y ∧
      F.val (is_term_eval_section R yR) ≤ F.val (is_term_eval_section U self_adjoint_projection_unit) + F.val (is_term_eval_section R' (padic_complex_valuation_partial_deriv p₀ y)) := by
  have h' : labelled_configuration_relation (siegel_family_prod (Inv_100.siegel_family_of_rat_function B U) T) (Sum.elim (Sum.inl ∘ self_adjoint_projection_unit) y)
      (fun z w => sum_bilinear_columns_mul_transpose U (T z w) : Inv_100 B Z W _ _) (Sum.elim (Sum.inl ∘ self_adjoint_projection_unit) y) :=
    labelled_configuration_relation.square_corner_bounds_reindex (Equiv.punitProd Z) Prod.snd (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl
  obtain ⟨u, θ, φ, hφ, eva_108, hle⟩ := exists_weighted_configuration F p₀ (h.trans h') h0
  have hc : Inv_100.differential_family_estimate (fun z w => sum_bilinear_columns_mul_transpose U (T z w) : Inv_100 B Z W _ _) u θ = sum_bilinear_columns_mul_transpose U (T.differential_family_estimate u θ) := by
    funext x
    simp only [Inv_100.differential_family_estimate, sum_bilinear_columns_mul_transpose, mul_sum, mul_left_comm]
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 eva_108
  rw [hc, restrict_compatible_weights hφ fun v => x₀ (.inl v)] at eva_108 hle
  have hU : U ≠ 0 := fun hz => eva_108 (by funext x; simp [sum_bilinear_columns_mul_transpose, hz])
  have hR' : weighted_configuration_value y (fun j x => φ j (flat_bound_of_surjective_tests (fun v => x₀ (.inl v)) x)) (T.differential_family_estimate u θ) ≠ 0 :=
    fun hz => eva_108 (by funext x; simp [sum_bilinear_columns_mul_transpose, hz])
  refine ⟨_, hR', (weighted_configuration_relation p₀ (fun j x x' H => hφ j _ _ fun v wed_100 => ?_) _).trans (labelled_configuration_relation.differential_family_estimate u θ), ?_⟩
  · rcases v with v | v
    exacts [rfl, H v wed_100]
  · rw [← val_block_section_add F hU hR']
    refine hle.trans_eq (congrArg (fun y => F.val (is_term_eval_section _ y)) (funext fun v => ?_))
    rcases v with v | v <;> rfl

end Ari_102.FiniteConfigurations.FiniteEnumeration_16
