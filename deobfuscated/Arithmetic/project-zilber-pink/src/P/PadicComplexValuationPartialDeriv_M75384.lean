module

public import P.IteCongrOfIff_M13000

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteEnumeration_16
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable {P₀ J : Type} [Fintype J]

def padic_complex_valuation_partial_deriv (p₀ : P₀) (y : V → P₀ ⊕ J) (v : V) : P₀ := (y v).elim id fun _ => p₀

theorem left_coordinate_of_inl (p₀ : P₀) {y : V → P₀ ⊕ J} {v : V} {p : P₀} (h : y v = .inl p) :
    padic_complex_valuation_partial_deriv p₀ y v = p := by
  simp [padic_complex_valuation_partial_deriv, h]

open Classical in
theorem weighted_value_eq_kernel_apply (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    weighted_configuration_value y φ S =
      kernel_apply_1 (fun x x' => (∏ v, if (y v).isLeft → x' v = x v then 1 else 0) * ∏ j, φ j x') S := by
  funext x
  simp only [weighted_configuration_value, kernel_apply_1, prod_ite_zero, prod_const_one, mem_univ, forall_const]
  refine sum_congr rfl fun x' _ => ?_
  split_ifs <;> simp

theorem weighted_configuration_relation (p₀ : P₀) {y : V → P₀ ⊕ J} {φ : J → (∀ v, X v) → ℚ} (hφ : rational_label_condition y φ)
    (S : (∀ v, X v) → ℚ) :
    labelled_configuration_relation (Inv_100.siegel_family_of_rat_function B (weighted_configuration_value y φ S)) (Sum.inl ∘ padic_complex_valuation_partial_deriv p₀ y) (Inv_100.siegel_family_of_rat_function B S) y := by
  classical
  rw [weighted_value_eq_kernel_apply]
  refine labelled_configuration_relation.configuration_relation_of_loc (T := Inv_100.siegel_family_of_rat_function B S) (Loc.mul (Loc.witt_filtration_finset_prod univ fun v _ =>
    block_kernel_compatibility.exists_column_choice_for_det_product (p := y v) fun a a' b b' ha hb => ?_) (Loc.witt_filtration_finset_prod univ fun j _ =>
    block_kernel_compatibility.exists_column_choice_for_det_product (p := .inr j) fun _ _ b b' _ => hφ j b b'))
  rcases wed_100 : y v with p | j
  · simp [wed_100, ha v (by simp [padic_complex_valuation_partial_deriv, wed_100]), hb v rfl]
  · simp [wed_100]

theorem exists_local_kernel_factorization (p₀ : P₀) {y' : V' → P₀} {y : V → P₀ ⊕ J} {K : (∀ v, X' v) → (∀ v, X v) → ℚ}
    (hK : Loc (Sum.inl ∘ y') y K) (a₀ : ∀ v, X' v) (x₀ : ∀ v, X v) :
    ∃ φ K', rational_label_condition y φ ∧ Loc y' (padic_complex_valuation_partial_deriv p₀ y) K' ∧ ∀ S, kernel_apply_1 K S = kernel_apply_1 K' (weighted_configuration_value y φ S) := by
  classical
  obtain ⟨s, k, polynomial_criterion_of_level_bounds, hk, hK'⟩ := hK.exists_finite_kernel_factorization (univ.image Sum.inr)
  refine ⟨fun j => k (.inr j) a₀, fun a b => (∏ p ∈ s.toLeft, k (.inl p) a b) *
    if ∀ v, (y v).isRight → b v = x₀ v then 1 else 0, fun j b b' => hk _ a₀ a₀ b b' fun _ _ => rfl,
    Loc.mul (Loc.witt_filtration_finset_prod _ fun p _ => block_kernel_compatibility.exists_column_choice_for_det_product (p := p) fun a a' b b' ha hb =>
      hk _ a a' b b' (fun u hu => ha u (Sum.inl_injective hu)) fun v wed_100 => hb v (left_coordinate_of_inl p₀ wed_100))
    (block_kernel_compatibility.exists_column_choice_for_det_product (p := p₀) fun a a' b b' _ hb => if_congr (forall_congr' fun v =>
      imp_congr_right fun wed_100 => by
        obtain ⟨j, hj⟩ := Sum.isRight_iff.1 wed_100; rw [hb v (by simp [padic_complex_valuation_partial_deriv, hj])]) rfl rfl),
    fun S => funext fun a => ?_⟩
  simp only [kernel_apply_1, weighted_configuration_value, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ∀ v, X v, ∀ v, b₀ v = if (y v).isLeft then x' v else x₀ v :=
    ⟨_, fun _ => rfl⟩
  rw [Fintype.sum_eq_single b₀ fun b hb => ?_]
  · have hc : ∀ v, (y v).isLeft → x' v = b₀ v := fun v wed_100 => by simp [hb₀, wed_100]
    have hx : ∀ v, (y v).isRight → b₀ v = x₀ v := fun v wed_100 => by
      simp [hb₀, Sum.not_isLeft.2 wed_100]
    rw [if_pos hc, if_pos hx, hK' s subset_rfl, prod_sum_eq_prod_toLeft_mul_prod_toRight,
      eq_univ_of_forall fun j => mem_toRight.2 (polynomial_criterion_of_level_bounds (by simp))]
    simp only [fun p => hk (.inl p) a a b₀ x' (fun _ _ => rfl) fun v wed_100 => by simp [hb₀, wed_100],
      fun j => hk (.inr j) a₀ a x' x' (fun u hu => by simp at hu) fun _ _ => rfl]
    ring
  beta_reduce
  split_ifs with h₁ h₂ <;> try simp only [mul_zero, zero_mul]
  refine absurd (funext fun v => ?_) hb
  rw [hb₀]; split_ifs with hl
  exacts [(h₂ v hl).symm, h₁ v (by simpa using hl)]

theorem exists_weighted_configuration (F : MonotoneTensorFunctional P₀) (p₀ : P₀) {R : (∀ v, X' v) → ℚ} {y' : V' → P₀} {T : Inv_100 B Z W V X}
    {y : V → P₀ ⊕ J} (h : labelled_configuration_relation (Inv_100.siegel_family_of_rat_function B R) (Sum.inl ∘ y') T y) (h0 : R ≠ 0) :
    ∃ u θ φ, rational_label_condition y φ ∧ weighted_configuration_value y φ (T.differential_family_estimate u θ) ≠ 0 ∧
      F.val (is_term_eval_section R y') ≤ F.val (is_term_eval_section (weighted_configuration_value y φ (T.differential_family_estimate u θ)) (padic_complex_valuation_partial_deriv p₀ y)) := by
  obtain ⟨f, κ, c, K, hK, hR⟩ := h.resolve_left (siegel_family_ne_zero_iff.2 h0)
  have hR' := congrFun (congrFun hR 1) 1
  simp only [Inv_100.siegel_family_of_rat_function, induced_homology_map, reindex_weighted_family_unit] at hR'
  subst hR'
  obtain ⟨a₀, ha⟩ := Function.ne_iff.1 h0
  obtain ⟨x₀, -⟩ := exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨φ, K', hφ, hK', h_le_7632⟩ := exists_local_kernel_factorization p₀ hK a₀ x₀
  rw [h_le_7632] at h0 ⊢
  exact ⟨_, _, φ, hφ, fun h => h0 (by rw [h, kernel_apply_zero]), val_kernel_section_le F hK' _⟩

theorem restrict_compatible_weights {self_adjoint_projection_unit : V' → P₀} {y : V → P₀ ⊕ J} {φ : J → (∀ p, transformed_pair_mem X' X p) → ℚ}
    (hφ : rational_label_condition (Sum.elim (Sum.inl ∘ self_adjoint_projection_unit) y) φ) (a₀ : ∀ v, X' v) (U : (∀ v, X' v) → ℚ)
    (S : (∀ v, X v) → ℚ) : weighted_configuration_value (Sum.elim (Sum.inl ∘ self_adjoint_projection_unit) y) φ (sum_bilinear_columns_mul_transpose U S) =
      sum_bilinear_columns_mul_transpose U (weighted_configuration_value y (fun j x => φ j (flat_bound_of_surjective_tests a₀ x)) S) := by
  funext x
  simp only [weighted_configuration_value, sum_bilinear_columns_mul_transpose]
  rw [sum_transformed_pairs, Fintype.sum_eq_single (fun v => x (.inl v)) fun a ha => ?_, mul_sum]
  · refine sum_congr rfl fun b _ => ?_
    have hφ' : ∀ j, φ j (flat_bound_of_surjective_tests (fun v => x (.inl v)) b) = φ j (flat_bound_of_surjective_tests a₀ b) := fun j =>
      hφ j _ _ fun | .inl _, hp => by simp at hp | .inr _, _ => rfl
    split_ifs with h₁ h₂ h₂
    · simp only [sum_family_inl, sum_family_inr, hφ']; ring
    · exact (h₂ fun v => h₁ (.inr v)).elim
    · exact (h₁ fun | .inl _, _ => rfl | .inr v, hp => h₂ v hp).elim
    · simp
  · exact sum_eq_zero fun b _ => if_neg fun h => ha (funext fun v => h (.inl v) rfl)

theorem val_block_section_add (F : MonotoneTensorFunctional P) {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0)
    (y : V → P) (y' : V' → P) :
    F.val (is_term_eval_section (sum_bilinear_columns_mul_transpose S T) (Sum.elim y y')) = F.val (is_term_eval_section S y) + F.val (is_term_eval_section T y') := by
  exact F.tensor_sum_comparison (W := transformed_pair_mem X X') S T hS hT (fun _ => .refl _) (fun _ => .refl _) (Sum.elim y y')

theorem weighted_tensor_comparison (F : MonotoneTensorFunctional P₀) (p₀ : P₀) {E : Type} {Y : E → Type} [Fintype E] [DecidableEq E]
    [∀ v, Fintype (Y v)] {R : (∀ v, Y v) → ℚ} {yR : E → P₀} {U : (∀ v, X' v) → ℚ} {self_adjoint_projection_unit : V' → P₀}
    {T : Inv_100 B Z W V X} {y : V → P₀ ⊕ J}
    (h : labelled_configuration_relation (Inv_100.siegel_family_of_rat_function B R) (Sum.inl ∘ yR) (siegel_family_prod (Inv_100.siegel_family_of_rat_function B U) T) (Sum.elim (Sum.inl ∘ self_adjoint_projection_unit) y))
    (h0 : R ≠ 0) :
    ∃ R' : (∀ v, X v) → ℚ, R' ≠ 0 ∧ labelled_configuration_relation (Inv_100.siegel_family_of_rat_function B R') (Sum.inl ∘ padic_complex_valuation_partial_deriv p₀ y) T y ∧
      F.val (is_term_eval_section R yR) ≤ F.val (is_term_eval_section U self_adjoint_projection_unit) + F.val (is_term_eval_section R' (padic_complex_valuation_partial_deriv p₀ y)) := by
  have h1 := h.trans (labelled_configuration_relation.square_corner_bounds_reindex (T := fun z w => sum_bilinear_columns_mul_transpose U (T z w)) (Equiv.punitProd Z) Prod.snd
    (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
  obtain ⟨z, w, x, hx⟩ := family_ne_zero_iff.1 (h1.local_factor_congruence (siegel_family_ne_zero_iff.2 h0))
  have hU : U ≠ 0 := fun hU => hx (by simp [sum_bilinear_columns_mul_transpose, hU])
  obtain ⟨u, θ, φ, hφ, hE, hle⟩ := exists_weighted_configuration F p₀ h1 h0
  have hc : Inv_100.differential_family_estimate (fun z w => sum_bilinear_columns_mul_transpose U (T z w)) u θ = sum_bilinear_columns_mul_transpose U (T.differential_family_estimate u θ) := by
    funext x; simp only [Inv_100.differential_family_estimate, sum_bilinear_columns_mul_transpose, mul_sum, mul_left_comm]
  rw [hc, restrict_compatible_weights hφ (fun v => x (.inl v))] at hE hle
  have hR : weighted_configuration_value y (fun j x' => φ j (flat_bound_of_surjective_tests (fun v => x (.inl v)) x')) (T.differential_family_estimate u θ) ≠ 0 :=
    fun h => hE (by rw [h]; funext; simp [sum_bilinear_columns_mul_transpose])
  refine ⟨_, hR, (weighted_configuration_relation p₀ (fun j a b hab => hφ j _ _ fun
    | .inl _, _ => rfl | .inr v, hp => hab v hp) _).trans (labelled_configuration_relation.differential_family_estimate u θ), ?_⟩
  rw [← val_block_section_add F hU hR]
  convert hle using 3
  ext (_ | _) <;> rfl

end Ari_102.FiniteConfigurations.FiniteEnumeration_16
