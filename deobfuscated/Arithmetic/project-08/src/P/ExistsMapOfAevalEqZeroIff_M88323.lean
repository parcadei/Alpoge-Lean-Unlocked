module

public import P.ChainOfInjectiveReindexing_M21785
public import P.PadicComplexValuationPartialDeriv_M75384

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteEnumeration_16
set_option linter.unusedSectionVars false
variable {B P₀ J : Type} [Fintype B] [DecidableEq B] [Fintype J] {G : ℝ}

def exists_map_of_aeval_eq_zero_iff (B J : Type) (R : IsCompatibleSplitIndex P₀) : ProbabilityAction (P₀ ⊕ J) B := ⟨Unit, Unit, R.V, R.X, Inv_100.siegel_family_of_rat_function B R.T, Sum.inl ∘ R.y⟩

structure MultiplicativeMajorantFamily (F : MonotoneTensorFunctional P₀) (𝒲 : Set (ProbabilityAction (P₀ ⊕ J) B × ℝ)) : Prop where
  one : ∃ w ∈ 𝒲, w.1.T ≠ 0 ∧ w.2 ≤ 0
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, ∃ w'' ∈ 𝒲, (w.1 * w'.1).Le w''.1 ∧ w''.2 ≤ w.2 + w'.2
  bound : ∀ w ∈ 𝒲, ∀ R : IsCompatibleSplitIndex P₀, R.T ≠ 0 → (exists_map_of_aeval_eq_zero_iff B J R).Le w.1 → F.val R ≤ w.2

def derivation_bound_of_polynomial_system (F : MonotoneTensorFunctional P₀) (G : ℝ) (𝒲 : Set (ProbabilityAction (P₀ ⊕ J) B × ℝ)) (U : ProbabilityAction (P₀ ⊕ J) B) : Set ℝ :=
  {r | ∃ R : IsCompatibleSplitIndex P₀, ∃ w ∈ 𝒲, R.T ≠ 0 ∧ (exists_map_of_aeval_eq_zero_iff B J R).Le (U * w.1) ∧
    r = Real.exp (F.val R / G) * Real.exp (-w.2 / G)}

def exists_nonzero_generators_with_one (F : MonotoneTensorFunctional P₀) (G : ℝ) (𝒲 : Set (ProbabilityAction (P₀ ⊕ J) B × ℝ)) (U : ProbabilityAction (P₀ ⊕ J) B) : ℝ := sSup (derivation_bound_of_polynomial_system F G 𝒲 U)

theorem unit_family_eq_of_rat_function {V : Type} {X : V → Type} (T : Inv_100 B Unit Unit V X) : T = Inv_100.siegel_family_of_rat_function B (T default default) :=
  funext fun z => funext fun w => by rw [Subsingleton.elim z default, Subsingleton.elim w default]; rfl

theorem siegel_family_prod_sum_left {Z W V Z' W' V' ι : Type} {X : V → Type} {X' : V' → Type} (s : Finset ι)
    (T : ι → Inv_100 B Z W V X) (U : Inv_100 B Z' W' V' X') : siegel_family_prod (∑ i ∈ s, T i) U = ∑ i ∈ s, siegel_family_prod (T i) U := by
  funext z w x; simp only [siegel_family_prod, sum_bilinear_columns_mul_transpose, Finset.sum_apply, sum_mul]

theorem siegel_family_prod_add_left {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (S T : Inv_100 B Z W V X)
    (U : Inv_100 B Z' W' V' X') : siegel_family_prod (S + T) U = siegel_family_prod S U + siegel_family_prod T U := by
  funext z w x; simp only [siegel_family_prod, sum_bilinear_columns_mul_transpose, Pi.add_apply, add_mul]

variable {F : MonotoneTensorFunctional P₀} {𝒲 : Set (ProbabilityAction (P₀ ⊕ J) B × ℝ)} (p₀ : P₀) (hne_106 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G) (h_arg_3257 : MultiplicativeMajorantFamily F 𝒲)

theorem action_weight_nonneg (U : ProbabilityAction (P₀ ⊕ J) B) : 0 ≤ exists_nonzero_generators_with_one F G 𝒲 U :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, h⟩ => h ▸ by positivity

theorem action_bound_le {U : ProbabilityAction (P₀ ⊕ J) B} {a : ℝ} (ha : 0 ≤ a) (h : ∀ R : IsCompatibleSplitIndex P₀, ∀ w ∈ 𝒲, R.T ≠ 0 →
    (exists_map_of_aeval_eq_zero_iff B J R).Le (U * w.1) → Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ a) : exists_nonzero_generators_with_one F G 𝒲 U ≤ a :=
  Real.sSup_le (fun _ ⟨R, w, hw, h0, H, e⟩ => e ▸ h R w hw h0 H) ha

include p₀ hne_106 hG h_arg_3257

theorem derivation_bound_bdd_above (U : ProbabilityAction (P₀ ⊕ J) B) : BddAbove (derivation_bound_of_polynomial_system F G 𝒲 U) := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine ⟨Real.exp (Real.log U.size), ?_⟩
  rintro _ ⟨R, w, hw, h0, H, rfl⟩
  have H' : labelled_configuration_relation (Inv_100.siegel_family_of_rat_function B R.T) (Sum.inl ∘ R.y) (siegel_family_prod U.T w.1.T) (Sum.elim U.y w.1.y) := H
  rw [eq_sum_coordinate_factors U.T, siegel_family_prod_sum_left] at H'
  obtain ⟨S, hS, H'⟩ := H'.sum_map_products_factor
  have hR : R.T = ∑ i, S i default default :=
    (congrFun (congrFun hS default) default).trans (by simp only [Finset.sum_apply])
  have key := F.bound_of_disjoint_prime_supports (fun i => S i default default) R.y (s := w.2) (fun i hi => h_arg_3257.bound w hw
    (is_term_eval_section (S i default default) R.y) hi (ProbabilityAction.Le.trans (T := U.chain_of_injective_reindexing (eval2_pderiv_sum_smul_map i _) * w.1) (by
      have := H' i
      rwa [unit_family_eq_of_rat_function (S i)] at this) (((U.finite_place_matrix_entry_le_one_1 i _).weighted_homogeneous_pair_rule _).trans w.1.one_mul_action_le))) (hR ▸ h0)
  rw [← hR] at key
  rw [← Real.exp_add, Real.exp_le_exp, ← add_div, div_le_iff₀ hne_106]
  have := mul_le_mul_of_nonneg_right (hG _ R.y) (Real.log_natCast_nonneg U.size)
  have e : F.val R ≤ w.2 + F.g R.y * Real.log U.size := key
  linarith

theorem exponential_weight_bound {U : ProbabilityAction (P₀ ⊕ J) B} (R : IsCompatibleSplitIndex P₀) {w} (hw : w ∈ 𝒲) (h0 : R.T ≠ 0) (H : (exists_map_of_aeval_eq_zero_iff B J R).Le (U * w.1)) :
    Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ exists_nonzero_generators_with_one F G 𝒲 U :=
  le_csSup (derivation_bound_bdd_above p₀ hne_106 hG h_arg_3257 U) ⟨R, w, hw, h0, H, rfl⟩

theorem generator_functional_monotone_subadditive : MonotoneSubadditiveFunctional (exists_nonzero_generators_with_one F G 𝒲) where
  nonneg := action_weight_nonneg
  mono S T h := action_bound_le (action_weight_nonneg T) fun R w hw h0 H => exponential_weight_bound p₀ hne_106 hG h_arg_3257 R hw h0 (H.trans (h.weighted_homogeneous_pair_rule _))
  add S T T' := by
    refine action_bound_le (add_nonneg (action_weight_nonneg _) (action_weight_nonneg _)) fun R w hw h0 H => ?_
    have H' : labelled_configuration_relation (Inv_100.siegel_family_of_rat_function B R.T) (Sum.inl ∘ R.y) (siegel_family_prod (T + T') w.1.T) (Sum.elim S.y w.1.y) := H
    rw [siegel_family_prod_add_left] at H'
    obtain ⟨R₁, R₂, hR, H₁, H₂⟩ := H'.labelled_relation_split_add
    rw [unit_family_eq_of_rat_function R₁] at H₁
    rw [unit_family_eq_of_rat_function R₂] at H₂
    have hR' : R.T = R₁ default default + R₂ default default := congrFun (congrFun hR default) default
    have b₁ := fun h => exponential_weight_bound p₀ hne_106 hG h_arg_3257 (U := S.chain_of_injective_reindexing T) (is_term_eval_section (R₁ default default) R.y) hw h H₁
    have b₂ := fun h => exponential_weight_bound p₀ hne_106 hG h_arg_3257 (U := S.chain_of_injective_reindexing T') (is_term_eval_section (R₂ default default) R.y) hw h H₂
    have e : F.val R = F.val (is_term_eval_section (R₁ default default + R₂ default default) R.y) :=
      congrArg (fun T => F.val (is_term_eval_section T R.y)) hR'
    rw [e]
    by_cases h₁ : R₁ default default = 0
    · rw [h₁, zero_add] at hR' ⊢
      exact le_add_of_nonneg_of_le (action_weight_nonneg _) (b₂ (hR' ▸ h0))
    by_cases h₂ : R₂ default default = 0
    · rw [h₂, add_zero]
      exact le_add_of_le_of_nonneg (b₁ h₁) (action_weight_nonneg _)
    have := mul_le_mul_of_nonneg_right (F.exponential_evaluation_bound _ _ R.y (hG _ _) hne_106 h₁ h₂) (Real.exp_pos (-w.2 / G)).le
    linarith [b₁ h₁, b₂ h₂]

theorem generator_functional_one : exists_nonzero_generators_with_one F G 𝒲 1 = 1 := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine le_antisymm (action_bound_le zero_le_one fun R w hw h0 H => ?_) ?_
  · rw [← Real.exp_add, Real.exp_le_one_iff, ← add_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [h_arg_3257.bound w hw R h0 (H.trans w.1.one_mul_action_le)]) hne_106.le
  · obtain ⟨w, hw, h0, hs⟩ := h_arg_3257.one
    have H := (ProbabilityAction.one_le_log_norm_discr_sum h0).trans w.1.mul_le_one_of_bounds
    refine le_trans ?_ (exponential_weight_bound p₀ hne_106 hG h_arg_3257 (is_term_eval_section (X := fun _ => Unit) (fun _ => 1) Empty.elim) hw
      (fun h => one_ne_zero (congrFun h default)) (labelled_configuration_relation.trans
        (labelled_configuration_relation.square_corner_bounds_reindex (.refl _) id (g := id) (fun v => v.elim) fun _ _ _ => rfl) H))
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (div_nonneg (F.nonneg_of_invariant_approximation _) hne_106.le))
      (Real.one_le_exp (div_nonneg (neg_nonneg.2 hs) hne_106.le))

theorem generator_functional_initial_mul_le (A : IsCompatibleSplitIndex P₀) (U : ProbabilityAction (P₀ ⊕ J) B) :
    exists_nonzero_generators_with_one F G 𝒲 (exists_map_of_aeval_eq_zero_iff B J A * U) ≤ Real.exp (F.val A / G) * exists_nonzero_generators_with_one F G 𝒲 U := by
  refine action_bound_le (mul_nonneg (Real.exp_pos _).le (action_weight_nonneg _)) fun R w hw h0 H => ?_
  obtain ⟨R', h_loc_23187, H', hle⟩ := weighted_tensor_comparison F p₀ (H.trans (ProbabilityAction.mul_assoc_le ..)) h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exponential_weight_bound p₀ hne_106 hG h_arg_3257 (is_term_eval_section R' _) hw h_loc_23187 H') (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add (F.val A / G), ← add_div]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hle hne_106.le)) (Real.exp_pos _).le

theorem generator_functional_le_initial_mul (A : IsCompatibleSplitIndex P₀) (hA : A.T ≠ 0) (U : ProbabilityAction (P₀ ⊕ J) B) :
    Real.exp (F.val A / G) * exists_nonzero_generators_with_one F G 𝒲 U ≤ exists_nonzero_generators_with_one F G 𝒲 (exists_map_of_aeval_eq_zero_iff B J A * U) := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine action_bound_le (div_nonneg (action_weight_nonneg _) (Real.exp_pos _).le) fun R w hw h0 H => ?_
  have H' : (exists_map_of_aeval_eq_zero_iff B J (is_term_eval_section (sum_bilinear_columns_mul_transpose A.T R.T) (Sum.elim A.y R.y))).Le (exists_map_of_aeval_eq_zero_iff B J A * exists_map_of_aeval_eq_zero_iff B J R) :=
    labelled_configuration_relation.square_corner_bounds_reindex (Equiv.prodPUnit _).symm (fun _ => ((), ())) (g := id) (fun v _ _ h => h v (by cases v <;> rfl))
      fun _ _ _ => rfl
  have := exponential_weight_bound p₀ hne_106 hG h_arg_3257 _ hw (bilinear_columns_product_ne_zero hA h0) (H'.trans ((H.height_one_mul_of_valuation_le_one _).trans (ProbabilityAction.mul_right_assoc_le_left_assoc ..)))
  rwa [val_block_section_add F hA h0, add_div, Real.exp_add, mul_assoc, ← le_div_iff₀' (Real.exp_pos _)] at this

theorem generator_functional_mul_le_exp {w} (hw : w ∈ 𝒲) (U : ProbabilityAction (P₀ ⊕ J) B) :
    exists_nonzero_generators_with_one F G 𝒲 (w.1 * U) ≤ Real.exp (w.2 / G) * exists_nonzero_generators_with_one F G 𝒲 U := by
  refine action_bound_le (mul_nonneg (Real.exp_pos _).le (action_weight_nonneg _)) fun R w' hw' h0 H => ?_
  obtain ⟨w'', hw'', H', hs⟩ := h_arg_3257.mul w hw w' hw'
  have := exponential_weight_bound p₀ hne_106 hG h_arg_3257 R hw'' h0
    (H.trans ((ProbabilityAction.mul_assoc_le ..).trans ((ProbabilityAction.bijective_residue_action_criterion ..).trans (H'.height_one_mul_of_valuation_le_one U))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le)
  rw [mul_left_comm, ← Real.exp_add (w.2 / G), ← add_div]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hne_106.le))
    (Real.exp_pos _).le

theorem exists_extrema_of_bounded_zpow : ∃ ψ : LabelledConfigurationFunctional (P₀ ⊕ J) B G, ψ.edge_embedding_compatible F id Sum.inl ∧ ∀ w ∈ 𝒲, w.1.T ≠ 0 →
    ψ.val w.1.T w.1.y ≤ w.2 := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  have hm := generator_functional_monotone_subadditive p₀ hne_106 hG h_arg_3257
  have h1 : ∀ U, exists_nonzero_generators_with_one F G 𝒲 (1 * U) = exists_nonzero_generators_with_one F G 𝒲 U := fun U => hm.congr U.one_mul_action_le U.mul_le_one_of_bounds
  let R : Set (ℝ × ProbabilityAction (P₀ ⊕ J) B × ℝ × ProbabilityAction (P₀ ⊕ J) B) := {r |
    (∃ A : IsCompatibleSplitIndex P₀, r = (1, exists_map_of_aeval_eq_zero_iff B J A, Real.exp (F.val A / G), 1)) ∨
    (∃ A : IsCompatibleSplitIndex P₀, A.T ≠ 0 ∧ r = (Real.exp (F.val A / G), 1, 1, exists_map_of_aeval_eq_zero_iff B J A)) ∨
    ∃ w ∈ 𝒲, r = (1, w.1, Real.exp (w.2 / G), 1)}
  obtain ⟨g, ⟨hg, hR⟩, g1, exists_congruent_lift_of_small_coordinates⟩ := (subadditive_functional_cone.mat_100 R).encard_ge_of_short_vector (f := exists_nonzero_generators_with_one F G 𝒲) ⟨hm, by
    rintro _ (⟨A, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨w, hw, rfl⟩) U <;> simp only [one_mul, h1]
    exacts [generator_functional_initial_mul_le p₀ hne_106 hG h_arg_3257 A U, generator_functional_le_initial_mul p₀ hne_106 hG h_arg_3257 A hA U, generator_functional_mul_le_exp p₀ hne_106 hG h_arg_3257 hw U]⟩
    (generator_functional_one p₀ hne_106 hG h_arg_3257)
  obtain ⟨ψ, hψ⟩ := exists_log_configuration_functional hne_106 hg g1 exists_congruent_lift_of_small_coordinates
  refine ⟨ψ, fun T y => ?_, fun w hw h0 => ?_⟩
  · by_cases h0 : T = 0
    · rw [h0, siegel_family_of_rat_zero, ψ.zero, F.zero]
    have a := hR _ (.inl ⟨is_term_eval_section T y, rfl⟩) 1
    have b := hR _ (.inr (.inl ⟨is_term_eval_section T y, h0, rfl⟩)) 1
    simp only [exists_congruent_lift_of_small_coordinates, g1, one_mul, mul_one] at a b
    refine (hψ (exists_map_of_aeval_eq_zero_iff B J (is_term_eval_section T y)) (siegel_family_ne_zero_iff.2 h0)).trans ?_
    rw [le_antisymm a b, Real.log_exp, mul_div_cancel₀ _ hne_106.ne']
    rfl
  · have a := hR _ (.inr (.inr ⟨w, hw, rfl⟩)) 1
    simp only [exists_congruent_lift_of_small_coordinates, g1, one_mul, mul_one] at a
    have hp : 0 < g w.1 := zero_lt_one.trans_le (g1 ▸ MonotoneSubadditiveFunctional.mono hg _ _ (ProbabilityAction.one_le_log_norm_discr_sum h0))
    rw [hψ _ h0, ← le_div_iff₀' hne_106, Real.log_le_iff_le_exp hp]
    exact a

end Ari_102.FiniteConfigurations.FiniteEnumeration_16
