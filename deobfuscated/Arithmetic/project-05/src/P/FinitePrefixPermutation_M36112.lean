module

public import P.MemGluedImageIff_M64867
public import P.ValLeVal_M50206

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 int_102 int_102.Sub
namespace weighted_atlas_transform.PolynomialMatrixIntegration
variable {K : Type} [Field K] {M : Fin_101.{0} K}

def FinitePrefixPermutation (p : M.W →ₗ[K] M.W) (c c' : CoreHypotheses M) : Prop :=
  (∀ m, ∀ w ∈ (optional_place_transition c.z m).bounded_aeval_of_common_denominator, p w ∈ (optional_place_transition c'.z m).bounded_aeval_of_common_denominator) ∧ ∀ m, ∀ w ∈ (optional_place_transition c.z' m).bounded_aeval_of_common_denominator, p w ∈ (optional_place_transition c'.z' m).bounded_aeval_of_common_denominator

theorem FinitePrefixPermutation.swap {p : M.W →ₗ[K] M.W} {c c' : CoreHypotheses M} (h : FinitePrefixPermutation p c c') : FinitePrefixPermutation p (swap c) (swap c') := h.symm

section Projection
variable {p : M.W →ₗ[K] M.W} {B : M.Sub Unit} (ker : ∀ w, w ∈ B.bounded_aeval_of_common_denominator ↔ p w = 0) (com_108 : ∀ w, w - p w ∈ B.bounded_aeval_of_common_denominator)
  {c c' : CoreHypotheses M} (h : FinitePrefixPermutation p c c') (h' : FinitePrefixPermutation p c' c')

include ker h' in
private theorem unit_submodule_value : c'.submodule_value_eq_limit Unit B = B := by
  refine Fin_101.eq_of_le_of_rank_ge ?_ (c'.limit_submodule_measure_eq _ B).ge
  rw [submodule_value_eq_sup_layers]
  refine iSup_le fun m => le_of_test_set_subset fun w hw => (ker w).2 (vanishes_on_multiples_closure (m := m) ?_ (h'.2 _ w hw.2))
  obtain ⟨b, hb, ht⟩ := sub_mem_bounded_aeval.1 hw.1
  simpa only [map_sub, (ker b).1 hb.1, sub_zero] using h'.1 _ _ ht

include ker com_108 h h' in
private theorem submodule_value_mono {V : M.Sub Unit} (hV : B ≤ V) : c.submodule_value_eq_limit Unit V ≤ c'.submodule_value_eq_limit Unit V := by
  rw [submodule_value_eq_sup_layers c]
  refine iSup_le fun m => le_of_test_set_subset fun w hw => ?_
  obtain ⟨v, wed_100, ht⟩ := sub_mem_bounded_aeval.1 hw.1
  rw [← sub_add_cancel w (p w)]
  refine Submodule.add_mem _ (complexity_bound_mono ((unit_submodule_value ker h').ge.trans (c'.monotone_submodule_value _ hV)) (com_108 w)) ?_
  rw [submodule_value_eq_sup_layers]
  refine complexity_bound_mono (le_iSup (fun m => ((V ⊓ optional_place_transition c'.z m) ⊔ optional_place_transition c'.z (m + 1)) ⊓ optional_place_transition c'.z' (-m)) m) (mem_inf_iff_2.2
    ⟨sub_mem_bounded_aeval.2 ⟨p v, mem_inf_iff_2.2 ⟨?_, h.1 _ v wed_100.2⟩, map_sub p w v ▸ h.1 _ _ ht⟩, h.2 _ w hw.2⟩)
  rw [← sub_sub_cancel v (p v)]
  exact Submodule.sub_mem _ wed_100.1 (complexity_bound_mono hV (com_108 v))

variable {n : ℕ} {N : ℤ}

include ker h h' in
private theorem lead_le_sup {E : M.Sub (Fin n)} (hE : E ≤ exists_group_factorization (optional_place_transition c.z) n N) (hle_121 : E ≤ exists_group_factorization (optional_place_transition c'.z) n N) :
    lead c n N E ≤ lead c' n N E ⊔ B := le_of_test_set_subset fun w hw => by
  obtain ⟨x, hx, rfl⟩ := (mem_lead_iff hE).1 hw
  refine sub_mem_bounded_aeval.2 ⟨_, (mem_lead_iff hle_121).2 ⟨x, hx, rfl⟩, ?_⟩
  rw [combine_coordinates, combine_coordinates, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => (ker _).2 (vanishes_on_multiples_closure (c := c') (m := N - i) ?_ ?_)
  · rw [← sub_sub_sub_cancel_left _ _ (x i), map_sub]
    exact Submodule.sub_mem _ (h'.1 _ _ (mem_transition_succ (mem_exp_cover_of_bounds.1 (hle_121 hx) i)))
      (h.1 _ _ (mem_transition_succ (mem_exp_cover_of_bounds.1 (hE hx) i)))
  · rw [map_sub]
    exact Submodule.sub_mem _ (h.2 _ _ (transition_denominator_bound c _ _)) (h'.2 _ _ (transition_denominator_bound c' _ _))

include com_108 h in
private theorem eventually_exists_ratio_multiplier (m : ℤ) :
    Fin_101.eta_100 (M := M) (optional_place_transition c.z (m + 1) ⊓ optional_place_transition c'.z m) - Fin_101.eta_100 (M := M) (optional_place_transition c.z (m + 1) ⊓ optional_place_transition c'.z (m + 1)) ≤
      Fin_101.eta_100 (M := M) (optional_place_transition c'.z m ⊓ B) - Fin_101.eta_100 (M := M) (optional_place_transition c'.z (m + 1) ⊓ B) := by
  have anti : optional_place_transition c'.z (m + 1) ≤ optional_place_transition c'.z m := optional_place_transition_antitone _ (by omega)
  have h₁ : optional_place_transition c.z (m + 1) ⊓ optional_place_transition c'.z m ≤ optional_place_transition c.z (m + 1) ⊓ (optional_place_transition c'.z (m + 1) ⊔ optional_place_transition c'.z m ⊓ B) :=
    le_inf inf_le_left (le_of_test_set_subset fun w hw => sub_mem_bounded_aeval.2 ⟨p w, h.1 _ w hw.1,
      mem_inf_iff_2.2 ⟨Submodule.sub_mem _ hw.2 (complexity_bound_mono anti (h.1 _ w hw.1)), com_108 w⟩⟩)
  have h₂ := Con_101.inf_val_sub_le (L := M.Sub Unit) (optional_place_transition c.z (m + 1))
    (le_sup_left : optional_place_transition c'.z (m + 1) ≤ optional_place_transition c'.z (m + 1) ⊔ optional_place_transition c'.z m ⊓ B)
  have h₃ := Fin_101.weight_sup_add_weight_inf (optional_place_transition c'.z (m + 1)) (optional_place_transition c'.z m ⊓ B)
  rw [← inf_assoc, inf_eq_left.2 anti] at h₃
  simp only [Fin_101.val_eq_ratio_multiplier] at h₂
  linarith [Fin_101.ratio_multiplier_mono h₁]

include com_108 h in
private theorem finite_rank_measure_bound : Fin_101.eta_100 (M := M) (exists_group_factorization (fun m => optional_place_transition c.z m ⊓ optional_place_transition c'.z m) n N ⊓ exists_group_factorization (optional_place_transition c.z) n (N + 1)) -
    Fin_101.eta_100 (exists_group_factorization (fun m => optional_place_transition c.z m ⊓ optional_place_transition c'.z m) n (N + 1)) ≤ Fin_101.eta_100 B := by
  let F : ℕ → ℝ := fun i => Fin_101.eta_100 (M := M) (optional_place_transition c'.z (N + 1 - i) ⊓ B)
  have valuation_sub_le_of_successive_bounds : ∑ i : Fin n, (F (i + 1) - F i) ≤ Fin_101.eta_100 B := by
    rw [Fin.sum_univ_eq_sum_range (fun i => F (i + 1) - F i), Finset.sum_range_sub]
    linarith [Fin_101.subspace_measure_nonneg_1 (M := M) (optional_place_transition c'.z (N + 1 - (0 : ℕ)) ⊓ B),
      Fin_101.ratio_multiplier_mono (inf_le_right : optional_place_transition c'.z (N + 1 - n) ⊓ B ≤ B)]
  refine le_trans ?_ valuation_sub_le_of_successive_bounds
  rw [exists_group_factorization, exists_group_factorization, exists_group_factorization, weighted_sum_inf, rank_direct_sum_eq_sum, rank_direct_sum_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have anti : optional_place_transition c.z (N - i + 1) ≤ optional_place_transition c.z (N - i) := optional_place_transition_antitone _ (by omega)
  simp only [F, Nat.cast_succ, add_sub_add_right_eq_sub]
  simp only [add_sub_right_comm]
  rw [inf_right_comm, inf_eq_right.2 anti]
  exact eventually_exists_ratio_multiplier com_108 h _

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M)

include hg com_108 h in
private theorem place_transition_measure_bound (h₀ : (c.R : ℤ) ≤ N) (h₁ : N - n ≤ -c.R) (h₁' : N - n ≤ -c'.R) :
    𝔟.exi_111 - Fin_101.eta_100 (lead c (n + 1) N (valuation_bound_of_derivation_stability 𝔟 (fun m => optional_place_transition c.z m ⊓ optional_place_transition c'.z m) g (n + 1) N)) ≤ Fin_101.eta_100 B := by
  have full := valuation_submodule_succ_rank 𝔟 (fun m => optional_place_transition c.z m ⊓ optional_place_transition c'.z m) hg (N := N) (n := n)
    (by rw [transition_eq_bot_of_lt_index c.int (by omega), bot_inf_eq]) (by rw [transition_eq_top_of_le_neg c.int h₁, transition_eq_top_of_le_neg c'.int h₁', inf_idem])
  have le : exists_group_factorization (fun m => optional_place_transition c.z m ⊓ optional_place_transition c'.z m) (n + 1) (N + 1) ≤
      exists_group_factorization (fun m => optional_place_transition c.z m ⊓ optional_place_transition c'.z m) (n + 1) N ⊓ exists_group_factorization (optional_place_transition c.z) (n + 1) (N + 1) :=
    le_inf (group_factorization_succ_le ((optional_place_transition_antitone _).inf (optional_place_transition_antitone _)) _ _) (factorization_bound_mono_1 fun _ => inf_le_left)
  have exists_eval_growth_lipschitz := Con_101.inf_val_sub_le (L := M.Sub (Fin (n + 1))) (𝔟.exists_glued_residue_data g (n + 1)) le
  rw [lead_measure_eq_sub ((matrix_index_le_uniform_bound _ _).trans (factorization_bound_mono_1 fun _ => inf_le_left)), valuation_bound_of_derivation_stability, inf_assoc]
  simp only [Fin_101.val_eq_ratio_multiplier, valuation_bound_of_derivation_stability] at exists_eval_growth_lipschitz full
  linarith [finite_rank_measure_bound (n := n + 1) (N := N) com_108 h]

include hg ker com_108 h h' in
private theorem action_distance_le_twice_mass : Con_101.rel (𝔟.matrix_action_value g c) (𝔟.matrix_action_value g c') ≤ 2 * Fin_101.eta_100 B := by
  obtain ⟨N, n, h₀, h₀', h₁, h₁'⟩ : ∃ (N : ℤ) (n : ℕ), c.R ≤ N ∧ c'.R ≤ N ∧ N - n ≤ -c.R ∧ N - n ≤ -c'.R :=
    ⟨c.R + c'.R, 2 * (c.R + c'.R), by omega⟩
  set E := valuation_bound_of_derivation_stability 𝔟 (fun m => optional_place_transition c.z m ⊓ optional_place_transition c'.z m) g (n + 1) N
  have hE : E ≤ valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g (n + 1) N := inf_le_inf_left _ (factorization_bound_mono_1 fun _ => inf_le_left)
  have hle_121 : E ≤ valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c'.z) g (n + 1) N := inf_le_inf_left _ (factorization_bound_mono_1 fun _ => inf_le_right)
  have hS : lead c (n + 1) N E ≤ exists_nearby_value_with_bounded_finset 𝔟 g c := (variable_condition_monotone hE).trans (lead_eq_zero_locus_estimate 𝔟 hg h₀ (by omega)).le
  have hS' : lead c (n + 1) N E ≤ exists_nearby_value_with_bounded_finset 𝔟 g c' ⊔ B :=
    (lead_le_sup ker h h' (hE.trans (matrix_index_le_uniform_bound _ _)) (hle_121.trans (matrix_index_le_uniform_bound _ _))).trans
      (sup_le_sup_right ((variable_condition_monotone hle_121).trans (lead_eq_zero_locus_estimate 𝔟 hg h₀' (by omega)).le) _)
  have first : Con_101.rel (𝔟.matrix_action_value g c) ((swap c).submodule_value_eq_limit Unit (lead c (n + 1) N E)) ≤ Fin_101.eta_100 B := by
    rw [Con_101.rel, swap_submodule_value, inf_eq_right.2 ((swap c).monotone_submodule_value _ hS), Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier,
      CoreHypotheses.limit_submodule_measure_eq, CoreHypotheses.limit_submodule_measure_eq, zero_locus_rank_eq 𝔟 hg]
    exact place_transition_measure_bound com_108 h hg 𝔟 h₀ h₁ h₁'
  have second : Con_101.rel ((swap c).submodule_value_eq_limit Unit (lead c (n + 1) N E)) (𝔟.matrix_action_value g c') ≤ Fin_101.eta_100 B := by
    refine (Con_101.rel_monotone_left (((swap c).monotone_submodule_value _ hS').trans
      (submodule_value_mono ker com_108 h.swap h'.swap le_sup_right)) _).trans ?_
    rw [Con_101.rel, swap_submodule_value, inf_eq_right.2 ((swap c').monotone_submodule_value _ le_sup_left), Fin_101.val_eq_ratio_multiplier,
      Fin_101.val_eq_ratio_multiplier, CoreHypotheses.limit_submodule_measure_eq, CoreHypotheses.limit_submodule_measure_eq]
    linarith [Fin_101.weight_sup_add_weight_inf (exists_nearby_value_with_bounded_finset 𝔟 g c') B, Fin_101.subspace_measure_nonneg_1 (M := M) (exists_nearby_value_with_bounded_finset 𝔟 g c' ⊓ B)]
  linarith [Con_101.rel_triangle_1 (𝔟.matrix_action_value g c) ((swap c).submodule_value_eq_limit Unit (lead c (n + 1) N E)) (𝔟.matrix_action_value g c')]
end Projection

theorem filtration_eq_of_compl_steps {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M) (c c' : CoreHypotheses M)
    {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a], S = (S ⊓ A) ⊔ (S ⊓ B))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    Con_101.is_term_conditional_prod (𝔟.matrix_action_value g c) (𝔟.matrix_action_value g c') ≤ 4 * Fin_101.eta_100 B := by
  have compl : IsCompl A.bounded_aeval_of_common_denominator B.bounded_aeval_of_common_denominator :=
    ⟨Submodule.disjoint_def.2 fun w ha hb => mem_bot_iff_eq_zero_1.1 (complexity_bound_mono hAB.inf_eq_bot.le (mem_inf_iff_2.2 ⟨ha, hb⟩)),
      codisjoint_iff_le_sup.2 fun w _ => Submodule.mem_sup.2 (exists_add_bounded_eval.1 (complexity_bound_mono hAB.sup_eq_top.ge trivial))⟩
  let p := A.bounded_aeval_of_common_denominator.projection B.bounded_aeval_of_common_denominator compl
  have ker : ∀ w, w ∈ B.bounded_aeval_of_common_denominator ↔ p w = 0 := fun w => (Submodule.projection_apply_eq_zero_iff compl).symm
  have com_108 : ∀ w, w - p w ∈ B.bounded_aeval_of_common_denominator := Submodule.sub_projection_mem compl
  have carry : ∀ {S S' : M.Sub Unit}, S = (S ⊓ A) ⊔ (S ⊓ B) → S ⊓ A = S' ⊓ A → ∀ w ∈ S.bounded_aeval_of_common_denominator, p w ∈ S'.bounded_aeval_of_common_denominator := by
    intro S S' split e w hw
    rw [split] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_bounded_eval.1 hw
    rw [map_add, (ker b).1 hb.2, add_zero, Submodule.projection_apply_left compl ⟨a, ha.2⟩]
    exact (complexity_bound_mono e.le ha).1
  have h₁ : FinitePrefixPermutation p c c' :=
    ⟨fun m => carry (hs m _ (by simp [optional_place_transition])) (he m).1, fun m => carry (hs m _ (by simp [optional_place_transition])) (he m).2⟩
  have h₂ : FinitePrefixPermutation p c' c :=
    ⟨fun m => carry (hs m _ (by simp [optional_place_transition])) (he m).1.symm, fun m => carry (hs m _ (by simp [optional_place_transition])) (he m).2.symm⟩
  have h₃ : FinitePrefixPermutation p c c := ⟨fun m => carry (hs m _ (by simp [optional_place_transition])) rfl, fun m => carry (hs m _ (by simp [optional_place_transition])) rfl⟩
  have h₄ : FinitePrefixPermutation p c' c' := ⟨fun m => carry (hs m _ (by simp [optional_place_transition])) rfl, fun m => carry (hs m _ (by simp [optional_place_transition])) rfl⟩
  rw [Con_101.derivation_correction_formula]
  linarith [action_distance_le_twice_mass ker com_108 h₁ h₄ hg 𝔟, action_distance_le_twice_mass ker com_108 h₂ h₃ hg 𝔟]

end weighted_atlas_transform.PolynomialMatrixIntegration
end Ari_102
