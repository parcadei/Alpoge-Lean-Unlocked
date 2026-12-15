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

theorem FinitePrefixPermutation.swap {p : M.W →ₗ[K] M.W} {c c' : CoreHypotheses M} (h : FinitePrefixPermutation p c c') : FinitePrefixPermutation p (swap c) (swap c') :=
    ⟨h.2, h.1⟩

private theorem rank_sub_inf {ι : Type} [Fintype ι] {U X Y : M.Sub ι} (h : U ≤ X ⊔ Y) :
    Fin_101.eta_100 U - Fin_101.eta_100 (U ⊓ X) ≤ Fin_101.eta_100 Y - Fin_101.eta_100 (X ⊓ Y) := by
  have := Fin_101.weight_sup_add_weight_inf U X; have := Fin_101.weight_sup_add_weight_inf X Y
  have := Fin_101.subspace_measure_strict_mono.monotone (sup_le h (le_sup_left : X ≤ X ⊔ Y))
  linarith

private theorem rank_sub_eq {ι : Type} [Fintype ι] (J : M.Sub ι) {X Y : M.Sub ι} (h : Y ≤ X) :
    Fin_101.eta_100 (J ⊓ X) - Fin_101.eta_100 (J ⊓ Y) ≤ Fin_101.eta_100 X - Fin_101.eta_100 Y := by
  have := rank_sub_inf (U := J ⊓ X) (X := Y) (Y := X) (inf_le_right.trans le_sup_right)
  rwa [inf_assoc, inf_eq_right.2 h, inf_eq_left.2 h] at this

section Projection
variable {p : M.W →ₗ[K] M.W} {B : M.Sub Unit} (ker : ∀ w, w ∈ B.bounded_aeval_of_common_denominator ↔ p w = 0) (com_108 : ∀ w, w - p w ∈ B.bounded_aeval_of_common_denominator)
  {c c' : CoreHypotheses M} (h : FinitePrefixPermutation p c c') (h' : FinitePrefixPermutation p c' c')

include h in
private theorem map_frame_matrix_mul (m : ℤ) (w : M.W) : p (thi_100 c m w) = thi_100 c' m (p w) := by
  have hc : ∀ l, thi_100 c' l (p (thi_100 c l w)) = p (thi_100 c l w) := fun l =>
    frame_matrix_fixes_intersection (h.1 l _ (lie_action_mem c l w)) (h.2 (-l) _ (transition_denominator_bound c l w))
  conv_rhs => rw [← sum_fiber_measures_eq_one c w]
  simp only [map_sum]
  rw [Finset.sum_eq_single m (fun l _ hl => by rw [← hc l, frame_action_comp_eq_zero_of_ne c' hl.symm]) fun hm => ?_]
  · exact (hc m).symm
  · simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with hm | hm <;> simp [frame_matrix_mul_eq_zero_below_range, frame_eq_zero_of_lt, hm]

include ker com_108 h h' in
private theorem submodule_value_mono {V : M.Sub Unit} (hV : B ≤ V) : c.submodule_value_eq_limit Unit V ≤ c'.submodule_value_eq_limit Unit V := by
  have hB : B ≤ c'.submodule_value_eq_limit Unit V := le_of_test_set_subset fun b hb => by
    rw [← sum_fiber_measures_eq_one c' b]
    refine Submodule.sum_mem _ fun m _ => ?_
    have h_le_1496 : thi_100 c' m b ∈ B.bounded_aeval_of_common_denominator := (ker _).2 (by rw [map_frame_matrix_mul h', (ker b).1 hb, map_zero])
    simpa only [frame_projection_idempotent] using matrix_mul_mem_bounded_submodule (complexity_bound_mono hV h_le_1496) (lie_action_mem c' m b)
  have coordinate_condition_comp : ∀ a ∈ V.bounded_aeval_of_common_denominator, p a ∈ V.bounded_aeval_of_common_denominator := fun a ha => by simpa using sub_mem ha (complexity_bound_mono hV (com_108 a))
  rw [submodule_value_eq_sup_layers c V]
  refine iSup_le fun m => le_of_test_set_subset fun w hw => ?_
  obtain ⟨hw1, exists_norm_reduction⟩ := mem_inf_iff_2.1 hw
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_bounded_eval.1 hw1
  obtain ⟨h_subset_92, ham⟩ := mem_inf_iff_2.1 ha
  have h_lt_729 : a + b ∈ (optional_place_transition c.z m).bounded_aeval_of_common_denominator := add_mem ham (complexity_bound_mono (optional_place_transition_antitone c.z (by omega)) hb)
  have e : a + b = thi_100 c m a := by
    rw [← frame_matrix_fixes_intersection h_lt_729 exists_norm_reduction, map_add, (denominator_membership_via_vanishing.1 hb) m (by omega), add_zero]
  rw [e, ← sub_add_cancel (thi_100 c m a) (p (thi_100 c m a))]
  refine add_mem (complexity_bound_mono hB (com_108 _)) ?_
  rw [map_frame_matrix_mul h]
  exact matrix_mul_mem_bounded_submodule (coordinate_condition_comp a h_subset_92) (h.1 m a ham)

variable {n : ℕ} {N : ℤ}

include ker h h' in
private theorem lead_le_sup {E : M.Sub (Fin n)} (hE : E ≤ exists_group_factorization (optional_place_transition c.z) n N) (hle_121 : E ≤ exists_group_factorization (optional_place_transition c'.z) n N) :
    lead c n N E ≤ lead c' n N E ⊔ B := le_of_test_set_subset fun w hw => by
  obtain ⟨x, hx, rfl⟩ := (mem_lead_iff hE).1 hw
  refine sub_mem_bounded_aeval.2 ⟨combine_coordinates c' n N x, (mem_lead_iff hle_121).2 ⟨x, hx, rfl⟩, ?_⟩
  rw [combine_coordinates, combine_coordinates, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun i _ => (ker _).2 (by rw [map_sub, map_frame_matrix_mul h, map_frame_matrix_mul h', sub_self])

include com_108 h in
private theorem eventually_exists_ratio_multiplier (m : ℤ) :
    Fin_101.eta_100 (M := M) (optional_place_transition c.z (m + 1) ⊓ optional_place_transition c'.z m) - Fin_101.eta_100 (M := M) (optional_place_transition c.z (m + 1) ⊓ optional_place_transition c'.z (m + 1)) ≤
      Fin_101.eta_100 (M := M) (optional_place_transition c'.z m ⊓ B) - Fin_101.eta_100 (M := M) (optional_place_transition c'.z (m + 1) ⊓ B) := by
  have hs : optional_place_transition c'.z (m + 1) ≤ optional_place_transition c'.z m := optional_place_transition_antitone c'.z (by omega)
  have := rank_sub_inf (U := optional_place_transition c.z (m + 1) ⊓ optional_place_transition c'.z m) (X := optional_place_transition c'.z (m + 1)) (Y := optional_place_transition c'.z m ⊓ B)
    (le_of_test_set_subset fun w hw => sub_mem_bounded_aeval.2 ⟨p w, h.1 (m + 1) w (mem_inf_iff_2.1 hw).1,
      mem_inf_iff_2.2 ⟨sub_mem (mem_inf_iff_2.1 hw).2
        (complexity_bound_mono hs (h.1 (m + 1) w (mem_inf_iff_2.1 hw).1)), com_108 w⟩⟩)
  rwa [inf_assoc, inf_eq_right.2 hs, ← inf_assoc, inf_eq_left.2 hs] at this

include com_108 h in
private theorem finite_rank_measure_bound : Fin_101.eta_100 (M := M) (exists_group_factorization (fun m => optional_place_transition c.z m ⊓ optional_place_transition c'.z m) n N ⊓ exists_group_factorization (optional_place_transition c.z) n (N + 1)) -
    Fin_101.eta_100 (exists_group_factorization (fun m => optional_place_transition c.z m ⊓ optional_place_transition c'.z m) n (N + 1)) ≤ Fin_101.eta_100 B := by
  let f : ℕ → ℝ := fun i => Fin_101.eta_100 (M := M) (optional_place_transition c'.z (N + 1 - i) ⊓ B)
  have key : ∀ i : ℕ, Fin_101.eta_100 (M := M) (optional_place_transition c.z (N - i) ⊓ optional_place_transition c'.z (N - i) ⊓ optional_place_transition c.z (N + 1 - i)) -
      Fin_101.eta_100 (M := M) (optional_place_transition c.z (N + 1 - i) ⊓ optional_place_transition c'.z (N + 1 - i)) ≤ f (i + 1) - f i := fun i => by
    have e : N + 1 - (i : ℤ) = N - i + 1 := by ring
    have e' : N + 1 - ((i + 1 : ℕ) : ℤ) = N - i := by push_cast; ring
    simp only [f, e, e', inf_right_comm _ (optional_place_transition c'.z _),
      inf_eq_right.2 (optional_place_transition_antitone c.z (by omega : N - i ≤ N - i + 1))]
    linarith [eventually_exists_ratio_multiplier com_108 h (N - i)]
  simp only [exists_group_factorization, weighted_sum_inf, rank_direct_sum_eq_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i : Fin n, (f (i + 1) - f i) := Finset.sum_le_sum fun i _ => key i
    _ = f n - f 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i), Finset.sum_range_sub]
    _ ≤ Fin_101.eta_100 B :=
      (sub_le_self _ ENNReal.toReal_nonneg).trans (Fin_101.subspace_measure_strict_mono.monotone inf_le_right)

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M)

include hg com_108 h in
private theorem place_transition_measure_bound (h₀ : (c.R : ℤ) ≤ N) (h₁ : N - n ≤ -c.R) (h₁' : N - n ≤ -c'.R) :
    𝔟.exi_111 - Fin_101.eta_100 (lead c (n + 1) N (valuation_bound_of_derivation_stability 𝔟 (fun m => optional_place_transition c.z m ⊓ optional_place_transition c'.z m) g (n + 1) N)) ≤ Fin_101.eta_100 B := by
  have hΓ : Antitone fun m => optional_place_transition c.z m ⊓ optional_place_transition c'.z m := fun a b hab =>
    inf_le_inf (optional_place_transition_antitone _ hab) (optional_place_transition_antitone _ hab)
  have hS : valuation_bound_of_derivation_stability 𝔟 (fun m => optional_place_transition c.z m ⊓ optional_place_transition c'.z m) g (n + 1) N ≤ exists_group_factorization (optional_place_transition c.z) (n + 1) N :=
    (matrix_index_le_uniform_bound 𝔟 _).trans (factorization_bound_mono_1 fun _ => inf_le_left)
  have e := valuation_submodule_succ_rank 𝔟 (fun m => optional_place_transition c.z m ⊓ optional_place_transition c'.z m) hg (n := n) (N := N)
    (by simp only [transition_eq_bot_of_lt_index c.int (by omega : (c.R : ℤ) < N + 1), bot_inf_eq])
    (by simp only [transition_eq_top_of_le_neg c.int h₁, transition_eq_top_of_le_neg c'.int h₁', inf_top_eq])
  have := rank_sub_eq (𝔟.exists_glued_residue_data g (n + 1))
    (le_inf (group_factorization_succ_le hΓ (n + 1) N) (factorization_bound_mono_1 (s' := optional_place_transition c.z) fun _ => inf_le_left))
  have := finite_rank_measure_bound com_108 h (n := n + 1) (N := N)
  rw [lead_measure_eq_sub hS]
  simp only [valuation_bound_of_derivation_stability, inf_assoc] at e this ⊢
  linarith

include hg ker com_108 h h' in
private theorem action_distance_le_twice_mass : Con_101.rel (𝔟.matrix_action_value g c) (𝔟.matrix_action_value g c') ≤ 2 * Fin_101.eta_100 B := by
  obtain ⟨R, hR, hR'⟩ : ∃ R : ℕ, c.R ≤ R ∧ c'.R ≤ R := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hlg := place_transition_measure_bound com_108 h hg 𝔟 (n := 2 * R) (N := R) (by omega) (by omega) (by omega)
  rw [← zero_locus_rank_eq 𝔟 hg c] at hlg
  set E := valuation_bound_of_derivation_stability 𝔟 (fun m => optional_place_transition c.z m ⊓ optional_place_transition c'.z m) g (2 * R + 1) R
  have hE : E ≤ exists_group_factorization (optional_place_transition c.z) (2 * R + 1) R :=
    (matrix_index_le_uniform_bound 𝔟 _).trans (factorization_bound_mono_1 fun _ => inf_le_left)
  have hle_121 : E ≤ exists_group_factorization (optional_place_transition c'.z) (2 * R + 1) R :=
    (matrix_index_le_uniform_bound 𝔟 _).trans (factorization_bound_mono_1 fun _ => inf_le_right)
  have hG : lead c (2 * R + 1) R E ≤ exists_nearby_value_with_bounded_finset 𝔟 g c := by
    rw [← lead_eq_zero_locus_estimate (c := c) (n := 2 * R + 1) (N := R) 𝔟 hg (by omega) (by omega)]
    exact variable_condition_monotone (inf_le_inf_left _ (factorization_bound_mono_1 fun _ => inf_le_left))
  have hG' : lead c' (2 * R + 1) R E ≤ exists_nearby_value_with_bounded_finset 𝔟 g c' := by
    rw [← lead_eq_zero_locus_estimate (c := c') (n := 2 * R + 1) (N := R) 𝔟 hg (by omega) (by omega)]
    exact variable_condition_monotone (inf_le_inf_left _ (factorization_bound_mono_1 fun _ => inf_le_right))
  replace hG' := (lead_le_sup ker h h' hE hle_121).trans (sup_le_sup_right hG' B)
  rw [swap_submodule_value, swap_submodule_value]
  have hY := ((swap c).monotone_submodule_value Unit hG').trans
    (submodule_value_mono ker com_108 h.swap h'.swap le_sup_right)
  have h1 := rank_sub_eq ((swap c).submodule_value_eq_limit Unit (exists_nearby_value_with_bounded_finset 𝔟 g c)) ((swap c').monotone_submodule_value Unit
    (le_sup_left : exists_nearby_value_with_bounded_finset 𝔟 g c' ≤ exists_nearby_value_with_bounded_finset 𝔟 g c' ⊔ B))
  have h2 := Fin_101.subspace_measure_strict_mono.monotone (le_inf ((swap c).monotone_submodule_value Unit hG) hY)
  have h3 := Fin_101.weight_sup_add_weight_inf (exists_nearby_value_with_bounded_finset 𝔟 g c') B
  have h4 : 0 ≤ Fin_101.eta_100 (exists_nearby_value_with_bounded_finset 𝔟 g c' ⊓ B) := ENNReal.toReal_nonneg
  simp only [CoreHypotheses.limit_submodule_measure_eq] at h1 h2
  rw [Con_101.rel, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier, CoreHypotheses.limit_submodule_measure_eq]
  linarith

end Projection

theorem filtration_eq_of_compl_steps {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M) (c c' : CoreHypotheses M)
    {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a], S = (S ⊓ A) ⊔ (S ⊓ B))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    Con_101.is_term_conditional_prod (𝔟.matrix_action_value g c) (𝔟.matrix_action_value g c') ≤ 4 * Fin_101.eta_100 B := by
  obtain ⟨p, h_mem_2162, ker, com_108⟩ : ∃ p : M.W →ₗ[K] M.W, (∀ a ∈ A.bounded_aeval_of_common_denominator, p a = a) ∧
      (∀ w, w ∈ B.bounded_aeval_of_common_denominator ↔ p w = 0) ∧ ∀ w, w - p w ∈ B.bounded_aeval_of_common_denominator := by
    have hc : IsCompl A.1 B.1 := ⟨disjoint_iff.2 (congrArg Subtype.val hAB.inf_eq_bot),
      codisjoint_iff.2 (congrArg Subtype.val hAB.sup_eq_top)⟩
    refine ⟨LinearMap.proj () ∘ₗ A.1.projection B.1 hc ∘ₗ LinearMap.pi fun _ => LinearMap.id,
      fun a ha => congrFun (A.1.projection_apply_of_mem_left hc (x := fun _ => a) ha) (),
      fun w => ?_,
      fun w => mem_iff_eval_unit_mem.1 (A.1.sub_projection_mem hc (fun _ => w))⟩
    refine (A.1.projection_apply_eq_zero_iff hc (x := fun _ => w)).symm.trans
      ⟨fun h0 => ?_, fun h0 => ?_⟩
    · exact congrFun h0 ()
    · exact funext fun _ => h0
  have key : ∀ (a : ℝ), ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a],
      ∀ S' : M.Sub Unit, S ⊓ A ≤ S' → ∀ w ∈ S.bounded_aeval_of_common_denominator, p w ∈ S'.bounded_aeval_of_common_denominator := by
    intro a S hS S' hS' w hw
    rw [hs a S hS] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_bounded_eval.1 hw
    rw [map_add, (ker b).1 (mem_inf_iff_2.1 hb).2, add_zero, h_mem_2162 a (mem_inf_iff_2.1 ha).2]
    exact complexity_bound_mono hS' ha
  have h1 := action_distance_le_twice_mass ker com_108
    ⟨fun m => key m _ (by simp [optional_place_transition]) _ ((he m).1.le.trans inf_le_left),
      fun m => key m _ (by simp [optional_place_transition]) _ ((he m).2.le.trans inf_le_left)⟩
    ⟨fun m => key m _ (by simp [optional_place_transition]) _ inf_le_left,
      fun m => key m _ (by simp [optional_place_transition]) _ inf_le_left⟩ hg 𝔟
  have h2 := action_distance_le_twice_mass ker com_108
    ⟨fun m => key m _ (by simp [optional_place_transition]) _ ((he m).1.ge.trans inf_le_left),
      fun m => key m _ (by simp [optional_place_transition]) _ ((he m).2.ge.trans inf_le_left)⟩
    ⟨fun m => key m _ (by simp [optional_place_transition]) _ inf_le_left,
      fun m => key m _ (by simp [optional_place_transition]) _ inf_le_left⟩ hg 𝔟
  have hm := Fin_101.weight_sup_add_weight_inf (𝔟.matrix_action_value g c) (𝔟.matrix_action_value g c')
  rw [Con_101.rel, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier] at h1 h2
  rw [inf_comm] at h2
  rw [Con_101.is_term_conditional_prod, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier]
  linarith

end weighted_atlas_transform.PolynomialMatrixIntegration
end Ari_102
