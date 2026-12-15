module
public import P.SquareCornerBounds_M57330
import P.ValLeVal_M50206

@[expose] public section

open Filter Topology
noncomputable section
namespace Ari_102
namespace weighted_atlas_transform
namespace AsymptoticScales
open Con_101
variable {K : Type} [Field K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}
private theorem one_point_factor_ne_zero (s : OnePoint K) : field_range_le_of_ratios_generate s ≠ 0 := by
  induction s using OnePoint.rec <;> simp [field_range_le_of_ratios_generate]

theorem pull_at_succ (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) : (𝔟.pull Λ).at Λ (f + 1) = 𝔟.at Λ f := by
  funext s
  simp only [SaturatedSiegelFamilyData.at]
  rw [𝔟.period_pair_map_eq Λ _ (one_point_factor_ne_zero _)]
  congr 1
  induction s using OnePoint.rec <;>
    simp [field_range_le_of_ratios_generate, ThresholdIndexedPath.coordinate_derivative_of_simple_root, -Function.iterate_succ, Function.iterate_succ_apply']

private theorem square_corner_pull {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedSiegelFamilyData M} {ε : ℝ} (h : SquareCornerBounds Λ x f 𝔟 ε) :
    SquareCornerBounds Λ x (f + 1) (𝔟.pull Λ) ε :=
  ⟨(𝔟.pull_invariants_and_degree Λ).2.1.2 h.1, fun s => by rw [pull_at_succ]; exact h.2 s⟩

theorem exists_square_corner_bounds_mono {x : OnePoint K → M.Sub Unit} {f g : ℕ} {𝔟 : SaturatedSiegelFamilyData M} {ε : ℝ} (h : SquareCornerBounds Λ x f 𝔟 ε)
    (hfg : f ≤ g) : ∃ 𝔠, SquareCornerBounds Λ x g 𝔠 ε := by
  induction g, hfg using Nat.le_induction with
  | base => exact ⟨𝔟, h⟩
  | succ g _ ih => obtain ⟨𝔠, h_arg_218⟩ := ih; exact ⟨_, square_corner_pull h_arg_218⟩

theorem exists_common_corner_approximation (x y : IterateGrowthBounds Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ f 𝔞 𝔟, SquareCornerBounds Λ x.1 f 𝔞 ε ∧ SquareCornerBounds Λ y.1 f 𝔟 ε := by
  obtain ⟨⟨f, 𝔞, ha⟩, ⟨g, 𝔟, hb⟩⟩ := And.intro (x.2 ε hε) (y.2 ε hε)
  obtain ⟨⟨h_arg_5467, ha'⟩, ⟨h_loc_9128, hb'⟩⟩ :=
    And.intro (exists_square_corner_bounds_mono ha (le_max_left f g)) (exists_square_corner_bounds_mono hb (le_max_right f g))
  exact ⟨_, h_arg_5467, h_loc_9128, ha', hb'⟩

theorem model_value_at_point (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) (s : OnePoint K) : val (𝔟.at Λ f s) = 𝔟.exi_111 := 𝔟.fiber_rank_eq (one_point_factor_ne_zero _)
theorem eval_aeval_eq (x : IterateGrowthBounds Λ M) (s : OnePoint K) : val (x.1 s) = x.exi_111 := by
  show val (x.1 s) = val (x.1 OnePoint.infty)
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨f, 𝔟, h⟩ := x.2 (ε / 2) (half_pos hε)
  have h1 := abs_le.1 ((abs_val_sub_le_controlled_product (x.1 s) _).trans (h.2 s))
  have h2 := abs_le.1 ((abs_val_sub_le_controlled_product (x.1 OnePoint.infty) _).trans (h.2 OnePoint.infty))
  rw [model_value_at_point] at h1 h2
  exact (Real.dist_eq _ _).le.trans (abs_le.2 ⟨by linarith, by linarith⟩)

theorem measure_approximation_of_uniform_bound {g : OnePoint K → M.Sub Unit} (h : ∀ ε > 0, ∃ c : IterateGrowthBounds Λ M, ∀ s, is_term_conditional_prod (g s) (c.1 s) ≤ ε) :
    projective_family_condition_1 Λ g := by
  intro ε hε
  obtain ⟨c, hc⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨f, 𝔟, h_loc_701⟩ := c.2 (ε / 2) (half_pos hε)
  exact ⟨f, 𝔟, h_loc_701.1, fun s => (symm_rel_triangle _ (c.1 s) _).trans (by linarith [hc s, h_loc_701.2 s])⟩
theorem exists_controlled_product_sequence (c : ℕ → IterateGrowthBounds Λ M) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ m n s, is_term_conditional_prod ((c m).1 s) ((c n).1 s) ≤ δ m + δ n) :
    ∃ b : IterateGrowthBounds Λ M, ∀ n s, is_term_conditional_prod (b.1 s) ((c n).1 s) ≤ δ n := by
  have hC : ∀ ε > 0, ∃ k, ∀ n ≥ k, δ n < ε / 2 := fun ε hε =>
    eventually_atTop.1 (hδ.eventually (gt_mem_nhds (half_pos hε)))
  choose b hb using fun s => exists_ultralimit_functional (fun n => (c n).1 s) fun ε hε => by
    obtain ⟨k, hk⟩ := hC ε hε
    exact ⟨k, fun m hm n hn => (h m n s).trans_lt (by linarith [hk m hm, hk n hn])⟩
  have key : ∀ n s, is_term_conditional_prod (b s) ((c n).1 s) ≤ δ n := fun n s => by
    have := ge_of_tendsto' ((hb s).add (hδ.add_const (δ n))) fun m =>
      (symm_rel_triangle (b s) ((c m).1 s) ((c n).1 s)).trans (by rw [controlled_product_with_indicator_comm (b s)]; exact add_le_add le_rfl (h m n s))
    simpa using this
  refine ⟨⟨b, measure_approximation_of_uniform_bound fun ε hε => ?_⟩, key⟩
  obtain ⟨k, hk⟩ := hC ε hε
  exact ⟨c k, fun s => (key k s).trans (by linarith [hk k le_rfl])⟩

theorem lattice_inf_bound {L : Type*} [Lattice L] [Con_101 L] (a b a' b' : L) :
    is_term_conditional_prod (a ⊓ a') (b ⊓ b') ≤ is_term_conditional_prod a b + is_term_conditional_prod a' b' := by
  linarith [indicator_product_subadditivity a b a' b', controlled_product_nonneg_1 (a ⊔ a') (b ⊔ b')]
theorem controlled_product_bound {L : Type*} [Lattice L] [Con_101 L] (a b a' b' : L) :
    is_term_conditional_prod (a ⊔ a') (b ⊔ b') ≤ is_term_conditional_prod a b + is_term_conditional_prod a' b' := by
  linarith [indicator_product_subadditivity a b a' b', controlled_product_nonneg_1 (a ⊓ a') (b ⊓ b')]

theorem tendsto_unit_mul_specialization_punctured (f : ℕ) : Tendsto (Λ.coordinate_derivative_of_simple_root f) cofinite cofinite :=
  Function.Injective.tendsto_cofinite (Option.map_injective (Λ.φ.symm.injective.iterate f))

variable [Infinite K]

theorem tendsto_val_inf {𝔞 𝔟 : SaturatedSiegelFamilyData M} (ha : 𝔞.polynomial_measure_principle) (hb : 𝔟.polynomial_measure_principle) (f : ℕ) :
    Tendsto (fun s => val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 (𝔞.log_quadratic_bound 𝔟).exi_111) :=
  (SaturatedSiegelFamilyData.tendsto_inf_1 ha hb).comp (tendsto_unit_mul_specialization_punctured f)

theorem val_inf_lower_bound_of_cofinite (x y : IterateGrowthBounds Λ M) {c : ℝ} (h : ∀ᶠ s in cofinite, c ≤ val (x.1 s ⊓ y.1 s))
    (s : OnePoint K) : c ≤ val (x.1 s ⊓ y.1 s) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := exists_common_corner_approximation x y (show 0 < ε / 4 by positivity)
  have mab_100 : ∀ t, |val (x.1 t ⊓ y.1 t) - val (𝔞.at Λ f t ⊓ 𝔟.at Λ f t)| ≤ ε / 2 := fun t =>
    (abs_val_sub_le_controlled_product _ _).trans ((lattice_inf_bound _ _ _ _).trans (by linarith [ha.2 t, hb.2 t]))
  have hrk : c - ε / 2 ≤ (𝔞.log_quadratic_bound 𝔟).exi_111 := ge_of_tendsto (tendsto_val_inf (Λ := Λ) ha.1 hb.1 f)
    (h.mono fun t ht => by linarith [(abs_le.1 (mab_100 t)).2])
  have hs : (𝔞.log_quadratic_bound 𝔟).exi_111 ≤ val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) := SaturatedSiegelFamilyData.paired_model_measure_bound 𝔞 𝔟 (one_point_factor_ne_zero _)
  linarith [(abs_le.1 (mab_100 s)).1]

theorem relation_le_of_cofinite (x y : IterateGrowthBounds Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, rel (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : rel (x.1 s) (y.1 s) ≤ ε := by
  have key : ∀ t, rel (x.1 t) (y.1 t) = x.exi_111 - val (x.1 t ⊓ y.1 t) := fun t => by rw [Con_101.rel, eval_aeval_eq]
  have := val_inf_lower_bound_of_cofinite x y (c := x.exi_111 - ε) (h.mono fun t ht => by linarith [key t]) s
  linarith [key s]

theorem controlled_product_le_of_cofinite (x y : IterateGrowthBounds Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, is_term_conditional_prod (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : is_term_conditional_prod (x.1 s) (y.1 s) ≤ ε := by
  have key : ∀ t, is_term_conditional_prod (x.1 t) (y.1 t) = x.exi_111 + y.exi_111 - 2 * val (x.1 t ⊓ y.1 t) := fun t => by
    rw [distance_eq_val_sub_meet, eval_aeval_eq, eval_aeval_eq]
  have := val_inf_lower_bound_of_cofinite x y (c := (x.exi_111 + y.exi_111 - ε) / 2) (h.mono fun t ht => by linarith [key t]) s
  linarith [key s]

theorem le_of_cofinite_error {x y : IterateGrowthBounds Λ M} {δ : OnePoint K → ℝ} (hδ : Tendsto δ cofinite (𝓝 0))
    (h : ∀ s, rel (x.1 s) (y.1 s) ≤ δ s) : x ≤ y := fun s =>
  le_of_rel_nonpos (le_of_forall_gt_imp_ge_of_dense fun _ hε =>
    relation_le_of_cofinite x y ((hδ.eventually (eventually_le_nhds hε)).mono fun t ht => (h t).trans ht) s)

theorem exists_generic_evaluation {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : IterateGrowthBounds Λ M, ∀ᶠ s in cofinite, is_term_conditional_prod (c.1 s) (g s) ≤ ε) :
    ∃ c : IterateGrowthBounds Λ M, Tendsto (fun s => is_term_conditional_prod (c.1 s) (g s)) cofinite (𝓝 0) := by
  choose c hc using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨b, hb⟩ := exists_controlled_product_sequence c tendsto_one_div_add_atTop_nhds_zero_nat fun m n s => by
    show _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)
    exact controlled_product_le_of_cofinite _ _ (((hc m).and (hc n)).mono fun t ht =>
      (symm_rel_triangle _ (g t) _).trans (by rw [controlled_product_with_indicator_comm (g t)]; linarith [ht.1, ht.2])) s
  refine ⟨b, tendsto_order.2 ⟨fun a ha => .of_forall fun s => ha.trans_le (controlled_product_nonneg_1 _ _), fun a ha => ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos ha)
  exact (hc n).mono fun s hs => by
    have h1 : is_term_conditional_prod (b.1 s) ((c n).1 s) ≤ 1 / ((n : ℝ) + 1) := hb n s
    linarith [symm_rel_triangle (b.1 s) ((c n).1 s) (g s)]

end AsymptoticScales
end weighted_atlas_transform
end Ari_102
