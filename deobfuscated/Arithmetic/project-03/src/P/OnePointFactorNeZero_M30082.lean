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

theorem pull_at_succ (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) : (𝔟.pull Λ).at Λ (f + 1) = 𝔟.at Λ f := funext fun s => by
  rw [SaturatedSiegelFamilyData.at, SaturatedSiegelFamilyData.at, SaturatedSiegelFamilyData.period_pair_map_eq _ _ _ (one_point_factor_ne_zero _), ← ThresholdIndexedPath.frobenius_projective_coordinates, ThresholdIndexedPath.specialization_succ_compatibility]

theorem exists_square_corner_bounds_mono {x : OnePoint K → M.Sub Unit} {f g : ℕ} {𝔟 : SaturatedSiegelFamilyData M} {ε : ℝ} (h : SquareCornerBounds Λ x f 𝔟 ε)
    (hfg : f ≤ g) : ∃ 𝔠, SquareCornerBounds Λ x g 𝔠 ε := by
  induction hfg with
  | refl => exact ⟨𝔟, h⟩
  | step _ ih =>
    obtain ⟨𝔠, hc⟩ := ih
    exact ⟨𝔠.pull Λ, (𝔠.pull_invariants_and_degree Λ).2.1.2 hc.1, fun s => (pull_at_succ 𝔠 _).symm ▸ hc.2 s⟩

theorem exists_common_corner_approximation (x y : IterateGrowthBounds Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ f 𝔞 𝔟, SquareCornerBounds Λ x.1 f 𝔞 ε ∧ SquareCornerBounds Λ y.1 f 𝔟 ε := by
  obtain ⟨f, 𝔞, ha⟩ := x.2 ε hε
  obtain ⟨g, 𝔟, hb⟩ := y.2 ε hε
  obtain ⟨h_arg_5467, ha'⟩ := exists_square_corner_bounds_mono ha (le_max_left f g)
  obtain ⟨h_loc_9128, hb'⟩ := exists_square_corner_bounds_mono hb (le_max_right f g)
  exact ⟨_, h_arg_5467, h_loc_9128, ha', hb'⟩

theorem model_value_at_point (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) (s : OnePoint K) : val (𝔟.at Λ f s) = 𝔟.exi_111 := 𝔟.fiber_rank_eq (one_point_factor_ne_zero _)

theorem eval_aeval_eq (x : IterateGrowthBounds Λ M) (s : OnePoint K) : val (x.1 s) = x.exi_111 := by
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨f, 𝔟, hb⟩ := x.2 _ (half_pos hε)
  have h₁ := abs_le.1 ((abs_val_sub_le_controlled_product _ _).trans (hb.2 s))
  have h₂ := abs_le.1 ((abs_val_sub_le_controlled_product _ _).trans (hb.2 OnePoint.infty))
  rw [model_value_at_point] at h₁ h₂
  rw [IterateGrowthBounds.exi_111, ← Fin_101.val_eq_ratio_multiplier, abs_le]
  constructor <;> linarith

theorem measure_approximation_of_uniform_bound {g : OnePoint K → M.Sub Unit} (h : ∀ ε > 0, ∃ c : IterateGrowthBounds Λ M, ∀ s, is_term_conditional_prod (g s) (c.1 s) ≤ ε) :
    projective_family_condition_1 Λ g := fun ε hε => by
  obtain ⟨c, hc⟩ := h _ (half_pos hε)
  obtain ⟨f, 𝔟, hb⟩ := c.2 _ (half_pos hε)
  exact ⟨f, 𝔟, hb.1, fun s => by linarith [symm_rel_triangle (g s) (c.1 s) (𝔟.at Λ f s), hc s, hb.2 s]⟩

theorem exists_controlled_product_sequence (c : ℕ → IterateGrowthBounds Λ M) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ m n s, is_term_conditional_prod ((c m).1 s) ((c n).1 s) ≤ δ m + δ n) : ∃ b : IterateGrowthBounds Λ M, ∀ n s, is_term_conditional_prod (b.1 s) ((c n).1 s) ≤ δ n := by
  have lim : ∀ s, ∃ b, Tendsto (fun n => is_term_conditional_prod ((c n).1 s) b) atTop (𝓝 0) := fun s => exists_ultralimit_functional _ fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hδ.eventually_lt_const (half_pos hε))
    exact ⟨k, fun m hm n hn => by linarith [h m n s, hk m hm, hk n hn]⟩
  choose b hb using lim
  have mab_100 : ∀ n s, is_term_conditional_prod (b s) ((c n).1 s) ≤ δ n := fun n s => by
    refine ge_of_tendsto' (by simpa using ((hb s).add hδ).add_const (δ n)) fun m => ?_
    linarith [symm_rel_triangle (b s) ((c m).1 s) ((c n).1 s), controlled_product_with_indicator_comm (b s) ((c m).1 s), h m n s]
  refine ⟨⟨b, measure_approximation_of_uniform_bound fun ε hε => ?_⟩, mab_100⟩
  obtain ⟨n, hn⟩ := (hδ.eventually_lt_const hε).exists
  exact ⟨c n, fun s => (mab_100 n s).trans hn.le⟩

theorem lattice_inf_bound {L : Type*} [Lattice L] [Con_101 L] (a b a' b' : L) :
    is_term_conditional_prod (a ⊓ a') (b ⊓ b') ≤ is_term_conditional_prod a b + is_term_conditional_prod a' b' := by
  linarith [indicator_product_subadditivity a b a' b', controlled_product_nonneg_1 (a ⊔ a') (b ⊔ b')]

theorem controlled_product_bound {L : Type*} [Lattice L] [Con_101 L] (a b a' b' : L) :
    is_term_conditional_prod (a ⊔ a') (b ⊔ b') ≤ is_term_conditional_prod a b + is_term_conditional_prod a' b' := by
  linarith [indicator_product_subadditivity a b a' b', controlled_product_nonneg_1 (a ⊓ a') (b ⊓ b')]

theorem tendsto_unit_mul_specialization_punctured (f : ℕ) : Tendsto (Λ.coordinate_derivative_of_simple_root f) cofinite cofinite :=
  (Function.LeftInverse.injective (Λ.up_specialization f)).tendsto_cofinite

variable [Infinite K]

theorem tendsto_val_inf {𝔞 𝔟 : SaturatedSiegelFamilyData M} (ha : 𝔞.polynomial_measure_principle) (hb : 𝔟.polynomial_measure_principle) (f : ℕ) :
    Tendsto (fun s => val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 (𝔞.log_quadratic_bound 𝔟).exi_111) :=
  (SaturatedSiegelFamilyData.tendsto_inf_1 ha hb).comp (tendsto_unit_mul_specialization_punctured f)

theorem val_inf_lower_bound_of_cofinite (x y : IterateGrowthBounds Λ M) {c : ℝ} (h : ∀ᶠ s in cofinite, c ≤ val (x.1 s ⊓ y.1 s))
    (s : OnePoint K) : c ≤ val (x.1 s ⊓ y.1 s) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := exists_common_corner_approximation x y (ε := ε / 4) (by positivity)
  have mab_100 : ∀ t, |val (x.1 t ⊓ y.1 t) - val (𝔞.at Λ f t ⊓ 𝔟.at Λ f t)| ≤ ε / 2 := fun t => by
    linarith [abs_val_sub_le_controlled_product (x.1 t ⊓ y.1 t) (𝔞.at Λ f t ⊓ 𝔟.at Λ f t),
      lattice_inf_bound (x.1 t) (𝔞.at Λ f t) (y.1 t) (𝔟.at Λ f t), ha.2 t, hb.2 t]
  have h₁ : c - ε / 2 ≤ (𝔞.log_quadratic_bound 𝔟).exi_111 :=
    ge_of_tendsto (tendsto_val_inf (Λ := Λ) ha.1 hb.1 f)
      (h.mono fun t ht => by linarith [(abs_le.1 (mab_100 t)).2])
  have h₂ : (𝔞.log_quadratic_bound 𝔟).exi_111 ≤ val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) := SaturatedSiegelFamilyData.paired_model_measure_bound 𝔞 𝔟 (one_point_factor_ne_zero _)
  linarith [(abs_le.1 (mab_100 s)).1]

theorem relation_le_of_cofinite (x y : IterateGrowthBounds Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, rel (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : rel (x.1 s) (y.1 s) ≤ ε := by
  simp only [rel, eval_aeval_eq, sub_le_comm] at h ⊢
  exact val_inf_lower_bound_of_cofinite x y h s

theorem controlled_product_le_of_cofinite (x y : IterateGrowthBounds Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, is_term_conditional_prod (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : is_term_conditional_prod (x.1 s) (y.1 s) ≤ ε := by
  simp only [distance_eq_val_sub_meet, eval_aeval_eq] at h ⊢
  linarith [val_inf_lower_bound_of_cofinite x y (c := (x.exi_111 + y.exi_111 - ε) / 2) (h.mono fun t ht => by linarith) s]

theorem le_of_cofinite_error {x y : IterateGrowthBounds Λ M} {δ : OnePoint K → ℝ} (hδ : Tendsto δ cofinite (𝓝 0))
    (h : ∀ s, rel (x.1 s) (y.1 s) ≤ δ s) : x ≤ y := fun s =>
  le_of_rel_nonpos (le_of_forall_pos_le_add fun ε hε => (zero_add ε).symm ▸
    relation_le_of_cofinite x y ((hδ.eventually_lt_const hε).mono fun t ht => (h t).trans ht.le) s)

theorem exists_generic_evaluation {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : IterateGrowthBounds Λ M, ∀ᶠ s in cofinite, is_term_conditional_prod (c.1 s) (g s) ≤ ε) :
    ∃ c : IterateGrowthBounds Λ M, Tendsto (fun s => is_term_conditional_prod (c.1 s) (g s)) cofinite (𝓝 0) := by
  choose c hc using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨b, hb⟩ := exists_controlled_product_sequence c lim fun m n => controlled_product_le_of_cofinite _ _ <| by
    filter_upwards [hc m, hc n] with s hm hn
    linarith [symm_rel_triangle ((c m).1 s) (g s) ((c n).1 s), controlled_product_with_indicator_comm (g s) ((c n).1 s)]
  refine ⟨b, tendsto_order.2 ⟨fun ε hε => .of_forall fun s => hε.trans_le (controlled_product_nonneg_1 _ _), fun ε hε => ?_⟩⟩
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const (half_pos hε)).exists
  filter_upwards [hc n] with s hs
  linarith [symm_rel_triangle (b.1 s) ((c n).1 s) (g s), hb n s]

end AsymptoticScales
end weighted_atlas_transform
end Ari_102
