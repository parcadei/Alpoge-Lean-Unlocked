module

public import P.OnePointFactorNeZero_M30082

@[expose] public section

open Filter Topology
noncomputable section
namespace Ari_102
namespace weighted_atlas_transform
namespace AsymptoticScales
open Con_101
variable {K : Type} [Field K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

theorem measure_condition_constant (S : M.Sub Unit) : projective_family_condition_1 Λ fun _ => S := by
  have e : (SaturatedSiegelFamilyData.const S).at Λ 0 = fun _ => S := funext fun s => SaturatedSiegelFamilyData.const_fiber S _
  exact e ▸ IterateGrowthBounds.polynomial_measure_at_level (SaturatedSiegelFamilyData.const_condition_and_bound S).1 0

theorem strict_mono_growth_value : StrictMono (IterateGrowthBounds.exi_111 : IterateGrowthBounds Λ M → ℝ) := fun x y h => by
  have hle : x.exi_111 ≤ y.exi_111 := val_mono (h.le OnePoint.infty)
  refine hle.lt_of_ne fun e => h.ne (IterateGrowthBounds.ext fun s => eq_of_le_of_val_ge (h.le s) ?_)
  rw [eval_aeval_eq, eval_aeval_eq, e]

theorem measure_approximation_of_sequence {g : OnePoint K → M.Sub Unit} {a : ℕ → IterateGrowthBounds Λ M}
    (lim : ∀ s, Tendsto (fun n => (a n).exi_111) atTop (𝓝 (val (g s))))
    (h : ∀ n s, is_term_conditional_prod (g s) ((a n).1 s) = |val (g s) - (a n).exi_111|) : projective_family_condition_1 Λ g := measure_approximation_of_uniform_bound fun ε hε => by
  have h₀ : Tendsto (fun n => |val (g OnePoint.infty) - (a n).exi_111|) atTop (𝓝 0) := by
    simpa using ((lim OnePoint.infty).const_sub (val (g OnePoint.infty))).abs
  obtain ⟨n, hn⟩ := (h₀.eventually_lt_const hε).exists
  exact ⟨a n, fun s => by rw [h, tendsto_nhds_unique (lim s) (lim OnePoint.infty)]; exact hn.le⟩

theorem tendsto_minor_invariant (a : ℕ → IterateGrowthBounds Λ M) (h : Monotone a) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => (a n).exi_111) atTop (𝓝 b.exi_111) := by
  have le : ∀ n s, (a n).1 s ≤ ⨆ n, (a n).1 s := fun n s => le_iSup (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).exi_111) atTop (𝓝 (val (⨆ n, (a n).1 s))) := fun s => by
    simpa only [eval_aeval_eq] using CompleteValuedLattice.tendsto_val_isup_of_monotone (a := fun n => (a n).1 s) fun _ _ hmn => h hmn s
  refine ⟨⟨_, measure_approximation_of_sequence lim fun n s => ?_⟩, le, lim OnePoint.infty⟩
  rw [controlled_product_with_indicator_comm, relative_value_eq_sub_of_le (le n s), ← eval_aeval_eq (a n) s, abs_of_nonneg (sub_nonneg.2 (val_mono (le n s)))]

theorem tendsto_minor_invariant_1 (a : ℕ → IterateGrowthBounds Λ M) (h : Antitone a) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => (a n).exi_111) atTop (𝓝 b.exi_111) := by
  have le : ∀ n s, ⨅ n, (a n).1 s ≤ (a n).1 s := fun n s => iInf_le (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).exi_111) atTop (𝓝 (val (⨅ n, (a n).1 s))) := fun s => by
    simpa only [eval_aeval_eq] using CompleteValuedLattice.tendsto_val_iinf (a := fun n => (a n).1 s) fun _ _ hmn => h hmn s
  refine ⟨⟨_, measure_approximation_of_sequence lim fun n s => ?_⟩, le, lim OnePoint.infty⟩
  rw [relative_value_eq_sub_of_le (le n s), ← eval_aeval_eq (a n) s, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (val_mono (le n s)))]

theorem tendsto_val_cofinite {c : IterateGrowthBounds Λ M} {g : OnePoint K → M.Sub Unit}
    (h : Tendsto (fun s => is_term_conditional_prod (c.1 s) (g s)) cofinite (𝓝 0)) : Tendsto (fun s => val (g s)) cofinite (𝓝 c.exi_111) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun s => by
    rw [Real.dist_eq, abs_sub_comm, ← eval_aeval_eq c s]
    exact abs_val_sub_le_controlled_product _ _) h)

private theorem rel_le_controlled_product {L : Type*} [Lattice L] [Con_101 L] (a b : L) : rel a b ≤ is_term_conditional_prod a b := by
  linarith [derivation_correction_formula a b, rel_nonneg b a]

variable [Infinite K]

section differential_exactness_valuation_condition
variable {𝔞 𝔟 : SaturatedSiegelFamilyData M} (ha : 𝔞.polynomial_measure_principle) (hb : 𝔟.polynomial_measure_principle) (f : ℕ)
include ha hb

theorem tendsto_inf_error_zero :
    Tendsto (fun s => is_term_conditional_prod ((𝔞.log_quadratic_bound 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have le : ∀ s, (𝔞.log_quadratic_bound 𝔟).at Λ f s ≤ 𝔞.at Λ f s ⊓ 𝔟.at Λ f s := fun s =>
    le_inf (SaturatedSiegelFamilyData.fiber_bound_mono (SaturatedSiegelFamilyData.le_iff_pointwise.2 fun _ => inf_le_left) _) (SaturatedSiegelFamilyData.fiber_bound_mono (SaturatedSiegelFamilyData.le_iff_pointwise.2 fun _ => inf_le_right) _)
  simpa only [relative_value_eq_sub_of_le (le _), model_value_at_point, sub_self] using
    (tendsto_val_inf (Λ := Λ) ha hb f).sub_const (𝔞.log_quadratic_bound 𝔟).exi_111

theorem tendsto_sup_error_zero :
    Tendsto (fun s => is_term_conditional_prod ((𝔞.polynomial_matrix_induction_step 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have le : ∀ s, 𝔞.at Λ f s ⊔ 𝔟.at Λ f s ≤ (𝔞.polynomial_matrix_induction_step 𝔟).at Λ f s := fun s =>
    sup_le (SaturatedSiegelFamilyData.fiber_bound_mono SaturatedSiegelFamilyData.le_induction_step _) (SaturatedSiegelFamilyData.fiber_bound_mono SaturatedSiegelFamilyData.right_le_polynomial_step _)
  have e : ∀ s, is_term_conditional_prod ((𝔞.polynomial_matrix_induction_step 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.log_quadratic_bound 𝔟).exi_111 := fun s => by
    have := sym_101 (𝔞.at Λ f s) (𝔟.at Λ f s)
    rw [model_value_at_point, model_value_at_point] at this
    rw [controlled_product_with_indicator_comm, relative_value_eq_sub_of_le (le s), model_value_at_point]
    linarith [SaturatedSiegelFamilyData.minor_rank_add ha hb]
  simpa only [e, sub_self] using (tendsto_val_inf (Λ := Λ) ha hb f).sub_const (𝔞.log_quadratic_bound 𝔟).exi_111
end differential_exactness_valuation_condition

theorem tendsto_product_inf_zero (x y : IterateGrowthBounds Λ M) : ∃ m : IterateGrowthBounds Λ M, Tendsto (fun s => is_term_conditional_prod (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) :=
  exists_generic_evaluation fun ε hε => by
    obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := exists_common_corner_approximation x y (ε := ε / 3) (by positivity)
    refine ⟨IterateGrowthBounds.gen Λ f _ (ha.1.log_quadratic_bound hb.1), ?_⟩
    filter_upwards [(tendsto_inf_error_zero (Λ := Λ) ha.1 hb.1 f).eventually_lt_const (u := ε / 3) (by positivity)] with s hs
    have h₁ := symm_rel_triangle ((𝔞.log_quadratic_bound 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) (x.1 s ⊓ y.1 s)
    have h₂ := lattice_inf_bound (x.1 s) (𝔞.at Λ f s) (y.1 s) (𝔟.at Λ f s)
    rw [controlled_product_with_indicator_comm] at h₂
    exact h₁.trans (by linarith [ha.2 s, hb.2 s])

theorem exists_submodule_of_normalized_gap_basis (x y : IterateGrowthBounds Λ M) : ∃ j : IterateGrowthBounds Λ M, Tendsto (fun s => is_term_conditional_prod (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) :=
  exists_generic_evaluation fun ε hε => by
    obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := exists_common_corner_approximation x y (ε := ε / 3) (by positivity)
    refine ⟨IterateGrowthBounds.gen Λ f _ (ha.1.polynomial_matrix_induction_step hb.1), ?_⟩
    filter_upwards [(tendsto_sup_error_zero (Λ := Λ) ha.1 hb.1 f).eventually_lt_const (u := ε / 3) (by positivity)] with s hs
    have h₁ := symm_rel_triangle ((𝔞.polynomial_matrix_induction_step 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) (x.1 s ⊔ y.1 s)
    have h₂ := controlled_product_bound (x.1 s) (𝔞.at Λ f s) (y.1 s) (𝔟.at Λ f s)
    rw [controlled_product_with_indicator_comm] at h₂
    exact h₁.trans (by linarith [ha.2 s, hb.2 s])

theorem is_glb_of_inf_error_tendsto_zero {x y m : IterateGrowthBounds Λ M} (h : Tendsto (fun s => is_term_conditional_prod (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) :
    IsGLB {x, y} m := by
  refine ⟨fun z hz => le_of_cofinite_error h fun s => (rel_antitone_right_1 _ ?_).trans (rel_le_controlled_product _ _),
    fun w hw => le_of_cofinite_error h fun s => ?_⟩
  · rcases hz with rfl | rfl
    exacts [inf_le_left, inf_le_right]
  · rw [controlled_product_with_indicator_comm]
    exact (rel_monotone_left (le_inf (hw (by simp) s) (hw (by simp) s)) _).trans (rel_le_controlled_product _ _)

theorem is_lub_of_sup_error_tendsto_zero {x y j : IterateGrowthBounds Λ M} (h : Tendsto (fun s => is_term_conditional_prod (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0)) :
    IsLUB {x, y} j := by
  refine ⟨fun z hz => le_of_cofinite_error h fun s => ?_,
    fun w hw => le_of_cofinite_error h fun s => (rel_antitone_right_1 _ ?_).trans (rel_le_controlled_product _ _)⟩
  · rw [controlled_product_with_indicator_comm]
    refine (rel_monotone_left ?_ _).trans (rel_le_controlled_product _ _)
    rcases hz with rfl | rfl
    exacts [le_sup_left, le_sup_right]
  · exact sup_le (hw (by simp) s) (hw (by simp) s)

theorem tendsto_model_inf_error_zero {x y m : IterateGrowthBounds Λ M} (h : IsGLB {x, y} m) :
    Tendsto (fun s => is_term_conditional_prod (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨m', hm⟩ := tendsto_product_inf_zero x y
  rwa [h.unique (is_glb_of_inf_error_tendsto_zero hm)]

theorem tendsto_controlled_product_sup_zero {x y j : IterateGrowthBounds Λ M} (h : IsLUB {x, y} j) :
    Tendsto (fun s => is_term_conditional_prod (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨j', hj⟩ := exists_submodule_of_normalized_gap_basis x y
  rwa [h.unique (is_lub_of_sup_error_tendsto_zero hj)]

theorem model_invariant_add {x y j m : IterateGrowthBounds Λ M} (hj : IsLUB {x, y} j) (hm : IsGLB {x, y} m) :
    j.exi_111 + m.exi_111 = x.exi_111 + y.exi_111 := by
  have h := (tendsto_val_cofinite (tendsto_controlled_product_sup_zero hj)).add (tendsto_val_cofinite (tendsto_model_inf_error_zero hm))
  simp only [sym_101, eval_aeval_eq] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem exists_lub_mem_of_bounded (S : Set (IterateGrowthBounds Λ M)) : ∃ b, IsLUB S b := by
  choose j hj using fun x y : IterateGrowthBounds Λ M => (exists_submodule_of_normalized_gap_basis x y).imp fun _ => is_lub_of_sup_error_tendsto_zero
  choose m hm using fun x y : IterateGrowthBounds Λ M => (tendsto_product_inf_zero x y).imp fun _ => is_glb_of_inf_error_tendsto_zero
  let : Lattice (IterateGrowthBounds Λ M) :=
    { (inferInstance : PartialOrder (IterateGrowthBounds Λ M)) with
      sup := j
      le_sup_left := fun x y => (hj x y).1 (by simp)
      le_sup_right := fun x y => (hj x y).1 (by simp)
      sup_le := fun x y z hx hy => (hj x y).2 (by simp [upperBounds, hx, hy])
      inf := m
      inf_le_left := fun x y => (hm x y).1 (by simp)
      inf_le_right := fun x y => (hm x y).1 (by simp)
      le_inf := fun x y z hx hy => (hm y z).2 (by simp [lowerBounds, hx, hy]) }
  let : BoundedOrder (IterateGrowthBounds Λ M) :=
    { top := ⟨_, measure_condition_constant ⊤⟩, le_top := fun _ _ => le_top, bot := ⟨_, measure_condition_constant ⊥⟩, bot_le := fun _ _ => bot_le }
  let : Con_101 (IterateGrowthBounds Λ M) :=
    ⟨IterateGrowthBounds.exi_111, fun x y => model_invariant_add (hj x y) (hm x y), strict_mono_growth_value, fun a h _ => tendsto_minor_invariant a h, fun a h _ => tendsto_minor_invariant_1 a h⟩
  exact exists_is_lub S

end AsymptoticScales
end weighted_atlas_transform
end Ari_102
