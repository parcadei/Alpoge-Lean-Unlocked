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

private theorem rel_le_of_left_le {L : Type*} [Lattice L] [Con_101 L] {a b : L} (c : L) (h : a ≤ b) :
    rel a c ≤ is_term_conditional_prod c b := by
  linarith [rel_triangle_1 a b c, ree_100 h, derivation_correction_formula b c, controlled_product_with_indicator_comm b c, rel_nonneg c b]

private theorem rel_le_of_right_le {L : Type*} [Lattice L] [Con_101 L] (a : L) {b c : L} (h : b ≤ c) :
    rel a c ≤ is_term_conditional_prod a b := by
  linarith [rel_triangle_1 a b c, ree_100 h, derivation_correction_formula a b, rel_nonneg b a]

theorem measure_condition_constant (S : M.Sub Unit) : projective_family_condition_1 Λ fun _ => S := fun ε hε =>
  ⟨0, SaturatedSiegelFamilyData.const S, (SaturatedSiegelFamilyData.const_condition_and_bound S).1, fun s => by simp [SaturatedSiegelFamilyData.at, SaturatedSiegelFamilyData.const_fiber, controlled_product_self, hε.le]⟩

theorem strict_mono_growth_value : StrictMono (IterateGrowthBounds.exi_111 : IterateGrowthBounds Λ M → ℝ) := fun x y h => by
  have hle : ∀ s, x.1 s ≤ y.1 s := fun s => h.le s
  refine lt_of_le_of_ne ?_ fun he => h.ne (IterateGrowthBounds.ext fun s => eq_of_le_of_val_ge (hle s) ?_)
  · simpa only [eval_aeval_eq] using val_mono (hle OnePoint.infty)
  · rw [eval_aeval_eq, eval_aeval_eq, he]

theorem measure_approximation_of_sequence {g : OnePoint K → M.Sub Unit} {a : ℕ → IterateGrowthBounds Λ M}
    (lim : ∀ s, Tendsto (fun n => (a n).exi_111) atTop (𝓝 (val (g s))))
    (h : ∀ n s, is_term_conditional_prod (g s) ((a n).1 s) = |val (g s) - (a n).exi_111|) : projective_family_condition_1 Λ g := by
  have wed_100 : ∀ s, val (g s) = val (g OnePoint.infty) := fun s => tendsto_nhds_unique (lim s) (lim _)
  refine measure_approximation_of_uniform_bound fun ε hε => ?_
  obtain ⟨n, hn⟩ := ((lim OnePoint.infty).eventually (Metric.ball_mem_nhds _ hε)).exists
  have hn' := Metric.mem_ball.1 hn
  rw [Real.dist_eq] at hn'
  exact ⟨a n, fun s => by rw [h, wed_100, abs_sub_comm]; exact hn'.le⟩

theorem tendsto_minor_invariant (a : ℕ → IterateGrowthBounds Λ M) (h : Monotone a) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => (a n).exi_111) atTop (𝓝 b.exi_111) := by
  let g : OnePoint K → M.Sub Unit := fun s => ⨆ n, (a n).1 s
  have le : ∀ n s, (a n).1 s ≤ g s := fun n s => le_iSup (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).exi_111) atTop (𝓝 (val (g s))) := fun s => by
    simpa only [eval_aeval_eq] using
      CompleteValuedLattice.tendsto_val_isup_of_monotone (fun m n hmn => h hmn s : Monotone fun n => (a n).1 s)
  let b : IterateGrowthBounds Λ M := ⟨g, measure_approximation_of_sequence lim fun n s => by
    rw [controlled_product_with_indicator_comm, relative_value_eq_sub_of_le (le n s), eval_aeval_eq,
      abs_of_nonneg (sub_nonneg.2 (eval_aeval_eq (a n) s ▸ val_mono (le n s)))]⟩
  exact ⟨b, fun n s => le n s, eval_aeval_eq b OnePoint.infty ▸ lim _⟩

theorem tendsto_minor_invariant_1 (a : ℕ → IterateGrowthBounds Λ M) (h : Antitone a) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => (a n).exi_111) atTop (𝓝 b.exi_111) := by
  let g : OnePoint K → M.Sub Unit := fun s => ⨅ n, (a n).1 s
  have le : ∀ n s, g s ≤ (a n).1 s := fun n s => iInf_le (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).exi_111) atTop (𝓝 (val (g s))) := fun s => by
    simpa only [eval_aeval_eq] using
      CompleteValuedLattice.tendsto_val_iinf (fun m n hmn => h hmn s : Antitone fun n => (a n).1 s)
  let b : IterateGrowthBounds Λ M := ⟨g, measure_approximation_of_sequence lim fun n s => by
    rw [relative_value_eq_sub_of_le (le n s), eval_aeval_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (eval_aeval_eq (a n) s ▸ val_mono (le n s)))]⟩
  exact ⟨b, fun n s => le n s, eval_aeval_eq b OnePoint.infty ▸ lim _⟩

theorem tendsto_val_cofinite {c : IterateGrowthBounds Λ M} {g : OnePoint K → M.Sub Unit}
    (h : Tendsto (fun s => is_term_conditional_prod (c.1 s) (g s)) cofinite (𝓝 0)) : Tendsto (fun s => val (g s)) cofinite (𝓝 c.exi_111) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h
  rw [Real.norm_eq_abs, ← eval_aeval_eq c s, abs_sub_comm]
  exact abs_val_sub_le_controlled_product _ _

variable [Infinite K]

section differential_exactness_valuation_condition
variable {𝔞 𝔟 : SaturatedSiegelFamilyData M} (ha : 𝔞.polynomial_measure_principle) (hb : 𝔟.polynomial_measure_principle) (f : ℕ)
include ha hb

theorem tendsto_inf_error_zero :
    Tendsto (fun s => is_term_conditional_prod ((𝔞.log_quadratic_bound 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have e : ∀ s, is_term_conditional_prod ((𝔞.log_quadratic_bound 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.log_quadratic_bound 𝔟).exi_111 := fun s => by
    have hle : (𝔞.log_quadratic_bound 𝔟).at Λ f s ≤ 𝔞.at Λ f s ⊓ 𝔟.at Λ f s :=
      le_inf (SaturatedSiegelFamilyData.fiber_bound_mono (SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e => inf_le_left) _)
        (SaturatedSiegelFamilyData.fiber_bound_mono (SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e => inf_le_right) _)
    rw [relative_value_eq_sub_of_le hle, model_value_at_point]
  simp only [e]
  simpa using (tendsto_val_inf ha hb f).sub_const (𝔞.log_quadratic_bound 𝔟).exi_111

theorem tendsto_sup_error_zero :
    Tendsto (fun s => is_term_conditional_prod ((𝔞.polynomial_matrix_induction_step 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have e : ∀ s, is_term_conditional_prod ((𝔞.polynomial_matrix_induction_step 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.log_quadratic_bound 𝔟).exi_111 := fun s => by
    have hle : 𝔞.at Λ f s ⊔ 𝔟.at Λ f s ≤ (𝔞.polynomial_matrix_induction_step 𝔟).at Λ f s :=
      sup_le (SaturatedSiegelFamilyData.fiber_bound_mono SaturatedSiegelFamilyData.le_induction_step _) (SaturatedSiegelFamilyData.fiber_bound_mono SaturatedSiegelFamilyData.right_le_polynomial_step _)
    rw [controlled_product_with_indicator_comm, relative_value_eq_sub_of_le hle]
    linarith [Con_101.sym_101 (𝔞.at Λ f s) (𝔟.at Λ f s), model_value_at_point (Λ := Λ) (𝔞.polynomial_matrix_induction_step 𝔟) f s,
      model_value_at_point (Λ := Λ) 𝔞 f s, model_value_at_point (Λ := Λ) 𝔟 f s, SaturatedSiegelFamilyData.minor_rank_add ha hb]
  simp only [e]
  simpa using (tendsto_val_inf ha hb f).sub_const (𝔞.log_quadratic_bound 𝔟).exi_111
end differential_exactness_valuation_condition

theorem tendsto_product_inf_zero (x y : IterateGrowthBounds Λ M) : ∃ m : IterateGrowthBounds Λ M, Tendsto (fun s => is_term_conditional_prod (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  refine exists_generic_evaluation fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ⟨ha, ha'⟩, hb, hb'⟩ := exists_common_corner_approximation x y (by positivity : 0 < ε / 3)
  refine ⟨IterateGrowthBounds.gen Λ f _ (ha.log_quadratic_bound hb), ?_⟩
  filter_upwards [(tendsto_inf_error_zero (Λ := Λ) ha hb f).eventually
    (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with s hs
  show is_term_conditional_prod ((𝔞.log_quadratic_bound 𝔟).at Λ f s) _ ≤ ε
  linarith [symm_rel_triangle ((𝔞.log_quadratic_bound 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) (x.1 s ⊓ y.1 s), ha' s, hb' s,
    lattice_inf_bound (𝔞.at Λ f s) (x.1 s) (𝔟.at Λ f s) (y.1 s), controlled_product_with_indicator_comm (x.1 s) (𝔞.at Λ f s),
    controlled_product_with_indicator_comm (y.1 s) (𝔟.at Λ f s), Set.mem_Iic.1 hs]

theorem exists_submodule_of_normalized_gap_basis (x y : IterateGrowthBounds Λ M) : ∃ j : IterateGrowthBounds Λ M, Tendsto (fun s => is_term_conditional_prod (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  refine exists_generic_evaluation fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ⟨ha, ha'⟩, hb, hb'⟩ := exists_common_corner_approximation x y (by positivity : 0 < ε / 3)
  refine ⟨IterateGrowthBounds.gen Λ f _ (ha.polynomial_matrix_induction_step hb), ?_⟩
  filter_upwards [(tendsto_sup_error_zero (Λ := Λ) ha hb f).eventually
    (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with s hs
  show is_term_conditional_prod ((𝔞.polynomial_matrix_induction_step 𝔟).at Λ f s) _ ≤ ε
  linarith [symm_rel_triangle ((𝔞.polynomial_matrix_induction_step 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) (x.1 s ⊔ y.1 s), ha' s, hb' s,
    controlled_product_bound (𝔞.at Λ f s) (x.1 s) (𝔟.at Λ f s) (y.1 s), controlled_product_with_indicator_comm (x.1 s) (𝔞.at Λ f s),
    controlled_product_with_indicator_comm (y.1 s) (𝔟.at Λ f s), Set.mem_Iic.1 hs]

theorem is_glb_of_inf_error_tendsto_zero {x y m : IterateGrowthBounds Λ M} (h : Tendsto (fun s => is_term_conditional_prod (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) :
    IsGLB {x, y} m := by
  have hx : m ≤ x := le_of_cofinite_error h fun s => rel_le_of_right_le _ inf_le_left
  have hy : m ≤ y := le_of_cofinite_error h fun s => rel_le_of_right_le _ inf_le_right
  refine ⟨by rintro z (rfl | rfl) <;> assumption, fun w hw => le_of_cofinite_error h fun s => ?_⟩
  exact rel_le_of_left_le _ (le_inf (hw (Set.mem_insert _ _) s) (hw (Set.mem_insert_of_mem _ rfl) s))

theorem is_lub_of_sup_error_tendsto_zero {x y j : IterateGrowthBounds Λ M} (h : Tendsto (fun s => is_term_conditional_prod (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0)) :
    IsLUB {x, y} j := by
  have hx : x ≤ j := le_of_cofinite_error h fun s => rel_le_of_left_le _ le_sup_left
  have hy : y ≤ j := le_of_cofinite_error h fun s => rel_le_of_left_le _ le_sup_right
  refine ⟨by rintro z (rfl | rfl) <;> assumption, fun w hw => le_of_cofinite_error h fun s => ?_⟩
  exact rel_le_of_right_le _ (sup_le (hw (Set.mem_insert _ _) s) (hw (Set.mem_insert_of_mem _ rfl) s))

theorem tendsto_model_inf_error_zero {x y m : IterateGrowthBounds Λ M} (h : IsGLB {x, y} m) :
    Tendsto (fun s => is_term_conditional_prod (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨m', hm'⟩ := tendsto_product_inf_zero x y
  rwa [h.unique (is_glb_of_inf_error_tendsto_zero hm')]

theorem tendsto_controlled_product_sup_zero {x y j : IterateGrowthBounds Λ M} (h : IsLUB {x, y} j) :
    Tendsto (fun s => is_term_conditional_prod (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨j', hj'⟩ := exists_submodule_of_normalized_gap_basis x y
  rwa [h.unique (is_lub_of_sup_error_tendsto_zero hj')]

theorem model_invariant_add {x y j m : IterateGrowthBounds Λ M} (hj : IsLUB {x, y} j) (hm : IsGLB {x, y} m) :
    j.exi_111 + m.exi_111 = x.exi_111 + y.exi_111 := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  refine tendsto_nhds_unique ((tendsto_val_cofinite (tendsto_controlled_product_sup_zero hj)).add
    (tendsto_val_cofinite (tendsto_model_inf_error_zero hm))) ?_
  simp only [Con_101.sym_101, eval_aeval_eq]
  exact tendsto_const_nhds

theorem exists_lub_mem_of_bounded (S : Set (IterateGrowthBounds Λ M)) : ∃ b, IsLUB S b := by
  let _ : Lattice (IterateGrowthBounds Λ M) :=
    { (inferInstance : PartialOrder (IterateGrowthBounds Λ M)) with
      sup := fun x y => (exists_submodule_of_normalized_gap_basis x y).choose
      inf := fun x y => (tendsto_product_inf_zero x y).choose
      le_sup_left := fun x y => (is_lub_of_sup_error_tendsto_zero (exists_submodule_of_normalized_gap_basis x y).choose_spec).1 (Set.mem_insert _ _)
      le_sup_right := fun x y =>
        (is_lub_of_sup_error_tendsto_zero (exists_submodule_of_normalized_gap_basis x y).choose_spec).1 (Set.mem_insert_of_mem _ rfl)
      sup_le := fun x y z hx hy =>
        (is_lub_of_sup_error_tendsto_zero (exists_submodule_of_normalized_gap_basis x y).choose_spec).2 (by rintro w (rfl | rfl) <;> assumption)
      inf_le_left := fun x y => (is_glb_of_inf_error_tendsto_zero (tendsto_product_inf_zero x y).choose_spec).1 (Set.mem_insert _ _)
      inf_le_right := fun x y =>
        (is_glb_of_inf_error_tendsto_zero (tendsto_product_inf_zero x y).choose_spec).1 (Set.mem_insert_of_mem _ rfl)
      le_inf := fun x y z hy hz =>
        (is_glb_of_inf_error_tendsto_zero (tendsto_product_inf_zero y z).choose_spec).2 (by rintro w (rfl | rfl) <;> assumption) }
  let _ : Con_101 (IterateGrowthBounds Λ M) := ⟨IterateGrowthBounds.exi_111,
    fun a b => model_invariant_add (is_lub_of_sup_error_tendsto_zero (exists_submodule_of_normalized_gap_basis a b).choose_spec)
      (is_glb_of_inf_error_tendsto_zero (tendsto_product_inf_zero a b).choose_spec),
    strict_mono_growth_value, fun a h _ => tendsto_minor_invariant a h, fun a h _ => tendsto_minor_invariant_1 a h⟩
  let _ : BoundedOrder (IterateGrowthBounds Λ M) :=
    { top := ⟨_, measure_condition_constant ⊤⟩, le_top := fun _ _ => le_top,
      bot := ⟨_, measure_condition_constant ⊥⟩, bot_le := fun _ _ => bot_le }
  exact Con_101.exists_is_lub S

end AsymptoticScales
end weighted_atlas_transform
end Ari_102
