module

public import P.PairedIntegralsEqDiagonal_M76592
public import P.SpanInsertOnePowMono_M94065
public import P.RelFinsetSupLeIntegral_M78396

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.MatrixIntegration_1
open int_102 int_102.Sub

variable {r : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} {I : Finset indexed_three_by_three_matrix} {A : ConfigurationFieldModel r I}
  {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]

theorem configuration_initial_value (x : configuration_space indexed_three_by_three_matrix) : configuration_condition_transform x 0 = configuration_space.exists_bounded_local_ideal_expansion := by
  simp [configuration_condition_transform]

private theorem configuration_transform_zero y (_ : Bool) : A.pc (configuration_condition_transform y 0) = A.pc configuration_space.exists_bounded_local_ideal_expansion := by
  rw [configuration_initial_value]

private theorem exi_148 y (_ : Bool) : A.pr (configuration_condition_transform y 0) = A.pr configuration_space.exists_bounded_local_ideal_expansion := by
  rw [configuration_initial_value]

theorem configuration_matrix_condition (h : MatrixMoveCompatibility r) (A : ConfigurationFieldModel r I) {x : configuration_space indexed_three_by_three_matrix} (hx : configuration_constraint I x) :
    regular_function_pairing A.r (fun (_ : Bool) y => A.pc (configuration_condition_transform x y)) (fun _ y => A.pr (configuration_condition_transform x y))
      fun _ _ => configuration_space.pairing_eq_weighted_sum I x x :=
  let ⟨q, ξ, r', hF, hg, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.configuration_agree_self
  ⟨q, ξ, r', hF, hg, fun b a m => by
    rw [← hN]
    exact A.agree (fun k => ⟨configuration_condition_transform x (b k).2.1, (b k).2.2⟩) (fun i => ⟨configuration_condition_transform x (a i).2.1, (a i).2.2⟩)
      m (fun _ => hx.configuration_condition_transform _) fun _ => hx.configuration_condition_transform _⟩

abbrev matrix_submodule (ρ : MonotoneSubspacePair A.r) : ρ.Sub Unit := ρ.K ⟨A.pr configuration_space.exists_bounded_local_ideal_expansion, 0⟩
abbrev threshold_subspace_1 (ρ : MonotoneSubspacePair A.r) (c : ℝ) : ρ.Sub Unit := ρ.U ⟨A.pc configuration_space.exists_bounded_local_ideal_expansion, c⟩
abbrev rational_function_derivation_identity (ρ : MonotoneSubspacePair A.r) (x : configuration_space indexed_three_by_three_matrix) (c b : ℝ) : ρ.Sub Unit :=
  ρ.mat_100 ⟨A.pr configuration_space.exists_bounded_local_ideal_expansion, 0⟩ (fun y => A.pc (configuration_condition_transform x y)) c b
def configuration_element_condition (A : ConfigurationFieldModel r I) (u : A.C) : Prop :=
  u = A.pc configuration_space.exists_bounded_local_ideal_expansion ∨ ∃ x b, configuration_constraint I x ∧ 0 < configuration_weight_3 I x ∧ u = A.exists_injective_matrix_extension x b

section cut
variable {C R : Type} {r : FinitelyGeneratedRelAlgClosedBase C R} (ρ : MonotoneSubspacePair r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem equivariant_factor_comparison : ρ.K k₀ ≤ ρ.mat_100 k₀ γ c b :=
  (ρ.is_glb_ray_sup k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right

theorem path_subspace_le_sup {y : ℝ} (hy : 0 ≤ y) : ρ.mat_100 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (ρ.is_glb_ray_sup k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem local_mean_square_le_sup : ρ.mat_100 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  simpa using path_subspace_le_sup ρ k₀ γ c b le_rfl
end cut

theorem norm_scale_zero (b : ℝ) : norm_scale 0 b = if b ≤ 0 then 1 else 0 := by
  unfold norm_scale; split_ifs <;> simp [*]

variable (ρ : MonotoneSubspacePair A.r)

theorem derivation_le_sup (x : configuration_space indexed_three_by_three_matrix) (c b : ℝ) : rational_function_derivation_identity ρ x c b ≤ threshold_subspace_1 ρ c ⊔ matrix_submodule ρ := by
  simpa only [configuration_initial_value] using local_mean_square_le_sup ρ ⟨A.pr configuration_space.exists_bounded_local_ideal_expansion, 0⟩ (fun y => A.pc (configuration_condition_transform x y)) c b

theorem matrix_submodule_dichotomy (h : MatrixMoveCompatibility r) {x : configuration_space indexed_three_by_three_matrix} (hx : configuration_constraint I x) (b : ℝ) :
    (∃ u, configuration_element_condition A u ∧ ∀ c, rational_function_derivation_identity ρ x c b = ρ.U ⟨u, c⟩ ⊔ matrix_submodule ρ) ∨ ∀ c, rational_function_derivation_identity ρ x c b = matrix_submodule ρ := by
  have hF := configuration_matrix_condition h A hx
  rcases lt_or_ge 0 (configuration_weight_3 I x) with hs | hs
  · exact Or.inl ⟨A.exists_injective_matrix_extension x b, Or.inr ⟨x, b, hx, hs, rfl⟩, fun c =>
      (hF.sup_kernel_eq_local_mean (configuration_transform_zero x) (exi_148 x) ρ A.matrix_norm_scaling_smul true (Real.sqrt_pos.1 hs) (A.source x b hx hs)
        c).symm⟩
  have h0 : √(configuration_space.pairing_eq_weighted_sum I x x) = 0 := le_antisymm hs (Real.sqrt_nonneg _)
  have hrel := fun c => hF.relative_measure_eq_exp_mul_scale (configuration_transform_zero x) (exi_148 x) ρ true c b
  by_cases hb : b ≤ 0 <;> simp only [h0, norm_scale_zero, hb, ↓reduceIte] at hrel
  · refine Or.inl ⟨A.pc configuration_space.exists_bounded_local_ideal_expansion, Or.inl rfl, fun c =>
      le_antisymm (derivation_le_sup ρ x c b) (ρ.M.strict ?_)⟩
    have hU : ρ.M.rel (threshold_subspace_1 ρ c ⊔ matrix_submodule ρ) (matrix_submodule ρ) = ENNReal.ofReal (Real.exp c) := by
      rw [RelativeSubmoduleMeasure.rel_sup_right_1, MonotoneSubspacePair.eval_relations_eq_zero_iff]
      congr 1
      simpa [configuration_initial_value] using hF.gauge_eq_exp_sq_dist (configuration_transform_zero x) (exi_148 x) true le_rfl c 0
    have := ρ.M.rel_add (equivariant_factor_comparison ρ _ _ c b) (derivation_le_sup ρ x c b)
    rw [hU, hrel c, mul_one] at this
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (by rw [zero_add]; exact this.symm)
  · exact Or.inr fun c => le_antisymm
      (ρ.M.strict (by simp [hrel])) (equivariant_factor_comparison ρ _ _ c b)

omit [DecidableEq σ] in
theorem exists_small_gradient_in_window (h : MatrixMoveCompatibility r) {x : configuration_space indexed_three_by_three_matrix} (hx : configuration_constraint I x) (b : ℝ) (v : σ → ℚ) :
    ∃ u w, configuration_element_condition A u ∧ ∀ c, homogeneous_gradient_estimate v (rational_function_derivation_identity ρ x c b) ⊔ pow σ (matrix_submodule ρ) =
      homogeneous_gradient_estimate w (ρ.U ⟨u, c⟩) ⊔ pow σ (matrix_submodule ρ) := by
  rcases matrix_submodule_dichotomy ρ h hx b with ⟨u, hu, he⟩ | he
  · exact ⟨u, v, hu, fun c => by rw [he, gradient_preserves_join, sup_assoc, sup_eq_right.2 (gradient_le_pow v _)]⟩
  · exact ⟨A.pc configuration_space.exists_bounded_local_ideal_expansion, fun _ => 0, Or.inl rfl, fun c => by
      rw [he, sup_eq_right.2 (gradient_le_pow v _), gradient_zero_eq_bot, bot_sup_eq]⟩

theorem relative_filtration_eq_weight {C R : Type} [Preorder C] [Preorder R] {r : FilteredMatrixGauge C R} (ρ : MonotoneSubspacePair r) (k : R)
    (a : ι → C) (w : Matrix σ ι ℚ) :
    ρ.M.rel (exists_independent_test_columns w (ρ.U ∘ a) ⊔ pow σ (ρ.K k)) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a w := by
  rw [RelativeSubmoduleMeasure.rel_sup_right_1, ← identity_minor_eq_power]
  exact (ρ.rel_eq a (fun _ => k) 1 w).trans (by rw [Matrix.one_mul])

def finite_family_of_curried_bounds (ρ : MonotoneSubspacePair A.r) (σ : Type) [Fintype σ] (c : ℝ) : ρ.Sub σ := pow σ (threshold_subspace_1 ρ c ⊔ matrix_submodule ρ)

def weighted_rational_subobject (ρ : MonotoneSubspacePair A.r) (u : ι → A.C) (w : Matrix σ ι ℚ) (c : ℝ) : ρ.Sub σ :=
  exists_independent_test_columns w (ρ.U ∘ fun i => ⟨u i, c⟩) ⊔ pow σ (matrix_submodule ρ)

section weighted_rational_subobject
variable (u : ι → A.C) (w : Matrix σ ι ℚ)

theorem configuration_norm_comparison (c : ℝ) : ρ.M.rel (weighted_rational_subobject ρ u w c) (pow σ (matrix_submodule ρ)) =
    ENNReal.ofReal
      (Real.exp c * A.r.N (fun _ : σ => ⟨A.pr configuration_space.exists_bounded_local_ideal_expansion, 0⟩) (fun i => ⟨u i, 0⟩) w) := by
  have := A.matrix_norm_scaling_smul.col (fun _ : σ => (⟨A.pr configuration_space.exists_bounded_local_ideal_expansion, 0⟩ : Tag A.R)) (fun i => ⟨u i, 0⟩) w c
  simp only [Function.comp_def, Tag.up, zero_add] at this
  rw [weighted_rational_subobject, relative_filtration_eq_weight, ← this, ENNReal.ofReal_coe_nnreal]

theorem configuration_norm_exp_bound (hu : ∀ i, configuration_element_condition A (u i)) {c c' : ℝ} (hc : c' ≤ c) :
    ρ.M.rel (weighted_rational_subobject ρ u w c ⊔ finite_family_of_curried_bounds ρ σ c') (pow σ (matrix_submodule ρ)) =
      ENNReal.ofReal ((Real.exp c - Real.exp c') *
        A.r.N (fun _ : σ => ⟨A.pr configuration_space.exists_bounded_local_ideal_expansion, 0⟩) (fun i => ⟨u i, 0⟩) w +
          Real.exp c' * Fintype.card σ) := by
  have e : weighted_rational_subobject ρ u w c ⊔ finite_family_of_curried_bounds ρ σ c' = exists_independent_test_columns (Matrix.fromCols w 1)
      (ρ.U ∘ Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc configuration_space.exists_bounded_local_ideal_expansion, c'⟩) ⊔ pow σ (matrix_submodule ρ) := by
    rw [Sum.comp_elim, test_columns_append_eq_sup, weighted_rational_subobject, finite_family_of_curried_bounds, sup_pow_eq_sup, sup_sup_sup_comm, sup_idem]
    congr 2
    exact (identity_matrix_constructions_eq _).symm
  have hs := A.matrix_norm_scaling_smul.col (fun _ : σ => (⟨A.pr configuration_space.exists_bounded_local_ideal_expansion, 0⟩ : Tag A.R))
    (Sum.elim (fun i => (⟨u i, c - c'⟩ : Tag A.C)) fun _ : σ => ⟨A.pc configuration_space.exists_bounded_local_ideal_expansion, 0⟩)
    (Matrix.fromCols w 1) c'
  rw [A.matrix_bound_of_integer_weights u w (c - c') (sub_nonneg.2 hc) hu, Sum.comp_elim] at hs
  simp only [Function.comp_def, Tag.up, sub_add_cancel, add_sub_cancel, zero_add, add_zero] at hs
  rw [e, relative_filtration_eq_weight, ← ENNReal.ofReal_coe_nnreal, hs,
    show Real.exp c = Real.exp (c - c') * Real.exp c' by rw [← Real.exp_add, sub_add_cancel]]
  congr 1
  ring
end weighted_rational_subobject

variable (v : Matrix σ ι ℚ) (x : ι → configuration_space indexed_three_by_three_matrix) (β₀ : ι → ℝ)

def linear_functional_bound_of_thresholds (β c : ℝ) : ρ.Sub σ := (exists_independent_test_columns v fun i => rational_function_derivation_identity ρ (x i) c (β - β₀ i)) ⊔ pow σ (matrix_submodule ρ)

def integral_scale (β : ℝ) : ℝ := (ρ.M.rel (linear_functional_bound_of_thresholds ρ v x β₀ β 0) (pow σ (matrix_submodule ρ))).toReal

omit [DecidableEq σ] in
theorem step_valuation_difference_mono {β β' c c' : ℝ} (hβ : β' ≤ β) (hc : c ≤ c') :
    linear_functional_bound_of_thresholds ρ v x β₀ β c ≤ linear_functional_bound_of_thresholds ρ v x β₀ β' c' :=
  sup_le_sup_right (matrix_span_mono v fun _ => ρ.local_mean_square_mono _ _ hc (sub_le_sub_right hβ _)) _

omit [DecidableEq σ] in
theorem normalized_intersection_le_map (β c : ℝ) : linear_functional_bound_of_thresholds ρ v x β₀ β c ≤ finite_family_of_curried_bounds ρ σ c :=
  sup_le (test_columns_le_pow v fun _ => derivation_le_sup ρ _ c _) (span_insert_one_pow_mono le_sup_right)

variable {x}

omit [DecidableEq σ] in
theorem exists_linear_functional_representation (h : MatrixMoveCompatibility r) (hx : ∀ i, configuration_constraint I (x i)) (β : ℝ) :
    ∃ (u : ι → A.C) (w : Matrix σ ι ℚ), (∀ i, configuration_element_condition A (u i)) ∧
      ∀ c, linear_functional_bound_of_thresholds ρ v x β₀ β c = weighted_rational_subobject ρ u w c := by
  choose u w hu he using fun i => exists_small_gradient_in_window ρ h (hx i) (β - β₀ i) fun m => v m i
  exact ⟨u, fun m i => w i m, hu, fun c => matrix_span_sup_congr fun i => he i c⟩

theorem filtration_sum_translate (h : MatrixMoveCompatibility r) (hx : ∀ i, configuration_constraint I (x i)) :
    MonotoneSubspaceFamily (pow σ (matrix_submodule ρ)) (linear_functional_bound_of_thresholds ρ v x β₀) (finite_family_of_curried_bounds ρ σ) (integral_scale ρ v x β₀) := by
  have hrel : ∀ β c, ρ.M.rel (linear_functional_bound_of_thresholds ρ v x β₀ β c) (pow σ (matrix_submodule ρ)) =
      ENNReal.ofReal (Real.exp c * integral_scale ρ v x β₀ β) := fun β c => by
    obtain ⟨u, w, -, he⟩ := exists_linear_functional_representation ρ v β₀ h hx β
    simp only [integral_scale, he, configuration_norm_comparison, Real.exp_zero, one_mul, ENNReal.ofReal_coe_nnreal,
      ENNReal.coe_toReal]
  refine ⟨fun _ _ => le_sup_right, step_valuation_difference_mono ρ v x β₀, fun c c' hc =>
      span_insert_one_pow_mono (sup_le_sup_right (ρ.representation_identity (a := ⟨_, c⟩) (b := ⟨_, c'⟩) ⟨rfl, hc⟩) _),
    normalized_intersection_le_map ρ v x β₀, fun a b hab => ENNReal.toReal_mono (by simp [hrel])
      (ρ.M.rel_monotone_left (step_valuation_difference_mono ρ v x β₀ hab le_rfl) _), fun _ => ENNReal.toReal_nonneg,
    hrel, fun β {c c'} hc => ?_⟩
  obtain ⟨u, w, hu, he⟩ := exists_linear_functional_representation ρ v β₀ h hx β
  have h2 := configuration_norm_exp_bound ρ u w hu (le_refl c')
  rw [sub_self, zero_mul, zero_add,
    sup_eq_right.2 ((he c').symm.trans_le (normalized_intersection_le_map ρ v x β₀ β c'))] at h2
  have h3 := ρ.M.rel_add (A := weighted_rational_subobject ρ u w c ⊔ finite_family_of_curried_bounds ρ σ c') (B := finite_family_of_curried_bounds ρ σ c')
    (span_insert_one_pow_mono le_sup_right) le_sup_right
  rw [configuration_norm_exp_bound ρ u w hu hc, RelativeSubmoduleMeasure.rel_sup_right_1, ← he, h2,
    ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hc)) (NNReal.coe_nonneg _))
      (by positivity)] at h3
  rw [integral_scale, he 0, configuration_norm_comparison, Real.exp_zero, one_mul, ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_toReal]
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 h3.symm

def rational_functions_take_values_comp_spec (ρ : MonotoneSubspacePair A.r) (v : Matrix σ ι ℚ) (x : ι → configuration_space indexed_three_by_three_matrix) (β₀ : ι → ℝ) (a : ℝ) : ρ.Sub σ :=
  exists_independent_test_columns v (ρ.U ∘ fun i => ⟨A.pc (configuration_condition_transform (x i) a), a * β₀ i⟩) ⊔ pow σ (matrix_submodule ρ)

omit [DecidableEq σ] in
theorem threshold_functional_le_evaluation {a : ℝ} (ha : 0 < a) (β : ℝ) :
    linear_functional_bound_of_thresholds ρ v x β₀ β (a * β) ≤ rational_functions_take_values_comp_spec ρ v x β₀ a := by
  rw [linear_functional_bound_of_thresholds, rational_functions_take_values_comp_spec]
  refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  have h1 := path_subspace_le_sup ρ ⟨A.pr configuration_space.exists_bounded_local_ideal_expansion, 0⟩ (fun y => A.pc (configuration_condition_transform (x i) y)) (a * β) (β - β₀ i) ha.le
  rw [mul_sub, sub_sub_cancel] at h1
  have h2 := column_image_le_matrix_image v (ρ.U ∘ fun i => (⟨A.pc (configuration_condition_transform (x i) a), a * β₀ i⟩ : Tag A.C)) i
  exact (gradient_estimate_mono _ h1).trans ((gradient_sup_le _ _ _).trans (sup_le_sup_right h2 _))

omit [DecidableEq σ] in
theorem threshold_join_bound (h : MatrixMoveCompatibility r) (hx : ∀ i, configuration_constraint I (x i)) {a : ℝ} (ha : 0 < a) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ B : Finset ℝ, ρ.M.rel (rational_functions_take_values_comp_spec ρ v x β₀ a)
      ((B.sup fun β => linear_functional_bound_of_thresholds ρ v x β₀ β (a * β)) ⊔ pow σ (matrix_submodule ρ)) ≤ ε := by
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose B hB using fun i =>
    (configuration_matrix_condition h A (hx i)).local_measure_sup_le (configuration_transform_zero (x i)) (exi_148 (x i)) ρ true ha (a * β₀ i) (hδ i)
  refine ⟨univ.biUnion fun i => (B i).image (β₀ i + ·), (relative_join_le_add _ _ _ _).trans
    (add_le_of_le_of_nonpos ((test_column_distance_le_sum _ v _ _ fun i => (gradient_sup_le _ _ _).trans
      (sup_le ?_ le_sup_right)).trans ((sum_le_sum fun i _ => hB i).trans
        ((ENNReal.sum_le_tsum _).trans hsum.le))) (ρ.M.ree_100 le_sup_right).le)⟩
  refine Finset.sup_induction (p := fun Y => homogeneous_gradient_estimate (fun m => v m i) Y ≤ _)
    ((gradient_le_pow _ _).trans ((span_insert_one_pow_mono bot_le).trans le_sup_right))
    (fun _ h₁ _ h₂ => (gradient_preserves_join _ _ _).trans_le (sup_le h₁ h₂)) fun b hb => ?_
  have := column_image_le_matrix_image v (fun j => rational_function_derivation_identity ρ (x j) (a * (β₀ i + b)) (β₀ i + b - β₀ j)) i
  simp only [add_sub_cancel_left] at this
  simp only [← mul_add]
  exact this.trans (le_sup_left.trans ((Finset.le_sup (f := fun β => linear_functional_bound_of_thresholds ρ v x β₀ β (a * β))
    (mem_biUnion.2 ⟨i, mem_univ _, mem_image_of_mem _ hb⟩)).trans le_sup_left))

theorem value_eq_sum_over_extensions (h : MatrixMoveCompatibility r) (hx : ∀ i, configuration_constraint I (x i)) {a : ℝ} (ha : 0 < a) :
    (MeasureTheory.Integrable fun β => a * Real.exp (a * β) * integral_scale ρ v x β₀ β) ∧
    (A.r.N (fun _ : σ => ⟨A.pr configuration_space.exists_bounded_local_ideal_expansion, 0⟩) (fun i => ⟨A.pc (configuration_condition_transform (x i) a), a * β₀ i⟩) v : ℝ) =
      ∫ β, a * Real.exp (a * β) * integral_scale ρ v x β₀ β :=
  (filtration_sum_translate ρ v β₀ h hx).rel_finset_sup_of_approximation ha (threshold_functional_le_evaluation ρ v β₀ ha) (NNReal.coe_nonneg _)
    (by rw [rational_functions_take_values_comp_spec, relative_filtration_eq_weight, ENNReal.ofReal_coe_nnreal]) fun _ => threshold_join_bound ρ v β₀ h hx ha

end Ari_102.FiniteConfigurations.MatrixIntegration_1
