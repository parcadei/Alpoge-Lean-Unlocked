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

theorem configuration_initial_value (x : configuration_space indexed_three_by_three_matrix) : configuration_condition_transform x 0 = configuration_space.exists_bounded_local_ideal_expansion := ite_eq_left le_rfl

theorem configuration_matrix_condition (h : MatrixMoveCompatibility r) (A : ConfigurationFieldModel r I) {x : configuration_space indexed_three_by_three_matrix} (hx : configuration_constraint I x) :
    regular_function_pairing A.r (fun (_ : Bool) y => A.pc (configuration_condition_transform x y)) (fun _ y => A.pr (configuration_condition_transform x y))
      fun _ _ => configuration_space.pairing_eq_weighted_sum I x x := by
  obtain ⟨q, ξ, r', hr', hξ, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.configuration_agree_self
  refine ⟨q, ξ, r', hr', hξ, fun b a m => (A.agree (fun k => ⟨configuration_condition_transform x (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨configuration_condition_transform x (a i).2.1, (a i).2.2⟩) m (fun _ => hx.configuration_condition_transform _) fun _ => hx.configuration_condition_transform _).trans (hN b a m)⟩

abbrev matrix_submodule (ρ : MonotoneSubspacePair A.r) : ρ.Sub Unit := ρ.K ⟨A.pr configuration_space.exists_bounded_local_ideal_expansion, 0⟩
abbrev threshold_subspace_1 (ρ : MonotoneSubspacePair A.r) (c : ℝ) : ρ.Sub Unit := ρ.U ⟨A.pc configuration_space.exists_bounded_local_ideal_expansion, c⟩
abbrev rational_function_derivation_identity (ρ : MonotoneSubspacePair A.r) (x : configuration_space indexed_three_by_three_matrix) (c b : ℝ) : ρ.Sub Unit :=
  ρ.mat_100 ⟨A.pr configuration_space.exists_bounded_local_ideal_expansion, 0⟩ (fun y => A.pc (configuration_condition_transform x y)) c b
def configuration_element_condition (A : ConfigurationFieldModel r I) (u : A.C) : Prop :=
  u = A.pc configuration_space.exists_bounded_local_ideal_expansion ∨ ∃ x b, configuration_constraint I x ∧ 0 < configuration_weight_3 I x ∧ u = A.exists_injective_matrix_extension x b

section cut
variable {C R : Type} {r : FinitelyGeneratedRelAlgClosedBase C R} (ρ : MonotoneSubspacePair r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem equivariant_factor_comparison : ρ.K k₀ ≤ ρ.mat_100 k₀ γ c b :=
  (ρ.is_glb_ray_sup k₀ γ c b).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

theorem path_subspace_le_sup {y : ℝ} (hy : 0 ≤ y) : ρ.mat_100 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (ρ.is_glb_ray_sup k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem local_mean_square_le_sup : ρ.mat_100 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  simpa only [zero_mul, sub_zero] using path_subspace_le_sup ρ k₀ γ c b le_rfl
end cut

theorem norm_scale_zero (b : ℝ) : norm_scale 0 b = if b ≤ 0 then 1 else 0 := by
  rw [norm_scale]
  split_ifs with hb <;> simp [hb]

variable (ρ : MonotoneSubspacePair A.r)

theorem derivation_le_sup (x : configuration_space indexed_three_by_three_matrix) (c b : ℝ) : rational_function_derivation_identity ρ x c b ≤ threshold_subspace_1 ρ c ⊔ matrix_submodule ρ := by
  simpa only [configuration_initial_value] using local_mean_square_le_sup ρ ⟨A.pr configuration_space.exists_bounded_local_ideal_expansion, 0⟩ (fun y => A.pc (configuration_condition_transform x y)) c b

theorem matrix_submodule_dichotomy (h : MatrixMoveCompatibility r) {x : configuration_space indexed_three_by_three_matrix} (hx : configuration_constraint I x) (b : ℝ) :
    (∃ u, configuration_element_condition A u ∧ ∀ c, rational_function_derivation_identity ρ x c b = ρ.U ⟨u, c⟩ ⊔ matrix_submodule ρ) ∨ ∀ c, rational_function_derivation_identity ρ x c b = matrix_submodule ρ := by
  have hc : ∀ _ : Bool, A.pc (configuration_condition_transform x 0) = A.pc configuration_space.exists_bounded_local_ideal_expansion := fun _ => by rw [configuration_initial_value]
  have hr : ∀ _ : Bool, A.pr (configuration_condition_transform x 0) = A.pr configuration_space.exists_bounded_local_ideal_expansion := fun _ => by rw [configuration_initial_value]
  rcases (configuration_pairing_nonnegative I x).eq_or_lt with h₀ | h₀
  · have len : ∀ c, ρ.M.rel (rational_function_derivation_identity ρ x c b) (matrix_submodule ρ) = ENNReal.ofReal (Real.exp c * if b ≤ 0 then 1 else 0) :=
      fun c => by rw [(configuration_matrix_condition h A hx).relative_measure_eq_exp_mul_scale hc hr ρ true c b, ← h₀, Real.sqrt_zero, norm_scale_zero]
    by_cases hb : b ≤ 0
    · refine .inl ⟨_, .inl rfl, fun c => le_antisymm (derivation_le_sup ρ x c b) (ρ.M.strict ?_)⟩
      have e := ρ.M.rel_add (equivariant_factor_comparison ρ _ _ c b) (derivation_le_sup ρ x c b)
      have one := (configuration_matrix_condition h A hx).gauge_eq_exp_sq_dist hc hr true le_rfl c 0
      rw [configuration_initial_value] at one
      rw [ρ.M.rel_sup_right_1, ρ.eval_relations_eq_zero_iff, one, len, ite_eq_left hb] at e
      simp only [sub_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
        add_zero] at e
      exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (e.symm.trans (zero_add _).symm)
    · refine .inr fun c => le_antisymm (ρ.M.strict ?_) (equivariant_factor_comparison ρ _ _ c b)
      rw [len, ite_eq_right hb, mul_zero, ENNReal.ofReal_zero]
  · have hs : 0 < configuration_weight_3 I x := Real.sqrt_pos.2 h₀
    exact .inl ⟨_, .inr ⟨x, b, hx, hs, rfl⟩, fun c =>
      ((configuration_matrix_condition h A hx).sup_kernel_eq_local_mean hc hr ρ A.matrix_norm_scaling_smul true h₀ (A.source x b hx hs) c).symm⟩

omit [DecidableEq σ] in
theorem exists_small_gradient_in_window (h : MatrixMoveCompatibility r) {x : configuration_space indexed_three_by_three_matrix} (hx : configuration_constraint I x) (b : ℝ) (v : σ → ℚ) : ∃ u w, configuration_element_condition A u ∧
    ∀ c, homogeneous_gradient_estimate v (rational_function_derivation_identity ρ x c b) ⊔ pow σ (matrix_submodule ρ) = homogeneous_gradient_estimate w (ρ.U ⟨u, c⟩) ⊔ pow σ (matrix_submodule ρ) := by
  rcases matrix_submodule_dichotomy ρ h hx b with ⟨u, hu, e⟩ | e
  · refine ⟨u, v, hu, fun c => ?_⟩
    rw [e, gradient_preserves_join, sup_assoc, sup_eq_right.2 (gradient_le_pow _ _)]
  · refine ⟨_, fun _ => 0, .inl rfl, fun c => ?_⟩
    rw [e, gradient_zero_eq_bot, bot_sup_eq, sup_eq_right.2 (gradient_le_pow _ _)]

theorem relative_filtration_eq_weight {C R : Type} [Preorder C] [Preorder R] {r : FilteredMatrixGauge C R} (ρ : MonotoneSubspacePair r) (k : R) (a : ι → C)
    (w : Matrix σ ι ℚ) : ρ.M.rel (exists_independent_test_columns w (ρ.U ∘ a) ⊔ pow σ (ρ.K k)) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a w := by
  rw [ρ.M.rel_sup_right_1, ← identity_minor_eq_power]
  exact (ρ.rel_eq a (fun _ => k) 1 w).trans (by rw [Matrix.one_mul])

def finite_family_of_curried_bounds (ρ : MonotoneSubspacePair A.r) (σ : Type) [Fintype σ] (c : ℝ) : ρ.Sub σ := pow σ (threshold_subspace_1 ρ c ⊔ matrix_submodule ρ)

def weighted_rational_subobject (ρ : MonotoneSubspacePair A.r) (u : ι → A.C) (w : Matrix σ ι ℚ) (c : ℝ) : ρ.Sub σ :=
  exists_independent_test_columns w (ρ.U ∘ fun i => ⟨u i, c⟩) ⊔ pow σ (matrix_submodule ρ)

section weighted_rational_subobject
variable (u : ι → A.C) (w : Matrix σ ι ℚ)

theorem configuration_norm_comparison (c : ℝ) : ρ.M.rel (weighted_rational_subobject ρ u w c) (pow σ (matrix_submodule ρ)) =
    ENNReal.ofReal (Real.exp c * A.r.N (fun _ : σ => ⟨A.pr configuration_space.exists_bounded_local_ideal_expansion, 0⟩) (fun i => ⟨u i, 0⟩) w) := by
  rw [weighted_rational_subobject, relative_filtration_eq_weight, ← A.matrix_norm_scaling_smul.col, ENNReal.ofReal_coe_nnreal]
  simp only [Function.comp_def, Tag.up, zero_add]

theorem configuration_norm_exp_bound (hu : ∀ i, configuration_element_condition A (u i)) {c c' : ℝ} (hc : c' ≤ c) :
    ρ.M.rel (weighted_rational_subobject ρ u w c ⊔ finite_family_of_curried_bounds ρ σ c') (pow σ (matrix_submodule ρ)) = ENNReal.ofReal ((Real.exp c - Real.exp c') *
      A.r.N (fun _ : σ => ⟨A.pr configuration_space.exists_bounded_local_ideal_expansion, 0⟩) (fun i => ⟨u i, 0⟩) w + Real.exp c' * Fintype.card σ) := by
  have e : weighted_rational_subobject ρ u w c ⊔ finite_family_of_curried_bounds ρ σ c' = exists_independent_test_columns (Matrix.fromCols w 1)
      (ρ.U ∘ Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc configuration_space.exists_bounded_local_ideal_expansion, c'⟩) ⊔ pow σ (matrix_submodule ρ) := by
    rw [weighted_rational_subobject, finite_family_of_curried_bounds, sup_pow_eq_sup, Sum.comp_elim, test_columns_append_eq_sup, ← sup_sup_distrib_right, ← identity_matrix_constructions_eq (threshold_subspace_1 ρ c')]
    rfl
  have tags : (Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc configuration_space.exists_bounded_local_ideal_expansion, c'⟩ : ι ⊕ σ → Tag A.C) =
      Tag.up c' ∘ Sum.elim (fun i => ⟨u i, c - c'⟩) fun _ : σ => ⟨A.pc configuration_space.exists_bounded_local_ideal_expansion, 0⟩ := by
    funext i
    cases i <;> simp [Tag.up]
  rw [e, relative_filtration_eq_weight, ← ENNReal.ofReal_coe_nnreal, tags, A.matrix_norm_scaling_smul.col, A.matrix_bound_of_integer_weights u w _ (sub_nonneg.2 hc) hu,
    Real.exp_sub]
  congr 1
  field_simp
end weighted_rational_subobject

variable (v : Matrix σ ι ℚ) (x : ι → configuration_space indexed_three_by_three_matrix) (β₀ : ι → ℝ)

def linear_functional_bound_of_thresholds (β c : ℝ) : ρ.Sub σ := (exists_independent_test_columns v fun i => rational_function_derivation_identity ρ (x i) c (β - β₀ i)) ⊔ pow σ (matrix_submodule ρ)

def integral_scale (β : ℝ) : ℝ := (ρ.M.rel (linear_functional_bound_of_thresholds ρ v x β₀ β 0) (pow σ (matrix_submodule ρ))).toReal

omit [DecidableEq σ] in
theorem step_valuation_difference_mono {β β' c c' : ℝ} (hβ : β' ≤ β) (hc : c ≤ c') : linear_functional_bound_of_thresholds ρ v x β₀ β c ≤ linear_functional_bound_of_thresholds ρ v x β₀ β' c' :=
  sup_le_sup_right (matrix_span_mono _ fun _ => ρ.local_mean_square_mono _ _ hc (sub_le_sub_right hβ _)) _

omit [DecidableEq σ] in
theorem normalized_intersection_le_map (β c : ℝ) : linear_functional_bound_of_thresholds ρ v x β₀ β c ≤ finite_family_of_curried_bounds ρ σ c :=
  sup_le (test_columns_le_pow _ fun _ => derivation_le_sup ρ _ _ _) (span_insert_one_pow_mono le_sup_right)

variable {x}

omit [DecidableEq σ] in
theorem exists_linear_functional_representation (h : MatrixMoveCompatibility r) (hx : ∀ i, configuration_constraint I (x i)) (β : ℝ) : ∃ (u : ι → A.C) (w : Matrix σ ι ℚ),
    (∀ i, configuration_element_condition A (u i)) ∧ ∀ c, linear_functional_bound_of_thresholds ρ v x β₀ β c = weighted_rational_subobject ρ u w c := by
  choose u w hu e using fun i => exists_small_gradient_in_window ρ h (hx i) (β - β₀ i) fun m => v m i
  exact ⟨u, Matrix.of fun m i => w i m, hu, fun c => matrix_span_sup_congr fun i => e i c⟩

theorem filtration_sum_translate (h : MatrixMoveCompatibility r) (hx : ∀ i, configuration_constraint I (x i)) :
    MonotoneSubspaceFamily (pow σ (matrix_submodule ρ)) (linear_functional_bound_of_thresholds ρ v x β₀) (finite_family_of_curried_bounds ρ σ) (integral_scale ρ v x β₀) := by
  choose u w hu e using exists_linear_functional_representation ρ v β₀ h hx
  have len : ∀ β, integral_scale ρ v x β₀ β = A.r.N (fun _ : σ => ⟨A.pr configuration_space.exists_bounded_local_ideal_expansion, 0⟩) (fun i => ⟨u β i, 0⟩) (w β) :=
    fun β => by rw [integral_scale, e, configuration_norm_comparison, Real.exp_zero, one_mul, ENNReal.toReal_ofReal (NNReal.coe_nonneg _)]
  have rel : ∀ β c, ρ.M.rel (linear_functional_bound_of_thresholds ρ v x β₀ β c) (pow σ (matrix_submodule ρ)) =
      ENNReal.ofReal (Real.exp c * integral_scale ρ v x β₀ β) := fun β c => by rw [len, e, configuration_norm_comparison]
  refine ⟨fun _ _ => le_sup_right, step_valuation_difference_mono ρ v x β₀, fun c c' hc => ?_, normalized_intersection_le_map ρ v x β₀, fun β β' hβ => ?_,
    fun _ => ENNReal.toReal_nonneg, rel, fun β c c' hc => ?_⟩
  · exact span_insert_one_pow_mono (sup_le_sup_right (ρ.representation_identity (show (⟨_, c⟩ : Tag A.C) ≤ ⟨_, c'⟩ from ⟨rfl, hc⟩)) _)
  · exact ENNReal.toReal_mono (rel β 0 ▸ ENNReal.ofReal_ne_top)
      (ρ.M.rel_monotone_left (step_valuation_difference_mono ρ v x β₀ hβ le_rfl) _)
  · have low := configuration_norm_exp_bound ρ (u β) (w β) (hu β) (le_refl c')
    rw [← e, sup_eq_right.2 (normalized_intersection_le_map ρ v x β₀ β c'), sub_self, zero_mul, zero_add] at low
    have join := configuration_norm_exp_bound ρ (u β) (w β) (hu β) hc
    have h₁ : 0 ≤ Real.exp c - Real.exp c' := sub_nonneg.2 (Real.exp_le_exp.2 hc)
    rw [← e, ρ.M.rel_add (B := finite_family_of_curried_bounds ρ σ c') (span_insert_one_pow_mono le_sup_right) le_sup_right, ρ.M.rel_sup_right_1, low,
      ENNReal.ofReal_add (by positivity) (by positivity), ← len] at join
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 join

def rational_functions_take_values_comp_spec (ρ : MonotoneSubspacePair A.r) (v : Matrix σ ι ℚ) (x : ι → configuration_space indexed_three_by_three_matrix) (β₀ : ι → ℝ) (a : ℝ) : ρ.Sub σ :=
  exists_independent_test_columns v (ρ.U ∘ fun i => ⟨A.pc (configuration_condition_transform (x i) a), a * β₀ i⟩) ⊔ pow σ (matrix_submodule ρ)

omit [DecidableEq σ] in
theorem threshold_functional_le_evaluation {a : ℝ} (ha : 0 < a) (β : ℝ) : linear_functional_bound_of_thresholds ρ v x β₀ β (a * β) ≤ rational_functions_take_values_comp_spec ρ v x β₀ a := by
  refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  have e : a * β - a * (β - β₀ i) = a * β₀ i := by ring
  refine (gradient_estimate_mono _ (path_subspace_le_sup ρ _ _ _ _ ha.le)).trans ((gradient_sup_le _ _ _).trans (sup_le_sup_right ?_ _))
  rw [e]
  exact column_image_le_matrix_image v (ρ.U ∘ fun i => ⟨A.pc (configuration_condition_transform (x i) a), a * β₀ i⟩) i

omit [DecidableEq σ] in
theorem threshold_join_bound (h : MatrixMoveCompatibility r) (hx : ∀ i, configuration_constraint I (x i)) {a : ℝ} (ha : 0 < a) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : Finset ℝ, ρ.M.rel (rational_functions_take_values_comp_spec ρ v x β₀ a)
      ((B.sup fun β => linear_functional_bound_of_thresholds ρ v x β₀ β (a * β)) ⊔ pow σ (matrix_submodule ρ)) ≤ ε := by
  classical
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose B hB using fun i => (configuration_matrix_condition h A (hx i)).local_measure_sup_le (fun _ => by rw [configuration_initial_value]) (fun _ => by rw [configuration_initial_value])
    ρ true ha (a * β₀ i) (hδ i)
  refine ⟨univ.biUnion fun i => (B i).image (β₀ i + ·), ?_⟩
  rw [rational_functions_take_values_comp_spec]
  refine (relative_join_le_add _ _ _ _).trans ?_
  rw [ρ.M.ree_100 le_sup_right, add_zero]
  refine (test_column_distance_le_sum _ v _ _ fun i => ?_).trans
    ((sum_le_sum fun i _ => hB i).trans ((tsum_fintype δ).ge.trans hsum.le))
  refine (gradient_sup_le _ _ _).trans (sup_le_sup_right (map_le_iff_le_comap_1.2 (Finset.sup_le fun b hb => ?_)) _)
  refine map_le_iff_le_comap_1.1 (le_trans ?_ (le_sup (f := fun β => linear_functional_bound_of_thresholds ρ v x β₀ β (a * β))
    (mem_biUnion.2 ⟨i, mem_univ i, mem_image_of_mem _ hb⟩)))
  refine le_sup_of_le_left (le_trans (le_of_eq ?_) (column_image_le_matrix_image v _ i))
  rw [add_sub_cancel_left, mul_add]
  rfl

theorem value_eq_sum_over_extensions (h : MatrixMoveCompatibility r) (hx : ∀ i, configuration_constraint I (x i)) {a : ℝ} (ha : 0 < a) :
    (MeasureTheory.Integrable fun β => a * Real.exp (a * β) * integral_scale ρ v x β₀ β) ∧
    (A.r.N (fun _ : σ => ⟨A.pr configuration_space.exists_bounded_local_ideal_expansion, 0⟩) (fun i => ⟨A.pc (configuration_condition_transform (x i) a), a * β₀ i⟩) v : ℝ) =
      ∫ β, a * Real.exp (a * β) * integral_scale ρ v x β₀ β :=
  (filtration_sum_translate ρ v β₀ h hx).rel_finset_sup_of_approximation ha (threshold_functional_le_evaluation ρ v β₀ ha) (NNReal.coe_nonneg _)
    ((relative_filtration_eq_weight ρ _ _ v).trans ENNReal.ofReal_coe_nnreal.symm) fun _ => threshold_join_bound ρ v β₀ h hx ha

end Ari_102.FiniteConfigurations.MatrixIntegration_1
