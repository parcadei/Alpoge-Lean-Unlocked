module

public import P.TaggedMatrixTransfer_M54107
public import P.ProjectiveGeneratorsTrdegBound_M63593
public import P.ConfigurationInitialValue_M34604

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.polynomial_specialization_condition

variable {F F' : Flat} {I : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix} {r : FinitelyGeneratedRelAlgClosedBase (mem_valuation_relation_of_basis_power I) (mem_valuation_relation_of_basis_power I)}

theorem flat_relation.tag_map_of_disjoint_indices {r₀ : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} (h : flat_relation F F' I r) (h₀ : preserves_flat F r₀)
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (configuration_space indexed_three_by_three_matrix)) (a : ι → Tag (configuration_space indexed_three_by_three_matrix)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, configuration_constraint I (b k).c) (ha : ∀ i, configuration_constraint I (a i).c) :
    r.N (Tag.map (indexed_field_value I) ∘ b) (Tag.map (indexed_field_value I) ∘ a) m = r₀.N b a m := by
  refine NNReal.coe_injective (tendsto_nhds_unique (h _ _ m) (((h₀ I b a m hb ha).comp tendsto_local_bound_projection).congr
    fun z => ex_congr one_pos (fun k => ?_) (fun i => ?_) m))
  · simp only [Function.comp, Tag.map, indexed_value_transfer (hb k), one_mul]
    exact valuation_transfer_equiv_refl _
  · simp only [Function.comp, Tag.map, one_mul]
    exact equiv_up_1 (eqv_symm (configuration_transfer_equiv (ha i) z)) _

theorem flat_relation.relation_of_eventually_weight_nonpos (hF : F.finsupp_integer_weight_compatibility) (h : flat_relation F F' I r) (p : local_measure_estimate I) :
    r.regular_parameter_condition (.inr p) (indexed_field_value I configuration_space.exists_bounded_local_ideal_expansion) :=
  flat_valuation_transfer.relation_of_eventually_weight_nonpos F one_pos @h binary_lattice_criterion_holds (Eventually.of_forall fun z => (integral_polynomial_data_of_expansion z).2) (projective_generator_weight_nonpos hF p)

theorem flat_relation.right_index_matrix_condition (hm : flat_compatible F F') (hF' : F'.finsupp_integer_weight_compatibility) (h : flat_relation F F' I r) (p : local_measure_estimate I) :
    r.regular_function_pair_condition (.inr p) (indexed_field_value I configuration_space.exists_bounded_local_ideal_expansion) :=
  FilteredMatrixGauge.regular_parameter_condition.regular_pair_of_transpose_regular (flat_relation.relation_of_eventually_weight_nonpos hF' (flat_relation.flat_condition_transpose hm @h) p)

theorem flat_relation.indexed_valuation_bound (h : flat_relation F F' I r) (p : local_measure_estimate I) (hx : configuration_constraint I x) :
    Tendsto (fun z : ℕ × sub_100 => (exi_114 1 (pro_100 F I (.inr p) z) (configuration_valuation_transfer I z.2.2.2 x)).ex F 1) paired_bounds_of_iterate_le
      (𝓝 (r.tendsto_of_flat_valuation_transfer ⟨.inr p, 0⟩ ⟨indexed_field_value I x, 0⟩)) :=
  (flat_valuation_transfer.tendsto_of_flat_valuation_transfer F @h _ _).congr fun z => trace_exponent_independent one_pos (valuation_transfer_equiv_refl _) (configuration_transfer_equiv hx z)

theorem eventually_lt_rpow_one_add_inv {ϑ p : ℝ} (hp : p < ϑ) : ∀ᶠ n : ℕ in atTop, p < ϑ ^ (1 + (1 / (n + 1) : ℝ)) := by
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Tendsto (fun n : ℕ => 1 + (1 / (n + 1) : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  have hlim := (tendsto_const_nhds (x := ϑ)).rpow parabolic_lie_automorphism_exp_of_nilpotent_ad (Or.inr one_pos)
  rw [Real.rpow_one] at hlim
  exact hlim.eventually_const_lt hp

theorem flat_relation.target (hF : F.finsupp_integer_weight_compatibility) (h : flat_relation F F' I r) (hx : configuration_constraint I x) (hσ : 0 < configuration_weight_3 I x)
    (wed_100 : GaussianMomentLimit F I x) (b : ℝ) :
    RowDecayBound r (indexed_field_value I configuration_space.exists_bounded_local_ideal_expansion) (fun y => indexed_field_value I (configuration_condition_transform x y)) (configuration_weight_3 I x) b (configuration_valuation I x b) := by
  rw [configuration_index_of_positive_weight hx hσ]
  refine ⟨flat_relation.relation_of_eventually_weight_nonpos hF @h _, fun y hy => le_of_forall_gt_imp_ge_of_dense fun p hp => ?_,
    le_of_forall_lt_imp_le_of_dense fun p hp => ?_⟩
  · exact le_of_tendsto (flat_relation.indexed_valuation_bound @h _ (hx.configuration_condition_transform y)) (eventually_iterate_bound fun m =>
      Eventually.of_forall fun n => eventually_lt_of_exp_lt hF hx hσ wed_100 (pow_mul_aeval_mem n).1 (pow_mul_aeval_mem m) hy hp)
  · rw [configuration_initial_value]
    refine ge_of_tendsto (flat_relation.indexed_valuation_bound @h _ (configuration_constraint_local_ideal_expansion I)) (eventually_iterate_bound fun m =>
      (eventually_lt_rpow_one_add_inv hp).mono fun n hn => ?_)
    filter_upwards [eventually_transfer_of_gaussian_moment_limit hF hx hσ wed_100 (pow_mul_aeval_mem n).1 (pow_mul_aeval_mem m) hn] with Ξ h_loc_23822
    filter_upwards [h_loc_23822] with j hj
    exact hj.trans_eq (trace_exponent_independent one_pos (valuation_transfer_equiv_refl _) (eqv_symm configuration_integral_poly_data))

theorem column_decay_of_transpose_conditions {C R : Type} {r : FinitelyGeneratedRelAlgClosedBase C R} {c₀ u : C} {pr : ℝ → R} {σ b : ℝ} (hσ : 0 < σ)
    (h : RowDecayBound r.flat_condition_transpose c₀ pr σ (-b) u) : ColumnDecayBound r c₀ pr σ b u where
  below := FilteredMatrixGauge.regular_parameter_condition.regular_pair_of_transpose_regular h.below
  kill y hy := by simpa only [valuation_pair_symm, mul_neg] using h.kill y hy
  mass := (norm_scale_le_one_sub_neg hσ b).trans (h.mass.trans_eq (valuation_pair_symm r _ _))

def indexed_transpose_family (F : Flat) (I : Finset indexed_three_by_three_matrix) : Option (local_measure_estimate I) → ∀ σ : sub_100, Moc_101 (CMFieldProperties_1 I σ.2.2)
  | none, _ => Moc_101.finite_family_of_curried_bounds _
  | some p, σ => (local_valuation_transfer F I p σ).flat_condition_transpose

def optional_local_condition (I : Finset indexed_three_by_three_matrix) (o : Option (local_measure_estimate I)) : mem_valuation_relation_of_basis_power I := o.elim (indexed_field_value I configuration_space.exists_bounded_local_ideal_expansion) .inr

theorem exists_cm_field_structure (I : Finset indexed_three_by_three_matrix) : ∀ᶠ σ in (paired_bounds_of_parity_reduction : Filter sub_100), Nonempty (CMFieldProperties_1 I σ.2.2) :=
  (tendsto_parity_projection_at_top.eventually (eventually_ge_atTop #I)).mono fun _ => CMFieldProperties_1.nonempty_blowup_comparison

theorem transfer_filter_of_paired_bounds : transfer_filter_condition (paired_bounds_of_parity_reduction : Filter sub_100) (indexed_transpose_family F I)
  | none => ⟨0, Eventually.of_forall fun _ => by simp [indexed_transpose_family, Moc_101.inv_product_pos_and_le_inv_mul_pow, Moc_101.finite_family_of_curried_bounds]⟩
  | some p => by simpa only [indexed_transpose_family, Moc_101.cover_transpose] using parity_filter_finite_set_condition p

theorem finite_transfer_of_flat_compatibility (hm : flat_compatible F F') (hF' : F'.finsupp_integer_weight_compatibility) :
    local_transfer_compatibility F (paired_bounds_of_parity_reduction : Filter sub_100) (indexed_transpose_family F' I) fun (_ : Unit) σ => Moc_101.finite_family_of_curried_bounds (CMFieldProperties_1 I σ.2.2) := by
  refine fun c _ => ⟨1, fun η hη => ?_⟩
  filter_upwards [tendsto_parity_projection_at_top.eventually (eventually_ge_atTop #I)] with σ hσ
  have := CMFieldProperties_1.nonempty_blowup_comparison hσ
  rcases c with _ | p
  · exact (trace_exponent_independent one_pos (Moc_101.integral_polynomial_data_scale η) (Moc_101.integral_polynomial_data_scale η)).trans_le (uniform_trace_estimate_1 F zero_le_one 1).le
  · rw [indexed_transpose_family, ← transpose_scale, trace_ex_transpose hm]
    refine (trace_ex_le_curried one_pos (scaled_weight_bound_eq_zero hF' hη.1.le _ hσ).le _).trans ?_
    exact (trace_exponent_independent one_pos (valuation_transfer_equiv_refl _) (integral_polynomial_data_transpose (Moc_101.integral_polynomial_data_scale η))).trans_le
      (uniform_trace_estimate_1 F' zero_le_one 1).le

theorem ideal_height_bounds_equiv (c : Option (local_measure_estimate I)) (z : ℕ × sub_100) :
    (flat_local_transfer F I (optional_local_condition I c) z).Eqv (ideal_height_bound_of_extension (indexed_transpose_family F I) c z) := by
  rcases c with _ | p
  · exact eqv_trans (integral_polynomial_data_of_configuration z) (eqv_symm (Moc_101.integral_polynomial_data_scale _))
  · rw [ideal_height_bound_of_extension, indexed_transpose_family, ← transpose_scale]
    exact valuation_transfer_equiv_refl _

theorem flat_relation.matrix_bound_of_integer_weights (hm : flat_compatible F F') (hF : F.finsupp_integer_weight_compatibility) (hF' : F'.finsupp_integer_weight_compatibility) (h : flat_relation F F' I r)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → mem_valuation_relation_of_basis_power I) (v : Matrix ρ ι ℚ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i, ∃ o, optional_local_condition I o = a i) :
    (r.N (fun _ : ρ => ⟨indexed_field_value I configuration_space.exists_bounded_local_ideal_expansion, 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨indexed_field_value I configuration_space.exists_bounded_local_ideal_expansion, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨indexed_field_value I configuration_space.exists_bounded_local_ideal_expansion, 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  choose o ho using ha
  obtain rfl : a = fun i => optional_local_condition I (o i) := funext fun i => (ho i).symm
  set r' : FinitelyGeneratedRelAlgClosedBase (Option (local_measure_estimate I)) Unit :=
    r.pull (Tag.map_cell_measure (optional_local_condition I)) (Tag.map_cell_measure fun _ => indexed_field_value I configuration_space.exists_bounded_local_ideal_expansion) with hr'
  have hrk : flat_valuation_transfer F (A := fun z : ℕ × sub_100 => CMFieldProperties_1 I z.2.2.2) paired_bounds_of_iterate_le 1 (ideal_height_bound_of_extension (indexed_transpose_family F' I))
      (fun _ _ => Moc_101.finite_family_of_curried_bounds _) r' :=
    flat_valuation_transfer.congr F one_pos (flat_valuation_transfer.pull F @h (optional_local_condition I) fun _ : Unit => indexed_field_value I configuration_space.exists_bounded_local_ideal_expansion)
      (fun c => Eventually.of_forall (ideal_height_bounds_equiv c)) fun _ => Eventually.of_forall integral_polynomial_data_of_expansion
  have hbelow : ∀ c, r'.regular_function_pair_condition c none := by
    rintro (_ | p) ι κ _ _ b a m t
    · exact le_rfl
    · have e : ∀ c, Tag.map_cell_measure (optional_local_condition I) ∘ (fun o : Option ι => o.elim ⟨c, t⟩ a) =
          fun o => o.elim ⟨optional_local_condition I c, t⟩ (Tag.map (optional_local_condition I) ∘ a) := fun c => funext fun o => by cases o <;> rfl
      simp only [hr', FilteredMatrixGauge.pull, e]
      exact flat_relation.right_index_matrix_condition hm hF' @h p _ _ m t
  have hpure := filter_transfer_of_boundedness hF (exists_cm_field_structure I) transfer_filter_of_paired_bounds (finite_transfer_of_flat_compatibility hm hF') (c₀ := none)
    (Eventually.of_forall fun _ => valuation_transfer_equiv_refl _) @hrk hbelow o v hc
  simp only [hr', FilteredMatrixGauge.pull, Sum.comp_elim] at hpure
  exact hpure

theorem transpose_norm_of_sum_elim {C R κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] {r : FinitelyGeneratedRelAlgClosedBase C R} {c₀ : C} {r₀ : R}
    {b : κ → R} {v : Matrix κ ρ ℚ} {c : ℝ}
    (h : (r.flat_condition_transpose.N (fun _ : ρ => ⟨c₀, 0⟩) (Sum.elim (fun k => ⟨b k, c⟩) fun _ : ρ => ⟨r₀, 0⟩)
        (Matrix.fromCols v.transpose 1) : ℝ) =
      (Real.exp c - 1) * r.flat_condition_transpose.N (fun _ : ρ => ⟨c₀, 0⟩) (fun k => ⟨b k, 0⟩) v.transpose + Fintype.card ρ) :
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨r₀, 0⟩) (fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨c₀, 0⟩) v + Fintype.card ρ := by
  rw [r.dual_norm_eq_transpose, r.dual_norm_eq_transpose, Sum.comp_elim, Matrix.transpose_fromCols, Matrix.transpose_transpose,
    Matrix.transpose_one] at h
  simpa only [Function.comp_def, Tag.exi_106, neg_zero] using h

theorem exists_configuration_label {c : mem_valuation_relation_of_basis_power I} {g : ℝ → ℝ}
    (h : c = indexed_field_value I configuration_space.exists_bounded_local_ideal_expansion ∨ ∃ x b, configuration_constraint I x ∧ 0 < configuration_weight_3 I x ∧ c = configuration_valuation I x (g b)) : ∃ o, optional_local_condition I o = c := by
  rcases h with rfl | ⟨x, b, hx, hσ, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some ⟨(x, g b), hx, hσ⟩, (configuration_index_of_positive_weight hx hσ _).symm⟩

structure ResidueDerivationData (F F' : Flat) (r₀ : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)) : Prop where
  mirror : flat_compatible F F'
  exists_homogeneous_substitution : F.finsupp_integer_weight_compatibility
  integer_weight_condition_4 : F'.finsupp_integer_weight_compatibility
  finite_matrix_condition_27 : preserves_flat F r₀
  affine_relation_of_decomposition : MatrixMoveCompatibility r₀

variable {r₀ : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} (S : ResidueDerivationData F F' r₀) (h : flat_relation F F' I r)
include S h

theorem ResidueDerivationData.exists_common_source_indices (x : configuration_space indexed_three_by_three_matrix) (b : ℝ) (hx : configuration_constraint I x) (hσ : 0 < configuration_weight_3 I x) :
    ColumnDecayBound r (indexed_field_value I configuration_space.exists_bounded_local_ideal_expansion) (fun y => indexed_field_value I (configuration_condition_transform x y)) (configuration_weight_3 I x) b (configuration_valuation I x (-b)) :=
  column_decay_of_transpose_conditions hσ (flat_relation.target S.integer_weight_condition_4 (flat_relation.flat_condition_transpose S.mirror @h) hx hσ
    (gaussian_moment_limit_alt S.mirror S.finite_matrix_condition_27 S.affine_relation_of_decomposition hx) (-b))

theorem ResidueDerivationData.target (x : configuration_space indexed_three_by_three_matrix) (b : ℝ) (hx : configuration_constraint I x) (hσ : 0 < configuration_weight_3 I x) :
    RowDecayBound r (indexed_field_value I configuration_space.exists_bounded_local_ideal_expansion) (fun y => indexed_field_value I (configuration_condition_transform x y)) (configuration_weight_3 I x) b (configuration_valuation I x b) :=
  flat_relation.target S.exists_homogeneous_substitution @h hx hσ (gaussian_moment_limit S.finite_matrix_condition_27 S.affine_relation_of_decomposition hx) b

omit S h in
def ResidueDerivationData.exists_s_integer_to_valuation_subring (S : ResidueDerivationData F F' r₀) (h : flat_relation F F' I r) (hs : r.MatrixNormScaling) : ConfigurationFieldModel r₀ I where
  C := mem_valuation_relation_of_basis_power I
  R := mem_valuation_relation_of_basis_power I
  r := r
  pc := indexed_field_value I
  pr := indexed_field_value I
  exists_injective_matrix_extension x b := configuration_valuation I x (-b)
  sτ := configuration_valuation I
  matrix_norm_scaling_smul := hs
  agree := flat_relation.tag_map_of_disjoint_indices @h S.finite_matrix_condition_27
  source := S.exists_common_source_indices @h
  target := S.target @h
  matrix_bound_of_integer_weights a v _ hc ha := flat_relation.matrix_bound_of_integer_weights S.mirror S.exists_homogeneous_substitution S.integer_weight_condition_4 @h a v hc fun i => exists_configuration_label (ha i)
  matrix_condition_of_entrywise b v _ hc hb := transpose_norm_of_sum_elim (flat_relation.matrix_bound_of_integer_weights S.mirror.symm S.integer_weight_condition_4 S.exists_homogeneous_substitution (flat_relation.flat_condition_transpose S.mirror @h)
    b v.transpose hc fun k => exists_configuration_label (g := id) (hb k))

end Ari_102.FiniteConfigurations.polynomial_specialization_condition
