module
public import P.SignOrderDataOfWeights_M46995
public import P.ResidueFrameEstimate_M00577
public import P.UniformizationRowSum_M79874
public import P.UniformizationRowSum_M01645
public import P.ConeOfNonnegativeFamily_M90789
public import P.DenMulMatrixEqOne_M29024

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegrals
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r : ℕ}

omit [Fact p.Prime] in
private theorem measurable_bounded_of_le {f γ : ℝ → ℝ≥0} (hf : Measurable f) (hγ : measurable_bounded_on_fundamental_interval p γ) (hle : ∀ μ, f μ ≤ γ μ) :
    measurable_bounded_on_fundamental_interval p f := by
  refine ⟨hf, ?_⟩
  obtain ⟨B, hB⟩ := hγ.2
  refine ⟨B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (hle μ).trans (hB ⟨μ, hμ, rfl⟩)

omit [Fact p.Prime] in
private theorem measurable_bounded_add {f γ : ℝ → ℝ≥0} (hf : measurable_bounded_on_fundamental_interval p f) (hγ : measurable_bounded_on_fundamental_interval p γ) : measurable_bounded_on_fundamental_interval p (f + γ) := by
  refine ⟨hf.1.add hγ.1, ?_⟩
  obtain ⟨B, hB⟩ := hf.2
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨B + C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact add_le_add (hB ⟨μ, hμ, rfl⟩) (hC ⟨μ, hμ, rfl⟩)

omit [Fact p.Prime] in
private theorem measurable_bounded_smul_1 (k : ℕ) {f : ℝ → ℝ≥0} (hf : measurable_bounded_on_fundamental_interval p f) : measurable_bounded_on_fundamental_interval p (k • f) := by
  have hm : Measurable (k • f) := by
    have : k • f = fun μ => (k : ℝ≥0) * f μ := by
      funext μ
      simp [nsmul_eq_mul]
    rw [this]
    exact measurable_const.mul hf.1
  refine ⟨hm, ?_⟩
  obtain ⟨B, hB⟩ := hf.2
  refine ⟨k • B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact nsmul_le_nsmul_right (hB ⟨μ, hμ, rfl⟩) k

private theorem single_level_projection_bound {ω c : ℝ → ℝ≥0} (hω : measurable_bounded_on_fundamental_interval p ω) (hc : measurable_bounded_on_fundamental_interval p c) (i : Fin (r + 1)) (m : ℕ) :
    InseparableResidueComparison p (com_125.Cone.weighted_characteristic_integral (sign_order_data_of_weights r (com_125.Cone.pri_103 1 ω) (com_125.Cone.pri_103 1 c) i) p m) := by
  have hγ : measurable_bounded_on_fundamental_interval p ((r - (i : ℕ)) • ω + c) := measurable_bounded_add (measurable_bounded_smul_1 _ hω) hc
  have height_bihomogeneous_le : ∀ k μ, sign_order_data_of_weights r (com_125.Cone.pri_103 1 ω) (com_125.Cone.pri_103 1 c) i k μ ≤
      ((r - (i : ℕ)) • ω + c) μ := by
    intro k μ
    simp only [sign_order_data_of_weights, com_125.Cone.pri_103, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp
  have hmeas : ∀ k, Measurable (sign_order_data_of_weights r (com_125.Cone.pri_103 1 ω) (com_125.Cone.pri_103 1 c) i k) := by
    intro k
    have h1 := (measurable_bounded_smul_1 (r - (i : ℕ)) hω).1
    simp only [sign_order_data_of_weights, com_125.Cone.pri_103]
    split_ifs
    · exact h1.add hc.1
    · simp only [_root_.smul_zero, add_zero]
      exact measurable_const
  refine ⟨measurable_bounded_of_le ?_ hγ fun μ => ?_, fun μ hμ => ?_⟩
  · exact ((hmeas m).sub (hmeas (m + 1))).indicator com_125.Cone.mea_101
  · simp only [com_125.Cone.weighted_characteristic_integral, com_125.mat_100]
    exact (Set.indicator_le_self _ _ μ).trans (tsub_le_self.trans (height_bihomogeneous_le m μ))
  · simp only [com_125.Cone.weighted_characteristic_integral, com_125.mat_100]
    exact Set.indicator_of_notMem hμ _

private theorem reindexed_residue_increments {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m, InseparableResidueComparison p (com_125.Cone.weighted_characteristic_integral a p m)) (g : residue_coordinate_space)
    {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) : g • com_125.sum_filtration_increments S n a E = com_125.sum_filtration_increments S n a (prime_power_lift_condition_reindex g E) := by
  rw [com_125.Cone.sum_filtration_increments_eq_sum, com_125.Cone.sum_filtration_increments_eq_sum, smul_finset_sum_character_1]
  exact finset_sum_character_congr_1 fun m hm => (S.equivariant_filtration_of_le (ha m) (Finset.mem_range.1 hm)).eqv g E hE

private theorem homogeneous_span_smul {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α m, InseparableResidueComparison p (com_125.Cone.weighted_characteristic_integral (A α) p m)) (g : residue_coordinate_space) {F : characteristic_locus → σ → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) :
    g • com_125.Cone.homogeneous_mem_span_of_degree_gt S n A F = com_125.Cone.homogeneous_mem_span_of_degree_gt S n A (prime_power_lift_condition_reindex g F) := by
  simp only [com_125.Cone.homogeneous_mem_span_of_degree_gt, smul_finset_sum_character_1]
  exact finset_sum_character_congr_1 fun α _ => reindexed_residue_increments S (hA α) g (((joint_iff_marginals_and_independence (E := fun α ω => F ω α)).1 hF).1 α)

theorem prime_measure_initial_indices {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ 1)} (int_109 : siegel_uniformization_1 Z) {Δ : Type} {Z' : characteristic_locus → Δ}
    (h_loc_13163 : Indep Z Z') :
    ∃ (ι : ℕ ↪ ℕ) (g : residue_coordinate_space), prime_power_lift_condition_reindex g Z = residue_sample_1 ι r ∧
      (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (0 + 1)) ι (r + 1))).filtered_generator_condition (prime_power_lift_condition_reindex g Z') := by
  classical
  obtain ⟨B, hB, hoff⟩ := siegel_uniformization_1.periodic_relation_of_coefficients int_109 h_loc_13163
  have hq : 2 ≤ p ^ 1 := by rw [pow_one]; exact (Fact.out : p.Prime).two_le
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨g, hg, hcov⟩ := FilteredNilpotentGenerators.exists_residue_approximation (q := p ^ 1) (E := fun (α : Fin (r + 1)) ω => Z ω α) hq hB int_109
    (Fin.valEmbedding.trans (Function.Embedding.refl ℕ))
  refine ⟨Function.Embedding.refl ℕ, g⁻¹, ?_, ?_⟩
  · funext ω l
    have h1 := congrFun (hg l) (g.1 ω)
    simp only [prime_power_lift_condition_reindex, Function.comp_apply, Equiv.symm_apply_apply] at h1
    show Z ((g⁻¹ : residue_coordinate_space).1.symm ω) l = exists_valuation_comparison_family (Function.Embedding.refl ℕ) (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p 0) ω
    have h2 : (g⁻¹ : residue_coordinate_space).1.symm ω = g.1 ω := by
      rw [Subgroup.coe_inv, Equiv.Perm.inv_def, Equiv.symm_symm]
    rw [h2, ← h1, exists_valuation_comparison_family, gram_single_eq]
    rfl
  · have h2 : (FilteredNilpotentGenerators.mk g (Finset.univ.image fun α : Fin (r + 1) =>
        sum_sq_norm_inner_matrix_mul_vec_eq (p ^ 1) ((Fin.valEmbedding.trans (Function.Embedding.refl ℕ)) α))).filtered_generator_condition Z' :=
      ⟨hoff.1, hcov ▸ hoff.2⟩
    have h3 := FiniteMeasureModels.filtered_generator_move h2 g⁻¹
    convert h3 using 1
    simp only [FilteredNilpotentGenerators.move, FilteredNilpotentGenerators.extract_weighted_indices, inv_mul_cancel]
    congr 1
    ext x
    simp [prime_measure_indices, Fin.exists_iff]


theorem single_level_cone_projection {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ 1)} (int_109 : siegel_uniformization_1 Z) {ω c : ℝ → ℝ≥0}
    (hω : measurable_bounded_on_fundamental_interval p ω) (hc : measurable_bounded_on_fundamental_interval p c) (g : residue_coordinate_space) (w : marked_geometric_fiber) :
    g • optional_residue_weight S 1 (sign_order_data_of_weights r (com_125.Cone.pri_103 1 ω) (com_125.Cone.pri_103 1 c)) Z w =
      optional_residue_weight S 1 (sign_order_data_of_weights r (com_125.Cone.pri_103 1 ω) (com_125.Cone.pri_103 1 c)) (prime_power_lift_condition_reindex g Z) w := by
  have hA : ∀ (i : Fin (r + 1)) m,
      InseparableResidueComparison p (com_125.Cone.weighted_characteristic_integral (sign_order_data_of_weights r (com_125.Cone.pri_103 1 ω) (com_125.Cone.pri_103 1 c) i) p m) :=
    single_level_projection_bound hω hc
  cases w with
  | none =>
    exact homogeneous_span_smul S (fun α m => hA (Fin.rev α) m) g int_109
  | some v =>
    exact homogeneous_span_smul S hA g (witt_coefficient_submodule_membership.uniformization_int_smul int_109 _)


end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegrals
