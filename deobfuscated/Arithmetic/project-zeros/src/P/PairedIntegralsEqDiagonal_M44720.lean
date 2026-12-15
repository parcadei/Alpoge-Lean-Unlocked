module

public import P.DisjointAverageNormDistBounds_M65106
public import P.LocalComponentLifting_M74226
import P.ExistsUniformTraceBound_M37829
import P.RepresentsUltralimitScalarAction_M58294
import P.NormKroneckerEqMul_M07387

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K] {G : Type} [Group G]
def ultrafilter_bounded {I : Type} (𝒰 : Ultrafilter I) {N : I → Fin_101.{0} K} (x : ∀ i, (N i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).prime_weight_bound_of_uniform_estimate A) ≤ ε
structure SubobjectUltraproduct {I : Type} (𝒰 : Ultrafilter I) (N : I → Fin_101.{0} K) (Ω : Fin_101.{0} K) where
  cls : ∀ (ι : Type) [Fintype ι], (∀ i, (N i).Sub ι) → Ω.Sub ι
  surj : ∀ ι [Fintype ι], Function.Surjective (cls ι)
  class_inf : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊓ T i) = cls ι S ⊓ cls ι T
  submodule_transfer_sup : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊔ T i) = cls ι S ⊔ cls ι T
  submodule_family_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls κ (fun i => (S i).map t) = (cls ι S).map t
  matrix_map_commutes_with_family : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls ι (fun i => (S i).exi_108 t) = (cls κ S).exi_108 t
  class_top : ∀ ι [Fintype ι], cls ι (fun _ => ⊤) = ⊤
  submodule_transfer_invariant_eq : ∀ ι [Fintype ι] S, Fin_101.eta_100 (cls ι S) = exists_pointwise_ultrafilter_limit 𝒰 fun i => Fin_101.eta_100 (S i)
  lim : (∀ i, (N i).F) → Ω.F
  ultrafilter_step : ∀ x, ultrafilter_bounded 𝒰 x → ∀ t, (lim x).step t = ⨅ s ∈ Set.Iio t, cls Unit fun i => (x i).step s
variable {I : Type} {𝒰 : Ultrafilter I} {N N' : I → Fin_101.{0} K} {M Ω Ω' : Fin_101.{0} K}
private theorem formally_etale_derivation_extension {ι : Type} [Fintype ι] (s : Set I) (f : ∀ i ∈ s, (N i).Sub ι) :
    ∃ F : ∀ i, (N i).Sub ι, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else ⊤, fun i hi => dite_eq_left hi⟩
theorem exists_subobject_ultraproduct (𝒰 : Ultrafilter I) (N : I → Fin_101.{0} K) (h : ∀ i, (N i).paired_integrals_eq_diagonal = 1) :
    ∃ Ω, Nonempty (SubobjectUltraproduct 𝒰 N Ω) := by
  obtain ⟨Ω, ⟨V⟩⟩ := Fin_101.exists_complete_valued_lattice_ultraproduct_1 𝒰 N 1 fun i => (h i).le
  exact ⟨Ω, ⟨⟨fun ι _ => V.exists_multiple_of_eigenvalue_mem, fun ι _ => V.surjective_quotient_comp_left, fun ι _ => V.class_inf,
    fun ι _ => V.submodule_transfer_sup, V.submodule_family_map, V.matrix_map_commutes_with_family, fun ι _ => V.class_top, fun ι _ => V.submodule_transfer_invariant_eq, V.uniform_bound_of_projective_generators,
    fun _ hx => (V.submodule_ultraproduct_quotient Unit).ultrafilter_step hx⟩⟩⟩
namespace SubobjectUltraproduct
variable (U : SubobjectUltraproduct 𝒰 N Ω) (h : ∀ i, (N i).paired_integrals_eq_diagonal = 1)
theorem closure_bot (ι : Type) [Fintype ι] : U.cls ι (fun _ => ⊥) = ⊥ := by
  simpa using U.submodule_family_map (0 : Matrix ι ι K) fun _ => ⊤
private theorem exists_map_product_class : ∃ φ : (int_102.wei_100 fun i => (N i).toint_102).Hom Ω.toint_102,
    ∀ ι [Fintype ι] S, φ.app ι (int_102.product_subobject_1 S) = U.cls ι S := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι (int_102.weighted_product_component A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩,
    fun t A => ?_, fun t A => ?_⟩, fun ι _ S => congrArg _ (int_102.components_of_assembled_submodule S)⟩
  all_goals
    try obtain ⟨S, rfl⟩ := int_102.product_submodule_bijective.2 A
    try obtain ⟨T, rfl⟩ := int_102.product_submodule_bijective.2 B
  · simp only [← int_102.product_subobject_sup, int_102.components_of_assembled_submodule]; exact U.submodule_transfer_sup ι S T
  · simp only [← int_102.product_subobject_inf_1, int_102.components_of_assembled_submodule]; exact U.class_inf ι S T
  · simp only [← int_102.product_subobject_top_1, int_102.components_of_assembled_submodule]; exact U.class_top ι
  · simp only [← int_102.product_subobject_bot_1, int_102.components_of_assembled_submodule]; exact U.closure_bot ι
  · show U.cls _ (int_102.weighted_product_component _) = (U.cls _ (int_102.weighted_product_component _)).map t
    simpa only [← int_102.product_subobject_commutes_with_map, int_102.components_of_assembled_submodule] using U.submodule_family_map t S
  · show U.cls _ (int_102.weighted_product_component _) = (U.cls _ (int_102.weighted_product_component _)).exi_108 t
    simpa only [← int_102.product_subobject_matrix_map, int_102.components_of_assembled_submodule] using U.matrix_map_commutes_with_family t S
include h in
theorem exists_ultraproduct_quotient_realization : ∃ V : Fin_101.UltraproductQuotient 𝒰 N Ω, (∀ ι [Fintype ι] S, V.exists_multiple_of_eigenvalue_mem S = U.cls ι S) ∧
    ∀ x, ultrafilter_bounded 𝒰 x → V.uniform_bound_of_projective_generators x = U.lim x := by
  obtain ⟨φ, hφ⟩ := U.exists_map_product_class
  refine ⟨⟨φ, fun ι _ B => ?_, fun ι _ S A hA => ?_, 1, .of_forall fun i => (h i).le⟩, hφ,
    fun x hx => ?_⟩
  · obtain ⟨S, rfl⟩ := U.surj ι B
    exact ⟨_, hφ ι S⟩
  · obtain rfl : A = int_102.product_subobject_1 S := int_102.Sub.ext fun x => (hA x).trans int_102.mem_pi_submodule_iff.symm
    rw [hφ]; exact U.submodule_transfer_invariant_eq ι S
  · refine Mri_100.ext (funext fun t => ?_)
    rw [CompleteValuedLattice.UltraproductQuotient.ultrafilter_step _ hx, U.ultrafilter_step x hx]
    simp only [Fin_101.UltraproductQuotient.submodule_quotient_class_eq_ultraproduct, Fin_101.UltraproductQuotient.exists_multiple_of_eigenvalue_mem, hφ]
include U h
theorem paired_integrals_eq_diagonal : Ω.paired_integrals_eq_diagonal = 1 :=
  let ⟨V, _⟩ := U.exists_ultraproduct_quotient_realization h
  tendsto_nhds_unique V.tendsto_scaled_residue_pairing (by simp only [h]; exact tendsto_const_nhds)
theorem tendsto_bilinear_form_1 {x y} (hx : ultrafilter_bounded 𝒰 x) (hy : ultrafilter_bounded 𝒰 y) :
    Tendsto (fun i => matrix_family_bilinear_form (x i) (y i)) 𝒰 (𝓝 (matrix_family_bilinear_form (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, hV⟩ := U.exists_ultraproduct_quotient_realization h
  rw [← hV x hx, ← hV y hy]; exact CompleteValuedLattice.UltraproductQuotient.tendsto_bilinear_form_1 _ hx hy
theorem tendsto_dist_lift {x y} (hx : ultrafilter_bounded 𝒰 x) (hy : ultrafilter_bounded 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, hV⟩ := U.exists_ultraproduct_quotient_realization h
  rw [← hV x hx, ← hV y hy]; exact CompleteValuedLattice.UltraproductQuotient.tendsto_dist_lift _ hx hy
theorem tendsto_projective_generators {x} (hx : ultrafilter_bounded 𝒰 x) : Tendsto (fun i => (x i).mul_volume_ball_le_lintegral_of_circle_average) 𝒰 (𝓝 (U.lim x).mul_volume_ball_le_lintegral_of_circle_average) := by
  obtain ⟨V, -, hV⟩ := U.exists_ultraproduct_quotient_realization h
  rw [← hV x hx]; exact CompleteValuedLattice.UltraproductQuotient.tendsto_projective_generators _ hx
theorem ultralimit_pair_add {x y} (hx : ultrafilter_bounded 𝒰 x) (hy : ultrafilter_bounded 𝒰 y) :
    U.lim (fun i => x i ⊞₂ y i) = U.lim x ⊞₂ U.lim y := by
  obtain ⟨V, -, hV⟩ := U.exists_ultraproduct_quotient_realization h
  obtain ⟨hb, e⟩ := (V.submodule_ultraproduct_quotient Unit).ultralimit_pair_add hx hy
  rw [← hV x hx, ← hV y hy, ← hV _ hb]; exact e
theorem projective_generator_scaling (t : ℝ≥0) {x} (hx : ultrafilter_bounded 𝒰 x) : U.lim (fun i => t • x i) = t • U.lim x := by
  obtain ⟨V, -, hV⟩ := U.exists_ultraproduct_quotient_realization h
  obtain ⟨hs, e⟩ := (V.submodule_ultraproduct_quotient Unit).projective_generator_scaling hx (tendsto_const_nhds (x := t))
  rw [← hV x hx, ← hV _ hs]; exact e
theorem projective_weight_bound_eq (A : ℝ≥0) {x} (hx : ultrafilter_bounded 𝒰 x) :
    U.lim (fun i => (x i).prime_weight_bound_of_uniform_estimate A) = (U.lim x).prime_weight_bound_of_uniform_estimate A := by
  obtain ⟨V, -, hV⟩ := U.exists_ultraproduct_quotient_realization h
  have hc : ultrafilter_bounded 𝒰 fun i => (x i).prime_weight_bound_of_uniform_estimate A :=
    ContinuousIntegration_3.ultrafilter_family_condition.scale_radius_of_rounded_steps (.of_forall fun i => Mri_100.bounded_filtration_truncate _ A)
  rw [← hV x hx, ← hV _ hc]; exact CompleteValuedLattice.UltraproductQuotient.projective_weight_bound_eq _ hx A
private theorem ultralimit_inductive_mean {x : ℕ → ∀ i, (N i).F} (hx : ∀ n, ultrafilter_bounded 𝒰 (x n)) (n : ℕ) :
    ultrafilter_bounded 𝒰 (fun i => inductive_mean (fun k => x k i) n) ∧
      U.lim (fun i => inductive_mean (fun k => x k i) n) = inductive_mean (fun k => U.lim (x k)) n := by
  obtain ⟨V, -, -⟩ := U.exists_ultraproduct_quotient_realization h
  have residue_approximation_of_discrete_norm (c : ℝ≥0) {y : ∀ i, (N i).F} (hy : ultrafilter_bounded 𝒰 y) : ultrafilter_bounded 𝒰 fun i => c • y i :=
    ((V.submodule_ultraproduct_quotient Unit).projective_generator_scaling hy tendsto_const_nhds).1
  induction n with
  | zero => exact ⟨hx 0, rfl⟩
  | succ n ih =>
    have ht : 1 / ((n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)⟩
    simp only [inductive_mean, geodesic_eq_weighted_pair _ _ ht]
    have ha := residue_approximation_of_discrete_norm (1 - 1 / ((n : ℝ) + 2)).toNNReal ih.1
    have hb := residue_approximation_of_discrete_norm (1 / ((n : ℝ) + 2)).toNNReal (hx (n + 1))
    refine ⟨((V.submodule_ultraproduct_quotient Unit).ultralimit_pair_add ha hb).1, ?_⟩
    rw [U.ultralimit_pair_add h ha hb, U.projective_generator_scaling h _ ih.1, U.projective_generator_scaling h _ (hx _), ih.2]
theorem ultrafilter_bounded_coordinate_limit {x : ℕ → ∀ i, (N i).F} (hx : ultrafilter_bounded 𝒰 (x 0)) (he : ∀ i, sequence_condition fun n => x n i)
    (hl : ∀ n i, (x n i).exists_computable_theta_level = (x 0 i).exists_computable_theta_level) (lie_bracket_eq_zero_of_ne : sequence_condition fun n => U.lim (x n)) :
    ultrafilter_bounded 𝒰 (fun i => transcendence_under_algebraic_extension fun n => x n i) ∧
      U.lim (fun i => transcendence_under_algebraic_extension fun n => x n i) = transcendence_under_algebraic_extension fun n => U.lim (x n) := by
  obtain ⟨V, -, -⟩ := U.exists_ultraproduct_quotient_realization h
  have hxn n : ultrafilter_bounded 𝒰 (x n) := Mri_100.ultrafilter_family_condition.ultrafilter_family_condition_congr hx (.of_forall (hl n))
  obtain ⟨B, hB⟩ : ∃ B, ∀ᶠ i in (𝒰 : Filter I), isi_100 (x 0 i) ^ 2 < B :=
    ⟨_, (((V.submodule_ultraproduct_quotient Unit).tendsto_scaled_values_of_submodule_limit hx).pow 2).eventually (gt_mem_nhds (lt_add_one _))⟩
  have mab_100 n : ∀ᶠ i in (𝒰 : Filter I),
      dist (transcendence_under_algebraic_extension fun k => x k i) (inductive_mean (fun k => x k i) n) ≤ √(B / (n + 1)) :=
    hB.mono fun i hi => by
    rw [dist_comm]
    refine (le_abs_self _).trans (Real.abs_le_sqrt (((he i).inductive_mean_dist_sq_le_1 n).trans ?_))
    gcongr
    exact (((he i).squared_norm_difference_identity 0).trans_le (sub_le_self _ (sq_nonneg _))).trans hi.le
  have hr : Tendsto (fun n : ℕ => √(B / (n + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).sqrt
  have hT : ultrafilter_bounded 𝒰 fun i => transcendence_under_algebraic_extension fun k => x k i := Mri_100.ultrafilter_family_condition.limit_model_of_dist_div_tendsto_zero fun ε hε => by
    obtain ⟨n, hn⟩ := (hr.eventually (ge_mem_nhds hε)).exists
    exact ⟨_, (U.ultralimit_inductive_mean h hxn n).1, (mab_100 n).mono fun i hi => hi.trans hn⟩
  refine ⟨hT, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hr)) lie_bracket_eq_zero_of_ne.tendsto_of_controlled_product⟩
  rw [← (U.ultralimit_inductive_mean h hxn n).2, dist_comm]
  exact le_of_tendsto (U.tendsto_dist_lift h hT (U.ultralimit_inductive_mean h hxn n).1) (mab_100 n)
theorem base_preserving_action_on_lattice (Γ : I → Subgroup G) (hΓ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ Γ i)
    (b : ∀ i, AdmissibleSubobjectAction (Γ i) (N i)) :
    ∃ a : AdmissibleSubobjectAction G Ω, ∀ g ι [Fintype ι] (S T : ∀ i, (N i).Sub ι),
      (∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, T i = ((b i).hom ⟨g, hg⟩).app ι (S i)) →
      U.cls ι T = (a.hom g).app ι (U.cls ι S) := by
  classical
  obtain ⟨V, hV, -⟩ := U.exists_ultraproduct_quotient_realization h
  obtain ⟨B, hB⟩ := V.base_preserving_action_on_lattice fun i => (⟨(b i).toAdmissibleSubobjectAction, (b i).eta_100⟩ : Fin_101.AdmissibleSubobjectAction (Γ i) (N i))
  let π : G → ∀ i, Γ i := fun g i => if hg : g ∈ Γ i then ⟨g, hg⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, π g i = ⟨g, hg⟩ :=
    fun g => (hΓ g).mono fun i hg => ⟨hg, dite_eq_left hg⟩
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ A => ?_, fun g g' ι _ A => ?_⟩, fun g => B.eta_100 (π g)⟩,
    fun g ι _ S T hT => ?_⟩
  · rw [show π 1 = 1 from funext fun i => dite_eq_left (Γ i).one_mem]; exact B.one ι A
  · obtain ⟨S, rfl⟩ := V.surjective_quotient_comp_left A
    simp only [hB]
    exact V.cls_eq_of_eventually_eq (((hπ g).and (hπ g')).mono fun i ⟨⟨hg, e⟩, hg', e'⟩ => by
      rw [e, e', show π (g * g') i = ⟨g, hg⟩ * ⟨g', hg'⟩ from dite_eq_left ((Γ i).mul_mem hg hg')]
      exact (b i).mul _ _ ι _)
  · rw [← hV, ← hV]; show V.exists_multiple_of_eigenvalue_mem T = (B.hom (π g)).app ι (V.exists_multiple_of_eigenvalue_mem S); rw [hB]
    exact V.cls_eq_of_eventually_eq ((hT.and (hπ g)).mono fun i ⟨⟨hg, e⟩, hg', e'⟩ => by rw [e, e'])
theorem exists_ultraproduct_submodule_map (s : Set I) (hs : s ∈ 𝒰) (d : ∀ i ∈ s, Fin_101.MeasurePreservingSubmoduleMap M (N i)) :
    ∃ D : Fin_101.MeasurePreservingSubmoduleMap M Ω, (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι),
        (∀ i (hi : i ∈ s), T i = (d i hi).transfer_invariant_valuation_predicate ι S) → D.transfer_invariant_valuation_predicate ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = (d i hi).adjoint_sub_eq_smul_imaginary_unit x) →
        ultrafilter_bounded 𝒰 y ∧ D.adjoint_sub_eq_smul_imaginary_unit x = U.lim y := by
  obtain ⟨V, hV, hl⟩ := U.exists_ultraproduct_quotient_realization h
  choose F hF using fun (ι : Type) (_ : Fintype ι) (A : M.Sub ι) =>
    formally_etale_derivation_extension s fun i hi => (d i hi).transfer_invariant_valuation_predicate ι A
  have ev : ∀ {ι : Type} [Fintype ι] {X Y : ∀ i, (N i).Sub ι}, (∀ i ∈ s, X i = Y i) →
      V.exists_multiple_of_eigenvalue_mem X = V.exists_multiple_of_eigenvalue_mem Y := fun e => V.cls_eq_of_eventually_eq (Filter.mem_of_superset hs e)
  have le : ∀ {ι : Type} [Fintype ι] {X Y : ∀ i, (N i).Sub ι}, (∀ i ∈ s, X i ≤ Y i) →
      V.exists_multiple_of_eigenvalue_mem X ≤ V.exists_multiple_of_eigenvalue_mem Y := fun {_ _ X Y} e =>
    (ev (Y := X ⊓ Y) fun i hi => (inf_eq_left.2 (e i hi)).symm).le.trans (V.witt_list_bound_mono inf_le_right)
  let D : Fin_101.MeasurePreservingSubmoduleMap M Ω := ⟨fun ι _ => ⟨fun A => V.exists_multiple_of_eigenvalue_mem (F ι _ A), fun A B e =>
      le fun i hi => by simpa only [hF _ _ _ _ hi] using ((d i hi).transfer_invariant_valuation_predicate ι).mono e⟩,
    fun ι _ A => by
      show Fin_101.eta_100 (V.exists_multiple_of_eigenvalue_mem _) = _
      rw [V.submodule_transfer_invariant_eq, ultrafilter_limit_congr (g := fun _ => Fin_101.eta_100 A) (Filter.mem_of_superset hs fun i hi =>
        ((congrArg Fin_101.eta_100 (hF _ _ _ _ hi)).trans ((d i hi).rank_transport_eq ι A) :)), ultrafilter_limit_const],
    fun ι _ => (ev fun i hi => by rw [hF _ _ _ _ hi]; exact (d i hi).top_valuation_decomposition ι).trans V.class_top,
    fun t A => by
      show (V.exists_multiple_of_eigenvalue_mem _).map t ≤ V.exists_multiple_of_eigenvalue_mem _
      rw [← V.submodule_family_map]
      exact le fun i hi => by simpa only [hF _ _ _ _ hi] using (d i hi).map_le t A,
    fun t B => by
      show V.exists_multiple_of_eigenvalue_mem _ ≤ (V.exists_multiple_of_eigenvalue_mem _).exi_108 t
      rw [← V.matrix_map_commutes_with_family]
      exact le fun i hi => by simpa only [hF _ _ _ _ hi] using (d i hi).le_comap t B,
    fun A B => by
      show V.exists_multiple_of_eigenvalue_mem _ = (V.exists_multiple_of_eigenvalue_mem _).sum_index_submodule (V.exists_multiple_of_eigenvalue_mem _)
      rw [← V.ultralimit_sum_submodules]; exact ev fun i hi => by simp only [hF _ _ _ _ hi, (d i hi).transfer_sum_index]⟩
  refine ⟨D, fun ι _ S T hT => ?_, fun x y hy => ?_⟩
  · rw [← hV]; exact ev fun i hi => by rw [hF _ _ _ _ hi, hT i hi]
  have ht : ultrafilter_bounded 𝒰 y := Mri_100.ultrafilter_family_condition.ultrafilter_condition_of_eventually_eq (μ := x.exists_computable_theta_level)
    (Filter.mem_of_superset hs fun i hi => (hy i hi ▸ theta_level_mul_imaginary_unit _ x :))
  refine ⟨ht, ?_⟩
  rw [← hl y ht]
  refine Mri_100.ext (funext fun a => ?_)
  rw [CompleteValuedLattice.UltraproductQuotient.ultrafilter_step _ ht, (D.adjoint_sub_eq_smul_imaginary_unit x).left]
  exact iInf_congr fun b => iInf_congr fun _ => ev fun i hi => by rw [hF _ _ _ _ hi, hy i hi]; rfl
theorem exists_group_hom_of_mul_on_points (s : Set I) (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toint_102.Hom (N i).toint_102)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), Fin_101.eta_100 (M := N i) ((φ i hi).app ι S) = Fin_101.eta_100 S) :
    ∃ Φ : M.toint_102.Hom Ω.toint_102, ∀ ι [Fintype ι] (S : M.Sub ι),
      Fin_101.eta_100 (M := Ω) (Φ.app ι S) = Fin_101.eta_100 S ∧
      ∀ T : ∀ i, (N i).Sub ι, (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) →
        Φ.app ι S = U.cls ι T := by
  obtain ⟨V, hV, -⟩ := U.exists_ultraproduct_quotient_realization h
  choose F hF using fun (ι : Type) (_ : Fintype ι) (A : M.Sub ι) =>
    formally_etale_derivation_extension s fun i hi => (φ i hi).app ι A
  have ev : ∀ {ι : Type} [Fintype ι] {X Y : ∀ i, (N i).Sub ι}, (∀ i ∈ s, X i = Y i) →
      U.cls ι X = U.cls ι Y := fun e => by
    rw [← hV, ← hV]; exact V.cls_eq_of_eventually_eq (Filter.mem_of_superset hs e)
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι (F ι _ A), fun A B => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact map_sup _ A B).trans (U.submodule_transfer_sup ι _ _)⟩,
      fun A B => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact map_inf _ A B).trans (U.class_inf ι _ _)⟩,
      (ev fun i hi => by rw [hF _ _ _ _ hi]; exact map_top _).trans (U.class_top ι),
      (ev fun i hi => by rw [hF _ _ _ _ hi]; exact map_bot _).trans (U.closure_bot ι)⟩,
    fun t A => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact (φ i hi).map_polynomial_action t A).trans (U.submodule_family_map t _),
    fun t A => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact (φ i hi).matrix_identity_2 t A).trans (U.matrix_map_commutes_with_family t _)⟩,
    fun ι _ S => ⟨(U.submodule_transfer_invariant_eq ι _).trans ((ultrafilter_limit_congr (g := fun _ => Fin_101.eta_100 S)
      (Filter.mem_of_superset hs fun i hi =>
        ((congrArg Fin_101.eta_100 (hF _ _ _ _ hi)).trans (hφ i hi ι S) :))).trans (ultrafilter_limit_const _)),
      fun T hT => ev fun i hi => by rw [hF _ _ _ _ hi, hT i hi]⟩⟩
private theorem ultraproduct_map_compatibility (U' : SubobjectUltraproduct 𝒰 N' Ω') (d : ∀ i, Fin_101.MeasurePreservingSubmoduleMap (N i) (N' i)) (D : Fin_101.MeasurePreservingSubmoduleMap Ω Ω')
    (hD : ∀ ι [Fintype ι] S, D.transfer_invariant_valuation_predicate ι (U.cls ι S) = U'.cls ι fun i => (d i).transfer_invariant_valuation_predicate ι (S i))
    {x} (hx : ultrafilter_bounded 𝒰 x) :
    D.adjoint_sub_eq_smul_imaginary_unit (U.lim x) = U'.lim fun i => (d i).adjoint_sub_eq_smul_imaginary_unit (x i) := by
  obtain ⟨V, hV, hl⟩ := U.exists_ultraproduct_quotient_realization h
  obtain ⟨V', hV', hl'⟩ := U'.exists_ultraproduct_quotient_realization fun i => (total_mass_eq_of_measure_map (d i)).trans (h i)
  have hy : ultrafilter_bounded 𝒰 fun i => (d i).adjoint_sub_eq_smul_imaginary_unit (x i) := Mri_100.ultrafilter_family_condition.ultrafilter_family_condition_congr hx (.of_forall fun i => theta_level_mul_imaginary_unit _ _)
  rw [← hl x hx, ← hl' _ hy]
  exact V.ultraproduct_map_compatibility V' d (fun ι _ S => by rw [hV, hV', hD]) hx
theorem ultralimit_preserves_valuation (U' : SubobjectUltraproduct 𝒰 N' Ω') (d : ∀ i, Fin_101.MeasurePreservingSubmoduleMap (N i) (N' i)) :
    ∃ D : Fin_101.MeasurePreservingSubmoduleMap Ω Ω',
      (∀ ι [Fintype ι] S, D.transfer_invariant_valuation_predicate ι (U.cls ι S) = U'.cls ι fun i => (d i).transfer_invariant_valuation_predicate ι (S i)) ∧
      ∀ x, ultrafilter_bounded 𝒰 x → D.adjoint_sub_eq_smul_imaginary_unit (U.lim x) = U'.lim fun i => (d i).adjoint_sub_eq_smul_imaginary_unit (x i) := by
  obtain ⟨V, hV, -⟩ := U.exists_ultraproduct_quotient_realization h
  obtain ⟨V', hV', -⟩ := U'.exists_ultraproduct_quotient_realization fun i => (total_mass_eq_of_measure_map (d i)).trans (h i)
  obtain ⟨D, hD⟩ := V.exists_ultraproduct_submodule_map V' d
  have hD' : ∀ ι [Fintype ι] S, D.transfer_invariant_valuation_predicate ι (U.cls ι S) = U'.cls ι fun i => (d i).transfer_invariant_valuation_predicate ι (S i) :=
    fun ι _ S => by rw [← hV, ← hV', hD]
  exact ⟨D, hD', fun x hx => U.ultraproduct_map_compatibility h U' d D hD' hx⟩
end SubobjectUltraproduct
theorem ultrafilter_bounded.box {x y : ∀ i, (N i).F} (_h : ∀ i, (N i).paired_integrals_eq_diagonal = 1) (hx : ultrafilter_bounded 𝒰 x)
    (hy : ultrafilter_bounded 𝒰 y) :
    ultrafilter_bounded 𝒰 fun i => x i ⊞₂ y i := ContinuousIntegration_3.ultrafilter_family_condition.box hx hy
theorem ultrafilter_bounded.const (x : M.F) : ultrafilter_bounded 𝒰 (N := fun _ => M) fun _ => x :=
  Mri_100.ultrafilter_family_condition.ultrafilter_condition_of_eventually_eq (.of_forall fun _ => rfl)
theorem ultrafilter_bounded.ultrafilter_family_condition_congr {x : ∀ i, (N i).F} {y : ∀ i, (N' i).F} (hx : ultrafilter_bounded 𝒰 x)
    (h : ∀ i, (y i).exists_computable_theta_level = (x i).exists_computable_theta_level) :
    ultrafilter_bounded 𝒰 y := Mri_100.ultrafilter_family_condition.ultrafilter_family_condition_congr hx (.of_forall h)

structure ScaleUltraproductExtension (𝒰 : Ultrafilter I) (S T : ScaleStepHypotheses K G) extends Ext S T where
  U : SubobjectUltraproduct 𝒰 (fun _ => S.src.M) T.src.M
  U' : SubobjectUltraproduct 𝒰 (fun _ => S.tgt.M) T.tgt.M
  hom_app_eq_const : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A
  hom_app_eq_const_prime : ∀ ι [Fintype ι] A, i'.hom.app ι A = U'.cls ι fun _ => A
  act : ∀ g ι [Fintype ι] A,
    (T.src.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (S.src.a.hom g).app ι (A n)
  act' : ∀ g ι [Fintype ι] A,
    (T.tgt.a.hom g).app ι (U'.cls ι A) = U'.cls ι fun n => (S.tgt.a.hom g).app ι (A n)
  transfer_invariant_valuation_predicate : ∀ ι [Fintype ι] A, T.d.transfer_invariant_valuation_predicate ι (U.cls ι A) = U'.cls ι fun n => S.d.transfer_invariant_valuation_predicate ι (A n)
private theorem embedding_eq_constant_limit {O : ProbabilityAction K G} {b : AdmissibleSubobjectAction G Ω} (U : SubobjectUltraproduct 𝒰 (fun _ => O.M) Ω) (i : AdmissibleActionHom O.a b)
    (hi : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) (x) :
    i.adjoint_sub_eq_smul_imaginary_unit x = U.lim fun _ => x := by
  obtain ⟨V, hc, hl⟩ := U.exists_ultraproduct_quotient_realization fun _ => O.one
  refine .trans ?_ ((V.induced_map_apply (fun _ => (AdmissibleActionHom.exists_root_reflection_matrix O.a).siegel_value_le_of_polynomial_map.toMeasurePreservingSubmoduleMap) x).trans
    (hl _ (.const x)))
  exact Mri_100.ext (funext fun _ => (hi Unit _).trans (hc Unit _).symm)
private theorem exists_equivariant_class_embedding (𝒰 : Ultrafilter I) (O : ProbabilityAction K G) :
    ∃ (P : ProbabilityAction K G) (U : SubobjectUltraproduct 𝒰 (fun _ => O.M) P.M) (i : AdmissibleActionHom O.a P.a),
      (∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) ∧
      ∀ g ι [Fintype ι] A,
        (P.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) := by
  obtain ⟨Ω, ⟨U⟩⟩ := exists_subobject_ultraproduct 𝒰 (fun _ => O.M) fun _ => O.one
  obtain ⟨a, ha⟩ := U.base_preserving_action_on_lattice (fun _ => O.one) (fun _ => ⊤)
    (fun _ => .of_forall fun _ => trivial) fun _ => O.a.comp (⊤ : Subgroup G).subtype
  obtain ⟨Φ, hΦ⟩ := U.exists_group_hom_of_mul_on_points (fun _ => O.one) Set.univ univ_mem (fun _ _ => (AdmissibleActionHom.exists_root_reflection_matrix O.a).hom)
    fun _ _ _ _ _ => rfl
  have hd : ∀ ι [Fintype ι] A, Φ.app ι A = U.cls ι fun _ => A := fun ι _ A =>
    (hΦ ι A).2 (fun _ => A) fun _ _ => rfl
  exact ⟨⟨Ω, a, U.paired_integrals_eq_diagonal fun _ => O.one⟩, U, ⟨Φ, fun ι _ A => (hΦ ι A).1, fun g ι _ A => by
    rw [hd, hd]; exact ha g ι _ _ (.of_forall fun _ => ⟨trivial, rfl⟩)⟩, hd,
    fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm⟩
theorem exists_scale_ultraproduct_extension (𝒰 : Ultrafilter I) (S : ScaleStepHypotheses K G) : ∃ T, Nonempty (ScaleUltraproductExtension 𝒰 S T) := by
  obtain ⟨P, U, i, hi, ha⟩ := exists_equivariant_class_embedding 𝒰 S.src
  obtain ⟨P', U', i', hi', ha'⟩ := exists_equivariant_class_embedding 𝒰 S.tgt
  obtain ⟨D, hD, hl⟩ := U.ultralimit_preserves_valuation (fun _ => S.src.one) U' fun _ => S.d.toMeasurePreservingSubmoduleMap
  refine ⟨⟨P, P', D, fun g ι _ A => ?_⟩, ⟨⟨i, i', fun x => ?_⟩, U, U', hi, hi', ha, ha', hD⟩⟩
  · obtain ⟨B, rfl⟩ := U.surj ι A
    rw [ha, hD, hD, ha']
    exact congrArg (U'.cls ι) (funext fun n => S.d.modular_action_equivariance g ι (B n))
  · rw [embedding_eq_constant_limit U i hi, embedding_eq_constant_limit U' i' hi']
    exact hl _ (.const x)
namespace ScaleUltraproductExtension
variable {S T : ScaleStepHypotheses K G} (E : ScaleUltraproductExtension 𝒰 S T)
theorem embedding_eq_constant_limit_1 (x) : E.i.adjoint_sub_eq_smul_imaginary_unit x = E.U.lim fun _ => x :=
  embedding_eq_constant_limit E.U E.i E.hom_app_eq_const x
theorem embedding_eq_constant_ultralimit (x) : E.i'.adjoint_sub_eq_smul_imaginary_unit x = E.U'.lim fun _ => x :=
  embedding_eq_constant_limit E.U' E.i' E.hom_app_eq_const_prime x
theorem ultraproduct_action_eq_componentwise_map (g) {x} (hx : ultrafilter_bounded 𝒰 x) :
    T.src.a.adjoint_sub_eq_smul_imaginary_unit g (E.U.lim x) = E.U.lim fun n => S.src.a.adjoint_sub_eq_smul_imaginary_unit g (x n) := by
  obtain ⟨V, hc, hl⟩ := E.U.exists_ultraproduct_quotient_realization fun _ => S.src.one
  rw [← hl _ hx, ← hl (fun n => S.src.a.adjoint_sub_eq_smul_imaginary_unit g (x n)) (hx.ultrafilter_family_condition_congr fun n => Fin_101.map_preserves_theta_level _ _ (x n))]
  exact V.ultraproduct_action_eq_componentwise_map (b := ⟨T.src.a.toAdmissibleSubobjectAction, T.src.a.eta_100⟩) (fun _ => S.src.a.eta_100 g)
    (fun A => (congrArg _ (hc Unit A)).trans ((E.act g Unit A).trans (hc Unit _).symm)) hx
theorem map_ultralimit {x} (hx : ultrafilter_bounded 𝒰 x) : T.d.adjoint_sub_eq_smul_imaginary_unit (E.U.lim x) = E.U'.lim fun n => S.d.adjoint_sub_eq_smul_imaginary_unit (x n) :=
  E.U.ultraproduct_map_compatibility (fun _ => S.src.one) E.U' (fun _ => S.d.toMeasurePreservingSubmoduleMap) T.d.toMeasurePreservingSubmoduleMap E.transfer_invariant_valuation_predicate hx
end ScaleUltraproductExtension

end Ari_102.PrimeLocalAnalysis
