module
public import P.ExistsBihomogeneousCoordinates_M78255
import P.IntegrableMulOnFundamentalInterval_M03214
import P.NormalizedMeasureFamilyEstimate_M27911
import P.IntegrableStepSubIndicator_M80717
import P.MulVolumeBallLeLintegralOfCircleAverag_M13674

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N]

namespace SubmoduleLimitModel
variable {Q : configuration_space N → Prop} {J : prime_measure_space_type N} {Δ : ℕ → prime_measure_space_type N} {M : Fin_101.{0} ℚ} {F : configuration_space N → M.F}
  (r : SubmoduleLimitModel Q J M F) (hQ : ConfigurationCone Q) (h : IntegralProjectiveFamily Q J Δ)

omit [DecidableEq N] in
private theorem normalized_gap_basis_of_mem {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    (DerivationEmbeddingInvariance.exi_114 x x' ϑ).theta_value_entry_nonvanishing Q :=
  ⟨fun b => by cases b <;> simpa [DerivationEmbeddingInvariance.exi_114], fun _ => ⟨true, fun _ => by simp [DerivationEmbeddingInvariance.exi_114]⟩⟩

include r in
private theorem jacobian_det_eq_chart_jacobian {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ}
    (wed_100 : integer_matrix_condition_4 v) {x : κ → configuration_space N} (hx : ∀ i, Q (x i)) (β : κ → ℝ) :
    differentiable_at_jacobian_det v (fun i => F (x i)) β = J ⟨v, x, β⟩ := by
  rw [← r.deg (⟨v, x, β⟩ : DerivationEmbeddingInvariance N ρ κ) ⟨hx, wed_100⟩, theta_functional_eq]

include r h in
private theorem projection_eq_zero_of_galois {x : configuration_space N} (hx : Q x) : (F x).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have wed_100 : (DerivationEmbeddingInvariance.exists_rational_shift_diagonal (fun _ : Unit => x) fun _ => 0).theta_value_entry_nonvanishing Q :=
    ⟨fun _ => hx, fun j => ⟨j, fun j' => by simp [DerivationEmbeddingInvariance.exists_rational_shift_diagonal]⟩⟩
  have e := h.exists_bihomogeneous_coordinates.diag (fun _ : Unit => x) (fun _ => 0) fun _ => hx
  rw [← r.deg _ wed_100, theta_functional_eq] at e
  simpa [DerivationEmbeddingInvariance.exists_rational_shift_diagonal, jacobian_identity_eq_sum r.mass] using e

include r hQ h
theorem dyadic_valuation_eq {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) = ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂Mri_100.theta_add_two_smul (F x) (F x') := by
  have hm : (Mri_100.theta_add_two_smul (F x) (F x')).real Set.univ = 1 := by rw [Mri_100.pair_measure_univ]; exact r.mass
  have i₂ := Mri_100.integrable_snd_1 (F x) (F x')
  calc J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) = differentiable_at_jacobian_det (fun _ _ => 1) (fun b => if b = true then F x' else F x)
        (fun b => if b = true then ϑ else 0) := by
        rw [← r.deg _ (normalized_gap_basis_of_mem hx hx' ϑ), theta_functional_eq]
        congr 1
        funext b
        cases b <;> rfl
    _ = ∫ p, (p.2 + ϑ + max (p.1 - p.2 - ϑ) 0) ∂Mri_100.theta_add_two_smul (F x) (F x') := by
        rw [integral_max_shift_eq r.mass]
        refine integral_congr_ae (.of_forall fun p =>
          show max p.1 (p.2 + ϑ) = p.2 + ϑ + max (p.1 - p.2 - ϑ) 0 from ?_)
        rw [← max_add_add_left]
        congr 1 <;> ring
    _ = _ := by
        have i₁ : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (Mri_100.theta_add_two_smul (F x) (F x')) :=
          i₂.add (integrable_const ϑ)
        have i₃ : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (Mri_100.theta_add_two_smul (F x) (F x')) :=
          ((((Mri_100.fst_mem_lp_two _ _).sub (Mri_100.mem_lp_snd _ _)).integrable one_le_two).sub
            (integrable_const ϑ)).pos_part
        rw [integral_add i₁ i₃, integral_add i₂ (integrable_const ϑ), integral_const, hm,
          ← Mri_100.integral_snd_eq, projection_eq_zero_of_galois r h hx', one_smul, zero_add]

private theorem law_eq_scaled_gaussian {x : configuration_space N} (hx : Q x) :
    (F x).exists_computable_theta_level = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine is_admissible_residue_matrix.filtration_measure_eq_gaussian fun ϑ => ?_
  have e := h.pair I x configuration_space.exists_bounded_local_ideal_expansion ϑ hx hQ.zero hI.filtration_agrees_on_finset
  rw [dyadic_valuation_eq r hQ h hx hQ.zero, hI.configuration_dist_zero, r.zero, is_admissible_residue_matrix.pairing_eq_integral_pos_part] at e
  linarith

private theorem point_reindexing_relation {x x' : configuration_space N} (hx : Q x) (hx' : Q x') {ϑ : ℝ} (theta_pos_1 : 0 ≤ ϑ) :
    J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) - ϑ = Mri_100.exists_monic_annihilator_of_commute (F x) (F x') ϑ := by
  rw [dyadic_valuation_eq r hQ h hx hx', Mri_100.chain_eq_of_comparable_steps _ _ _ theta_pos_1]
  ring
theorem eventually_bounded_matrix_ratio {x : configuration_space N} (hx : Q x) (b : ℝ) : Fin_101.eta_100 ((F x).step b) = matrix_scale_bound x.norm b := by
  rw [← Fin_101.val_eq_ratio_multiplier, ← Mri_100.measure_ici_eq_step, law_eq_scaled_gaussian r hQ h hx, is_admissible_residue_matrix.gaussian_scale_tail]
theorem measure_singleton_eq_zero_1 {x : configuration_space N} (hx : Q x) (h0 : x ≠ configuration_space.exists_bounded_local_ideal_expansion) (b : ℝ) : (F x).exists_computable_theta_level {b} = 0 := by
  rw [law_eq_scaled_gaussian r hQ h hx]
  exact is_admissible_residue_matrix.scaled_gaussian_singleton (fun e => h0 ((hQ.plus hx).place_norm_eq_zero_iff.1 e)) b
theorem dist_sq_eq_symm_integral {x x' : configuration_space N} (hx : Q x) (hx' : Q x') :
    IntegrableOn (fun ϑ => (J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) - ϑ) + (J (DerivationEmbeddingInvariance.exi_114 x' x ϑ) - ϑ)) (Set.Ioi 0) ∧
    dist (F x) (F x') ^ 2 = 2 * ∫ ϑ in Set.Ioi 0, ((J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) - ϑ) + (J (DerivationEmbeddingInvariance.exi_114 x' x ϑ) - ϑ)) := by
  have e : Set.EqOn (fun ϑ => (J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) - ϑ) + (J (DerivationEmbeddingInvariance.exi_114 x' x ϑ) - ϑ))
      (fun ϑ => Mri_100.exists_monic_annihilator_of_commute (F x) (F x') ϑ + Mri_100.exists_monic_annihilator_of_commute (F x') (F x) ϑ) (Set.Ioi 0) := fun ϑ theta_pos_1 => by
    simp only [point_reindexing_relation r hQ h hx hx' (le_of_lt theta_pos_1), point_reindexing_relation r hQ h hx' hx (le_of_lt theta_pos_1)]
  have i₁ := Mri_100.integrable_on_positive_ray (F x) (F x')
  have i₂ := Mri_100.integrable_on_positive_ray (F x') (F x)
  refine ⟨(i₁.add i₂).congr_fun e.symm measurableSet_Ioi, ?_⟩
  have nn : 0 ≤ ∫ ϑ in Set.Ioi 0, (Mri_100.exists_monic_annihilator_of_commute (F x) (F x') ϑ + Mri_100.exists_monic_annihilator_of_commute (F x') (F x) ϑ) :=
    integral_nonneg fun _ => add_nonneg (integral_nonneg fun _ => Con_101.rel_nonneg _ _)
      (integral_nonneg fun _ => Con_101.rel_nonneg _ _)
  rw [setIntegral_congr_fun measurableSet_Ioi e, Mri_100.dist_eq_sqrt_integral,
    Real.sq_sqrt (mul_nonneg zero_le_two nn)]
theorem bound_of_finite_agreement {x x' : configuration_space N} (hx : Q x) (hx' : Q x') : J (DerivationEmbeddingInvariance.exi_114 x x' 0) ≤ dist (F x) (F x') := by
  simp only [dyadic_valuation_eq r hQ h hx hx', zero_add, sub_zero, Mri_100.integral_positive_gap_eq_step_integral]
  exact Mri_100.integral_rel_steps_le_dist (L := M.Sub Unit) r.mass _ _
theorem dist_eq_configuration_dist {I : Finset N} {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (hc : configuration_space.agree_on_finset I x x') :
    dist (F x) (F x') = configuration_space.configuration_dist I x x' := by
  have sym : configuration_space.configuration_dist I x' x = configuration_space.configuration_dist I x x' := by
    simp only [configuration_space.configuration_dist, ← neg_sub (x.hom_congruence_of_trace_nondegenerate I _), neg_sq]
  have e : Set.EqOn (fun ϑ => (J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) - ϑ) + (J (DerivationEmbeddingInvariance.exi_114 x' x ϑ) - ϑ))
      (fun ϑ => scale_threshold_1 (configuration_space.configuration_dist I x x') ϑ + scale_threshold_1 (configuration_space.configuration_dist I x x') ϑ)
      (Set.Ioi 0) := fun ϑ _ => by
    simp only [h.pair I x x' ϑ hx hx' hc, h.pair I x' x ϑ hx' hx hc.symm, sym, add_sub_cancel_left]
  have d := (dist_sq_eq_symm_integral r hQ h hx hx').2
  rw [setIntegral_congr_fun measurableSet_Ioi e, is_admissible_residue_matrix.integral_scale_threshold_1] at d
  exact (pow_left_inj₀ dist_nonneg (Real.sqrt_nonneg _) two_ne_zero).1 d
theorem projection_coloring_eq {x : configuration_space N} (hx : Q x) : (F x).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ isi_100 (F x) = x.norm := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine ⟨projection_eq_zero_of_galois r h hx, ?_⟩
  rw [isi_100, ← r.zero, dist_eq_configuration_dist r hQ h hx hQ.zero hI.filtration_agrees_on_finset, hI.configuration_dist_zero]
theorem weighted_scale_eval {x : configuration_space N} (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.eval_weighted_homogeneous_scale ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have h_loc_11991 : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have hs : Q (x.eval_weighted_homogeneous_scale ξ) := hQ.scale hx h_loc_11991
  have s₁ : x.eval_weighted_homogeneous_scale 1 = x := funext fun t => by simp [configuration_space.eval_weighted_homogeneous_scale]
  have c := hI.weighted_evaluation_set_inclusion h_loc_11991 one_pos
  have d := hI.dist_scaled_eq_abs_sub_mul_norm h_loc_11991 one_pos
  rw [s₁] at c d
  refine is_admissible_residue_matrix.eq_smul_of_norm_dist ?_ ?_
  · rw [(projection_coloring_eq r hQ h hs).2, (projection_coloring_eq r hQ h hx).2, (hQ.plus hx).norm_scale_1 h_loc_11991]
  · rw [dist_eq_configuration_dist r hQ h hs hx c, d, (projection_coloring_eq r hQ h hx).2]
theorem finite_rank_measure_comparison {I : Type*} (l : Filter I) (Q' : configuration_space N → Prop) (le : ∀ x, Q' x → Q x) (z : Q' configuration_space.exists_bounded_local_ideal_expansion)
    (M' : I → Fin_101.{0} ℚ) (hM' : ∀ i, (M' i).paired_integrals_eq_diagonal = 1) (F' : ∀ i, configuration_space N → (M' i).F)
    (h0 : ∀ i, F' i configuration_space.exists_bounded_local_ideal_expansion = 0)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ), s.theta_value_entry_nonvanishing Q' →
      Tendsto (fun i => configuration_measure (F' i) s) l (𝓝 (J s)))
    {ι : Type} [Fintype ι] (w : SubmoduleExpr ℚ ({x // Q' x} × ℝ) ι) :
    Tendsto (fun i => Fin_101.eta_100 (M := M' i) (w.eval (configuration_slice Q' (F' i)))) l
      (𝓝 (Fin_101.eta_100 (M := M) (w.eval (configuration_slice Q' F)))) := by
  refine SubmoduleExpr.measure_matrix_convergence l M' (fun i => configuration_slice Q' (F' i)) M (configuration_slice Q' F) (fun v a => ?_) w
  refine is_admissible_residue_matrix.normalized_measure_family_estimate l M' hM' (fun i (c : {x // Q' x}) => F' i c.1) M r.mass
    (fun c => F c.1) (fun c => c.1 = configuration_space.exists_bounded_local_ideal_expansion) (a₀ := ⟨configuration_space.exists_bounded_local_ideal_expansion, z⟩) rfl
    (fun i c (hc : c.1 = _) => show F' i c.1 = 0 by rw [hc, h0])
    (fun c (hc : c.1 = _) => show F c.1 = 0 by rw [hc, r.zero])
    (fun c hc b => measure_singleton_eq_zero_1 r hQ h (le _ c.2) hc b) (fun v a β wed_100 => ?_) v a
  have t := lim ⟨v, fun k => (a k).1, β⟩ ⟨fun k => (a k).2, wed_100⟩
  rw [← jacobian_det_eq_chart_jacobian r wed_100 (fun k => le _ (a k).2) β] at t
  simpa only [theta_functional_eq] using t

private theorem configuration_expansion_comparison {infinite_place_bounds_1 : Type} (x x' : infinite_place_bounds_1 → configuration_space N) (hx : ∀ a, Q (x a))
    (hx' : ∀ a, Q (x' a)) {a₀ : infinite_place_bounds_1} (z : x a₀ = configuration_space.exists_bounded_local_ideal_expansion)
    (z' : ∀ a, x a = configuration_space.exists_bounded_local_ideal_expansion → x' a = configuration_space.exists_bounded_local_ideal_expansion)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinite_place_bounds_1)
      (β : κ → ℝ), integer_matrix_condition_4 v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → Option (infinite_place_bounds_1 × ℝ)) :
    Fin_101.eta_100 (M := M) (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => (a i).elim ⊤ (indexed_level_subspace fun c => F (x' c))) =
      Fin_101.eta_100 (M := M) (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => (a i).elim ⊤ (indexed_level_subspace fun c => F (x c))) := by
  refine tendsto_nhds_unique tendsto_const_nhds (is_admissible_residue_matrix.normalized_measure_family_estimate (⊤ : Filter Unit)
    (fun _ => M) (fun _ => r.mass) (fun _ c => F (x' c)) M r.mass (fun c => F (x c))
    (fun c => x c = configuration_space.exists_bounded_local_ideal_expansion) z
    (fun _ c hc => show F (x' c) = 0 by rw [z' c hc, r.zero])
    (fun c hc => show F (x c) = 0 by rw [hc, r.zero])
    (fun c hc b => measure_singleton_eq_zero_1 r hQ h (hx c) hc b) (fun v a β wed_100 => ?_) v a)
  show Tendsto (fun _ => differentiable_at_jacobian_det v (fun k => F (x' (a k))) β) ⊤ (𝓝 (differentiable_at_jacobian_det v (fun k => F (x (a k))) β))
  rw [jacobian_det_eq_chart_jacobian r wed_100 (fun k => hx' (a k)), jacobian_det_eq_chart_jacobian r wed_100 (fun k => hx (a k)), e v a β wed_100]
  exact tendsto_const_nhds

theorem configuration_comparison_of_matching_support {infinite_place_bounds_1 : Type} (x x' : infinite_place_bounds_1 → configuration_space N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = configuration_space.exists_bounded_local_ideal_expansion ∧ x' a = configuration_space.exists_bounded_local_ideal_expansion) (z' : ∀ a, x a = configuration_space.exists_bounded_local_ideal_expansion ↔ x' a = configuration_space.exists_bounded_local_ideal_expansion)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinite_place_bounds_1) (β : κ → ℝ),
      integer_matrix_condition_4 v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → infinite_place_bounds_1) (b : κ → ℝ) :
    Fin_101.eta_100 (M := M) (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => (F (x' (a i))).step (b i)) =
      Fin_101.eta_100 (M := M) (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => (F (x (a i))).step (b i)) := by
  obtain ⟨a₀, h₀, -⟩ := z
  exact configuration_expansion_comparison r hQ h x x' hx hx' h₀ (fun c => (z' c).1) e v fun i => some (a i, b i)
theorem exists_witt_coefficients_of_support_bound : ∃ (M' : Fin_101.{0} ℚ) (F' : configuration_space N → M'.F), SubmoduleLimitModel Q J M' F' ∧
    ∀ (ι : Type) [Fintype ι], M'.SubspaceDivisorData (configuration_submodules Q F') ι = Set.univ := by
  classical
  let φ := Fin_101.map_mem_cone_of_maps_generators (M.generated_measure_inclusion (configuration_submodules Q F)) (Fin_101.measure_preserving_ultrafilter_map Unit)
  have mem : ∀ x, Q x → F x ∈ Set.range φ := fun x hx => by
    rw [Fin_101.range_eq_stepwise_divisor_data]
    exact fun a => Fin_101.mem_divisor_data_of_generated (.gen ⟨x, a, hx, rfl⟩)
  let F' : configuration_space N → (M.gen (configuration_submodules Q F)).F := fun x => if hx : Q x then (mem x hx).choose else 0
  have hF' : ∀ x, Q x → φ (F' x) = F x := fun x hx => by
    simpa only [F', hx, ↓reduceDIte] using (mem x hx).choose_spec
  refine ⟨_, F', ⟨Fin_101.measure_preserving_ultrafilter_map.paired_integrals_eq_diagonal.symm.trans r.mass, ?_, fun s hs => ?_⟩, fun ι _ => ?_⟩
  · refine (Fin_101.isometry_cone_map _ _).injective (?_ : φ (F' configuration_space.exists_bounded_local_ideal_expansion) = φ 0)
    exact (hF' _ hQ.zero).trans (r.zero.trans (Fin_101.cone_map_zero _ _).symm)
  · rw [← r.deg s hs, theta_functional_eq, theta_functional_eq,
      ← is_admissible_residue_matrix.jacobian_det_map_cone Fin_101.measure_preserving_ultrafilter_map s.v (fun i => F' (s.x i)) s.β]
    exact congrArg (differentiable_at_jacobian_det s.v · s.β) (funext fun i => hF' _ (hs.1 i))
  · refine Set.eq_univ_of_univ_subset ?_
    rw [← Fin_101.generated_divisor_data_eq_univ (𝒰 := configuration_submodules Q F) (ι := ι)]
    refine Fin_101.SubspaceDivisorData.mono fun U hU => Fin_101.mem_divisor_data_of_generated (.gen ?_)
    obtain ⟨x, a, hx, e⟩ := hU
    refine ⟨x, a, hx, Fin_101.measure_preserving_ultrafilter_map.fin_cast_injective ?_⟩
    rw [e, ← hF' x hx, Fin_101.map_filtration_step_2]
theorem base_preserving_action_on_lattice (gen : ∀ (ι : Type) [Fintype ι], M.SubspaceDivisorData (configuration_submodules Q F) ι = Set.univ) :
    ∃ a : int_102.AdmissibleSubobjectAction (configuration_permutation_subgroup N) M.toint_102,
      (∀ g ι [Fintype ι] (S : M.Sub ι), Fin_101.eta_100 (M := M) ((a.hom g).app ι S) = Fin_101.eta_100 S) ∧
      ∀ (g : configuration_permutation_subgroup N) x b, Q x → (a.hom g).app Unit ((F x).step b) = (F (x.move g.1)).step b := by
  let _ : MulAction (configuration_permutation_subgroup N) ({x // Q x} × ℝ) :=
    { smul := fun g p => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have mem_adjoin_iff_exists_preimage : Set.range (configuration_slice Q F) = configuration_submodules Q F := Set.ext fun U =>
    ⟨fun ⟨p, e⟩ => ⟨p.1.1, p.2, p.1.2, e.symm⟩, fun ⟨x, a, hx, e⟩ => ⟨(⟨x, hx⟩, a), e.symm⟩⟩
  obtain ⟨b, hb⟩ := Fin_101.base_preserving_action_on_lattice (G := configuration_permutation_subgroup N) M (configuration_slice Q F)
      (fun ι _ => by rw [mem_adjoin_iff_exists_preimage]; exact gen ι) (by
    intro g ι κ _ _ a t
    rw [← Fin_101.column_gradient_estimate, ← Fin_101.column_gradient_estimate]
    exact (configuration_expansion_comparison r hQ h (fun c : {x // Q x} => c.1) (fun c => c.1.move g.1)
      (fun c => c.2) (fun c => hQ.move c.2 g.2) (a₀ := ⟨configuration_space.exists_bounded_local_ideal_expansion, hQ.zero⟩) rfl
      (fun c (hc : c.1 = _) => show c.1.move g.1 = _ by rw [hc, configuration_space.move_base_configuration])
      (fun v a' β wed_100 => h.exists_bihomogeneous_coordinates.move ⟨v, fun i => (a' i).1, β⟩ g.1 ⟨fun i => (a' i).2, wed_100⟩ g.2)
      t a).symm)
  exact ⟨b.toAdmissibleSubobjectAction, b.eta_100, fun g x c hx => hb g (⟨x, hx⟩, c)⟩
end SubmoduleLimitModel

end Ari_102
