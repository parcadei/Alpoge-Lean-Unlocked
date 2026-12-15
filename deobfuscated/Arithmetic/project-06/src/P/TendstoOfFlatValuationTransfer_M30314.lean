module

public import P.EventuallyExistsAlgebraicModel_M85481
public import P.ExistsBoundedLocalIdealExpansion_M65247
public import P.FgAdjoinAndIsTranscendenceBasis_M46146
import P.MapPreservesBilinearForm_M69934
import P.PowUnit_M60539

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

section siegel_uniformization_1
variable {Γ σ τ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → Γ}

theorem siegel_uniformization_1.tendsto_of_flat_valuation_transfer (hE : siegel_uniformization_1 fun ω α => E α ω) (α : σ) : siegel_uniformization_1 (E α) := (joint_iff_marginals_and_independence.1 hE).1 α

theorem siegel_uniformization_1.exists_integral_reindexing [AddCommGroup Γ] [Fintype τ] [DecidableEq τ] (hE : siegel_uniformization_1 fun ω α => E α ω) {i : τ → σ}
    (hi : Function.Injective i) : siegel_uniformization_1 fun ω t => E (i t) ω :=
  hE.comp (prime_condition_of_surjective (AddMonoidHom.pi fun t => Pi.evalAddMonoidHom (fun _ => Γ) (i t)) (hi.surjective_comp_right))

theorem siegel_uniformization_1.indep_of_distinct_indices (hE : siegel_uniformization_1 fun ω α => E α ω) {a : σ} {i : τ → σ} (hi : ∀ t, i t ≠ a) :
    Indep (E a) fun ω t => E (i t) ω :=
  have split : siegel_uniformization_1 (exi_114 (E a) fun ω (j : {j // j ≠ a}) => E j ω) := hE.comp (uniform_fibers_of_equiv (Equiv.funSplitAt a Γ))
  (uniform_pair_iff.1 split).2.2.mono (fun _ _ e => e) fun _ _ e => funext fun t => congrFun e ⟨i t, hi t⟩

theorem exists_uniform_residue_family (p : ℕ) [Fact p.Prime] (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ E : σ → characteristic_locus → ZMod p, siegel_uniformization_1 fun ω α => E α ω :=
  ⟨_, uniformization_row_sum (Fact.out : p.Prime).two_le ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)⟩

theorem siegel_uniformization_1.exists_disjoint_reindexing {E' : σ → characteristic_locus → Γ} (hE : siegel_uniformization_1 fun ω α => E α ω) (hle_121 : siegel_uniformization_1 fun ω α => E' α ω) :
    ∃ g : residue_coordinate_space, ∀ α, PrimeLocalAnalysis.prime_power_lift_condition_reindex g (E α) = E' α :=
  (conj' hE.1 hle_121.1 fun c => (hE.2 c).trans (hle_121.2 c).symm).imp fun _ hg α =>
    funext fun ω => congrFun (congrFun hg ω) α
end siegel_uniformization_1

theorem rep_finset_sum {L : Type} [CompleteValuedLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Mri_100.Flat L ν}
    {σ : Type} (s : Finset σ) {X : σ → Ω → ℝ} {x : σ → Mri_100 L} (h : ∀ α, Φ.Rep (X α) (x α)) :
    Φ.Rep (fun ω => ∑ α ∈ s, X α ω) (prime_power_fiber_scaling_finset_sum s x) := by
  simp only [← Finset.sum_map_toList, prime_power_fiber_scaling_finset_sum]
  induction s.toList with
  | nil => exact Φ.exists_bounded_local_ideal_expansion
  | cons a l ih => exact Φ.add (h a) ih

section h_arg_8475
variable {K : Type} [Field K] {M N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
  (hφ : ∀ S : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit S) = Fin_101.eta_100 S)

theorem map_finset_sum_character_1 {σ : Type} (s : Finset σ) (x : σ → M.F) :
    Fin_101.map_mem_cone_of_maps_generators φ hφ (prime_power_fiber_scaling_finset_sum s x) = prime_power_fiber_scaling_finset_sum s fun α => Fin_101.map_mem_cone_of_maps_generators φ hφ (x α) := by
  simp only [prime_power_fiber_scaling_finset_sum]
  induction s.toList with
  | nil => exact Fin_101.cone_map_zero φ hφ
  | cons a l ih => exact (Fin_101.map_binary_sum φ hφ _ _).trans (congrArg _ ih)

theorem map_preserves_theta_level (x : M.F) : (Fin_101.map_mem_cone_of_maps_generators φ hφ x).exists_computable_theta_level = x.exists_computable_theta_level := Mri_100.filtration_map_level _ _ _ x

theorem mapped_pairing_integrand (x y : M.F) (a : ℝ) : Mri_100.filtration_pairing_integrand (Fin_101.map_mem_cone_of_maps_generators φ hφ x) (Fin_101.map_mem_cone_of_maps_generators φ hφ y) a = Mri_100.filtration_pairing_integrand x y a :=
  congrArg (fun m : Measure (ℝ × ℝ) => ∫ q in Set.univ ×ˢ Set.Ici a, q.1 ^ 2 ∂m)
    (Mri_100.pairing_transfer_transfer _ _ _ (fun A B => φ.app_inf A B) x y)

theorem filtration_compatibility_map {J : Type} {x x' : J → M.F} (h : Mri_100.Pai_100 x x') :
    Mri_100.Pai_100 (fun j => Fin_101.map_mem_cone_of_maps_generators φ hφ (x j)) fun j => Fin_101.map_mem_cone_of_maps_generators φ hφ (x' j) :=
  ⟨fun j => (Fin_101.compatible_pair_map_iff_1 φ hφ).2 (h.adj_100 j), fun i j =>
    ⟨Fin_101.map_weighted_matrix_condition φ hφ (h.adj_100 i) (h.the_104 i j).1, Fin_101.map_weighted_matrix_condition φ hφ (h.adj_100 i) (h.the_104 i j).2⟩⟩
end h_arg_8475

section Model
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ Δ : Type}

theorem pairing_integrand_smul (g : residue_coordinate_space) (x y : W.M.F) (a : ℝ) : Mri_100.filtration_pairing_integrand (g • x) (g • y) a = Mri_100.filtration_pairing_integrand x y a :=
  mapped_pairing_integrand (W.act.hom g) (W.ratio_multiplier_eq g Unit) x y a

theorem bou_100.residual_sup_step_compatibility {Z : characteristic_locus → Γ} {y z : W.M.F} (hy : bou_100 Z y) (hz : bou_100 Z z) (a b : ℝ) :
    bou_100 Z (Mri_100.algebraic_independent_of_adjoin_eq_top (y.step a ⊓ z.step b) : W.M.F) ∧ bou_100 Z (Mri_100.algebraic_independent_of_adjoin_eq_top (y.step a ⊔ z.step b) : W.M.F) := by
  have ind : ∀ (g : residue_coordinate_space) (S : W.M.Sub Unit), g • (Mri_100.algebraic_independent_of_adjoin_eq_top S : W.M.F) = Mri_100.algebraic_independent_of_adjoin_eq_top ((W.act.hom g).app Unit S) :=
    fun g S => Mri_100.residual_map_apply _ (W.ratio_multiplier_eq g Unit) ((W.act.hom g).app Unit).map_top' S
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · rw [ind, int_102.Hom.app_inf, ← W.action_step, ← W.action_step, ← W.smul_eq_left_mul_matrix, ← W.smul_eq_left_mul_matrix, hy g hg, hz g hg]
  · rw [ind, int_102.Hom.app_sup, ← W.action_step, ← W.action_step, ← W.smul_eq_left_mul_matrix, ← W.smul_eq_left_mul_matrix, hy g hg, hz g hg]

theorem val_inf_eq_mul_of_dense [W.IsDense] {E : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (h : Indep E Z) {y : W.M.F} (hy : bou_100 Z y) (a b : ℝ) :
    val ((witt_lift_matrix_condition W E).step a ⊓ y.step b) = val ((witt_lift_matrix_condition W E).step a) * val (y.step b) := by
  obtain ⟨B, hB, hB'⟩ := h.periodic_relation_of_coefficients
  have on : RelationTerm.power_series_evaluation_condition (Setoid.ker (prime_power_lift_condition_reindex B.g⁻¹ E)) B.I := fun ω ω' e =>
    hB (x := B.g.1 ω) (y := B.g.1 ω') (by
      change exists_integral_tuple_of_valuation_bound B.I (B.g.1.symm (B.g.1 ω)) (B.g.1.symm (B.g.1 ω'))
      simpa only [Equiv.symm_apply_apply] using e)
  have := algebraic_independent_of_adjoin_eq_top (U := (B.g⁻¹ • witt_lift_matrix_condition W E).step a)
    ⟨_, a, eventual_residue_model_of_local (h.1.prime_power_lift_condition_reindex _), configuration_space.filtration_of_evaluation_condition on, by rw [smul_local_observable _ h.1]; rfl⟩ (hy.exists_common_exceptional_integer hB' b)
  rw [int_102.Sub.pow_unit_1, W.smul_eq_left_mul_matrix, W.smul_eq_left_mul_matrix, W.action_step, W.action_step, ← int_102.Hom.app_inf, W.ratio_multiplier_eq, W.ratio_multiplier_eq,
    W.ratio_multiplier_eq] at this
  rw [inf_comm, mul_comm]
  exact this
end Model

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] (D : CommonMeasureFamily W)
namespace CommonMeasureFamily
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → ZMod p} {e : characteristic_locus → ZMod p} {γ γ' : ℝ → ℝ≥0}

theorem finite_model_measure : IsFiniteMeasure D.m := D.fundamental_measure_spec.1
theorem measure_compl_ico_eq_zero : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := D.fundamental_measure_spec.2.1

theorem indicator_transform_congr (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') (he : siegel_uniformization_1 e) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = γ' μ) :
    D.indicator_transform_at_six γ e = D.indicator_transform_at_six γ' e :=
  D.congr hγ hγ' he (Filter.mem_of_superset (mem_ae_iff.2 D.measure_compl_ico_eq_zero) h)

theorem indicator_transform_invariant (hγ : measurable_bounded_on_fundamental_interval p γ) (he : siegel_uniformization_1 e) {q n : ℕ} (hq : q = p ^ (2 * n)) :
    D.indicator_transform_at_six (γ ∘ eventually_exists_algebraic_model p √q) e = D.indicator_transform_at_six γ e := by
  have pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have root : √(q : ℝ) = (p : ℝ) ^ n := by
    rw [hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (pow_pos pos n).le]
  rw [root]
  exact D.indicator_transform_congr (hγ.eventually_exists_algebraic_model (pow_pos pos n)) hγ he fun μ hμ => congrArg γ (specialization_pow_1 n hμ)

theorem frame_dist_sq_eq_integral (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') (he : siegel_uniformization_1 e) :
    dist (D.indicator_transform_at_six γ e) (D.indicator_transform_at_six γ' e) ^ 2 = ∫ μ, (γ μ - γ' μ : ℝ) ^ 2 ∂D.m := by
  have := D.finite_model_measure
  have h := hγ.mem_lp_two_of_bounded_on_interval D.measure_compl_ico_eq_zero
  have h' := hγ'.mem_lp_two_of_bounded_on_interval D.measure_compl_ico_eq_zero
  have i₀ : Integrable (fun μ => (γ μ * γ μ : ℝ)) D.m := h.integrable_mul h
  have i₀' : Integrable (fun μ => (γ' μ * γ' μ : ℝ)) D.m := h'.integrable_mul h'
  have i₁ : Integrable (fun μ => (γ μ * γ μ + γ' μ * γ' μ : ℝ)) D.m := i₀.add i₀'
  have i₂ : Integrable (fun μ => 2 * (γ μ * γ' μ : ℝ)) D.m := (h.integrable_mul h').const_mul 2
  rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, D.independent_sum_matrix_estimate hγ hγ he, D.independent_sum_matrix_estimate hγ' hγ' he, D.independent_sum_matrix_estimate hγ hγ' he,
    ← integral_add i₀ i₀', ← integral_const_mul, ← integral_sub i₁ i₂]
  congr 1
  ext μ
  ring

def polynomial_sum_bound (γ : σ → ℝ → ℝ≥0) (E : σ → characteristic_locus → ZMod p) : W.M.F := prime_power_fiber_scaling_finset_sum Finset.univ fun α => D.indicator_transform_at_six (γ α) (E α)

omit [W.IsDense] in
theorem bounded_indicator_transform_of_uniformization (hγ : measurable_bounded_on_fundamental_interval p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) (α : σ) :
    bou_100 (fun ω α => E α ω) (D.indicator_transform_at_six γ (E α)) :=
  ((D.eqv γ hγ).exists_base_coordinates_of_galois_stable_line (hE.tendsto_of_flat_valuation_transfer α)).mono fun _ _ h => congrFun h α

omit [W.IsDense] in
theorem bounded_polynomial_sum {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, measurable_bounded_on_fundamental_interval p (γ α)) (hE : siegel_uniformization_1 fun ω α => E α ω) :
    bou_100 (fun ω α => E α ω) (D.polynomial_sum_bound γ E) := (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun α _ => D.bounded_indicator_transform_of_uniformization (hγ α) hE α

omit [W.IsDense] in
theorem polynomial_sum_bound_reindex (g : residue_coordinate_space) {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, measurable_bounded_on_fundamental_interval p (γ α)) (hE : siegel_uniformization_1 fun ω α => E α ω) :
    g • D.polynomial_sum_bound γ E = D.polynomial_sum_bound γ fun α => prime_power_lift_condition_reindex g (E α) := by
  simp only [polynomial_sum_bound, smul_finset_sum_character_1, fun α => D.eqv _ (hγ α) g _ (hE.tendsto_of_flat_valuation_transfer α)]

theorem indicator_pairing_eq_zero (hγ : measurable_bounded_on_fundamental_interval p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) {a : σ} {τ : Type} {i : τ → σ} (hi : ∀ t, i t ≠ a)
    {y : W.M.F} (hy : bou_100 (fun ω t => E (i t) ω) y) : matrix_family_bilinear_form (D.indicator_transform_at_six γ (E a)) y = 0 :=
  bilinear_form_eq_zero_of_indep (hE.indep_of_distinct_indices hi) ((D.equivariant_filtration_assignment_of_approx hγ).preserved_under_nonneg_shift _ (hE.tendsto_of_flat_valuation_transfer a)) ((D.eqv γ hγ).exists_base_coordinates_of_galois_stable_line (hE.tendsto_of_flat_valuation_transfer a)) hy

theorem exists_finite_measure_representation (hE : siegel_uniformization_1 fun ω α => E α ω) {J : Type} [Fintype J] (a : J → σ) (γ : J → ℝ → ℝ≥0)
    (hγ : ∀ j, measurable_bounded_on_fundamental_interval p (γ j)) : ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Mri_100.Flat (W.M.Sub Unit) ν),
      ∀ j, Φ.Rep (fun ω => ω j) (D.indicator_transform_at_six (γ j) (E (a j))) := by
  obtain ⟨E', hle_121⟩ := exists_uniform_residue_family p (Σ _ : σ, Fin 1)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, hx⟩ := D.exists_joint_modular_model (fun _ => 1) (fun _ => one_pos) hE hle_121
  have all := filtration_compatibility_map φ hφ comm
  have sub : Mri_100.Pai_100 (fun j => Fin_101.map_mem_cone_of_maps_generators φ hφ (x (a j, ⟨γ j, hγ j⟩)))
      fun j => Fin_101.map_mem_cone_of_maps_generators φ hφ (x' (a j, ⟨γ j, hγ j⟩)) := ⟨fun _ => all.adj_100 _, fun _ _ => all.the_104 _ _⟩
  obtain ⟨ν, fin, Φ, rep⟩ := sub.exists_finite_measure_representation
  exact ⟨ν, fin, Φ, fun j => (hx (a j) ⟨γ j, hγ j⟩).1 ▸ rep j⟩

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : Mri_100.Flat (W.M.Sub Unit) ν}

theorem indicator_pairing_vanishes (hγ : measurable_bounded_on_fundamental_interval p γ) (he : siegel_uniformization_1 e) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Loc Z) {y z : W.M.F}
    (exists_map_of_commuting_action : bou_100 Z y) (finite_of_separating_valuations : bou_100 Z z) (h_mem_2506 : matrix_family_bilinear_form (D.indicator_transform_at_six γ e) y = 0) (smul_aeval_mem_of_integral : matrix_family_bilinear_form (D.indicator_transform_at_six γ e) z = 0) {f g h : Ω → ℝ}
    (reindex_sum_matrix : Φ.Rep f (D.indicator_transform_at_six γ e)) (ry : Φ.Rep g y) (sum_mul_vec_smul : Φ.Rep h z) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (int : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have pos : ∀ u : W.M.F, bou_100 Z u → 0 ≤ matrix_family_bilinear_form u (D.indicator_transform_at_six γ e) := fun u hu =>
    (bilinear_form_nonneg_of_equivariant (D.equivariant_filtration_assignment_of_approx hγ) (D.le hγ hγ fun _ _ => le_rfl) he (hu.parameter_condition_of_local int_109)).trans_eq (matrix_family_pairing_comm _ _)
  have steps : ∀ u : W.M.F, bou_100 Z u → matrix_family_bilinear_form (D.indicator_transform_at_six γ e) u = 0 → ∀ a, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (u.step a)) (D.indicator_transform_at_six γ e) = 0 :=
    fun u hu h0 => Mri_100.bilinear_form_step_eq_zero ((D.equivariant_filtration_assignment_of_approx hγ).preserved_under_nonneg_shift e he).mul_volume_ball_le_lintegral_of_circle_average
      (fun a => by simpa using pos _ (hu.residual_sup_step_compatibility hu a a).1) ((matrix_family_pairing_comm _ _).trans h0)
  exact Mri_100.Flat.indicator_pairing_vanishes reindex_sum_matrix ry sum_mul_vec_smul (fun a b => pos _ (exists_map_of_commuting_action.residual_sup_step_compatibility finite_of_separating_valuations a b).1)
    (fun a b => pos _ (exists_map_of_commuting_action.residual_sup_step_compatibility finite_of_separating_valuations a b).2) (steps y exists_map_of_commuting_action h_mem_2506) (steps z finite_of_separating_valuations smul_aeval_mem_of_integral) hF int

theorem pairing_zero_comparison (hγ : measurable_bounded_on_fundamental_interval p γ) (he : siegel_uniformization_1 e) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Loc Z) {y z : W.M.F}
    (exists_map_of_commuting_action : bou_100 Z y) (finite_of_separating_valuations : bou_100 Z z) (h_mem_2506 : matrix_family_bilinear_form (D.indicator_transform_at_six γ e) y = 0) (smul_aeval_mem_of_integral : matrix_family_bilinear_form (D.indicator_transform_at_six γ e) z = 0) {f g h : Ω → ℝ}
    (reindex_sum_matrix : Φ.Rep f (D.indicator_transform_at_six γ e)) (ry : Φ.Rep g y) (sum_mul_vec_smul : Φ.Rep h z) (a : ℝ) :
    Mri_100.filtration_pairing_integrand (D.indicator_transform_at_six γ e ⊞₂ y) z a = Mri_100.filtration_pairing_integrand (D.indicator_transform_at_six γ e) z a + Mri_100.filtration_pairing_integrand y z a := by
  have hA : MeasurableSet (h ⁻¹' Set.Ici a) := Φ.mea_102 sum_mul_vec_smul measurableSet_Ici
  have cut : ∀ ω, f ω * (Set.univ ×ˢ Set.Ici a).indicator Prod.fst (g ω, h ω) =
      (h ⁻¹' Set.Ici a).indicator (fun ω => f ω * g ω) ω := fun ω => by
    by_cases hω : a ≤ h ω <;> simp [hω]
  have := D.indicator_pairing_vanishes hγ he int_109 exists_map_of_commuting_action finite_of_separating_valuations h_mem_2506 smul_aeval_mem_of_integral reindex_sum_matrix ry sum_mul_vec_smul
    (measurable_fst.indicator (MeasurableSet.univ.prod measurableSet_Ici (t := Set.Ici a)))
    (by simp only [cut]; exact ((Φ.memLp reindex_sum_matrix).integrable_mul (Φ.memLp ry)).indicator hA)
  simp only [cut] at this
  exact Mri_100.Flat.pairing_zero_comparison reindex_sum_matrix ry sum_mul_vec_smul a ((integral_indicator hA).symm.trans this)

theorem integrable_abs_pow (hγ : measurable_bounded_on_fundamental_interval p γ) (he : siegel_uniformization_1 e) (n : ℕ) :
    Integrable (fun t => |t| ^ n) (D.indicator_transform_at_six γ e).exists_computable_theta_level := by
  obtain ⟨ϱ, h_loc_1054⟩ := hγ.det_imaginary_part_transform
  have hc : measurable_bounded_on_fundamental_interval p ((fun _ => ϱ) - γ) := (measurable_bounded_on_fundamental_interval.const ϱ).fg_adjoin_and_is_transcendence_basis hγ.1
  have one : measurable_bounded_on_fundamental_interval p 1 := measurable_bounded_on_fundamental_interval.const 1
  have total : D.indicator_transform_at_six γ e ⊞₂ D.indicator_transform_at_six ((fun _ => ϱ) - γ) e = ϱ • witt_lift_matrix_condition W e := by
    rw [← D.add hγ hc he, ← D.one e he, ← D.smul one he]
    exact D.indicator_transform_congr (hγ.add hc) (one.smul ϱ) he fun μ hμ => by simp [add_tsub_cancel_of_le (h_loc_1054 μ hμ)]
  have analytic_component_size : ∀ x : W.M.F, IsProbabilityMeasure x.exists_computable_theta_level := fun x =>
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((Mri_100.measure_real_univ x).trans W.mass)⟩
  have := analytic_component_size (D.indicator_transform_at_six γ e)
  have := analytic_component_size (ϱ • witt_lift_matrix_condition W e)
  have fix := (D.eqv γ hγ).exists_base_coordinates_of_galois_stable_line he
  refine integral_comparison_of_call_bounds (μ' := (ϱ • witt_lift_matrix_condition W e).exists_computable_theta_level) ((Mri_100.mem_lp_two_id _).integrable one_le_two)
    (fun s => ?_) ?_ (fun c => total ▸ Mri_100.positive_part_integral_le (fun a => ?_) c) n
  · rw [Mri_100.distribution_smul, valuation_measure_eq_gaussian he.1, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, ← mul_assoc] using ProbabilityTheory.integrable_exp_mul_gaussianReal (s * ϱ)
  · exact ((D.equivariant_filtration_assignment_of_approx hγ).preserved_under_nonneg_shift e he).mul_volume_ball_le_lintegral_of_circle_average.trans ((mem_polar_cone_of_local he.1).smul ϱ).mul_volume_ball_le_lintegral_of_circle_average.symm
  · rw [matrix_family_pairing_comm]
    simpa using bilinear_form_nonneg_of_equivariant (D.equivariant_filtration_assignment_of_approx hc) (D.le hc hc fun _ _ => le_rfl) he ((fix.residual_sup_step_compatibility fix a a).1.parameter_condition_of_local he.1)

omit [IsFiniteMeasure ν] in
theorem integrable_of_indicator_rep (hγ : measurable_bounded_on_fundamental_interval p γ) (he : siegel_uniformization_1 e) {f : Ω → ℝ} (reindex_sum_matrix : Φ.Rep f (D.indicator_transform_at_six γ e)) : HasAllAbsoluteMoments ν f :=
  ⟨Φ.mea_102 reindex_sum_matrix, fun n => (Mri_100.Flat.integrable_iff_comp_rep reindex_sum_matrix (by fun_prop)).1 (D.integrable_abs_pow hγ he n)⟩
end CommonMeasureFamily

end Ari_102.PrimeLocalAnalysis
