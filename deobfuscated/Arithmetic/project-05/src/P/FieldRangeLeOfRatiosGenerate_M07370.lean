module

public import P.PeriodDerivationSup_M60367
public import P.InvariantSpanOfBoundedGenerators_M17323
public import P.TendstoNormalizedShift_M35449
public import P.LogQuadraticBound_M44660
public import P.MinimalPrimeEqKerAeval_M07202
public import P.EventualResidueModel_M46456
public import P.ExistsUniformGrowthConstants_M93477

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.Pri_101
open number_field_zeta_condition number_field_zeta_condition.ResidueDerivationData Con_101

variable {R : UltrafilterScale}

def constant_weight_measure_data (S : ResidueDerivationData R) (hn : 0 < R.n) : ValuedEquivariantCone R (fun _ => 1) (fun _ => 1) fun _ => 2 :=
  S.exists_uniform_growth_constants hn (fun _ => ⟨one_pos, le_rfl, rfl, Nat.coprime_one_left 1⟩) (UltrafilterScale.finite_family_count_const _)

structure Data_1 (X : determinant_product_equations) (R : UltrafilterScale) (τ : Fin 7 → ℝ≥0) where
  S : EventualResidueModel X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : NormalizedWeightCoordinates R.n → prime_residue_family
  finite_index_condition_3 : R.prime_residue_bounds Z (prod_pow_le_of_coordinate_bounds R τ)
  E : ∀ p : ℕ × Nat.Primes, NormalizedWeightCoordinates R.n → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.prime_power_residue_family_condition Z E

namespace Data_1
variable {X : determinant_product_equations} {τ : Fin 7 → ℝ≥0} (d : Data_1 X R τ)

abbrev T : ResidueDerivationData R := d.S.toResidueDerivationData
def s : ℝ := √d.T.κ
def field_range_le_of_ratios_generate (y : WittCoordinateLift prime_measure_index_1) (s t : FilteredNilpotentGenerators R.n → ℝ≥0) : d.T.X := minimal_prime_eq_ker_aeval (constant_weight_measure_data d.T d.hn) d.Z y s t
def coordinate_weight (y : WittCoordinateLift prime_measure_index_1) : d.T.X := d.field_range_le_of_ratios_generate y (fun β => τ β.matrix_evaluations_eq_on_domain) 0
def val (x : WeightedResidueData (WittCoordinateLift prime_measure_index_1) R.n) : d.T.prime_measure_space := (d.T.exists_map_of_aeval_eq_zero_iff (d.field_range_le_of_ratios_generate x.y x.s x.t)).step (x.β * d.s)
def ultrafilter_bounded (z : WittCoordinateLift prime_measure_index_1) : Set d.T.prime_measure_space := {U | ∃ V, d.T.exists_multiple_of_eigenvalue_mem V = U ∧ d.T.ultrafilter_bounded (d.coordinate_weight z) V}
def reindex_sigma_of_admissible (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.prime_measure_space) : ℝ := d.T.sum_nat_abs_coeff_le u (g * d.s) (d.T.differential_elimination_bound U) (d.T.differential_elimination_bound U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.valuation_specialization_of_integral_generator p.1)

theorem scale_pos_1 : 0 < d.s := Real.sqrt_pos.2 d.T.quadratic_bound
include d in
theorem small_range_sequence_zero : SmallRangeSequence R τ 0 := bounded_adjoint_lattice_zero fun l => (d.hτ l).1

variable {y z : WittCoordinateLift prime_measure_index_1} {u : ℕ → ℕ} {g : ℝ}

theorem top (hy : SmallRangeSequence R τ y) : d.T.valuation_estimate_of_local_coordinates.Top (P₀ R) (d.coordinate_weight y) :=
  top_of_depth_eq_one (W := constant_weight_measure_data d.T d.hn) d.hn d.hτ d.finite_index_condition_3 hy inf_affine_relations_depth_one.1 inf_affine_relations_depth_one.2

theorem ratio_value_eq_zero_parameter (hy : SmallRangeSequence R τ y) {s t : FilteredNilpotentGenerators R.n → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y β.matrix_evaluations_eq_on_domain = 0) : d.field_range_le_of_ratios_generate y s t = d.field_range_le_of_ratios_generate 0 s t :=
  weighted_pair_eq_zero_weight_of_le (W := constant_weight_measure_data d.T d.hn) d.hn d.hτ d.finite_index_condition_3 hy h

theorem add_block_eq_reconstruct (hy : SmallRangeSequence R τ y) (s s' t t' : FilteredNilpotentGenerators R.n → ℝ≥0) :
    d.field_range_le_of_ratios_generate y (s + s') (t + t') = d.field_range_le_of_ratios_generate y s t ⊞ d.field_range_le_of_ratios_generate y s' t' :=
  weighted_pair_add (W := constant_weight_measure_data d.T d.hn) d.hn d.hτ d.finite_index_condition_3 hy s s' t t'

theorem exists_smul_projective_repr (hy : SmallRangeSequence R τ y) (ξ : ℝ≥0) (s t : FilteredNilpotentGenerators R.n → ℝ≥0) : d.field_range_le_of_ratios_generate y (ξ • s) (ξ • t) = ξ • d.field_range_le_of_ratios_generate y s t :=
  weighted_pair_smul (W := constant_weight_measure_data d.T d.hn) d.hn d.hτ d.finite_index_condition_3 hy ξ s t

theorem derivative_eq_weight_pairing (hy : SmallRangeSequence R τ y) (s t : FilteredNilpotentGenerators R.n → ℝ≥0) : d.T.D (d.field_range_le_of_ratios_generate y s t) = matrix_family_bilinear_form (d.field_range_le_of_ratios_generate y s t) (d.coordinate_weight y) :=
  degree_weighted_pair_eq_pairing (W := constant_weight_measure_data d.T d.hn) d.hn d.hτ d.finite_index_condition_3 hy s t

theorem uniformization_weight_formula (hy : SmallRangeSequence R τ y) (s t : FilteredNilpotentGenerators R.n → ℝ≥0) : matrix_family_bilinear_form (d.field_range_le_of_ratios_generate y s 0) (d.field_range_le_of_ratios_generate y 0 t) = 0 :=
  pairing_left_right_eq_zero (W := constant_weight_measure_data d.T d.hn) d.hn d.hτ d.finite_index_condition_3 hy s t

theorem difference_eq_sum_self_pairings (hy : SmallRangeSequence R τ y) (t : FilteredNilpotentGenerators R.n → ℝ≥0) : d.T.valuation_estimate_of_local_coordinates.InvariantOrthogonalityConditions (P₀ R) (d.coordinate_weight y) (d.field_range_le_of_ratios_generate y 0 t) :=
  orthogonality_of_depth_pos (W := constant_weight_measure_data d.T d.hn) d.hn d.finite_index_condition_3 hy inf_affine_relations_depth_one.1 (inf_affine_relations_depth_one.2.symm ▸ one_pos) _ _ _ _

theorem weighted_matrix_condition_residue (hy : SmallRangeSequence R τ y) (s t : FilteredNilpotentGenerators R.n → ℝ≥0) :
    d.T.CompatibleValuationFamily (d.field_range_le_of_ratios_generate y s t) fun p => d.T.ζ p (exists_fraction_of_adjoin_eq (exists_residue_specialization p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt s t) :=
  d.T.compatible_valuation_family_of_residues (fun α => ⟨_, (preserved_by_adjoint_translation d.finite_index_condition_3 hy).specialization_add_smul α⟩) (residue_condition_map d.hat) _

theorem continuous_at_gram_of_coordinates {x : WeightedResidueData (WittCoordinateLift prime_measure_index_1) R.n} (hy : SmallRangeSequence R τ x.y) (hx : x.AlgebraicCoordinateData) :
    Continuous fun c => Ari_102.val ((d.T.exists_map_of_aeval_eq_zero_iff (d.field_range_le_of_ratios_generate x.y x.s x.t)).step c) := by
  refine (d.weighted_matrix_condition_residue hy _ _).continuous_step_valuation (fun e => ?_) ?_
  · have := (eq_zero_iff_both_zero (W := constant_weight_measure_data d.T d.hn) d.hn d.hτ d.finite_index_condition_3 hy).1 e
    exact hx.elim (· this.1) (· this.2)
  · filter_upwards [d.S.normal, (residue_condition_map (y := x.y) d.hat).1] with p hp hu using hp _ _ hu

theorem val_mem_of_small_range (x : WeightedResidueData (WittCoordinateLift prime_measure_index_1) R.n) (hy : SmallRangeSequence R τ x.y) (hx : x.AlgebraicCoordinateData) : d.val x ∈ d.ultrafilter_bounded x.y := by
  have e : d.T.point_pair_value (d.field_range_le_of_ratios_generate x.y x.s x.t) (d.coordinate_weight x.y) = d.T.D (d.field_range_le_of_ratios_generate x.y x.s x.t) :=
    le_antisymm (d.top hy _) ((d.derivative_eq_weight_pairing hy _ _).trans_le (d.T.valuation_estimate_of_local_coordinates.pairing_le_busemann _ _ _ inf_affine_relations_depth_one.1))
  obtain ⟨V, hV, h⟩ := invariant_span_of_bounded_generators _ (d.continuous_at_gram_of_coordinates hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩

theorem map_int_lift_eq_zero_value (y : WittCoordinateLift ℤ) : d.ultrafilter_bounded (fun l => (y l : prime_measure_index_1)) = d.ultrafilter_bounded 0 := by
  have e : d.T.valuation_estimate_of_local_coordinates.ν (P₀ R) (d.coordinate_weight fun l => (y l : prime_measure_index_1)) = d.T.valuation_estimate_of_local_coordinates.ν (P₀ R) (d.coordinate_weight 0) :=
    quotient_curve_weight_eq_zero_label (W := constant_weight_measure_data d.T d.hn) d.hn d.hτ d.finite_index_condition_3 d.T.eval_weighted_homogeneous_scale inf_affine_relations_depth_one.1 inf_affine_relations_depth_one.2 y
  simp only [ultrafilter_bounded, ultrafilter_bounded_congr e]

theorem idempotent_glue_mul (t : FilteredNilpotentGenerators R.n → ℝ≥0) (U : d.T.prime_measure_space) (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  simp only [val, zero_mul] at h ⊢
  have zero : d.field_range_le_of_ratios_generate 0 0 0 = 0 := (eq_zero_iff_both_zero (W := constant_weight_measure_data d.T d.hn) d.hn d.hτ d.finite_index_condition_3 d.small_range_sequence_zero).2 ⟨rfl, rfl⟩
  induction t using Pi.single_induction with
  | zero => rw [zero, initial_map_preserves_cone_pairing.exists_bounded_local_ideal_expansion, Mri_100.zero_step, ite_eq_left le_rfl]; exact le_top
  | add f g hf hg =>
    have := d.add_block_eq_reconstruct d.small_range_sequence_zero 0 0 f g
    rw [add_zero] at this
    rw [this, initial_map_preserves_cone_pairing.box]
    simpa using (le_inf hf hg).trans (Mri_100.inf_step_le_sum_step _ _ 0 0)
  | single β ξ =>
    have := d.exists_smul_projective_repr d.small_range_sequence_zero ξ 0 (Pi.single β 1)
    rw [smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
    rw [this, initial_map_preserves_cone_pairing.smul]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [MetricCone.zero_smul', Mri_100.zero_step, ite_eq_left le_rfl]
      exact le_top
    · rw [Mri_100.smul_step_bounds hξ, zero_div]
      exact h β

theorem coefficient_sum_div (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hg : 0 ≤ g) (V V' : d.T.IteratedIdealBounds) :
    d.reindex_sigma_of_admissible u g (d.T.exists_multiple_of_eigenvalue_mem V) (d.T.exists_multiple_of_eigenvalue_mem V') = d.T.sum_nat_abs_coeff_le u (g * d.s) V V' / d.s := by
  rw [reindex_sigma_of_admissible, coeff_bound_independent_of_basis hu (mul_nonneg hg d.scale_pos_1.le) (d.T.eigenvalue_multiple_right_inverse _) (d.T.eigenvalue_multiple_right_inverse _)]

theorem reindexed_sum_le_depth_mul_rel (U U' : d.T.prime_measure_space) (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hg : 0 ≤ g) :
    d.reindex_sigma_of_admissible u g U U' ≤ (PadicComplexValuation.fin u).depth R * g * rel U U' := by
  have := exponential_scale_bound hu (mul_nonneg hg d.scale_pos_1.le) (d.T.differential_elimination_bound U) (d.T.differential_elimination_bound U')
  rw [eigenvalue_multiple_right_inverse, eigenvalue_multiple_right_inverse] at this
  rw [reindex_sigma_of_admissible, div_le_iff₀ d.scale_pos_1]
  linarith

theorem reindexed_sum_triangle (U U' h_arg_1029 : d.T.prime_measure_space) (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hg : 0 ≤ g) :
    d.reindex_sigma_of_admissible u g U h_arg_1029 ≤ d.reindex_sigma_of_admissible u g U U' + d.reindex_sigma_of_admissible u g U' h_arg_1029 := by
  rw [reindex_sigma_of_admissible, reindex_sigma_of_admissible, reindex_sigma_of_admissible, ← add_div]
  exact div_le_div_of_nonneg_right (coefficient_bound_triangle hu (mul_nonneg hg d.scale_pos_1.le) _ _ _) d.scale_pos_1.le

theorem sup_le_add (U' : d.T.prime_measure_space) (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hg : 0 ≤ g) (hz : SmallRangeSequence R τ z) :
    ∀ U₁ ∈ d.ultrafilter_bounded z, ∀ U₂ ∈ d.ultrafilter_bounded z, d.reindex_sigma_of_admissible u g (U₁ ⊔ U₂) U' ≤ d.reindex_sigma_of_admissible u g U₁ U' + d.reindex_sigma_of_admissible u g U₂ U' := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.exists_adic_ultraproduct_field.surj U'
  have := h₁.1.coefficient_bound_sup_left h₂.1 hu (mul_nonneg hg d.scale_pos_1.le) V'
  rw [(h₁.period_derivation_sup (d.top hz) h₂).2.2, add_zero] at this
  rw [← submodule_transfer_sup, d.coefficient_sum_div hu hg, d.coefficient_sum_div hu hg, d.coefficient_sum_div hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.scale_pos_1.le

theorem inf_le_add (U' : d.T.prime_measure_space) (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hg : 0 ≤ g) (hz : SmallRangeSequence R τ z) :
    ∀ U₁ ∈ d.ultrafilter_bounded z, ∀ U₂ ∈ d.ultrafilter_bounded z, d.reindex_sigma_of_admissible u g U' (U₁ ⊓ U₂) ≤ d.reindex_sigma_of_admissible u g U' U₁ + d.reindex_sigma_of_admissible u g U' U₂ := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.exists_adic_ultraproduct_field.surj U'
  have := h₁.1.coefficient_bound_sup_right h₂.1 hu (mul_nonneg hg d.scale_pos_1.le) V'
  rw [(h₁.period_derivation_sup (d.top hz) h₂).2.2, add_zero] at this
  rw [← class_inf, d.coefficient_sum_div hu hg, d.coefficient_sum_div hu hg, d.coefficient_sum_div hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.scale_pos_1.le

theorem estimate_of_single_depth_weight (s : FilteredNilpotentGenerators R.n → ℝ≥0) (β : ℝ) (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hd : 0 < (PadicComplexValuation.fin u).depth R)
    (h2 : 2 * (PadicComplexValuation.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : SmallRangeSequence R τ z) (e : z 6 = algebraic_relation_of_cofinite_specializations u)
    (hs : ∀ b, s b = if FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain b = 6 then 1 else 0) : d.reindex_sigma_of_admissible u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (valuation_step_comparison (x := d.field_range_le_of_ratios_generate z s 0) (x' := d.field_range_le_of_ratios_generate 0 s 0) (β := β * d.s) hu
    (mul_nonneg hg d.scale_pos_1.le) (indicator_weight_of_depth_bound (W := constant_weight_measure_data d.T d.hn) d.hn d.hτ d.finite_index_condition_3 hz hu hd h2 e hs)
    (d.T.eigenvalue_multiple_right_inverse _).le ?_) d.scale_pos_1.le
  rw [eigenvalue_multiple_right_inverse, ← sub_mul]
  rfl

theorem pairwise_independent_family_bound {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) (ω : Fin 7 → ℝ≥0) (γ : ℝ) (U K : d.T.prime_measure_space)
    (hu : ∀ f, (PadicComplexValuation.fin (u f)).AffineRelationSystem R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (PadicComplexValuation.fin (u f)).places_coprime R (.fin (u f')))
    (hz : SmallRangeSequence R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hU : U ∈ d.ultrafilter_bounded z) (hK : K ∈ d.ultrafilter_bounded 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω β.matrix_evaluations_eq_on_domain, 0⟩) (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω β.matrix_evaluations_eq_on_domain, γ⟩ ≤ K) :
    (∑ f, (PadicComplexValuation.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.reindex_sigma_of_admissible (u f) (g f) U K := by
  obtain ⟨V, rfl, hV⟩ := hU
  obtain ⟨V', rfl, hV'⟩ := hK
  have inv : d.field_range_le_of_ratios_generate z 0 (fun β => ω β.matrix_evaluations_eq_on_domain) = d.field_range_le_of_ratios_generate 0 0 fun β => ω β.matrix_evaluations_eq_on_domain := d.ratio_value_eq_zero_parameter hz fun _ => .inl zero_le
  have e : (d.coordinate_weight z ⊞ d.field_range_le_of_ratios_generate 0 0 (fun β => ω β.matrix_evaluations_eq_on_domain) : d.T.X) = d.coordinate_weight 0 ⊞ d.field_range_le_of_ratios_generate 0 0 fun β => ω β.matrix_evaluations_eq_on_domain := by
    rw [coordinate_weight, coordinate_weight, ← d.add_block_eq_reconstruct d.small_range_sequence_zero, ← inv, ← d.add_block_eq_reconstruct hz]
    exact d.ratio_value_eq_zero_parameter hz fun β => (hω β.matrix_evaluations_eq_on_domain).imp (fun h => by simp [h]) And.right
  have hi₀ := d.uniformization_weight_formula d.small_range_sequence_zero (fun β => τ β.matrix_evaluations_eq_on_domain) fun β => ω β.matrix_evaluations_eq_on_domain
  have h := ResidueDerivationData.pairwise_independent_family_bound (d.top d.small_range_sequence_zero) ((d.derivative_eq_weight_pairing d.small_range_sequence_zero _ _).trans ((MetricConeWithPairing.matrix_family_pairing_comm _ _).trans hi₀)) hi₀.ge
    (d.difference_eq_sum_self_pairings d.small_range_sequence_zero _) (inv ▸ d.difference_eq_sum_self_pairings hz _) e hV hV' lo hi (u := u) (g := fun f => g f * d.s)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.scale_pos_1.le⟩) hd
  simp only [fun f => d.coefficient_sum_div (hu f).1 (hu f).2 V V']
  rw [← Finset.sum_div, le_div_iff₀ d.scale_pos_1]
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  linarith

theorem sigma_div_scale_tendsto : Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.prime_scale_filter (𝓝 d.s) := by
  refine (d.T.limit_value.sqrt.comp R.tendsto_fst_ultrafilter).congr fun p => ?_
  simp [σ, Real.sqrt_div']

theorem ideal_term_convergence_residue_eval {x : BoundedLatticePairs (WeightedResidueData (WittCoordinateLift prime_measure_index_1) R.n)} (hx : x.box_parametrization_principle fun a => SmallRangeSequence R τ a.y ∧ a.AlgebraicCoordinateData) :
    ∃ V, d.T.exists_multiple_of_eigenvalue_mem V = x.eval d.val ∧
      d.T.IdealTermConvergence V fun p => (x.map (WeightedResidueData.map (exists_residue_specialization p.1 _))).eval (independent_residue_weight (d.T.ζ p) (d.E p) (d.σ p)) := by
  induction x with
  | atom a =>
    obtain ⟨V, hV, h⟩ := d.val_mem_of_small_range a hx.1 hx.2
    refine ⟨V, hV, (d.weighted_matrix_condition_residue hx.1 a.s a.t).valuation_family_asymptotic_bound (d.continuous_at_gram_of_coordinates hx.1 hx.2).continuousAt h.1 hV
      (b := fun p => a.β * d.σ p) ?_⟩
    simpa only [mul_div_assoc] using d.sigma_div_scale_tendsto.const_mul a.β
  | sup x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊔ V', by rw [submodule_transfer_sup, hV, hV']; rfl, h.ana_100 h'⟩
  | inf x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊓ V', by rw [class_inf, hV, hV']; rfl, h.log_quadratic_bound h'⟩

theorem tendsto_lambda_at_top : Tendsto (fun p : ℕ × Nat.Primes => (d.T.lam p.1 : ℝ)) R.prime_scale_filter atTop :=
  d.T.tendsto_lambda_at_top.comp R.tendsto_fst_ultrafilter

theorem exi_138 : Tendsto d.σ R.prime_scale_filter atTop := by
  refine (d.sigma_div_scale_tendsto.pos_mul_atTop d.scale_pos_1 d.tendsto_lambda_at_top).congr' ?_
  filter_upwards [d.tendsto_lambda_at_top.eventually_gt_atTop 0] with p hp using div_mul_cancel₀ _ hp.ne'

theorem small (C : ℝ) : ∀ᶠ p in R.prime_scale_filter, (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ) := by
  have exists_group_factorization : ∀ᶠ p in R.prime_scale_filter, (p.2 : ℕ) ∈ R.exists_group_factorization p.1 := R.eventually_prime_pair_iff.2 (R.eventually_mem_factorization.mono fun _ h _ => h)
  filter_upwards [d.sigma_div_scale_tendsto.eventually_le_const (lt_add_one _), exists_group_factorization, d.tendsto_lambda_at_top.eventually_ge_atTop 1,
    d.tendsto_lambda_at_top.eventually_ge_atTop (|C| * (d.s + 1)), R.tendsto_fst_ultrafilter.eventually d.T.eventually_lambda_sq_le_tenth_power,
    R.tendsto_fst_ultrafilter.eventually (UltrafilterScale.index_tendsto_at_top.eventually_ge_atTop 1)] with p h₁ h₂ h₃ h₄ h₅ h₆
  have h0 : 0 ≤ d.σ p := Real.sqrt_nonneg _
  rw [div_le_iff₀ (by linarith)] at h₁
  have h₇ : |C * d.σ p| ≤ R.J p.1 := by
    rw [abs_mul, abs_of_nonneg h0]
    calc |C| * d.σ p ≤ |C| * (d.s + 1) * d.T.lam p.1 := by rw [mul_assoc]; gcongr
      _ ≤ d.T.lam p.1 * d.T.lam p.1 := by gcongr
      _ ≤ R.J p.1 := by rw [← sq]; exact h₅.1.trans h₅.2
  calc (C * d.σ p) ^ 3 ≤ R.J p.1 ^ 3 := (pow_le_pow_left₀ (abs_nonneg _) h₇ 3).trans' (by
        rw [← abs_pow]; exact le_abs_self _)
    _ ≤ R.J p.1 ^ 10 := pow_le_pow_right₀ h₆ (by norm_num)
    _ ≤ _ := (R.mem_exp_cover_of_bounds h₂ h₆).2.1

theorem ex : ∀ᶠ p in R.prime_scale_filter, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧ siegel_uniformization_1 fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1, d.exi_138.eventually_gt_atTop 0] with p h₁ h₂ h₃
  rw [σ, Real.sq_sqrt (Real.sqrt_pos.1 h₃).le]
  exact ⟨h₁, h₂⟩

def ranked_value_space_of_polynomial_relations : RankedValueSpace X R τ where
  𝔏 := d.T.prime_measure_space
  val := d.val
  Tight := d.ultrafilter_bounded
  reindex_sigma_of_admissible := d.reindex_sigma_of_admissible
  val_inv _ _ _ _ hy h := by simp only [val, d.ratio_value_eq_zero_parameter hy fun β => .inl (h β)]
  corner := d.idempotent_glue_mul
  val_mem_of_small_range := d.val_mem_of_small_range
  tight_sup_closed _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.submodule_transfer_sup _ _, (h.period_derivation_sup (d.top hz) h').1⟩
  inf_mem_tight _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.class_inf _ _, (h.period_derivation_sup (d.top hz) h').2.1⟩
  map_int_lift_eq_zero_value := d.map_int_lift_eq_zero_value
  reindexed_sum_le_depth_mul_rel _ _ := d.reindexed_sum_le_depth_mul_rel
  reindexed_sum_triangle _ _ := d.reindexed_sum_triangle
  sup_le_add _ _ _ := d.sup_le_add
  inf_le_add _ _ _ := d.inf_le_add
  con _ _ _ := d.estimate_of_single_depth_weight
  pairwise_independent_family_bound u g _ ω γ U K hu hd hz hω _ _ := d.pairwise_independent_family_bound u g ω γ U K hu hd hz hω
  W := d.T.A.res
  ζ := d.T.ζ
  σ := d.σ
  E := d.E
  ex := d.ex
  exi_138 := d.exi_138
  small := d.small
  red _ _ hx hx' := by
    obtain ⟨V, hV, h⟩ := d.ideal_term_convergence_residue_eval hx
    obtain ⟨V', hV', h'⟩ := d.ideal_term_convergence_residue_eval hx'
    exact hV ▸ hV' ▸ h.tendsto_rel_zero_of_map h'

end Data_1

theorem finite_condition_of_residue_models {X : determinant_product_equations} (h : ∀ R : UltrafilterScale, 0 < R.n → Nonempty (EventualResidueModel X R)) : determinant_product_condition_2 X := by
  intro R τ hn hτ
  obtain ⟨S⟩ := h R hn
  have hτ' : ∀ l, 0 < τ l ∧ τ l < 2 := fun l => ⟨(hτ l).1, (hτ l).2.1⟩
  obtain ⟨Z, int_109⟩ := exists_generating_lie_word_extension R hτ'
  obtain ⟨E, hE⟩ := UltrafilterScale.exists_prime_power_coordinate_pair int_109.1 int_109.residue_family_of_bounds
  exact ⟨Data_1.ranked_value_space_of_polynomial_relations ⟨S, hn, hτ', Z, int_109, E, hE⟩⟩

end Ari_102.Pri_101
