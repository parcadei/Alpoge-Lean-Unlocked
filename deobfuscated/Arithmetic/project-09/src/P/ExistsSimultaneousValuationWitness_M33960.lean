module
public import P.ExistsBaseCoordinatesOfGaloisStableLin_M82133
public import P.RelatedImagesOfGaussian_M48660
public import P.PairedIntegralsEqDiagonal_M30217
import P.ExistsBranchedFibersAndPullback_M28858
import P.EventuallyTransferToAlgClosedFields_M36592

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace Ari_102.Pri_101
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}
namespace DerivationEmbeddingInvariance
variable (S : DerivationEmbeddingInvariance D)

def exists_simultaneous_valuation_witness (γ : ℝ → ℝ≥0) (n : ℕ) : number_field_zeta_condition.IndependentSum W n := fun E a =>
  prime_power_fiber_scaling_finset_sum Finset.univ fun α => prime_power_fiber_scaling_finset_sum Finset.univ fun j : Fin n => a (α, j) • S.G γ n (j + 1) (E α)

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {σ : Type} [Fintype σ] [DecidableEq σ]
  {E : σ → characteristic_locus → ZMod (p ^ n)}

omit [W.IsDense] [DecidableEq σ] in
private theorem simultaneous_witness_eq_sum (γ : ℝ → ℝ≥0) (E : σ → characteristic_locus → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    S.exists_simultaneous_valuation_witness γ n E a = prime_power_fiber_scaling_finset_sum Finset.univ fun α => S.exists_branched_fibers_and_pullback γ n (fun j => a (α, j)) (E α) := rfl

omit [W.IsDense] in
private theorem simultaneous_witness_unit (γ : ℝ → ℝ≥0) (E : characteristic_locus → ZMod (p ^ n)) (a : Unit × Fin n → ℝ≥0) :
    S.exists_simultaneous_valuation_witness γ n (fun _ : Unit => E) a = S.exists_branched_fibers_and_pullback γ n (fun j => a ((), j)) E := by
  rw [simultaneous_witness_eq_sum, Finset.univ_unique, finset_sum_character_singleton]

omit [W.IsDense] [DecidableEq σ] in
private theorem valuation_witness_smul (γ : ℝ → ℝ≥0) (E : σ → characteristic_locus → ZMod (p ^ n)) (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) :
    S.exists_simultaneous_valuation_witness γ n E (t • a) = t • S.exists_simultaneous_valuation_witness γ n E a := by
  rw [simultaneous_witness_eq_sum, simultaneous_witness_eq_sum, smul_finset_sum_character]
  exact finset_sum_character_congr_1 fun α _ => S.fiber_pullback_smul γ t _ _

private theorem weierstrass_operator_add (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    S.exists_simultaneous_valuation_witness γ n E (a + b) = S.exists_simultaneous_valuation_witness γ n E a ⊞₂ S.exists_simultaneous_valuation_witness γ n E b := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_additive_pairing_cone_2 hE
  have eventually_norm_sub_fderiv_le_second_variable := (joint_iff_marginals_and_independence.1 hE).1
  rw [simultaneous_witness_eq_sum, simultaneous_witness_eq_sum, simultaneous_witness_eq_sum, ← flat.pair_finset_sum (fun α _ => mem α _ (S.shifted_point_mem_ball hγ (eventually_norm_sub_fderiv_le_second_variable α) _))
    fun α _ => mem α _ (S.shifted_point_mem_ball hγ (eventually_norm_sub_fderiv_le_second_variable α) _)]
  exact finset_sum_character_congr_1 fun α _ => S.pullback_preserves_addition hγ (eventually_norm_sub_fderiv_le_second_variable α) _ _

theorem eval_single_eq_coordinate (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) (α : σ) (j : Fin n) :
    S.exists_simultaneous_valuation_witness γ n E (Pi.single (α, j) 1) = S.G γ n (j + 1) (E α) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_additive_pairing_cone_2 hE
  have eventually_norm_sub_fderiv_le_second_variable := (joint_iff_marginals_and_independence.1 hE).1
  rw [simultaneous_witness_eq_sum, flat.sum_character_eq_single (Finset.mem_univ α) (mem α _ (S.shifted_point_mem_ball hγ (eventually_norm_sub_fderiv_le_second_variable α) _)) fun β _ e => by
    rw [← S.eq_zero_of_vanishes_on_real γ (E β)]
    exact congrArg (S.exists_branched_fibers_and_pullback γ n · (E β)) (funext fun k => by simp [e]),
    S.pullback_of_single_support hγ (eventually_norm_sub_fderiv_le_second_variable α) j fun k e => by simp [e], Pi.single_eq_same, one_smul]

private theorem bilinear_form_eq_sum_pairings (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (hE : siegel_uniformization_1 fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    matrix_family_bilinear_form (S.exists_simultaneous_valuation_witness γ n E a) (S.exists_simultaneous_valuation_witness γ' n E b) = ∑ x, ∑ y, (a x : ℝ) * number_field_zeta_condition.sum_100 σ n (pri_101 p γ γ') x y * b y := by
  obtain ⟨ℒ, flat, mem, -, ske_100⟩ := S.exists_additive_pairing_cone_2 hE
  have eventually_norm_sub_fderiv_le_second_variable := (joint_iff_marginals_and_independence.1 hE).1
  rw [simultaneous_witness_eq_sum, simultaneous_witness_eq_sum, flat.exists_compatible_parameter_fibers (fun α _ => mem α _ (S.shifted_point_mem_ball hγ (eventually_norm_sub_fderiv_le_second_variable α) _))
    fun α _ => mem α _ (S.shifted_point_mem_ball hγ' (eventually_norm_sub_fderiv_le_second_variable α) _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single_of_mem α (Finset.mem_univ α) fun β _ e =>
    ske_100 α β _ _ e.symm (S.shifted_point_mem_ball hγ (eventually_norm_sub_fderiv_le_second_variable α) _) (S.shifted_point_mem_ball hγ' (eventually_norm_sub_fderiv_le_second_variable β) _), S.prime_pairing_eq_double_sum hγ hγ' (eventually_norm_sub_fderiv_le_second_variable α)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem α (Finset.mem_univ α) fun β _ e => by
    simp [number_field_zeta_condition.sum_100, e.symm]]
  simp [number_field_zeta_condition.sum_100]

private theorem bounded_polar_witness (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    mem_polar_cone_1 (S.exists_simultaneous_valuation_witness γ n E a) ∧ bou_100 (fun ω α => E α ω) (S.exists_simultaneous_valuation_witness γ n E a) :=
  let ⟨_, flat, mem, hN, _⟩ := S.exists_additive_pairing_cone_2 hE
  hN _ (flat.finset_sum_mem_cone fun α _ => mem α _ (S.shifted_point_mem_ball hγ ((joint_iff_marginals_and_independence.1 hE).1 α) _))

private theorem valuation_witness_reindex (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    S.exists_simultaneous_valuation_witness γ n E a = S.exists_simultaneous_valuation_witness γ n (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_additive_pairing_cone_2 hE
  exact flat.sum_character_equiv (u := fun α => S.exists_branched_fibers_and_pullback γ n (fun j => a (α, j)) (E α)) i
    (fun α => mem α _ (S.shifted_point_mem_ball hγ ((joint_iff_marginals_and_independence.1 hE).1 α) _)) fun α hα => by
      rw [show (fun j => a (α, j)) = 0 from funext fun j => ha (α, j) hα, eq_zero_of_vanishes_on_real]

private theorem fiber_character_sum_identity (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.exists_simultaneous_valuation_witness γ n E a = (S.exists_branched_fibers_and_pullback γ n (fun j => a (α, j)) (E α) ⊞₂ S.exists_branched_fibers_and_pullback γ n (fun j => a (β, j)) (E β)) ⊞₂
      prime_power_fiber_scaling_finset_sum ((Finset.univ.erase α).erase β) fun δ => S.exists_branched_fibers_and_pullback γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.exists_additive_pairing_cone_2 hE
  flat.sum_eq_pair_add_sum_erase (u := fun δ => S.exists_branched_fibers_and_pullback γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.shifted_point_mem_ball hγ ((joint_iff_marginals_and_independence.1 hE).1 δ) _)

private theorem residue_update_comparison (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) {α β : σ} (e : α ≠ β)
    (u : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (ha : ∀ m, number_field_zeta_condition.norm_kronecker_eq_mul (fun j => a (α, j)) m ≤ number_field_zeta_condition.norm_kronecker_eq_mul (fun j => a (β, j)) m) :
    S.exists_simultaneous_valuation_witness γ n (Function.update E α fun ω => u * E α ω + χ * E β ω) a = S.exists_simultaneous_valuation_witness γ n E a := by
  have two := PrimeResidueMeasures.uniformization_pair_of_ne hE e
  rw [S.fiber_character_sum_identity hγ (PrimeResidueMeasures.siegel_uniformization_update hE e u χ) e, S.fiber_character_sum_identity hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, S.pullback_comparison hγ χ ha _ _ (by simpa using PrimeResidueMeasures.siegel_uniformization_unit_shear two u 0),
    S.profile_scalar_invariant hγ _ u (uniform_pair_iff.1 two).1]
  refine congrArg _ (finset_sum_character_congr_1 fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

private theorem related_images_of_residue_profiles (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (δ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, measurable_bounded_on_fundamental_interval p (δ α i)) ∧
      SquareCornerBounds Ξ (S.exists_simultaneous_valuation_witness γ n E a) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => residue_profile_mem D n (δ α) (E α)) := by
  have eventually_norm_sub_fderiv_le_second_variable := (joint_iff_marginals_and_independence.1 hE).1
  have hp : 3 ≤ p := le_trans (by norm_num) S.meromorphic_data
  cases n with
  | zero =>
    refine ⟨0, 0, fun _ _ => PrimeResidueMeasures.measurable_bounded_zero, square_corner_zero_iff_eq.2 (finset_sum_character_congr_1 fun α _ => ?_)⟩
    rw [residue_profile_mem, Finset.univ_eq_empty, sum_character_empty, Finset.range_zero, sum_character_empty]
  | succ m =>
    have one : ∀ α, polynomial_expression_bound_map_of_monomials ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => funext fun ω => by
      simp [polynomial_expression_bound_map_of_monomials, Matrix.one_apply]
    have digit_zero_one : ∀ α i, linear_combination_digit i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = admissible_ray_of_local_bounds p i ∘ E α := fun α i => by
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by omega)⟩
      have d₀ : admissible_ray_of_local_bounds p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [admissible_ray_of_local_bounds]
      have d₁ : admissible_ray_of_local_bounds p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [admissible_ray_of_local_bounds, ZMod.val_one]
      funext ω
      simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, Matrix.one_apply, apply_ite (admissible_ray_of_local_bounds p 0), d₀, d₁]
    choose δ frame_vanishing_and_independence mab_100 using fun α => S.residue_profile_matrix_pairing hγ (eventually_norm_sub_fderiv_le_second_variable α) fun j => a (α, j)
    have := exists_chart_for_parameter_fiber hE 1 isUnit_one δ frame_vanishing_and_independence (fun α => S.exists_branched_fibers_and_pullback γ (m + 1) (fun j => a (α, j)) (E α))
      (fun α => by rw [one]; exact (S.equivariant_branched_fibers hγ _).eqv.exists_base_coordinates_of_galois_stable_line (eventually_norm_sub_fderiv_le_second_variable α)) (fun α => by rw [one]; exact mab_100 α) hp
    simp only [digit_zero_one] at this
    exact ⟨_, δ, frame_vanishing_and_independence, this⟩

theorem related_matrix_images_of_witness (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    RelatedMatrixImages (S.exists_simultaneous_valuation_witness γ n E a) := by
  obtain ⟨Ξ, δ, hδ, mab_100⟩ := S.related_images_of_residue_profiles hγ hE a
  have digits := PrimeResidueMeasures.siegel_uniformization_digits hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => admissible_ray_of_local_bounds p q.2 ∘ E q.1) digits
  have nonempty_fundamental_interval_measure := related_matrix_images_sum D (le_trans (by norm_num) S.meromorphic_data) (E := fun q : σ × Fin n => admissible_ray_of_local_bounds p q.2 ∘ E q.1) digits
    (fun q => δ q.1 q.2) fun q => hδ _ _
  rw [flat.sum_character_prod_type fun q => mem _ q (hδ _ _)] at nonempty_fundamental_interval_measure
  rw [finset_sum_character_congr_1 (u := fun α => residue_profile_mem D n (δ α) (E α)) fun α _ =>
    flat.character_sum_range_eq_fin fun i hi => mem _ (α, ⟨i, hi⟩) (hδ α i)] at mab_100
  rwa [RelatedMatrixImages, mab_100.exists_computable_theta_level.1, mab_100.exists_computable_theta_level.2.1]

theorem moment_bounds_of_normalization (hγ : InseparableResidueComparison p γ) (le : ∀ μ, γ μ ≤ lam) : number_field_zeta_condition.IndependentSumAdditivity (S.exists_simultaneous_valuation_witness γ n) (pri_101 p γ γ) (prime_profile_value p γ) lam where
  add _ a b hE := S.weierstrass_operator_add hγ hE a b
  smul E t a _ := S.valuation_witness_smul γ E t a
  gram _ a b hE := S.bilinear_form_eq_sum_pairings hγ hγ hE a b
  sub _ i _ hE ha := S.valuation_witness_reindex hγ hE i ha
  modular_action_equivariance E a g hE := by
    rw [simultaneous_witness_eq_sum, smul_finset_sum_character_1]
    exact finset_sum_character_congr_1 fun α _ => (S.equivariant_branched_fibers hγ _).eqv g _ ((joint_iff_marginals_and_independence.1 hE).1 α)
  finite_polynomial_system_estimate E a α β u χ e hu hE ha := by
    obtain ⟨u, rfl⟩ := hu
    exact S.residue_update_comparison hγ hE a e u χ ha
  independent_residue_law E Z f a hE ind ha := by
    rw [simultaneous_witness_unit, simultaneous_witness_unit]
    have eqv := (S.equivariant_branched_fibers hγ fun j => a ((), j)).eqv
    exact independent_shift_identity eqv ((S.pullback_scaled_sum_comparison hγ le _).valuation_bound_mono_1 eqv (mul_le_of_le_one_right' ha)) hE ind f
  mod E E' a hE hle_121 := by
    rw [simultaneous_witness_unit, simultaneous_witness_unit]
    simpa using dist_le_of_observable_family_close (S.equivariant_branched_fibers hγ _).eqv (valuation_le_iff_inv_mul_mem_comap.1 (S.pullback_scaled_sum_comparison hγ le fun j => a ((), j))) hE hle_121
  independent_residue_estimate E Z a hE ind := by
    have mem := S.shifted_point_mem_ball hγ hE fun j => a ((), j)
    have sub := (S.cone_additive_and_bounded hE).2
    have prod := polar_cone_of_indep ind (sub _ mem).1 (mem_polar_cone_of_local hE.1) (sub _ (mem.box (S.smul_differential_mem_top E))).1 (sub _ mem).2
      (bounded_parameter_set_of_loc hE.1) (box_cone_and_is_closed_of_bounded_parameters Z).1.zero (bounded_parameter_set_of_loc ind.2.1)
    rw [number_field_zeta_condition.scaled_pair_sum, one_smul, simultaneous_witness_unit, ← S.profile_integral_eq_diagonal hγ hE]
    refine (congrArg _ (independent_sum_and_orthogonality ind).1).trans ?_
    simpa using prod.2.1
  target_mem_of_evaluation _ _ _ _ := NormalizedMeasureAction.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' :=
    (polar_cone_of_indep ind (S.bounded_polar_witness hγ hE a).1 (S.bounded_polar_witness hγ hE b).1 (S.weierstrass_operator_add hγ hE a b ▸ (S.bounded_polar_witness hγ hE _).1)
      (S.bounded_polar_witness hγ hE a).2 (S.bounded_polar_witness hγ hE b).2 hy.2 hy'.2).1
  mean _ a hE := (S.bounded_polar_witness hγ hE a).1.mul_volume_ball_le_lintegral_of_circle_average
  tail _ a A hE := by
    obtain ⟨int, bound⟩ := (S.related_matrix_images_of_witness hγ hE a).integrable_character_sum 2
    refine (number_field_zeta_condition.ResidueIntegration_1.second_moment_sq_le_fourth _ A int).trans (bound.trans_eq ?_)
    norm_num [Nat.doubleFactorial]

theorem exists_valuation_representation (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) {x : W.M.F}
    (hx : Cone {y | ∃ α j, j ≤ n ∧ y = S.G γ n j (E α)} x) : ∃ a, x = S.exists_simultaneous_valuation_witness γ n E a := by
  have zero : 0 = S.exists_simultaneous_valuation_witness γ n E 0 := (finset_sum_character_eq_zero fun α _ => S.eq_zero_of_vanishes_on_real γ (E α)).symm
  induction hx with
  | gen h =>
    obtain ⟨α, _ | j, hj, rfl⟩ := h
    · exact ⟨0, (S.residue_sum_zero_index hγ ((joint_iff_marginals_and_independence.1 hE).1 α)).trans zero⟩
    · exact ⟨_, (S.eval_single_eq_coordinate hγ hE α ⟨j, hj⟩).symm⟩
  | zero => exact ⟨0, zero⟩
  | box _ _ ih ih' =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, rfl⟩ := ih'
    exact ⟨a + b, (S.weierstrass_operator_add hγ hE a b).symm⟩
  | smul c _ ih =>
    obtain ⟨a, rfl⟩ := ih
    exact ⟨c • a, (S.valuation_witness_smul γ E c a).symm⟩

omit [Fintype σ] in
private theorem inner_product_bound_le_dimension_mul {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) : number_field_zeta_condition.sum_100 σ n κ x y ≤ n * κ := by
  rw [number_field_zeta_condition.sum_100]
  split_ifs
  · have : min (x.2 : ℕ) y.2 + 1 ≤ n := (min_le_left _ _).trans_lt x.2.2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hκ
  · positivity

theorem weighted_sum_sq_le (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (hE : siegel_uniformization_1 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    dist (S.exists_simultaneous_valuation_witness γ n E a) (S.exists_simultaneous_valuation_witness γ' n E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * summable_on_cone_of_polynomial_bound p γ γ' := by
  have nonneg : 0 ≤ summable_on_cone_of_polynomial_bound p γ γ' := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have gram : ∀ x y, number_field_zeta_condition.sum_100 σ n (summable_on_cone_of_polynomial_bound p γ γ') x y =
      number_field_zeta_condition.sum_100 σ n (pri_101 p γ γ) x y + number_field_zeta_condition.sum_100 σ n (pri_101 p γ' γ') x y - 2 * number_field_zeta_condition.sum_100 σ n (pri_101 p γ γ') x y := fun x y => by
    simp only [number_field_zeta_condition.sum_100, profile_distance_expansion hγ.1 hγ'.1]
    split_ifs <;> ring
  calc dist (S.exists_simultaneous_valuation_witness γ n E a) (S.exists_simultaneous_valuation_witness γ' n E a) ^ 2
      = ∑ x, ∑ y, (a x : ℝ) * number_field_zeta_condition.sum_100 σ n (summable_on_cone_of_polynomial_bound p γ γ') x y * a y := by
        rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, S.bilinear_form_eq_sum_pairings hγ hγ hE, S.bilinear_form_eq_sum_pairings hγ' hγ' hE, S.bilinear_form_eq_sum_pairings hγ hγ' hE]
        simp only [gram, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ x, ∑ y, (a x : ℝ) * (n * summable_on_cone_of_polynomial_bound p γ γ') * a y := by
        gcongr with x _ y _
        exact inner_product_bound_le_dimension_mul nonneg x y
    _ = n * (∑ q, (a q : ℝ)) ^ 2 * summable_on_cone_of_polynomial_bound p γ γ' := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring

private theorem linear_combination_indicator {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, exists_group_factorization η l ⊆ ima_100 p) (𝒥 : NormalizedMomentBounds W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, siegel_uniformization_1 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (window_indicator η l) n (j + 1) E)
    (hE : siegel_uniformization_1 fun ω α => E α ω) (w : σ × Λ × Fin n → ℝ≥0) :
    𝒥.comb E w = prime_power_fiber_scaling_finset_sum Finset.univ fun q => w q • S.G (window_indicator η q.2.1) n (q.2.2 + 1) (E q.1) := by
  classical
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_additive_pairing_cone_2 hE
  have single : ∀ (q : σ × Λ × Fin n) (t : ℝ≥0),
      𝒥.comb E (Pi.single q t) = t • S.G (window_indicator η q.2.1) n (q.2.2 + 1) (E q.1) := fun ⟨α, l, j⟩ t => by
    rw [← h l j _ ((joint_iff_marginals_and_independence.1 hE).1 α), show Pi.single (α, l, j) t = t • (Pi.single (α, l, j) 1 : _ → ℝ≥0) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], 𝒥.valuation_witness_smul E t _ hE,
      𝒥.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => Pi.single_eq_of_ne
        (fun e => hq ⟨(), (congrArg Prod.fst e).symm⟩) _]
    congr 2
    funext q
    change (Pi.single (α, l, j) 1 : σ × Λ × Fin n → ℝ≥0) (α, q.2) = _
    simp [Pi.single_apply]
  have part : ∀ s : Finset (σ × Λ × Fin n), 𝒥.comb E (∑ q ∈ s, Pi.single q (w q)) =
      prime_power_fiber_scaling_finset_sum s fun q => w q • S.G (window_indicator η q.2.1) n (q.2.2 + 1) (E q.1) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using 𝒥.valuation_witness_smul E 0 0 hE
    | insert q s hq ih =>
      rw [Finset.sum_insert hq, 𝒥.weierstrass_operator_add E _ _ hE, ih, single, uniformized_polar_family_bound flat hq fun q _ =>
        mem q.1 _ (S.weight_bound_of_coeff_filtration (residue_comparison_of_window_subset (hΛ _ q.2.1.2)) _ _ _)]
  rw [← part, Finset.univ_sum_single]

theorem evaluate_indicator_basis {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, exists_group_factorization η l ⊆ ima_100 p) (𝒥 : NormalizedMomentBounds W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, siegel_uniformization_1 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (window_indicator η l) n (j + 1) E)
    (hE : siegel_uniformization_1 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    number_field_zeta_condition.tendsto_centered_value_log 𝒥 E a = S.exists_simultaneous_valuation_witness (∑ l ∈ Λ, (lo η l).toNNReal • window_indicator η l) n E a := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_additive_pairing_cone_2 hE
  have eventually_norm_sub_fderiv_le_second_variable := (joint_iff_marginals_and_independence.1 hE).1
  have pf : ∀ l : Λ, InseparableResidueComparison p (window_indicator η l) := fun l => residue_comparison_of_window_subset (hΛ l l.2)
  have term : ∀ α (l : Λ) (j : Fin n) (t : ℝ≥0), t • S.G (window_indicator η l) n (j + 1) (E α) ∈ ℒ := fun α l j t =>
    mem α _ (S.weight_bound_of_coeff_filtration (pf l) t j _)
  rw [number_field_zeta_condition.tendsto_centered_value_log, S.linear_combination_indicator hΛ 𝒥 h hE, flat.sum_character_prod_type fun q : σ × Λ × Fin n => term q.1 q.2.1 q.2.2 _, exists_simultaneous_valuation_witness]
  refine finset_sum_character_congr_1 fun α _ => ?_
  rw [flat.sum_character_prod_type fun q : Λ × Fin n => term α q.1 q.2 _, flat.character_sum_comm fun l _ j _ => term α l j _]
  refine finset_sum_character_congr_1 fun j _ => ?_
  rw [← Finset.sum_coe_sort Λ, S.character_map_sum (fun (l : Λ) _ => (pf l).smul _) j.2 (eventually_norm_sub_fderiv_le_second_variable α), smul_finset_sum_character]
  exact finset_sum_character_congr_1 fun l _ => by rw [S.eisenstein_series_scale (pf l) _ j.2 (eventually_norm_sub_fderiv_le_second_variable α), mul_smul]

end DerivationEmbeddingInvariance
end Ari_102.Pri_101
