module
public import P.ExistsBaseCoordinatesOfGaloisStableLin_M82133
public import P.RelatedImagesOfGaussian_M48660
public import P.PairedIntegralsEqDiagonal_M30217
import P.ExistsBranchedFibersAndPullback_M28858
import P.EventuallyTransferToAlgClosedFields_M36592

@[expose] public section
open scoped NNReal BigOperators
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
  simp [simultaneous_witness_eq_sum, prime_power_fiber_scaling_finset_sum]

omit [W.IsDense] [DecidableEq σ] in
private theorem valuation_witness_smul (γ : ℝ → ℝ≥0) (E : σ → characteristic_locus → ZMod (p ^ n)) (t : ℝ≥0)
    (a : σ × Fin n → ℝ≥0) :
    S.exists_simultaneous_valuation_witness γ n E (t • a) = t • S.exists_simultaneous_valuation_witness γ n E a := by
  rw [simultaneous_witness_eq_sum, simultaneous_witness_eq_sum, smul_finset_sum_character]
  exact finset_sum_character_congr_1 fun α _ => S.fiber_pullback_smul γ t _ (E α)

private theorem weierstrass_operator_add (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    S.exists_simultaneous_valuation_witness γ n E (a + b) = S.exists_simultaneous_valuation_witness γ n E a ⊞₂ S.exists_simultaneous_valuation_witness γ n E b := by
  obtain ⟨eventually_norm_sub_fderiv_le_second_variable, -⟩ := joint_iff_marginals_and_independence.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_additive_pairing_cone_2 hE
  rw [simultaneous_witness_eq_sum, simultaneous_witness_eq_sum, simultaneous_witness_eq_sum, ← flat.pair_finset_sum (fun α _ => mem α _ (S.shifted_point_mem_ball hγ (eventually_norm_sub_fderiv_le_second_variable α) _))
    fun α _ => mem α _ (S.shifted_point_mem_ball hγ (eventually_norm_sub_fderiv_le_second_variable α) _)]
  exact finset_sum_character_congr_1 fun α _ => S.pullback_preserves_addition hγ (eventually_norm_sub_fderiv_le_second_variable α) _ _

theorem eval_single_eq_coordinate (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) (α : σ) (j : Fin n) :
    S.exists_simultaneous_valuation_witness γ n E (Pi.single (α, j) 1) = S.G γ n (j + 1) (E α) := by
  have u := (joint_iff_marginals_and_independence.1 hE).1
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_additive_pairing_cone_2 hE
  rw [simultaneous_witness_eq_sum,
    flat.sum_character_eq_single (Finset.mem_univ α) (mem α _ (S.shifted_point_mem_ball hγ (u α) _)) fun β _ hβ => ?_,
    S.pullback_of_single_support hγ (u α) j fun j' hj' => by simp [hj'], Pi.single_eq_same, one_smul]
  simpa [hβ, Pi.zero_def] using S.eq_zero_of_vanishes_on_real γ (E β)

private theorem bilinear_form_eq_sum_pairings (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (hE : siegel_uniformization_1 fun ω α => E α ω)
    (a b : σ × Fin n → ℝ≥0) : matrix_family_bilinear_form (S.exists_simultaneous_valuation_witness γ n E a) (S.exists_simultaneous_valuation_witness γ' n E b) =
      ∑ x, ∑ y, (a x : ℝ) * number_field_zeta_condition.sum_100 σ n (pri_101 p γ γ') x y * b y := by
  obtain ⟨eventually_norm_sub_fderiv_le_second_variable, -⟩ := joint_iff_marginals_and_independence.1 hE
  obtain ⟨ℒ, flat, mem, -, ske_100⟩ := S.exists_additive_pairing_cone_2 hE
  rw [simultaneous_witness_eq_sum, simultaneous_witness_eq_sum, flat.exists_compatible_parameter_fibers (fun α _ => mem α _ (S.shifted_point_mem_ball hγ (eventually_norm_sub_fderiv_le_second_variable α) _))
    (fun α _ => mem α _ (S.shifted_point_mem_ball hγ' (eventually_norm_sub_fderiv_le_second_variable α) _))]
  simp only [Fintype.sum_prod_type, number_field_zeta_condition.sum_100]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases e : α = β
  · subst e
    rw [S.prime_pairing_eq_double_sum hγ hγ' (eventually_norm_sub_fderiv_le_second_variable α)]
    simp
  · rw [ske_100 α β _ _ e (S.shifted_point_mem_ball hγ (eventually_norm_sub_fderiv_le_second_variable α) _) (S.shifted_point_mem_ball hγ' (eventually_norm_sub_fderiv_le_second_variable β) _)]
    simp [e]

private theorem bounded_polar_witness (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    mem_polar_cone_1 (S.exists_simultaneous_valuation_witness γ n E a) ∧ bou_100 (fun ω α => E α ω) (S.exists_simultaneous_valuation_witness γ n E a) := by
  obtain ⟨eventually_norm_sub_fderiv_le_second_variable, -⟩ := joint_iff_marginals_and_independence.1 hE
  obtain ⟨ℒ, flat, mem, hN, -⟩ := S.exists_additive_pairing_cone_2 hE
  exact hN _ (flat.finset_sum_mem_cone fun α _ => mem α _ (S.shifted_point_mem_ball hγ (eventually_norm_sub_fderiv_le_second_variable α) _))

private theorem valuation_witness_reindex (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) {τ : Type} [Fintype τ]
    (i : τ ↪ σ)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    S.exists_simultaneous_valuation_witness γ n E a = S.exists_simultaneous_valuation_witness γ n (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨eventually_norm_sub_fderiv_le_second_variable, -⟩ := joint_iff_marginals_and_independence.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_additive_pairing_cone_2 hE
  refine flat.sum_character_equiv i (fun α => mem α _ (S.shifted_point_mem_ball hγ (eventually_norm_sub_fderiv_le_second_variable α) _)) fun α hα => ?_
  exact (congrArg (S.exists_branched_fibers_and_pullback γ n · (E α)) (funext fun j => ha (α, j) hα)).trans (S.eq_zero_of_vanishes_on_real γ (E α))

private theorem fiber_character_sum_identity (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) {α β : σ} (e : α ≠ β)
    (a : σ × Fin n → ℝ≥0) : S.exists_simultaneous_valuation_witness γ n E a =
      (S.exists_branched_fibers_and_pullback γ n (fun j => a (α, j)) (E α) ⊞₂ S.exists_branched_fibers_and_pullback γ n (fun j => a (β, j)) (E β)) ⊞₂
      prime_power_fiber_scaling_finset_sum ((Finset.univ.erase α).erase β) fun δ => S.exists_branched_fibers_and_pullback γ n (fun j => a (δ, j)) (E δ) := by
  obtain ⟨eventually_norm_sub_fderiv_le_second_variable, -⟩ := joint_iff_marginals_and_independence.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_additive_pairing_cone_2 hE
  exact flat.sum_eq_pair_add_sum_erase e fun α => mem α _ (S.shifted_point_mem_ball hγ (eventually_norm_sub_fderiv_le_second_variable α) _)

private theorem residue_update_comparison (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0)
    {α β : σ} (e : α ≠ β)
    (u : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (ha : ∀ m, number_field_zeta_condition.norm_kronecker_eq_mul (fun j => a (α, j)) m ≤ number_field_zeta_condition.norm_kronecker_eq_mul (fun j => a (β, j)) m) :
    S.exists_simultaneous_valuation_witness γ n (Function.update E α fun ω => u * E α ω + χ * E β ω) a = S.exists_simultaneous_valuation_witness γ n E a := by
  have two := PrimeResidueMeasures.uniformization_pair_of_ne hE e
  rw [S.fiber_character_sum_identity hγ (PrimeResidueMeasures.siegel_uniformization_update hE e u χ) e, S.fiber_character_sum_identity hγ hE e, Function.update_self,
    Function.update_of_ne e.symm]
  have hu : (fun ω => (u : ZMod (p ^ n)) * E α ω + χ * E β ω) =
      fun ω => (u : ZMod (p ^ n)) * (E α ω + (u⁻¹ : (ZMod (p ^ n))ˣ) * χ * E β ω) := by
    funext ω
    rw [mul_add, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hu, S.profile_scalar_invariant hγ _ u (uniform_pair_iff.1 (PrimeResidueMeasures.uniformization_shear_1 two _)).1,
    S.pullback_comparison hγ _ ha _ _ two]
  congr 1
  exact finset_sum_character_congr_1 fun δ hδ => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

private theorem related_images_of_residue_profiles (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (δ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, measurable_bounded_on_fundamental_interval p (δ α i)) ∧
      SquareCornerBounds Ξ (S.exists_simultaneous_valuation_witness γ n E a) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => residue_profile_mem D n (δ α) (E α)) := by
  have eventually_norm_sub_fderiv_le_second_variable := (joint_iff_marginals_and_independence.1 hE).1
  rcases n with _ | m
  · refine ⟨0, 0, fun _ _ => PrimeResidueMeasures.measurable_bounded_zero, square_corner_zero_iff_eq.2 ?_⟩
    rw [simultaneous_witness_eq_sum]
    refine finset_sum_character_congr_1 fun α _ => ?_
    simp [exists_branched_fibers_and_pullback, residue_profile_mem]
  · have row : ∀ α, polynomial_expression_bound_map_of_monomials ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => by
      funext ω
      simp [polynomial_expression_bound_map_of_monomials, Matrix.one_apply]
    have h_loc_8725 : ∀ α i, linear_combination_digit i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = admissible_ray_of_local_bounds p i ∘ E α := by
      intro α i
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by have := S.meromorphic_data; omega)⟩
      have zero : admissible_ray_of_local_bounds p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [admissible_ray_of_local_bounds]
      have one : admissible_ray_of_local_bounds p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [admissible_ray_of_local_bounds, ZMod.val_one]
      funext ω
      simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, Matrix.one_apply, apply_ite (admissible_ray_of_local_bounds p 0), zero, one]
    choose δ frame_vanishing_and_independence mab_100 using fun α => S.residue_profile_matrix_pairing hγ (eventually_norm_sub_fderiv_le_second_variable α) fun j => a (α, j)
    have h := exists_chart_for_parameter_fiber hE 1 isUnit_one δ frame_vanishing_and_independence (fun α => S.exists_branched_fibers_and_pullback γ (m + 1) (fun j => a (α, j)) (E α))
      (fun α => by rw [row]; exact (S.equivariant_branched_fibers hγ _).eqv.exists_base_coordinates_of_galois_stable_line (eventually_norm_sub_fderiv_le_second_variable α))
      (fun α => by rw [row]; exact mab_100 α) (by have := S.meromorphic_data; omega)
    simp only [h_loc_8725] at h
    exact ⟨_, δ, frame_vanishing_and_independence, h⟩

theorem related_matrix_images_of_witness (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    RelatedMatrixImages (S.exists_simultaneous_valuation_witness γ n E a) := by
  obtain ⟨Ξ, δ, hδ, mab_100⟩ := S.related_images_of_residue_profiles hγ hE a
  have digits := PrimeResidueMeasures.siegel_uniformization_digits hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => admissible_ray_of_local_bounds p q.2 ∘ E q.1) digits
  have sum : (prime_power_fiber_scaling_finset_sum Finset.univ fun α => residue_profile_mem D n (δ α) (E α)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun q : σ × Fin n => D.indicator_transform_at_six (δ q.1 q.2) (admissible_ray_of_local_bounds p q.2 ∘ E q.1) := by
    rw [flat.sum_character_prod_type fun q => mem _ q (hδ _ _)]
    exact finset_sum_character_congr_1 fun α _ => flat.character_sum_range_eq_fin fun i hi => mem _ (α, ⟨i, hi⟩) (hδ α i)
  rw [sum] at mab_100
  rw [RelatedMatrixImages, mab_100.exists_computable_theta_level.1, mab_100.exists_computable_theta_level.2.1]
  exact related_matrix_images_sum D (by have := S.meromorphic_data; omega) digits (fun q => δ q.1 q.2) fun q => hδ _ _

theorem moment_bounds_of_normalization (hγ : InseparableResidueComparison p γ) (le : ∀ μ, γ μ ≤ lam) :
    number_field_zeta_condition.IndependentSumAdditivity (S.exists_simultaneous_valuation_witness γ n) (pri_101 p γ γ) (prime_profile_value p γ) lam where
  add E a b hE := S.weierstrass_operator_add hγ hE a b
  smul E t a _ := S.valuation_witness_smul γ E t a
  gram E a b hE := S.bilinear_form_eq_sum_pairings hγ hγ hE a b
  sub E i a hE ha := S.valuation_witness_reindex hγ hE i ha
  modular_action_equivariance E a g hE := by
    rw [simultaneous_witness_eq_sum, simultaneous_witness_eq_sum, smul_finset_sum_character_1]
    refine finset_sum_character_congr_1 fun α _ => ?_
    exact (S.equivariant_branched_fibers hγ _).eqv g _ ((joint_iff_marginals_and_independence.1 hE).1 α)
  finite_polynomial_system_estimate E a α β u χ e hu hE ha := S.residue_update_comparison hγ hE a e hu.unit χ ha
  independent_residue_law E Z f a hE ind ha := by
    have eqv := (S.equivariant_branched_fibers hγ fun j => a ((), j)).eqv
    have bound := (S.pullback_scaled_sum_comparison hγ le fun j => a ((), j)).valuation_bound_mono_1 eqv (mul_le_of_le_one_right' ha)
    rw [simultaneous_witness_unit, simultaneous_witness_unit]
    exact independent_shift_identity eqv bound hE ind f
  mod E E' a hE hle_121 := by
    have h := dist_le_of_observable_family_close (S.equivariant_branched_fibers hγ fun j => a ((), j)).eqv
      (valuation_le_iff_inv_mul_mem_comap.1 (S.pullback_scaled_sum_comparison hγ le fun j => a ((), j))) hE hle_121
    rw [simultaneous_witness_unit, simultaneous_witness_unit]
    simpa using h
  independent_residue_estimate E Z a hE ind := by
    have hx := S.shifted_point_mem_ball hγ hE fun j => a ((), j)
    have cone := (S.cone_additive_and_bounded hE).2
    have h := polar_cone_of_indep ind (cone _ hx).1 (mem_polar_cone_of_local hE.1) (cone _ (hx.box (S.smul_differential_mem_top E))).1
      (cone _ hx).2
      (bounded_parameter_set_of_loc hE.1) (box_cone_and_is_closed_of_bounded_parameters Z).1.zero (bounded_parameter_set_of_loc ind.2.1)
    rw [number_field_zeta_condition.scaled_pair_sum, one_smul, simultaneous_witness_unit, ← S.profile_integral_eq_diagonal hγ hE]
    simp [← (independent_sum_and_orthogonality ind).1] at h
    exact h.2.1
  target_mem_of_evaluation _ _ _ _ := NormalizedMeasureAction.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod E Z a b y y' hE ind hy hy' := by
    obtain ⟨nonarchimedean_sum_le_one_mul, fa⟩ := S.bounded_polar_witness hγ hE a
    obtain ⟨nb, fb⟩ := S.bounded_polar_witness hγ hE b
    have derivation_triple := S.weierstrass_operator_add hγ hE a b ▸ (S.bounded_polar_witness hγ hE (a + b)).1
    exact (polar_cone_of_indep ind nonarchimedean_sum_le_one_mul nb derivation_triple fa fb hy.2 hy'.2).1
  mean E a hE := (S.bounded_polar_witness hγ hE a).1.mul_volume_ball_le_lintegral_of_circle_average
  tail E a A hE := by
    obtain ⟨int, bound⟩ := (S.related_matrix_images_of_witness hγ hE a).integrable_character_sum 2
    refine (number_field_zeta_condition.ResidueIntegration_1.second_moment_sq_le_fourth _ A int).trans (bound.trans_eq ?_)
    norm_num [Nat.doubleFactorial]

theorem exists_valuation_representation (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) {x : W.M.F}
    (hx : Cone {y | ∃ α j, j ≤ n ∧ y = S.G γ n j (E α)} x) : ∃ a, x = S.exists_simultaneous_valuation_witness γ n E a := by
  have zero : S.exists_simultaneous_valuation_witness γ n E 0 = 0 := by simpa using S.valuation_witness_smul γ E 0 0
  induction hx with
  | gen h =>
    obtain ⟨α, j, hj, rfl⟩ := h
    rcases j with _ | k
    · exact ⟨0, by rw [S.residue_sum_zero_index hγ ((joint_iff_marginals_and_independence.1 hE).1 α), zero]⟩
    · exact ⟨Pi.single (α, ⟨k, hj⟩) 1, (S.eval_single_eq_coordinate hγ hE α ⟨k, hj⟩).symm⟩
  | zero => exact ⟨0, zero.symm⟩
  | box _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (S.weierstrass_operator_add hγ hE a b).symm⟩
  | smul c _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨c • a, (S.valuation_witness_smul γ E c a).symm⟩

omit [Fintype σ] in
private theorem inner_product_bound_le_dimension_mul {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    number_field_zeta_condition.sum_100 σ n κ x y ≤ n * κ := by
  have := x.2.isLt
  unfold number_field_zeta_condition.sum_100
  split_ifs
  · exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by omega)) hκ
  · positivity

theorem weighted_sum_sq_le (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (hE : siegel_uniformization_1 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    dist (S.exists_simultaneous_valuation_witness γ n E a) (S.exists_simultaneous_valuation_witness γ' n E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * summable_on_cone_of_polynomial_bound p γ γ' := by
  have hd : 0 ≤ summable_on_cone_of_polynomial_bound p γ γ' := MeasureTheory.integral_nonneg fun μ => sq_nonneg _
  have key : ∀ x y, number_field_zeta_condition.sum_100 σ n (summable_on_cone_of_polynomial_bound p γ γ') x y = number_field_zeta_condition.sum_100 σ n (pri_101 p γ γ) x y +
      number_field_zeta_condition.sum_100 σ n (pri_101 p γ' γ') x y - 2 * number_field_zeta_condition.sum_100 σ n (pri_101 p γ γ') x y := by
    intro x y
    rw [profile_distance_expansion hγ.1 hγ'.1]
    unfold number_field_zeta_condition.sum_100
    split_ifs <;> ring
  rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, S.bilinear_form_eq_sum_pairings hγ hγ hE, S.bilinear_form_eq_sum_pairings hγ' hγ' hE,
    S.bilinear_form_eq_sum_pairings hγ hγ' hE, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (inner_product_bound_le_dimension_mul hd x y) (a x).coe_nonneg)
    (a y).coe_nonneg
  rw [key] at h
  linarith

private theorem linear_combination_indicator {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, exists_group_factorization η l ⊆ ima_100 p) (𝒥 : NormalizedMomentBounds W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, siegel_uniformization_1 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (window_indicator η l) n (j + 1) E)
    (hE : siegel_uniformization_1 fun ω α => E α ω) (w : σ × Λ × Fin n → ℝ≥0) :
    𝒥.comb E w = prime_power_fiber_scaling_finset_sum Finset.univ fun q => w q • S.G (window_indicator η q.2.1) n (q.2.2 + 1) (E q.1) := by
  obtain ⟨eventually_norm_sub_fderiv_le_second_variable, -⟩ := joint_iff_marginals_and_independence.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_additive_pairing_cone_2 hE
  have hG : ∀ q : σ × Λ × Fin n, w q • S.G (window_indicator η q.2.1) n (q.2.2 + 1) (E q.1) ∈ ℒ := fun q =>
    mem q.1 _ (.smul _ (S.cone_of_inseparable_residue_comparison (residue_comparison_of_window_subset (hΛ _ q.2.1.2)) q.2.2.2 _))
  have one : ∀ q : σ × Λ × Fin n,
      𝒥.comb E (Pi.single q 1) = S.G (window_indicator η q.2.1) n (q.2.2 + 1) (E q.1) := by
    intro q
    rw [𝒥.sub E ⟨fun _ : Unit => q.1, fun _ _ _ => rfl⟩ _ hE fun r hr => ?_]
    · convert h q.2.1 q.2.2 (E q.1) (eventually_norm_sub_fderiv_le_second_variable q.1) using 2
      all_goals first
        | rfl
        | funext r
          simp only [Pi.single_apply, Prod.ext_iff]
          exact if_congr ⟨And.right, fun h => ⟨rfl, h⟩⟩ rfl rfl
    · have : r.1 ≠ q.1 := fun e => hr ⟨(), e.symm⟩
      simp [Prod.ext_iff, this]
  have part : ∀ s : Finset (σ × Λ × Fin n), 𝒥.comb E (∑ q ∈ s, w q • Pi.single q 1) =
      prime_power_fiber_scaling_finset_sum s fun q => w q • S.G (window_indicator η q.2.1) n (q.2.2 + 1) (E q.1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using 𝒥.valuation_witness_smul E 0 0 hE
    | insert q s hq ih =>
      rw [Finset.sum_insert hq, 𝒥.weierstrass_operator_add E _ _ hE, 𝒥.valuation_witness_smul E _ _ hE, one, ih,
        uniformized_polar_family_bound flat hq fun r _ => hG r]
  rw [← part]
  congr 1
  funext r
  simp [Finset.sum_apply, Pi.single_apply]

theorem evaluate_indicator_basis {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, exists_group_factorization η l ⊆ ima_100 p) (𝒥 : NormalizedMomentBounds W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, siegel_uniformization_1 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (window_indicator η l) n (j + 1) E)
    (hE : siegel_uniformization_1 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    number_field_zeta_condition.tendsto_centered_value_log 𝒥 E a = S.exists_simultaneous_valuation_witness (∑ l ∈ Λ, (lo η l).toNNReal • window_indicator η l) n E a := by
  obtain ⟨eventually_norm_sub_fderiv_le_second_variable, -⟩ := joint_iff_marginals_and_independence.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_additive_pairing_cone_2 hE
  have m : ∀ α (l : Λ) (j : Fin n) (c : ℝ≥0), c • S.G (window_indicator η l) n (j + 1) (E α) ∈ ℒ :=
    fun α l j c => mem α _ (.smul c (S.cone_of_inseparable_residue_comparison (residue_comparison_of_window_subset (hΛ _ l.2)) j.2 _))
  have steps : ∀ α (j : Fin n), S.G (∑ l : Λ, (lo η l).toNNReal • window_indicator η l) n (j + 1) (E α) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun l : Λ => (lo η l).toNNReal • S.G (window_indicator η l) n (j + 1) (E α) := by
    intro α j
    rw [S.character_map_sum (fun l _ => (residue_comparison_of_window_subset (hΛ _ l.2)).smul _) j.2 (eventually_norm_sub_fderiv_le_second_variable α)]
    exact finset_sum_character_congr_1 fun l _ => S.eisenstein_series_scale (residue_comparison_of_window_subset (hΛ _ l.2)) _ j.2 (eventually_norm_sub_fderiv_le_second_variable α)
  rw [← Finset.sum_coe_sort Λ, number_field_zeta_condition.tendsto_centered_value_log, S.linear_combination_indicator hΛ 𝒥 h hE, simultaneous_witness_eq_sum,
    flat.sum_character_prod_type fun q => m _ _ _ _]
  refine finset_sum_character_congr_1 fun α _ => ?_
  rw [flat.sum_character_prod_type fun q => m _ _ _ _, exists_branched_fibers_and_pullback, flat.character_sum_comm fun l _ j _ => m _ _ _ _]
  refine finset_sum_character_congr_1 fun j _ => ?_
  rw [steps, smul_finset_sum_character]
  exact finset_sum_character_congr_1 fun l _ => mul_smul _ _ _

end DerivationEmbeddingInvariance
end Ari_102.Pri_101
