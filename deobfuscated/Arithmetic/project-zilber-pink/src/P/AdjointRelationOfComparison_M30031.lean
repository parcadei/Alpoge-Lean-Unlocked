import P.ExistsAlgClosedValuationExtension_M22063
import P.TendstoOfFlatValuationTransfer_M88342

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.B
open Matrix NumberField Module L finitary_prime_condition.MatrixAction
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (Equ_100 embedded_point_condition complex_linear_map_of_rational analytic_matrix_condition_17)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (Val SeparatingLevelCoordinates PadicComplexValuation exists_homogeneous_polynomial_over_algebra)
open polynomial_differentiation_condition_1 (com_124)
open Filter Topology
variable {n l : ℕ} [Fact l.Prime]
theorem adjoint_relation_of_comparison {f : ℕ → ℚ_[l]} {x : ℚ_[l]} (h : ∀ j, ‖x - f j‖ ≤ ‖(l : ℚ_[l])‖ ^ j) : Tendsto f atTop (𝓝 x) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => (norm_sub_rev _ _).trans_le (h j))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one))
theorem affine_height_le_of_pullback_vanishes {T : ℕ → transform_compatible n ℚ_[l]} {X} (h : ∀ j, recursive_degree_bound_1 (‖(l : ℚ_[l])‖ ^ j) (X - T j)) : Tendsto T atTop (𝓝 X) :=
  tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => adjoint_relation_of_comparison fun j => h j a b
theorem tendsto_pair_sub_zero {T : ℕ → transform_compatible n ℚ_[l]} (h : ∀ i j, i ≤ j → recursive_degree_bound_1 (‖(l : ℚ_[l])‖ ^ i) (T i - T j)) : ∃ W, ∀ i, recursive_degree_bound_1 (‖(l : ℚ_[l])‖ ^ i) (W - T i) := by
  choose W t using fun a b => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun i => T i a b) _ 1 Padic.norm_p_lt_one
    fun i => by rw [dist_eq_norm, one_mul]; exact h i _ i.le_succ a b)
  exact ⟨W, fun i a b => le_of_tendsto ((t a b).sub_const _).norm (eventually_atTop.2 ⟨i, fun j e => (norm_sub_rev _ _).trans_le (h i j e a b)⟩)⟩
theorem adjoint_transform_sub_valuation_le : frobenius_intertwining_matrix_criterion := fun D C k y R σ p v r₀ γ c E e x w 𝔱 δ₀ δ projection_eq_of_bracket_eq_zero mk transcendence_basis_specialization_step l _ o => by
  have co := (Nat.coprime_primes Fact.out v.hp.1).2 o
  have lv : ∀ j, Ari_100 p (3 * l ^ j) := fun j => ⟨mul_pos three_pos (pow_pos (Fact.out : l.Prime).pos j), dvd_mul_right _ _,
    ((Nat.coprime_primes Nat.prime_three v.hp.1).2 projection_eq_of_bracket_eq_zero.ne).mul_left (co.pow_left j)⟩
  have padic_value_prime_zpow : ∀ j, ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ ≤ ‖(l : ℚ_[l])‖ ^ j := fun j => (padic_norm_le_of_dvd_1 (dvd_mul_left _ _)).trans_eq (by simp)
  let φ : transform_compatible D.n ℤ →+* transform_compatible D.n ℚ_[l] := (Rat.castHom _).mapMatrix.comp (Int.castRingHom ℚ).mapMatrix
  have bi : ∀ A, SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 (φ A) := fun A i j => (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
  have cg : ∀ M M', Ari_100 p M → Ari_100 p M' → M ∣ M' → SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ‖(M : ℚ_[l])‖ (φ (w M).1 - φ (w M').1) := fun M M' a b d =>
    (conjugate_period_lattice_iff_local a.1).1 ((transcendence_basis_specialization_step.cyclotomic_exponents_compatible M a).2 M' b d) l
  have c1 := fun i j (h : i ≤ j) => separating_level_coordinates_mono_1 (cg _ _ (lv i) (lv j) (mul_dvd_mul_left 3 (pow_dvd_pow l h))) (padic_value_prime_zpow i)
  obtain ⟨W, hW⟩ := tendsto_pair_sub_zero c1
  obtain ⟨W', hW'⟩ := tendsto_pair_sub_zero (T := fun j => φ (w (3 * l ^ j))⁻¹.1) fun i j h => by
    have := ((bi (w (3 * l ^ i))⁻¹.1).mul (separating_coordinates_neg (c1 i j h)) one_pos.le (by positivity)).mul (bi (w (3 * l ^ j))⁻¹.1) (by positivity) one_pos.le
    rwa [one_mul, mul_one, neg_sub, mul_sub, sub_mul, mul_assoc, ← map_mul, ← map_mul φ _ (w _).1, Units.mul_inv, Units.inv_mul, map_one,
      mul_one, one_mul] at this
  have a := affine_height_le_of_pullback_vanishes hW
  have g : Tendsto (fun j => φ (γ (3 * l ^ j))) atTop (𝓝 (R.ϱ l σ)) := affine_height_le_of_pullback_vanishes fun j => separating_level_coordinates_mono_1 (v := exists_homogeneous_polynomial_over_algebra l) ((R.lim σ γ mk l).2 _ (lv j).1) (padic_value_prime_zpow j)
  have i : W * W' = 1 := tendsto_nhds_unique (a.mul (affine_height_le_of_pullback_vanishes hW')) (tendsto_const_nhds.congr fun j => by rw [← map_mul, Units.mul_inv, map_one])
  have b : ∀ {W : transform_compatible D.n ℚ_[l]} {A}, recursive_degree_bound_1 (‖(l : ℚ_[l])‖ ^ 0) (W - φ A) → recursive_degree_bound_1 1 W := fun {W A} h =>
    sub_add_cancel W (φ A) ▸ SeparatingLevelCoordinates.add (v := exists_homogeneous_polynomial_over_algebra l) h (bi A)
  have q := fun j => mem_weight_space_iff.1 (padic_image_mem_group ((mem_congruence_image_iff three_pos dvd_rfl).1 ⟨_, (transcendence_basis_specialization_step.cyclotomic_exponents_compatible _ (lv j)).1, rfl⟩).1 l)
  have mv : ∀ {T : ℕ → transform_compatible D.n ℚ_[l]} {X} (z : complex_coordinate_condition D.n ℚ_[l]), Tendsto T atTop (𝓝 X) → Tendsto (fun j => T j *ᵥ z) atTop (𝓝 (X *ᵥ z)) :=
    fun z h => ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp h
  refine ⟨W, fun M m => ?_, ⟨⟨.of_mul_eq_one _ i, fun z => tendsto_nhds_unique (a.mul_const _) (((((matrix_to_derivation_polynomial D.L ℚ_[l]).continuous_of_finiteDimensional.tendsto
    _).comp (mv z a)).mul a).congr fun j => ((q j).1 z).symm)⟩, b (hW 0), inv_eq_right_inv i ▸ b (hW' 0)⟩, fun ω h => tendsto_nhds_unique
      (a.mul_const _) ((a.const_mul _).congr fun j => (q j).2 _ (period_growth_of_dual_coordinates (Rat.castHom ℚ_[l]) h)), sub_eq_zero.1 (tendsto_nhds_unique
        ((a.mul_const _).sub ((g.pow _).mul a)) (affine_height_le_of_pullback_vanishes fun j => ?_)), fun z h => finitary_prime_condition.TwoPointTestFunction.span_rat_image_le (K := ℚ_[l]) (P := ((R.ϱ l σ).mulVecLin ∘ₗ
          W.mulVecLin).eqLocus W.mulVecLin) (fun z h => ?_) (Submodule.subset_span ⟨z, h, rfl⟩)⟩
  · have u := lv (M.factorization l)
    have u' : Ari_100 p (3 * l ^ M.factorization l * M) := ⟨mul_pos u.1 m.1, m.2.1.mul_left _, u.2.2.mul_left m.2.2⟩
    have s : ‖(l : ℚ_[l])‖ ^ M.factorization l = ‖(M : ℚ_[l])‖ := by rw [factorial_bound_congr m.1, Padic.norm_p, inv_pow]
    have := (SeparatingLevelCoordinates.add (v := exists_homogeneous_polynomial_over_algebra l) (s ▸ hW _) (separating_level_coordinates_mono_1 (cg _ _ u u' (dvd_mul_right _ _)) ((padic_value_prime_zpow _).trans_eq s))).add
      (separating_coordinates_neg (cg _ _ m u' (dvd_mul_left _ _)))
    rwa [sub_add_sub_cancel, neg_sub, sub_add_sub_cancel] at this
  · obtain ⟨s, A, h⟩ := transcendence_basis_specialization_step.frob.2.2.2.2.2.2.2 _ (lv j)
    have := separating_coordinates_neg (separating_level_coordinates_mono_1 (padic_deviation_bound ⟨s, A, (congrArg _ (add_sub_cancel_right _ 1)).trans h⟩ co) (padic_value_prime_zpow j))
    rw [map_subst_of_constant_coeff_zero, add_sub_cancel_right, ← RingHom.mapMatrix_apply, map_sub, map_mul, map_pow] at this
    rw [zero_sub, ← map_pow φ, ← map_mul φ]
    exact this
  · refine (mulVec_mulVec _ _ _).trans (sub_eq_zero.1 (tendsto_nhds_unique ((mv _ (g.mul a)).sub (mv _ a))
      (tendsto_pi_nhds.2 fun s => adjoint_relation_of_comparison fun j => le_trans (le_of_eq ?_) ((finitary_prime_condition.TwoPointTestFunction.faithful_killing_representation (transcendence_basis_specialization_step.fix _ (lv j) z h s)).trans (padic_value_prime_zpow j)))))
    rw [Pi.zero_apply, zero_sub, norm_neg, ← map_mul, mulVec_mulVec]
    simp [φ, mulVec, dotProduct, finitary_prime_condition.TwoPointTestFunction.mixed_monomial_coordinate]
end finite_scale_index.integral_polynomial_hypothesis.B
