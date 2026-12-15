import P.IdempotentGlueMul_M58693
import P.ExistsCommonNumberField_M05032
import P.RealCoordinatePolynomialIdentity_M72625
import P.RealCoordinatePolynomialBound_M31925
import P.SummableAndTsumGeometricNatAbs_M22858
import P.ThetaEvaluationOnFactorialPeriods_M35708

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.N
open SiegelGeometry.SchemeSetting_1 w_arith.AbelianHeights_1 Matrix Complex MvPolynomial

theorem reciprocal_reduction_condition : RealPolynomialCoordinates.continuous_polynomial_bound_1 fun g => 1 / (dist_le_of_rare_residue_error g : ℝ) := fun g =>
  ⟨by have := residue_error_bound_pos g; positivity, fun τ hτ => by
    obtain ⟨γ, h⟩ := exists_reduced_representative τ hτ
    obtain ⟨hs, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ := reduced_of_matrix_condition h
    exact ⟨γ.1, γ.2, r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hs.1.apply i j] at this), add_le_mul_add_div, mul_pow_add_sq_le⟩⟩

theorem genus_bound_pos_1 (g : ℕ) : 0 < bound_in_genus g := Nat.succ_pos _

theorem genus_matrix_bound : RealPolynomialCoordinates.uniform_polynomial_threshold bound_in_genus := by
  have h := real_coordinate_polynomial_identity _ _ matrix_group_condition_holds reciprocal_reduction_condition
    (real_coordinate_polynomial_bound _ theta_lattice_summand_transformation_law differential_submodule_criterion polynomial_specialization_condition_holds_7 complex_matrix_quadratic_decay_bound)
    theta_transformation_law_iff_siegel_transform
  intro g a b ha hb
  have hr : (dist_le_of_rare_residue_error g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (residue_error_bound_pos g).ne'
  have hle : max (⌈2 * (((g : ℝ) + 3 * ((g : ℝ) + 1)) / (1 / (dist_le_of_rare_residue_error g : ℝ)) ^ 2)⌉₊ + 1) 1 ≤ bound_in_genus g :=
    max_le (Nat.succ_le_succ (Nat.ceil_le.2 (le_of_eq (by push_cast; field_simp; ring)))) (genus_bound_pos_1 g)
  exact h g a b (hle.trans ha) (hle.trans hb)

theorem submodule_limit_of_theta_transformation (g n : ℕ) (hn : n = bound_in_genus g) : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ k : ℕ,
    ∀ F, theta_transformation_law_2 ((k + 1) * (2 * n) ^ 2) τ F → SubmoduleLimitModel (2 * n) (k + 1) τ F := by
  have h := genus_matrix_bound g
  rw [← hn] at h
  obtain ⟨N₀, rfl⟩ : ∃ N₀, n = N₀ + 1 := ⟨_, hn⟩
  intro τ hτ
  have hle : N₀ + 1 ≤ (2 * (N₀ + 1)) ^ 2 := by nlinarith
  have h1 : ∀ F, theta_transformation_law_2 ((2 * (N₀ + 1)) ^ 2) τ F → SubmoduleLimitModel (2 * (N₀ + 1)) 1 τ F := fun F hF =>
    submodule_limit_model_of_mem_span (by rintro _ ⟨u, rfl⟩; exact theta_summand_limit_model (by omega) hτ u)
      (differential_submodule_criterion g _ τ (by positivity) hτ F hF)
  intro k
  induction k with
  | zero => intro F hF; rw [zero_add, one_mul] at hF; exact h1 F hF
  | succ k ih =>
    intro F hF
    rw [add_mul (k + 1), one_mul] at hF
    refine submodule_limit_model_of_mem_span ?_ (h _ _ (hle.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))) hle τ hτ F hF)
    rintro _ ⟨f, f', hf, hf', rfl⟩
    obtain ⟨P, hP, e⟩ := ih f hf
    obtain ⟨Q, hQ, e'⟩ := h1 f' hf'
    exact ⟨P * Q, hP.mul hQ, fun w => by simp [e, e']⟩

theorem theta_coordinates_invariant_siegel_family (g n : ℕ) (en : n = bound_in_genus g) : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ValuedEmbeddingAgreement.Inv_100 (theta_coordinates (2 * n) τ) := by
  have h := submodule_limit_of_theta_transformation g n en
  have hn : 0 < n := en ▸ genus_bound_pos_1 g
  intro τ hτ
  have hN : 0 < 2 * n := by omega
  have hN' : ((2 * n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hd := fun c => matrix_differential_property g (2 * n) τ c hτ
  refine ⟨?_, fun z s v wed_100 => ?_, fun w a b => ?_⟩
  · obtain ⟨ε, hε, -, hs⟩ := polynomial_elimination g (2 * n) τ hτ
    refine contDiff_pi.2 fun c => ?_
    have h1 : ContDiff ℂ 1 fun z : Fin g → ℂ => ((0 : upper_triangular_indices g → ℂ), z) := by fun_prop
    have := (hs c).comp_contDiff h1 fun z => ⟨Metric.mem_ball_self hε, Set.mem_univ _⟩
    simpa [Function.comp_def, upper_triangular_deformation, theta_coordinates] using this
  · have hl := Fintype.linearIndependent_iff.1 (w_arith.AbelianHeights_1.CoordinateMap.linear_independence_condition_holds g (2 * n) τ z hN ⟨n, rfl⟩ hτ)
      (fun o => o.elim s v) (by
        rw [Fintype.sum_option, ← wed_100]
        congr 1
        ext c
        have e1 : fderiv ℂ (theta_coordinates (2 * n) τ) z v c =
            fderiv ℂ (fun w => the_102 (2 * n) τ w c) z v := by
          have := fderiv_pi (𝕜 := ℂ) (x := z) (φ := fun c w => the_102 (2 * n) τ w c) fun c => hd c z
          exact congrFun (congrArg (fun L : (Fin g → ℂ) →L[ℂ] Der_100 g (2 * n) → ℂ => L v) this) c
        have e2 : v = ∑ j, v j • (Pi.single j 1 : Fin g → ℂ) := by
          ext j; simp [Pi.single_apply]
        rw [e1]
        conv_rhs => rw [e2]
        simp)
    exact ⟨hl none, funext fun j => hl (some j)⟩
  · obtain ⟨P, hP, e⟩ := h τ hτ 7
      (fun x => the_102 (2 * n) τ ((2 * (2 * n : ℕ) : ℂ) • x - w) a *
        the_102 (2 * n) τ ((2 * (2 * n : ℕ) : ℂ) • x + w) b)
      ⟨((hd a).comp (by fun_prop)).mul ((hd b).comp (by fun_prop)), fun m x => ⟨by
        simp only [smul_add, add_sub_right_comm, add_right_comm _ _ w, theta_period_double_level hN hτ.1], by
        simp only [smul_add, add_sub_right_comm, add_right_comm _ _ w, theta_quasiperiod_double_level hN hτ.1]
        rw [mul_mul_mul_comm, ← exp_add]
        congr 2
        simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        push_cast; ring⟩⟩
    refine ⟨fun x => eval x P, ⟨P, hP, fun _ => rfl⟩, fun z => ?_⟩
    have := e (((2 * n : ℕ) : ℂ)⁻¹ • z)
    simp only [smul_smul, mul_assoc, mul_inv_cancel₀ hN', mul_one, one_smul] at this
    exact this

theorem exists_nonzero_auxiliary_polynomial (g N n : ℕ) (hN : 0 < N) (hn : n = ((g + 1) * N ^ 2) ^ g) : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ W : (Der_100 g N → ℂ) →ₗ[ℂ] Option (Option (Fin g)) → ℂ,
      ∃ F : MvPolynomial (Option (Option (Fin g))) ℂ, F ≠ 0 ∧ F.IsHomogeneous ((g + 1) * n) ∧
        ∀ z, eval (W (theta_coordinates N τ z)) F = 0 := by
  classical
  have form_nonneg_of_mem : 0 < n := by rw [hn]; positivity
  intro τ hτ W
  let d : (Option (Fin g) → Fin (n + 1)) → Option (Option (Fin g)) →₀ ℕ := fun e =>
    Finsupp.equivFunOnFinite.symm fun o => o.elim ((g + 1) * n - ∑ j, (e j : ℕ)) fun j => e j
  have hdi : Function.Injective d := fun e e' h => funext fun j => Fin.ext (by
    simpa [d] using DFunLike.congr_fun h (some j))
  have exists_weighted_homogeneous_monic_relation : ∀ e, (monomial (d e) (1 : ℂ)).IsHomogeneous ((g + 1) * n) := by
    intro e
    refine isHomogeneous_monomial _ ?_
    have hle : ∑ j, (e j : ℕ) ≤ (g + 1) * n := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun j => (e j : ℕ)) n fun j _ => Nat.lt_succ_iff.1 (e j).2
      simpa using this
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    exact Nat.sub_add_cancel hle
  have hb := number_field_measure_condition_holds g N ((g + 1) * n) τ hN (by positivity) hτ
  generalize theta_coordinates N τ = φ at hb ⊢
  clear_value d
  set V := Submodule.span ℂ {f : (Fin g → ℂ) → ℂ | ∃ G : MvPolynomial (Der_100 g N) ℂ,
    G.IsHomogeneous ((g + 1) * n) ∧ f = fun z => eval (φ z) G} with hV
  let Λ : MvPolynomial (Der_100 g N) ℂ →ₗ[ℂ] (Fin g → ℂ) → ℂ :=
    { toFun := fun G z => eval (φ z) G
      map_add' := fun G H => funext fun z => by simp
      map_smul' := fun c G => funext fun z => by simp [smul_eval] }
  have hfin : FiniteDimensional ℂ V := by
    refine Submodule.finiteDimensional_of_le
      (S₂ := (restrictTotalDegree (Der_100 g N) ℂ ((g + 1) * n)).map Λ) (Submodule.span_le.2 ?_)
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, (mem_restrictTotalDegree _ _ _).2 hG.totalDegree_le, rfl⟩
  have hmem : ∀ e, (fun z => eval (W (φ z)) (monomial (d e) (1 : ℂ))) ∈ V := by
    intro e
    obtain ⟨P, hP, component_mul_projection_apply⟩ := ValuedEmbeddingAgreement.is_form_of_homogeneous_eval_comp (exists_weighted_homogeneous_monic_relation e) W
    refine Submodule.subset_span ⟨P, hP, ?_⟩
    funext z
    exact component_mul_projection_apply (φ z)
  obtain ⟨f, hf⟩ : ∃ f : (Option (Fin g) → Fin (n + 1)) → V,
      ∀ e z, (f e).1 z = eval (W (φ z)) (monomial (d e) (1 : ℂ)) := ⟨fun e => ⟨_, hmem e⟩, fun _ _ => rfl⟩
  have hnl : ¬ LinearIndependent ℂ f := by
    intro hl
    have h1 := hl.fintype_card_le_finrank.trans hb
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option] at h1
    have h2 : ((g + 1) * n * N ^ 2) ^ g = n ^ (g + 1) := by
      rw [mul_right_comm, mul_pow, ← hn, pow_succ']
    rw [h2] at h1
    exact absurd h1 (not_le.2 (Nat.pow_lt_pow_left (Nat.lt_succ_self n) (Nat.succ_ne_zero g)))
  obtain ⟨c, hc, e₀, he₀⟩ := Fintype.not_linearIndependent_iff.1 hnl
  refine ⟨∑ e, C (c e) * monomial (d e) 1, fun h0 => he₀ ?_,
    IsHomogeneous.sum _ _ _ fun e _ => (exists_weighted_homogeneous_monic_relation e).C_mul _, fun z => ?_⟩
  · have := congrArg (fun P : MvPolynomial (Option (Option (Fin g))) ℂ => P.coeff (d e₀)) h0
    simpa [coeff_sum, coeff_monomial, hdi.eq_iff] using this
  · have := congrFun (congrArg Subtype.val hc) z
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hf,
      Submodule.coe_zero, Pi.zero_apply] at this
    simp only [map_sum, map_mul, eval_C]
    exact this

theorem theta_intertwiner_point_set_condition (g N K : ℕ) (hN : 0 < N) (h2 : 2 ∣ N) : ∀ M : ℕ, 0 < M → N * K.factorial ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ValuedEmbeddingAgreement.point_set_condition (theta_coordinates N τ) (exists_intertwining_endomorphism τ M) K := by
  let m : ℕ → ℕ := fun k => N * (k + 1).factorial
  have hm : ∀ k, 0 < m k := fun k => Nat.mul_pos hN (Nat.factorial_pos _)
  have h := fun k => CoordinateMap.theta_evaluation_on_factorial_periods g N (k + 1) hN h2
  intro M hM hd τ hτ k hk G hG wed_100 z
  cases k with
  | zero =>
    have h1 := hG.form_apply_smul 0 (theta_coordinates N τ z)
    have h2 := hG.form_apply_smul 0 (theta_coordinates N τ (exists_intertwining_endomorphism τ M 0))
    rw [zero_smul, pow_zero, one_mul] at h1 h2
    rw [← h1, h2, wed_100]
  | succ k =>
    obtain ⟨P, hP, e⟩ := hG
    obtain ⟨l, hl⟩ : m k ∣ M := (mul_dvd_mul_left N (Nat.factorial_dvd_factorial hk)).trans hd
    rw [e]
    refine h k τ P hτ hP (fun p q => ?_) z
    have hlo_200 : (l : ℂ) ≠ 0 := by
      rintro h0
      rw [Nat.cast_eq_zero.1 h0] at hl
      omega
    have hm0 : (m k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hm k).ne'
    have : exists_intertwining_endomorphism τ M (l • (p, q)) = scaled_period_vector τ (m k) p q := by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ]
      show (l : ℂ) • (M : ℂ)⁻¹ • weierstrass_uniformization_point τ p q = (m k : ℂ)⁻¹ • weierstrass_uniformization_point τ p q
      rw [smul_smul, hl]
      congr 1
      push_cast; field_simp
    show eval (theta_coordinates N τ (scaled_period_vector τ (m k) p q)) P = 0
    rw [← this, ← e]
    exact wed_100 _

theorem exists_bounded_polynomial_family (g M : ℕ) (hM : 0 < M) (height_ratio_le : le_chain_index g ∣ M) (τ τ' : WittCoordinateLift g) (hτ : Siegel_1 τ) (hτ' : Siegel_1 τ')
    (h_loc_758 : period_matrix_relation_2 M τ τ') :
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, matrix_congruence_condition_2 (M * 2) γ ∧ τ' = siegel_action γ τ := by
  obtain ⟨n, en⟩ : ∃ n, n = bound_in_genus g := ⟨_, rfl⟩
  have hn : 0 < n := en ▸ genus_bound_pos_1 g
  have extended_function_family := theta_coordinates_invariant_siegel_family g n en
  have hN : 0 < 2 * n := by omega
  have hrel := exists_nonzero_auxiliary_polynomial g (2 * n) _ hN rfl
  have hden := theta_intertwiner_point_set_condition g (2 * n) (orbit_pair_weight g) hN ⟨n, rfl⟩
  have hmM : 2 * n * (orbit_pair_weight g).factorial ∣ M := by rw [en]; exact height_ratio_le
  have hNM : 2 * n ∣ M := (dvd_mul_right _ _).trans hmM
  have h2 : 2 ∣ M := (dvd_mul_right _ _).trans hNM
  have eK : orbit_pair_weight g = Fintype.card (Der_100 g (2 * n)) * ((g + 1) * ((g + 1) * (2 * n) ^ 2) ^ g) +
      (g + 1) * ((g + 1) * (2 * n) ^ 2) ^ g + 16 := by
    rw [orbit_pair_weight, ← en, add_mul, one_mul, two_mul g, pow_add]
    simp
  obtain ⟨R, b, hR⟩ := ValuedEmbeddingAgreement.lin_103 (κ := Option (Fin g)) (extended_function_family τ hτ) (extended_function_family τ' hτ') (exists_intertwining_endomorphism τ M) (exists_intertwining_endomorphism τ' M)
    (by simp [add_comm]) (hrel τ hτ) (by omega) (by omega) (by omega) (hden M hM hmM τ hτ) (hden M hM hmM τ' hτ')
    fun a => by
      obtain ⟨s, hs, e⟩ := complex_matrix_condition_holds g (2 * n) M τ τ' a.1 a.2 hM hNM hτ.1 hτ'.1 h_loc_758
      refine ⟨s⁻¹, inv_ne_zero hs, ?_⟩
      show theta_coordinates (2 * n) τ (scaled_period_vector τ M a.1 a.2) =
        s⁻¹ • theta_coordinates (2 * n) τ' (scaled_period_vector τ' M a.1 a.2)
      rw [e, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hF : ∀ z, theta_data_equivalent 2 τ τ' z
      (LinearMap.toMatrix' (R : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ) *ᵥ z + b) := by
    intro z
    obtain ⟨s, hs, e⟩ := hR z
    refine ⟨s, hs, funext fun c => ?_⟩
    obtain ⟨c', hc'⟩ := exists_common_number_field hn c
    have := congrFun e c'
    simp only [theta_coordinates, Pi.smul_apply, hc'] at this
    rw [LinearMap.toMatrix'_mulVec]
    exact this
  refine finite_matrix_polynomial_bound real_matrix_condition_1 CoordinateMap.differentiability_holds
    (differentiable_polynomial_estimate matrix_differential_property CoordinateMap.differentiability_holds
      CoordinateMap.exists_double_period_of_theta_data_equivalent real_matrix_condition_1 matrix_differentiation_condition_holds)
    g M τ τ' _ b hM h2 hτ hτ' hF fun p q => ?_
  obtain ⟨κ₁, hκ₁, e₁⟩ := hF (scaled_period_vector τ M p q)
  obtain ⟨κ₂, hκ₂, e₂⟩ := complex_matrix_condition_holds g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 h_loc_758
  rw [Nat.cast_ofNat]
  refine CoordinateMap.exists_double_period_of_theta_data_equivalent g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
  rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]

end SiegelGeometry.N
