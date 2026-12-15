import P.DerivationFrameBaseChange_M34427

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.coordinate_norm_bound_1
open Matrix NumberField Module L finitary_prime_condition.MatrixAction B Filter Topology
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100 SiegelGeneratorStep)
open E (Equ_100 embedded_point_condition complex_linear_map_of_rational conjugate_orbit_condition subfield_descent_with_bounds intermediate_field_boundedness)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open indexed_polynomial_row.R (valuation_le_one_of_aut norm_embedding_le_mul_height_of_ne_zero witt_level_representation_bound linear_map_mem_of_span mul_vec_mem_of_span commutator_mem_of_ad_mem ex_mem_closed_unit_ball complexify_quadratic_matrix_mul_vec theta_data_image complexify_fixed_by_automorphism)
open finitary_prime_condition (Val SeparatingLevelCoordinates PadicComplexValuation exists_homogeneous_polynomial_over_algebra)
open finite_scale_index.LT (rational_to_complex_linear ad_complexification_1 complexify_ad_mul_vec_2)
open polynomial_differentiation_condition_1 (com_124)
open scoped IntermediateField
section
section
variable {k k' : Equ_100} {r r' : ℕ}
theorem valuation_parameter_mul (a : mem_and_fixed_by_compatible_automorphisms r (BoundedAnalyticChart k)) (b : mem_and_fixed_by_compatible_automorphisms r' (BoundedAnalyticChart k')) : mem_and_fixed_by_compatible_automorphisms (r * r') (BoundedAnalyticChart (k ⊔ k')) := fun q O σ p n v i =>
  mem_stabilizer_iff_1.2 (sup_le (a := k) (b := k') (c := (RingHom.eqLocusField (σ : ℂ →+* ℂ) (RingHom.id ℂ)).toIntermediateField (map_ratCast σ))
    (mem_stabilizer_iff_1.1 (valuation_parameter_of_dvd a (dvd_mul_right _ _) q O σ p n v i)) (mem_stabilizer_iff_1.1 (valuation_parameter_of_dvd b (dvd_mul_left _ _) q O σ p n v i)))
theorem period_growth_of_dvd {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {y} {R : PrimeAnalyticFamily C k y} {σ τ} (h : R.PeriodGrowthBounds r σ τ) (d : r' ∣ r) : R.PeriodGrowthBounds r' σ τ := period_growth_iff_inv_mul_mem.2 (filtration_mono d (period_growth_iff_inv_mul_mem.1 h))
theorem deformed_anticommutator (k : Equ_100) {η : ℝ} (h : 0 ≤ η) : 2 ≤ finrank ℚ k + η + 2 := le_add_of_nonneg_left (by positivity)
end
variable {S : DerivationEmbeddingInvariance} (matrix_coordinate_polynomial_of_nondegenerate : subfield_descent_with_bounds S) (h_loc_9632 : chart_index_and_discriminant_condition)
include matrix_coordinate_polynomial_of_nondegenerate h_loc_9632
theorem exists_valuation_adapted_coordinates (D : IsHypersurfacePresentation) {ζ : ℂ} (a : IsAlgebraic ℚ ζ) : ∃ c : ℕ, ∀ {y k η}, (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η →
    ∃ (k₀ : Equ_100) (r : ℕ), k₀ ≤ k ⊔ ℚ⟮ζ⟯ ∧ ζ ∈ k₀ ∧ (S.C D).GeneratedFunctionAlgebra k₀ y ∧ (S.C D).arithmetic_point_condition k₀ y (finrank ℚ k * η) ∧ 0 < r ∧ mem_and_fixed_by_compatible_automorphisms r (BoundedAnalyticChart k₀) ∧
      Real.log r ≤ (finrank ℚ k + η + 2) ^ c := by
  obtain ⟨c, h⟩ := matrix_coordinate_polynomial_of_nondegenerate D
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  obtain ⟨r, tendsto_inv_pow_at_top_zero, u⟩ := exists_positive_chart_radius h_loc_9632 ℚ⟮ζ⟯
  refine ⟨c + r + 1, fun {y k η} i o => ?_⟩
  obtain ⟨k₀, _, l, i', o', b⟩ := h y k η i o
  have d0 := Int.natAbs_pos.2 (discr_ne_zero k₀)
  exact ⟨k₀ ⊔ ℚ⟮ζ⟯, _, sup_le_sup_right l _, le_sup_right (a := k₀) (IntermediateField.mem_adjoin_simple_self ℚ ζ),
    valuation_le_one_of_aut i' le_sup_left inferInstance, norm_embedding_le_mul_height_of_ne_zero o' le_sup_left le_rfl, mul_pos d0 tendsto_inv_pow_at_top_zero, valuation_parameter_mul (h_loc_9632 k₀).2 u,
    commute_of_commute_padic_limit (deformed_anticommutator k o.1) d0 tendsto_inv_pow_at_top_zero (by rwa [Nat.cast_natAbs, Int.cast_abs]) (log_nat_le_pow (deformed_anticommutator k o.1) r)⟩
variable (mk : number_field_data_nonempty) (base_bound_of_witness : finitary_prime_condition.kernel_generator_valuation_condition_1)
include mk base_bound_of_witness
theorem controlled_moving_frame_of_spanning_family (valuation_condition_of_degree_bounds : kernel_generator_valuation_condition_1 S) (valuation_condition_of_local_tests : exists_exceptional_modulus_and_prime_power_bound S) {D U₀ D' h_arg_12012} (s : Top.hypersurface_root_condition D U₀) (s' : Top.hypersurface_root_condition D' h_arg_12012) (a : ℕ) {n₀ : ℕ} (n0 : 0 < n₀) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ n₀ ∣ N₀ ∧ ∃ c : ℕ, ∀ y ∈ derivation_residue_set U₀, ∀ y' ∈ derivation_residue_set h_arg_12012, ∀ k η (k₁ : Equ_100) (r₁ : ℕ), (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η →
    (S.C D').GeneratedFunctionAlgebra k y' → (S.C D').arithmetic_point_condition k y' η → FiniteDimensional ℚ k₁ → mem_and_fixed_by_compatible_automorphisms r₁ (BoundedAnalyticChart k₁) →
    ∃ (k' : Equ_100) (R : PrimeAnalyticFamily (S.C D) k' y) (R' : PrimeAnalyticFamily (S.C D') k' y'), k₁ ≤ k' ∧ (S.C D).GeneratedFunctionAlgebra k' y ∧ ∀ (N r : ℕ) (Y : ℝ),
      ∀ τ ∈ K R N₀ ⊓ K R' N₀, 0 < N → 0 < r → r₁ ∣ r → finrank ℚ k + η + 2 ≤ Y → finrank ℚ ↥(k ⊔ k₁) ≤ Y ^ a → N ≤ Y →
      Real.log r ≤ Y ^ a → ∃ (p : ℕ) (v : Pad_200 p) (d d' : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, IntegralValuations_3.val_166 v ∧ v.σ = σ ∧ ¬ p ∣ r ∧ R.PeriodGrowthBounds N σ τ ∧
        R.ControlledMovingFrame σ p d ∧ R'.ControlledMovingFrame σ p d' ∧ (p + (d + d') : ℝ) ≤ Y ^ c := by
  obtain ⟨c₁, N₁, ζ, n1, az, h₁⟩ := valuation_condition_of_local_tests D U₀ s
  obtain ⟨c₂, N₂, ζ', power_growth_estimate_of_le_pow, h_loc_1964, h₂⟩ := valuation_condition_of_local_tests D' h_arg_12012 s'
  obtain ⟨b₁, g₁⟩ := exists_valuation_adapted_coordinates matrix_coordinate_polynomial_of_nondegenerate h_loc_9632 D az
  obtain ⟨b₂, g₂⟩ := exists_valuation_adapted_coordinates matrix_coordinate_polynomial_of_nondegenerate h_loc_9632 D' h_loc_1964
  obtain ⟨c, h⟩ := valuation_condition_of_degree_bounds D D' (admissible_of_hypersurface_root s) (admissible_of_hypersurface_root s')
  obtain ⟨w⟩ := (base_bound_of_witness 3).1
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  have := IntermediateField.adjoin.finiteDimensional h_loc_1964.isIntegral
  refine ⟨9 * n₀ * (N₁ * N₂), by positivity, (dvd_mul_left _ _).mul_right _, ?_⟩
  constructor
  intro y hy y' hy' k η k₁ r₁ i o i' o' f u
  obtain ⟨k₀, t, l, z, j, q, t0, invariant_form_period, evaluate_at⟩ := g₁ i o
  obtain ⟨k₀', t', l', z', j', q', h_loc_14697, h_loc_24242, bt'⟩ := g₂ i' o'
  obtain ⟨_, _, _⟩ := And.intro i.2.1 (And.intro j.2.1 j'.2.1)
  have m : k₀ ≤ k₀ ⊔ k₀' ⊔ k₁ := le_sup_left.trans le_sup_left
  have m' : k₀' ≤ k₀ ⊔ k₀' ⊔ k₁ := le_sup_right.trans le_sup_left
  replace j := valuation_le_one_of_aut j m inferInstance
  replace j' := valuation_le_one_of_aut j' m' inferInstance
  replace q := norm_embedding_le_mul_height_of_ne_zero q m le_rfl
  replace q' := norm_embedding_le_mul_height_of_ne_zero q' m' le_rfl
  obtain ⟨R⟩ := mk _ _ _ _ j
  obtain ⟨R'⟩ := mk _ _ _ _ j'
  obtain ⟨r₂, tendsto_inv_pow_at_top_zero, exists_integral_commutator_expansion, n⟩ := h₁ y hy _ _ R j q (m z)
  obtain ⟨r₂', lie_representation_of_not_dvd, br', n'⟩ := h₂ y' hy' _ _ R' j' q' (m' z')
  refine ⟨_, R, R', le_sup_right, j, fun N r Y τ g is_compatible_lie_extension r1 exists_monic_division_degree_bound x coordinate_bound_of_growth bN mul_mem_both => ?_⟩
  obtain ⟨p, v, σ, cp, e, valuation_eq_uniformizer_pow_2, sum_vanishes_iff_on_uniqueness_sets, tp', cn, h_cont_50, bp⟩ := h y y' _ _ R R' w.κ (N * (9 * n₀ * (N₁ * N₂))) (t * t' * r * (r₂ * r₂')) τ j q j' q'
    (by positivity) (by positivity) (valuation_parameter_of_dvd (valuation_parameter_mul (valuation_parameter_mul invariant_form_period h_loc_24242) u) ((mul_dvd_mul_left _ exists_monic_division_degree_bound).mul_right _))
    (filtration_mono ((dvd_mul_right _ _).mul_right _) g.1) (filtration_mono ((dvd_mul_right _ _).mul_right _) g.2)
  have G := period_growth_trans (period_growth_of_dvd cn (dvd_mul_left _ _)) g.1
  have G' := period_growth_trans (period_growth_of_dvd h_cont_50 (dvd_mul_left _ _)) g.2
  obtain ⟨d, norm_sq_mul_pow_le_sum_of_squares, integral_matrix_hypotheses_of_growth⟩ := n p v σ _ cp e (fun a => valuation_eq_uniformizer_pow_2 ((a.mul_right _).mul_left _)) (period_growth_of_dvd G ((dvd_mul_right _ _).mul_left _)) sum_vanishes_iff_on_uniqueness_sets
  obtain ⟨d', exists_uniform_period_bound_1, h_arg_1314⟩ := n' p v σ _ cp e (fun a => valuation_eq_uniformizer_pow_2 ((a.mul_left _).mul_left _)) (period_growth_of_dvd G' ((dvd_mul_left _ _).mul_left _)) tp'
  refine ⟨p, v, d, d', σ, ⟨G, G'⟩, cp, e, fun a => valuation_eq_uniformizer_pow_2 ((a.mul_left _).mul_right _), period_growth_of_dvd cn (dvd_mul_right _ _), integral_matrix_hypotheses_of_growth, h_arg_1314, ?_⟩
  have eta_pos := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have DedekindArithmetic_10 := (deformed_anticommutator k eta_pos).trans x
  have e1 := abs_add_abs_le_pow_succ DedekindArithmetic_10 (le_trans (a := (finrank ℚ ↥(k₀ ⊔ k₀' ⊔ k₁) : ℝ)) (by
    exact_mod_cast (IntermediateField.finrank_le_of_le_right (sup_le (sup_le (l.trans (sup_le_sup le_sup_left le_sup_left))
      (l'.trans (sup_le_sup le_sup_left le_sup_right))) (le_sup_right.trans le_sup_left))).trans (IntermediateField.finrank_sup_le _ _))
    (mul_le_pow_add_of_le DedekindArithmetic_10 coordinate_bound_of_growth (nat_cast_le_self_indexed_pow DedekindArithmetic_10 (finrank ℚ ↥(ℚ⟮ζ⟯ ⊔ ℚ⟮ζ'⟯))))) (mul_le_pow_add_of_le DedekindArithmetic_10 (analytic_composition_bound (a := finrank ℚ k) (by linarith)) (analytic_composition_bound (a := η) (by linarith)))
  have e2 := abs_add_abs_le_pow_succ DedekindArithmetic_10 e1 (analytic_composition_bound DedekindArithmetic_10)
  have spe_100 := bp.trans (pow_bound_of_le (abs_add_abs_le_pow_succ DedekindArithmetic_10 (abs_add_abs_le_pow_succ DedekindArithmetic_10 (abs_add_abs_le_pow_succ DedekindArithmetic_10 e1 ((Nat.cast_mul _ _).trans_le (mul_le_pow_add_of_le DedekindArithmetic_10 (analytic_composition_bound bN) (nat_cast_le_self_indexed_pow DedekindArithmetic_10 _)))) (commute_of_commute_padic_limit DedekindArithmetic_10 (by positivity)
    (by positivity) (commute_of_commute_padic_limit DedekindArithmetic_10 (by positivity) r1 (commute_of_commute_padic_limit DedekindArithmetic_10 t0 h_loc_14697 (evaluate_at.trans (pow_bound_of_le (analytic_composition_bound x) _)) (bt'.trans (pow_bound_of_le (analytic_composition_bound x) _))) mul_mem_both)
      (commute_of_commute_padic_limit DedekindArithmetic_10 tendsto_inv_pow_at_top_zero lie_representation_of_not_dvd (exists_integral_commutator_expansion.trans (pow_bound_of_le e2 _)) (br'.trans (pow_bound_of_le e2 _))))) (analytic_composition_bound DedekindArithmetic_10)) c)
  exact abs_add_abs_le_pow_succ DedekindArithmetic_10 spe_100 (abs_add_abs_le_pow_succ DedekindArithmetic_10 (le_trans (by exact_mod_cast norm_sq_mul_pow_le_sum_of_squares) (pow_bound_of_le spe_100 c₁)) (le_trans (by exact_mod_cast exists_uniform_period_bound_1) (pow_bound_of_le spe_100 c₂)))
theorem intertwine_and_conjugate_hom (proj_comp_smul_add : modular_matrix_condition_3) (uniform_bounds_of_certificates : algebraic_ratio_approximation) (log : polynomial_relation_condition_18) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) : finite_variable_polynomial_coefficient_condition S := fun ty valuation_condition_of_degree_bounds valuation_condition_of_local_tests D U₀ s => by
  obtain ⟨N₀, -, -, c, h⟩ := controlled_moving_frame_of_spanning_family matrix_coordinate_polynomial_of_nondegenerate h_loc_9632 mk base_bound_of_witness valuation_condition_of_degree_bounds valuation_condition_of_local_tests s s 1 one_pos
  obtain ⟨b, exi_122, pj⟩ := proj_comp_smul_add D
  constructor
  intro y hy k η U i o e
  obtain ⟨k', R, R', -, -, f⟩ := h y hy y hy k η ⊥ 1 i o i o inferInstance fun q O σ _ _ _ _ => mem_stabilizer_iff_1.2 fun a u => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 u
    exact map_ratCast σ q
  have eta_pos := o.1
  have x := deformed_anticommutator k eta_pos
  rw [sup_bot_eq] at f
  obtain ⟨p, v, d, d₁, σ, -, -, -, -, -, integral_matrix_hypotheses_of_growth, -, bp⟩ := f 1 1 _ 1 (one_mem _) one_pos one_pos dvd_rfl le_rfl (analytic_composition_bound (by linarith))
    (by push_cast; linarith) (log_nat_le_pow x 1)
  have p0 : (0 : ℝ) ≤ p := p.cast_nonneg
  obtain ⟨p', v', d', d₂, σ', -, -, -, valuation_eq_uniformizer_pow_2, -, h_arg_1314, -, bp'⟩ := f 1 p (finrank ℚ k + η + 2 + p) 1 (one_mem _) one_pos v.hp.1.pos (one_dvd _)
    (by linarith) (analytic_composition_bound (by linarith)) (by push_cast; linarith) (analytic_composition_bound ((Real.log_le_self p0).trans (by linarith)))
  have t := (uniform_bounds_of_certificates D U y e.1).1
  obtain ⟨⟨N, exi_145⟩, dp, -⟩ := count_le_succ_height_mul_pi D _ y t.1
  obtain ⟨P, hP⟩ := (dp N).1 exi_145
  have is_compatible_lie_extension : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 exi_145.1.ne'
  have key : ∀ {p d : ℕ} (d' : ℕ) {σ} (l : ℕ) [Fact l.Prime], R.ControlledMovingFrame σ p d → l ≠ p → SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ‖((N : ℚ) : ℚ_[l])‖
      ((((b * d ^ 2 * d' ^ 2 : ℕ) : ℚ) • pairing_condition_of_abs_det_le P).map (Rat.castHom _)) := fun {p d} d' σ l _ integral_matrix_hypotheses_of_growth a i j => by
    obtain ⟨w⟩ := (base_bound_of_witness l).1
    obtain ⟨A, hA⟩ := (log _ _ l _ ⟨_, D.mem⟩ (mem_level_three_of_related R l σ)).1
    have := pj U y _ w.toVal d N P t (ty D U y e).1 ((integral_matrix_hypotheses_of_growth.2 l w A a hA).2 U e) (integral_matrix_hypotheses_of_growth.2 l w A a hA).1 hP i j
    rw [← map_natCast w.κ N, w.nm, Matrix.smul_apply, map_apply, ← map_natCast w.κ, ← map_intCast w.κ, smul_eq_mul, ← map_mul, w.nm] at this
    refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[l] (d' ^ 2))).trans
      (this.trans_eq (by simp)))
    rw [← norm_mul]
    change ‖(((b * d ^ 2 * d' ^ 2 : ℕ) * (P i j : ℚ) : ℚ) : ℚ_[l])‖ = _
    congr 1; push_cast; ring
  obtain ⟨A, hA⟩ := (local_bounds_iff_integral_multiple (A := ((b * d ^ 2 * d' ^ 2 : ℕ) : ℚ) • pairing_condition_of_abs_det_le P) N is_compatible_lie_extension fun _ => rfl).1 fun l => by
    by_cases a : l.1 = p
    · exact mul_right_comm b (d' ^ 2) _ ▸ key d l h_arg_1314 fun a' => valuation_eq_uniformizer_pow_2 (a' ▸ a ▸ dvd_rfl)
    · exact key d' l integral_matrix_hypotheses_of_growth a
  have := integral_matrix_hypotheses_of_growth.1
  have := h_arg_1314.1
  refine ⟨b * d ^ 2 * d' ^ 2, subalgebra_compatible_of_orthogonal (by positivity) (_ / N) (div_mul_cancel₀ _ is_compatible_lie_extension) fun a => ⟨_, A *ᵥ a, ?_, hP.2 a⟩, ?_⟩
  · rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ is_compatible_lie_extension, local_approximation_bound.int_mul_vec_cast_rat, local_approximation_bound.int_mul_vec_cast_rat, ← smul_mulVec, ← smul_mulVec, hA]; rfl
  have u : ∀ a b c : ℕ, (a : ℝ) ≤ a + (b + c) ∧ (b : ℝ) ≤ a + (b + c) := fun a b c => by
    exact_mod_cast (by omega : a ≤ a + (b + c) ∧ b ≤ a + (b + c))
  push_cast
  exact mul_le_pow_add_of_le x (mul_le_pow_add_of_le x (nat_cast_le_self_indexed_pow x b) (pow_bound_of_le ((u ..).2.trans bp) 2)) (pow_bound_of_le (((u ..).2.trans bp').trans (pow_bound_of_le (abs_add_abs_le_pow_succ x (analytic_composition_bound le_rfl) ((u ..).1.trans bp)) c)) 2)
end
open finitary_prime_condition.TwoPointTestFunction (fin_100 integer_matrix_coefficient_compatibility span_rat_image_le) in
theorem coordinate_lift_mul_vec_equivariant {n n' l : ℕ} [Fact l.Prime] {g : transform_compatible n ℚ_[l]} {g' : transform_compatible n' ℚ_[l]} {u u' U β} (h : fin_100 g u) (h' : fin_100 g' u')
    (k : fib_100.root_coroot_transform_condition u u' U β β) : ∀ a ∈ U, g' *ᵥ coordinate_lift_mul_vec (β *ᵥ a) = map_mod_principal β *ᵥ g *ᵥ coordinate_lift_mul_vec a := fun a m => by
  obtain ⟨d, A, B, d0, a1, a2, e⟩ := k
  have q : ∀ {A : Matrix _ _ ℤ}, A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β → finitary_prime_condition.finite_type_countable_fibre_relations ℚ_[l] A = (d : ℚ_[l]) • map_mod_principal β := fun e =>
    Matrix.ext fun i j => by simpa [finitary_prime_condition.finite_type_countable_fibre_relations, map_mod_principal] using congrArg (Rat.cast : ℚ → ℚ_[l]) (congrFun₂ e i j)
  have : (g' * finitary_prime_condition.finite_type_countable_fibre_relations ℚ_[l] A) *ᵥ coordinate_lift_mul_vec a = (finitary_prime_condition.finite_type_countable_fibre_relations ℚ_[l] B * g) *ᵥ coordinate_lift_mul_vec a := span_rat_image_le (P := (mulVecLin _).eqLocus (mulVecLin _)) (fun a m => funext fun i =>
    ((h'.mul (integer_matrix_coefficient_compatibility A)).exi_110 a i).eq (((integer_matrix_coefficient_compatibility B).mul h).exi_110 a i) fun N p => by simpa [sub_mulVec] using e N p a m i)
      (Submodule.subset_span ⟨a, m, rfl⟩)
  rw [q a1, q a2, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact (congrArg (g' *ᵥ ·) (finitary_prime_condition.MatrixAction.map_matrix_mul_vec (Rat.castHom ℚ_[l]) β a)).trans
    (smul_right_injective _ (Nat.cast_ne_zero (R := ℚ_[l]).2 d0.ne') this)
theorem canonical_theta_relation {S : DerivationEmbeddingInvariance} (matrix_coordinate_polynomial_of_nondegenerate : subfield_descent_with_bounds S) (h_loc_9632 : chart_index_and_discriminant_condition) (mk : number_field_data_nonempty) (base_bound_of_witness : finitary_prime_condition.kernel_generator_valuation_condition_1) (derivative_transformed_section : intermediate_field_boundedness) : integral_differential_of_valuation_hypotheses S := by
  intro valuation_condition_of_degree_bounds valuation_condition_of_local_tests level_correspondence_compatibility_1 even_theta_relation_estimate van_200 out f D U₀ D' h_arg_12012 s cr s'
  obtain ⟨a, n₀, n0, transcendence_basis_specialization_step⟩ := level_correspondence_compatibility_1 D U₀ s cr
  obtain ⟨N₀, is_compatible_lie_extension, exists_monic_division_degree_bound, c, h⟩ := controlled_moving_frame_of_spanning_family matrix_coordinate_polynomial_of_nondegenerate h_loc_9632 mk base_bound_of_witness valuation_condition_of_degree_bounds valuation_condition_of_local_tests s s' (1 * a + (1 + 1 + 1) + 1) n0
  obtain ⟨_, st⟩ := even_theta_relation_estimate D
  obtain ⟨b, bounded_polynomial_projection⟩ := van_200 f D
  obtain ⟨o, submodule_estimate_of_analytic_bounds⟩ := out D' D
  obtain ⟨g, hg⟩ : ∃ g, g = c + (1 + c + 1) * a + 1 := ⟨_, rfl⟩
  obtain ⟨e₀, de⟩ := derivative_transformed_section ((1 + (g + 1) + 1) * b)
  constructor
  intro y hy y' hy' k η U U' t B β e e' ψ i q i' q' gp ex _ exists_ring_maps_with_nilpotent_images lo F _ r arithmetic_parameter_bound_3 tendsto_inv_pow_at_top_zero
  obtain ⟨r₁, k₁, r1, exists_integral_commutator_expansion, f1, coordinate_bound_of_growth, u, pl⟩ := transcendence_basis_specialization_step y hy k η U t B i q gp
  obtain ⟨k', R, R', l, j, integral_matrix_hypotheses_of_growth⟩ := h y hy y' hy' k η k₁ r₁ i q i' q' f1 u
  have eta_pos := q.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have constantZero_1 : (0 : ℝ) ≤ B := B.cast_nonneg
  have l1 := Real.log_natCast_nonneg r
  have exists_square_decomposition_of_quartic : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  generalize hY : finrank ℚ k + η + B + 2 + Real.log |(discr F : ℝ)| + Real.log r = Y
  have DedekindArithmetic_10 : 2 ≤ Y := by linarith
  have specializes_of_normalized_monomials : ∀ N, ∀ τ ∈ K R N₀ ⊓ K R' N₀, PolynomialListBounds R U t e F N τ → ∃ (p : ℕ) (v : Pad_200 p) (d E : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, ∃ x w 𝔱 δ₀,
      v.σ = σ ∧ ¬ p ∣ r ∧ frobenius_family_compatibility (S.C D) y U t v E x w 𝔱 δ₀ ∧ ProjectiveThetaUniformization D.L e (exists_unique_adic_variable_lift e 𝔱) F ∧ R'.ControlledMovingFrame σ p d ∧
        (p + (E + d) : ℝ) ≤ (Y + N) ^ g := fun N τ m cl => by
    have n : (0 : ℝ) ≤ N := N.cast_nonneg
    have Z : 2 ≤ Y + N := by linarith
    have X : finrank ℚ k + η + B + 2 ≤ (Y + N) ^ 1 := analytic_composition_bound (by linarith)
    obtain ⟨p, v, d, d', σ, G, cp, e, valuation_eq_uniformizer_pow_2, cn, n1, power_growth_estimate_of_le_pow, bp⟩ := integral_matrix_hypotheses_of_growth N (r₁ * (r * N)) (Y + N) τ m cl.1 (mul_pos r1 (mul_pos tendsto_inv_pow_at_top_zero cl.1))
      (dvd_mul_right _ _) (by linarith) ((le_trans (by exact_mod_cast coordinate_bound_of_growth) (mul_le_pow_add_of_le Z (nat_cast_le_self_indexed_pow Z a) (analytic_composition_bound (a := finrank ℚ k) (by linarith)))).trans
        (pow_le_pow_right₀ (one_le_two.trans Z) (by omega))) (by linarith) (commute_of_commute_padic_limit Z r1 (mul_pos tendsto_inv_pow_at_top_zero cl.1) (exists_integral_commutator_expansion.trans (pow_bound_of_le X a))
          (commute_of_commute_padic_limit Z tendsto_inv_pow_at_top_zero cl.1 (analytic_composition_bound (by linarith)) (analytic_composition_bound ((Real.log_le_self n).trans (by linarith)))))
    obtain ⟨E, x, w, 𝔱, δ₀, exists_integral_regular_representation, relation_factorial_bound⟩ := pl k' R p v σ d l cp e (mt (·.mul_right _) valuation_eq_uniformizer_pow_2) (filtration_mono exists_monic_division_degree_bound G.1) n1
    have : (0 : ℝ) ≤ d := d.cast_nonneg
    exact ⟨p, v, d', E, σ, G, x, w, 𝔱, δ₀, e, fun a => valuation_eq_uniformizer_pow_2 ((a.mul_right _).mul_left _), exists_integral_regular_representation,
      cl.2 p v σ E x w 𝔱 δ₀ e (fun a => valuation_eq_uniformizer_pow_2 ((a.mul_left _).mul_left _)) cn exists_integral_regular_representation, power_growth_estimate_of_le_pow, le_trans (by linarith)
        (hg ▸ abs_add_abs_le_pow_succ Z bp (relation_factorial_bound.trans (pow_bound_of_le (abs_add_abs_le_pow_succ Z X ((le_add_of_nonneg_right (by positivity)).trans bp)) a)))⟩
  obtain ⟨N, ⟨τ, m, cl⟩, bN⟩ := de (fun N => ∃ τ ∈ K R N₀ ⊓ K R' N₀, PolynomialListBounds R U t e F N τ) Y DedekindArithmetic_10 (st k' y R U t B j gp e F _ exists_ring_maps_with_nilpotent_images.fac.1
    inferInstance (Subgroup.index_inf_ne_zero (congruence_index_ne_zero_and_le R is_compatible_lie_extension).1 (congruence_index_ne_zero_and_le R' is_compatible_lie_extension).1)) fun N ⟨τ, m, cl⟩ => by
    obtain ⟨p, v, d, E, σ, G, x, w, 𝔱, δ₀, ev, -, exists_integral_regular_representation, transform_polynomial_pair, -, bp⟩ := specializes_of_normalized_monomials N τ m cl
    obtain ⟨N', h_loc_25144, bN⟩ := bounded_polynomial_projection k' y R U t B j gp e F p v σ E x w 𝔱 δ₀ exists_ring_maps_with_nilpotent_images.fac.1 arithmetic_parameter_bound_3 ev exists_integral_regular_representation transform_polynomial_pair
    have n : (1 : ℝ) ≤ N := by exact_mod_cast cl.1
    have exi_119 := Real.log_natCast_nonneg N
    have exists_affine_fourth_power_repr := Nat.cast_add (R := ℝ) p E ▸ Real.log_natCast_nonneg (p + E)
    have Z : 2 ≤ Y + Real.log N := by linarith
    have p0 := v.hp.1.pos
    have count_le_succ_height_mul_pi : Real.log (Y + N) ≤ Y + Real.log N := (Real.log_le_log (by linarith) (by nlinarith : _ ≤ (Y + 1) * N)).trans (by
      rw [Real.log_mul (by linarith) (by linarith)]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Y + 1)])
    have height_succ_le_pow_two := (Real.log_le_log (by positivity) ((add_le_add_right (le_add_of_nonneg_right d.cast_nonneg) _).trans bp)).trans_eq (Real.log_pow _ _)
    exact ⟨N', ⟨σ, G, h_loc_25144⟩, bN.trans (pow_bound_of_le (le_trans (by linarith) (abs_add_abs_le_pow_succ Z (analytic_composition_bound le_rfl)
      (height_succ_le_pow_two.trans (mul_le_pow_add_of_le Z (nat_cast_le_self_indexed_pow Z g) (analytic_composition_bound count_le_succ_height_mul_pi) (Real.log_nonneg (by linarith)))))) b)⟩
  obtain ⟨p, v, d, E, σ, -, x, w, 𝔱, δ₀, ev, valuation_eq_uniformizer_pow_2, exists_integral_regular_representation, transform_polynomial_pair, power_growth_estimate_of_le_pow, bp⟩ := specializes_of_normalized_monomials N τ m cl
  have := i.2.1
  have := exists_extension_matrix_data k
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ((h_loc_9632 k).1.trans_ne finrank_pos.ne') σ.1
  replace bp := bp.trans (pow_bound_of_le (abs_add_abs_le_pow_succ DedekindArithmetic_10 (analytic_composition_bound le_rfl) bN) g)
  refine ⟨p, v, (E + d) ^ o, minpoly ℚ δ₀, valuation_eq_uniformizer_pow_2, ?_, submodule_estimate_of_analytic_bounds k' y R U t B j gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ₀ ex exists_ring_maps_with_nilpotent_images ev exists_integral_regular_representation transform_polynomial_pair power_growth_estimate_of_le_pow m0
    fun l _ z => ?_⟩
  · push_cast
    exact abs_add_abs_le_pow_succ DedekindArithmetic_10 ((le_add_of_nonneg_right (by positivity)).trans bp) (pow_bound_of_le ((le_add_of_nonneg_left p.cast_nonneg).trans bp) o)
  obtain ⟨⟨γ, a⟩, γ', a'⟩ := And.intro (R.ex (σ ^ (m * z))) (R'.ex (σ ^ (m * z)))
  rw [← map_pow, ← map_pow]
  exact coordinate_lift_mul_vec_equivariant (valuation_matrix_aeval R a) (valuation_matrix_aeval R' a') (lo _ γ γ' (mem_stabilizer_iff_1.1 (by rw [pow_mul]; exact pow_mem hm z)) a a')
end finite_scale_index.integral_polynomial_hypothesis.coordinate_norm_bound_1
