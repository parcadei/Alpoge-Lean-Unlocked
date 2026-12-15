import P.ScaledMulMemFiltration_M46424
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.PrimeIdealEstimates
open NumberField finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField
open MvPolynomial hiding constantCoeff
open Subring (inclusion)
open Ideal (span mem_span_singleton)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {l N p : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} {v : PadicComplexValuation p} {y : complex_coordinate_condition D.n ℝ}
  {i : Fin (C.r 3)} {j : Fin W.n} {κ : 𝓞 K →+* v.V}

theorem exists_generated_affine_relation {h} : PeriodIsogenyData v C h y ↔ ∃ i, ∃ c : ScaledLaurentMonomialData v C i y, IsUnit (eval (fun l => (⟨_, c.2.2.1 l⟩ : v.V)) h) := exists_congr fun i =>
  exists_prop.symm.trans (exists_congr fun c => by
    rw [v.V.valuation_eq_one_iff, ← aeval_eq_eval]
    exact (congrArg (v.V.valuation · = 1) (aeval_algebraMap_apply ℂ (fun l => (⟨_, c.2.2.1 l⟩ : v.V)) h)).to_iff)
theorem differential_valuation_family_of_cone (c : ScaledLaurentMonomialData v C i y) : (⟨_, c.2.2.1 i⟩ : v.V) = 1 := Subtype.ext (div_self c.2.1)
variable (A : W.LocalArithmeticCompatibility H N)
include A
theorem evaluation_comp_substitution (k : ∀ a, (κ a : ℂ) = (a : K)) (c : ScaledLaurentMonomialData v C i y) (G) :
    W.IntegralMatrixHypotheses y (eval₂ W.κ (W.f i) G) (eval₂ κ (fun l => ⟨_, c.2.2.1 l⟩) G : v.V) := by
  induction G using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C, k]; exact A.eventually_scale_pow_mul_le c.1 a
  | add _ _ a b => rw [eval₂_add, eval₂_add]; exact a.add b
  | mul_X _ l a => rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; exact a.mul (A.integral_matrix_of_theta_ratio c.1 c.2.1 l)
theorem exists_homogeneous_of_bounded_polynomial (b : W.S j) : ∃ (d : ℕ) (G : MvPolynomial _ (𝓞 K)) (u : W.S j), IsUnit u ∧ (G * W.U j).IsHomogeneous d ∧
    (u * b).1 = eval₂ W.κ (W.f (W.i j)) (G * W.U j) := by
  have n : (N : W.F) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have n' := (A.gen j).2.1
  have m : W.h (W.i j) j 1 ∈ (eval₂Hom W.κ (W.f (W.i j))).range := ⟨W.U j, rfl⟩
  obtain ⟨k, G, e⟩ := (A.generated_subring_le_iff (S := localize_at_element _ _ (mul_mem (natCast_mem _ N) m))).2 ⟨⟨fun a => le_extension_of_mem _ ⟨.C a, eval₂_C _ _ _⟩,
    fun l => le_extension_of_mem _ ⟨X l, eval₂_X _ _ _⟩⟩, ⟨1, by rwa [pow_one, mul_comm, inv_mul_cancel_left₀ n]⟩,
    1, by rw [pow_one, mul_inv_cancel_right₀ n']; exact natCast_mem _ N⟩ b.2
  obtain ⟨d, G', g, e'⟩ := exists_homogeneous_substitution W.κ (W.f (W.i j)) (i := W.i j) (div_self (A.ne_zero_of_order_eq_one j)) G
  obtain ⟨d', g'⟩ := (A.gen j).2.2.1
  obtain ⟨-, u, u'⟩ := (A.generated_subring_le_iff (j := j)).1 le_rfl
  have w := IsUnit.of_mul_eq_one (a := (⟨_, A.single_mem_weight_space_1 j⟩ : W.S j)) ⟨_, u'⟩ (Subtype.ext (mul_inv_cancel₀ n'))
  refine ⟨_, G', _, w.mul (((IsUnit.of_mul_eq_one (a := (N : W.S j)) ⟨_, u⟩ (Subtype.ext (mul_inv_cancel₀ n))).mul w).pow k), g.mul g', ?_⟩
  rw [eval₂_mul, mul_comm (eval₂ _ _ G'), show eval₂ _ _ G' = _ from e'.trans e, mul_assoc]
  rfl
variable [Fact p.Prime] (P : W.GoodReductionPrime N v)
include P
theorem prime_degree_bounds_map_cast_int_matrix (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (local_orbit_comparison : matrix_growth_condition_1) (exists_ring_maps_with_nilpotent_images : smooth_continuity_condition_3) (sat : paired_representation_bounds_empty) {r m₀ c} (de : point_set_condition v C r m₀ c ⊤) : ∀ a ∈ W.local_section_set v 3, ∀ i f, SmoothCoordinateFrame a i f →
    ∀ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) ℤ), h.IsHomogeneous k → (∃ y, PeriodIsogenyData v C (h.map (Int.castRingHom _)) y) →
      ¬ (p : a.R) ∣ aeval f h := by
  rintro a ⟨R, _, δ, ι, h⟩ i f cf k Q hQ ⟨y₀, u₀⟩ exists_monic_division_degree_bound
  have ev : ∀ {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) x c x', (∀ l, g (x l) = c * x' l) → g (aeval x Q) = c ^ k * aeval x' Q :=
    fun g x c x' e => (DFunLike.congr_fun (comp_aeval x g.toIntAlgHom) Q).trans ((congrArg (aeval · Q) (funext e)).trans (aev_102 hQ _ c x'))
  obtain ⟨q, hq⟩ := h.cp.2.2.2 _ ((ev (ι.comp δ.φ) _ _ _ (co A P sat h cf)).symm ▸ exists_monic_division_degree_bound.mul_left _ : _ ∣ (ι.comp δ.φ) _)
  have pr := (Ideal.Quotient.isDomain_iff_prime _).1 δ.transfer_invariant_valuation_predicate.2.2
  obtain ⟨b, evr_100, blm_100⟩ := (local_orbit_comparison _ Unit (fun _ => R) (fun _ => δ.φ) fun _ => exists_unique_adic_variable_lift A etale_reduction_of_etale_coordinates δ).1 () 1 _ pr pr.one_notMem
  obtain ⟨x, y₁, t, u⟩ := (exists_ring_maps_with_nilpotent_images _ _ _ _ W _ H N A p v P _ R δ).2.2.2 R (.id R) δ.transfer_invariant_valuation_predicate _ (mt mem_span_singleton.2 evr_100)
  replace t : W.WittCoordinateLift y₁ (valuation_nat_eq_one_of_comap_eq v (x.comp δ.φ)) := t.exists_residue_specialization δ.mul_mem_both.le
  obtain ⟨d, G, w, tez_100, twm_100, analytic_tensor_entry⟩ := exists_homogeneous_of_bounded_polynomial A b
  have kronecker_mul_vec_apply_1 : ∀ a, (((x.comp δ.φ).comp (com_109 A _) a : v.V) : ℂ) = (a : K) := fun a => (t _).lift_unique_of_jacobian (A.eventually_scale_pow_mul_le t.pow_mul_mem_of_span_mul_le a)
  generalize (x.comp δ.φ).comp (com_109 A _) = κ at kronecker_mul_vec_apply_1
  have eigenvalue_valuation_eq_of_integral_left_mul : ∀ y (ε : W.S δ.j →+* v.V) (t : W.WittCoordinateLift y (valuation_nat_eq_one_of_comap_eq v ε)), ε (w * b) = eval₂ κ (fun l => ⟨_, (A.exi_103 t).2.2.1 l⟩) (G * W.U δ.j) :=
    fun y ε t => Subtype.ext ((t _).lift_unique_of_jacobian (analytic_tensor_entry ▸ evaluation_comp_substitution A kronecker_mul_vec_apply_1 (A.exi_103 t) _))
  obtain ⟨i₀, c₀, u₀⟩ := exists_generated_affine_relation.1 u₀
  obtain ⟨_, α, -, -, -, -, u'⟩ := de (k + d) _ _ ((hQ.map _).mul (isHomogeneous_X_pow i₀ d)) ((isHomogeneous_X_pow (W.i δ.j) k).mul (twm_100.map κ))
    ⟨y₀, ⟨c₀.1, L.mem_derivation_residue_set_top⟩, exists_generated_affine_relation.2 ⟨i₀, c₀, by rwa [map_mul, map_pow, eval_X, differential_valuation_family_of_cone c₀, one_pow, mul_one]⟩⟩
    ⟨y₁, ⟨t.pow_mul_mem_of_span_mul_le, L.mem_derivation_residue_set_top⟩, exists_generated_affine_relation.2 ⟨_, A.exi_103 t, by
      rw [map_mul, map_pow, eval_X, differential_valuation_family_of_cone (A.exi_103 t), one_pow, one_mul, eval_map, ← eigenvalue_valuation_eq_of_integral_left_mul _ _ t, map_mul]
      exact (tez_100.map _).mul u⟩⟩
  obtain ⟨i₂, c₂, u'⟩ := exists_generated_affine_relation.1 u'
  rw [map_mul, map_mul, map_mul, eval_map, eval_map, IsUnit.mul_iff, IsUnit.mul_iff, IsUnit.mul_iff] at u'
  obtain ⟨⟨u1, -⟩, -, mem_subfield_of_algebraic_sequence⟩ := u'
  have exists_uniform_adjoint_residual_bound : ∀ a (z : v.V), IsUnit z → W.IntegralMatrixHypotheses (trdeg_of_independent_coordinate_polynomials α c) a z → a⁻¹ ∈ W.NormalizedMultiplicativeWeight (trdeg_of_independent_coordinate_polynomials α c) v.V.toSubring := fun a z u e => (mem_normalized_weight_iff c₂.1).2
    ⟨_, map_units_inv v.V.subtype u.unit ▸ u.unit⁻¹.1.2, A.exi_104 e (u.map v.V.subtype).ne_zero⟩
  obtain ⟨ε, t'⟩ := exists_valuation_ring_lift v fun _ m => (mem_normalized_weight_iff c₂.1).1 (A.pullback_subring_le orbit_approximation_even_scale ((A.reg _ c₂.1 _).1 c₂.2.1).1
    (fun a => (mem_normalized_weight_iff c₂.1).2 ⟨_, (κ a).2, (kronecker_mul_vec_apply_1 a).symm ▸ A.eventually_scale_pow_mul_le c₂.1 a⟩) (exists_uniform_adjoint_residual_bound _ N (map_natCast (x.comp δ.φ) N ▸ (IsUnit.of_mul_eq_one
      ⟨_, (A.generated_subring_le_iff.1 le_rfl).2.1⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))).map _) (integral_matrix_diagonal c₂.1 N))
    (fun l => (mem_normalized_weight_iff c₂.1).2 ⟨_, c₂.2.2.1 l, A.integral_matrix_of_theta_ratio c₂.1 c₂.2.1 l⟩)
    (exists_uniform_adjoint_residual_bound _ _ (isUnit_of_mul_isUnit_right (eval₂_mul κ _ ▸ mem_subfield_of_algebraic_sequence)) (evaluation_comp_substitution A kronecker_mul_vec_apply_1 c₂ _)) (A.unit_action_1.ge m))
  have c₃ := A.exi_103 t'
  have sc : ∀ l, (⟨_, c₃.2.2.1 l⟩ : v.V) = ⟨_, c₃.2.2.1 i₂⟩ * ⟨_, c₂.2.2.1 l⟩ := fun l =>
    Subtype.ext ((mul_comm _ _).trans (div_mul_div_cancel₀ c₂.2.1)).symm
  have eventually_one_le_weighted_norm_sq := IsUnit.of_mul_eq_one _ ((sc _).symm.trans (differential_valuation_family_of_cone c₃))
  let ρ := (algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField v.V))).comp (IsLocalRing.residue v.V)
  have ub : IsUnit (ε (w * b)) := by rw [eigenvalue_valuation_eq_of_integral_left_mul _ ε t', funext sc, aev_102 twm_100]; exact (eventually_one_le_weighted_norm_sq.pow d).mul mem_subfield_of_algebraic_sequence
  obtain ⟨z, e, -⟩ := blm_100 _ (ρ.comp ε) ((isUnit_of_mul_isUnit_right (map_mul ε w b ▸ ub)).map ρ).ne_zero
  refine (((eventually_one_le_weighted_norm_sq.pow k).mul u1).map ρ).ne_zero ((congrArg ρ (ev ε (pair_eq_code_of_equality A _) _ _ fun l => (Subtype.ext ((t' _).lift_unique_of_jacobian
    (A.integral_matrix_of_theta_ratio c₃.1 c₃.2.1 l))).trans (sc l))).symm.trans ((DFunLike.congr_fun e _).symm.trans ((congrArg z hq).trans ?_)))
  rw [map_mul, map_natCast, ← map_natCast ρ, RingHom.comp_apply, (IsLocalRing.residue_eq_zero_iff _).2 ((v.V.valuation_lt_one_iff _).2
    (by simpa using v.lt)), map_zero, zero_mul]
omit A P

open MvPowerSeries (constantCoeff) in
theorem polynomial_elimination_of_local_criteria (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (tendsto_of_completion_fixed : modular_matrix_condition_9) (local_orbit_comparison : matrix_growth_condition_1) (exists_ring_maps_with_nilpotent_images : smooth_continuity_condition_3) (sat : paired_representation_bounds_empty) : polynomial_elimination_condition_11 := fun D C s K W _ H N A p _ v P T o m e r m₀ c transcendence_basis_specialization_step exists_injective_matrix_extension de compatible_lift_of_unit_eval =>
  ⟨prime_degree_bounds_map_cast_int_matrix A P etale_reduction_of_etale_coordinates local_orbit_comparison exists_ring_maps_with_nilpotent_images sat de, by
  rintro a ⟨R, _, δ, ι, h⟩ i f cf x y E I τ on matrix_reduction_of_auxiliary_bounds
  obtain ⟨τ', t1, t2⟩ := transcendence_basis_specialization_step y τ matrix_reduction_of_auxiliary_bounds.2.2.1
  have t : W.WittCoordinateLift (o.pr y) (valuation_nat_eq_one_of_comap_eq v ((x.comp ι).comp δ.φ)) := ((h.on _ _ _).1 on).1.exists_residue_specialization δ.mul_mem_both.le
  let μ := MvPowerSeries.map (σ := Fin (T.n + 1)) v.V.subtype
  let θ := τ'.comp (inclusion t.le)
  have cc : ∀ a, constantCoeff (θ a) = x (ι (δ.φ a)) := fun a => (t1 _).trans (t a).2.2
  have finite_of_separating_valuations : ∀ l, θ (pair_eq_code_of_equality A _ l) * τ (m.z (e (W.i δ.j))) = τ (m.z (e l)) := fun l =>
    ((t2 _ (A.exi_103 t).2.1).2 1 l (inclusion t.le (pair_eq_code_of_equality A _ l)) (by rw [map_one]; rfl)).trans (by simp)
  have weierstrass_invariants_and_torsion_mem : ∀ l, τ (m.z l) ∈ μ.range := fun l => ⟨fun d => ⟨_, compatible_lift_of_unit_eval y I τ matrix_reduction_of_auxiliary_bounds l d⟩, rfl⟩
  obtain ⟨⟨mixed_monomial_coordinate, χ, m1, dot_product_singleton_words⟩, -, scaled_matrix_product_expansion, -⟩ := matrix_reduction_of_auxiliary_bounds
  obtain ⟨l₀, ad_cube_apply_eq_ad_apply⟩ := Finsupp.support_nonempty_iff.2 fun z : χ = 0 => m.common_positive_degree.1.ne' ((m.common_positive_degree.2 χ m1).symm.trans (z ▸ map_zero _))
  obtain ⟨l₀, rfl⟩ := exists_injective_matrix_extension l₀
  have u : IsUnit (∏ i ∈ χ.support, (⟨_, mixed_monomial_coordinate i⟩ : v.V) ^ χ i) := (v.V.valuation_eq_one_iff _).2 (by simpa [valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization.compare_compatible_matrix_images, Finsupp.prod] using dot_product_singleton_words)
  replace u := (isUnit_pow_iff (Finsupp.mem_support_iff.1 ad_cube_apply_eq_ad_apply)).1 (IsUnit.prod_iff.1 u _ ad_cube_apply_eq_ad_apply)
  rw [show (⟨_, mixed_monomial_coordinate (e l₀)⟩ : v.V) = x (ι (δ.φ (pair_eq_code_of_equality A _ l₀))) * ⟨_, mixed_monomial_coordinate _⟩ from Subtype.ext ((scaled_matrix_product_expansion _).symm.trans
    ((congrArg constantCoeff (finite_of_separating_valuations l₀)).symm.trans ((map_mul _ _ _).trans (congrArg₂ (· * ·) (cc _) (scaled_matrix_product_expansion _)))))] at u
  obtain ⟨w, hw⟩ := (isUnit_of_mul_isUnit_right u).exists_left_inv
  let Y := (μ.range.comap θ).map (W.S δ.j).subtype
  have shifted_commutator_sandwich_eq_zero : ∀ a, W.κ a ∈ Y := fun a => ⟨com_109 A _ a, ⟨.C _, (MvPowerSeries.map_C _ _).trans ((congrArg _ (cc _).symm).trans
    (compatible_lift_of_mul (integral_map_of_integral_int (θ.comp (com_109 A _)) (RingOfIntegers.isIntegral a))))⟩, rfl⟩
  have mul_106 : ∀ l, W.f (W.i δ.j) l ∈ Y := fun l => ⟨pair_eq_code_of_equality A _ l, mem_map_range_of_mul_mem Subtype.val_injective (weierstrass_invariants_and_torsion_mem _) w
    ((scaled_matrix_product_expansion _).symm ▸ congrArg Subtype.val hw) ((finite_of_separating_valuations l).symm ▸ weierstrass_invariants_and_torsion_mem _), rfl⟩
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ a ∈ Y, a ≠ 0 → a⁻¹ ∈ W.S δ.j → a⁻¹ ∈ Y := by
    rintro _ ⟨a, u, rfl⟩ n k
    have q : θ ⟨_, k⟩ * θ a = 1 := (map_mul _ _ _).symm.trans ((congrArg θ (Subtype.ext (inv_mul_cancel₀ n))).trans (map_one θ))
    exact ⟨⟨_, k⟩, mem_map_range_of_mul_mem Subtype.val_injective u _ (cc _ ▸ (map_mul _ _ _).symm.trans ((congrArg constantCoeff q).trans (map_one _)))
      (q.symm ▸ one_mem _), rfl⟩
  obtain ⟨-, u1, mem_subfield_of_algebraic_sequence⟩ := (A.generated_subring_le_iff (j := δ.j)).1 le_rfl
  obtain ⟨ε, q⟩ := invariant_siegel_family_of_exp_action μ (fun _ _ e => MvPowerSeries.ext fun d => Subtype.ext (congrFun e d)) θ fun a => by
    obtain ⟨b, u, e⟩ := A.generated_subring_le_iff.2 ⟨⟨shifted_commutator_sandwich_eq_zero, mul_106⟩, ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ (natCast_mem _ N) (Nat.cast_ne_zero.2 A.fin.2.2.1.ne') u1,
      ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ (eval_mem_of_sup_inf_closed shifted_commutator_sandwich_eq_zero mul_106 _) (A.gen _).2.1 mem_subfield_of_algebraic_sequence⟩ a.2
    exact (Subtype.ext e : b = a) ▸ u
  obtain ⟨Θ, rfl, e2⟩ := exists_power_series_lift_1 (exists_unique_adic_variable_lift A etale_reduction_of_etale_coordinates δ) ε (x.comp ι) fun a => Subtype.ext ((congrArg constantCoeff (q a)).trans (cc a))
  obtain ⟨Θ, rfl, -⟩ := up tendsto_of_completion_fixed h Θ (by rw [FilteredCoefficientConditions, ← map_natCast MvPowerSeries.C]; exact RankedValueSpace.analytic_slice_decomposition.adic_complete_power_series P.pr.2.2.1)
  obtain rfl : constantCoeff.comp Θ = x := (up tendsto_of_completion_fixed h _ P.pr.2.2.1).unique e2 rfl
  have q' : ∀ l, θ (pair_eq_code_of_equality A _ l) = θ (pair_eq_code_of_equality A _ i) * (μ.comp Θ) (f l) := fun l => by
    rw [← q, ← q]; exact (congrArg (μ.comp Θ) (co A P sat h cf l)).trans (map_mul _ _ _)
  exact ⟨μ.comp Θ, fun r => ⟨fun d => (Θ r d).2, rfl⟩, fun j l => by rw [← finite_of_separating_valuations l, ← finite_of_separating_valuations j, q' l, q' j]; ring⟩⟩

end finite_scale_index.extended_lie_algebra.PrimeIdealEstimates
