import P.MatrixBoundsOfEntrywiseApprox_M10375
import P.CurvePointVanishingOfFiberHypotheses_M69088
import P.SingletonHeightPrimeSetCondition_M13236
import P.ExistsBoundedIndexSpanningFamily_M39966
import P.HomIntertwinesAd_M13423

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.B
open Matrix IsHypersurfacePresentation K
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (SurjectiveParabolicLieEndomorphism)
open Lie (ProductFieldAutomorphism)
open multivariate_polynomial_analytic_hypothesis (Ari_100 pairing_condition_of_abs_det_le)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open E.ArithmeticCoordinates_2 (eval_two_relation_of_algebraic_coefficients chain_matrix_conditions_iff_descends)
variable {D : IsHypersurfacePresentation} {p d M N : ℕ} {α : transform_compatible D.n ℚ} {a b k τ τ' : transform_compatible D.n (EventuallyRingHom p)} {q q' : prime_matrix_type p} {r : ℝ}

def uniform_good_reduction_at_prime_1 : Prop := uniform_matrix_algebra_condition fun {D _ p _} _ _ => good_reduction_at D p

theorem inv_mem_atlas_of_nonzero_value (h : D.Hom D α) (d : α.det ≠ 0) : D.Hom D α⁻¹ := ⟨SurjectiveParabolicLieEndomorphism.exi_104 h.1 (mul_nonsing_inv _ d.isUnit), fun y m => by
  obtain ⟨x, m', rfl⟩ := (L.bijective_mul_vec_and_image_cover ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 d.isUnit)).trans (Fintype.card_fin _), rfl, h⟩).2 m
  exact Set.mem_of_eq_of_mem ((action_iff_mul_action _ _ x).symm.trans (by rw [nonsing_inv_mul _ d.isUnit, trace_one_ne_zero_of_finite_extension])) m'⟩
theorem cartier_ad_basis (h : CartierOperator q r a) (tendsto_inv_pow_at_top_zero : 0 ≤ r) (i) : CartierOperator q r (ad D.L _ (a *ᵥ Pi.single i 1)) := fun j k => by
  rw [mulVec_single_one, ad, Matrix.sum_apply, Finset.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg tendsto_inv_pow_at_top_zero fun l _ => (norm_mul _ _).trans_le
    ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (h l i))
theorem cartier_operator_inverse (h : CartierOperator q r (a - 1)) (tendsto_inv_pow_at_top_zero : 0 ≤ r) (r1 : r < 1) (e : b * a = 1) : CartierOperator q 1 b := fun i j => by
  haveI : Nonempty (Fin D.n × Fin D.n) := ⟨(i, j)⟩
  obtain ⟨x, hx⟩ := Finite.exists_max fun x : Fin D.n × Fin D.n => ‖b x.1 x.2 q‖
  have := (one_out_action_eq_self.mono (le_max_left _ _)).add ((CartierOperator.mul (a := b) (fun i j => hx (i, j)) h (norm_nonneg _) tendsto_inv_pow_at_top_zero).exi_106.mono (le_max_right _ _)) x.1 x.2
  rw [mul_sub, e, mul_one, neg_sub, add_sub_cancel] at this
  refine (hx (i, j)).trans ((le_max_iff.1 this).elim id fun c => ?_)
  nlinarith [norm_nonneg (b x.1 x.2 q)]
theorem ideal_point_iff_norm_bounds (h : 0 < N) : matrix_congruent_at_level 1 ((N : EventuallyRingHom p) • a) 0 ↔ ∀ q, CartierOperator q ‖(N : ℚ_[q.1.1])‖⁻¹ a :=
  unit_condition_iff_cartier.trans (forall₃_congr fun q i j => by rw [← mul_one ‖_‖⁻¹, le_inv_mul_iff₀ (padic_norm_nat_cast_pos q h), ← norm_mul]; rfl)
theorem hermitian_contraction_identity (hp : p.Prime) {A B : transform_compatible D.n ℤ} (h : ConjugatePeriodLattice M A B) : matrix_congruent_at_level M (skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le A)) (skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le B)) := by
  choose Z int_109 using h
  exact matrix_congruent_of_equiv hp ⟨0, of Z, Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℚ) (int_109 i j)
    simpa [pairing_condition_of_abs_det_le] using this⟩
theorem comap_valuation_lt_one_iff (e : Loc p) (x : ℂ) : e.v.ν x < 1 ↔ e.w.V.valuation x < 1 := by
  by_cases z : x = 0
  · simp [z]
  rw [← not_le, ← not_le, ← inv_le_one₀ (e.v.ν.pos z), ← inv_le_one₀ (e.w.V.valuation.pos_iff.2 z), ← map_inv₀, ← map_inv₀,
    e.w.V.valuation_le_one_iff, e.valuation_le_pow_of_mem_pow]
theorem ranked_height_criterion (e : Loc p) : e.w.theta_ratio_frobenius_congruence e.v.σ := fun x m => (comap_valuation_lt_one_iff e _).1 ((e.v.fr x).2 ((e.valuation_le_pow_of_mem_pow x).1 m))

def ψ (q : prime_matrix_type p) : EventuallyRingHom p →+* PadicAlgCl q.1.1 := (algebraMap _ _).comp (Pi.evalRingHom _ q)
variable (D) in
def grid_data_condition (q : prime_matrix_type p) : Submonoid (transform_compatible D.n (EventuallyRingHom p)) := (U D.L _).comap (ψ q).mapMatrix
theorem mem_fixed_span_iff : skew_adjoint_of_hermitian_contraction p α ∈ grid_data_condition D q ↔ intermediate_field_of_polynomial_hypotheses α ∈ U D.L ℂ := by
  obtain ⟨ι⟩ := E.IntegralBases.uniformization_comparison_of_kernel_and_action q.1.1
  have e : (ψ q).mapMatrix (skew_adjoint_of_hermitian_contraction p α) = α.map Rat.cast := Matrix.ext fun _ _ => map_ratCast (algebraMap ℚ_[q.1.1] _) _
  rw [grid_data_condition, Submonoid.mem_comap, e]
  exact ⟨fun h => Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => (map_ratCast ι.symm _).symm) (map_mem_unipotent ι.symm.toRingHom h),
    fun h => Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => (map_ratCast ι _).symm) (map_mem_unipotent ι.toRingHom h)⟩
theorem grid_mem_of_mul_mem (h : b ∈ grid_data_condition D q) (h' : a * b ∈ grid_data_condition D q) : a ∈ grid_data_condition D q := group_mem_of_mul_mem h (map_mul (ψ q).mapMatrix a b ▸ h')

theorem exists_bounded_eliminant_of_invariant_family (q : prime_matrix_type p) : ∃ χ : EventuallyRingHom p →+* ℂ, ∀ a, χ.mapMatrix a ∈ U D.L ℂ → a ∈ grid_data_condition D q :=
  let ⟨ι⟩ := E.IntegralBases.uniformization_comparison_of_kernel_and_action q.1.1
  ⟨ι.symm.toRingHom.comp (ψ q), fun a h => show (ψ q).mapMatrix a ∈ U D.L _ from Set.mem_of_eq_of_mem
    (Matrix.ext fun _ _ => (ι.apply_symm_apply _).symm) (map_mem_unipotent ι.toRingHom h)⟩
theorem exists_common_coordinate_indexing (homogeneous_triple_comparison : local_number_field_condition_2) (norm_lt_one_of_trace_bounds : ring_filtration_prime_polynomial_condition) {C : D.LevelIndexedCoordinateFamily} (g : LocalSubgroupData D C) : ∃ N, 0 < N ∧ ∀ (p : ℕ) (q : prime_matrix_type p),
    (∀ a, ProductFieldAutomorphism D.L a → a ^ N ∈ grid_data_condition D q) ∧ ∃ cl : transform_compatible D.n (EventuallyRingHom p) → Fin N, ∀ a b, ProductFieldAutomorphism D.L a → ProductFieldAutomorphism D.L b → cl a = cl b → a * b⁻¹ ∈ grid_data_condition D q := by
  obtain ⟨σ, ⟨P, hP⟩, -, e, -⟩ := g.exists_generators_and_derivations
  rw [← hP] at e
  obtain ⟨N, is_compatible_lie_extension, h1, cl, h2⟩ := norm_lt_one_of_trace_bounds _ _ _ σ
  refine ⟨N, is_compatible_lie_extension, fun p q => ?_⟩
  obtain ⟨χ, hχ⟩ := exists_bounded_eliminant_of_invariant_family (D := D) q
  obtain ⟨f, hf⟩ : ∃ f : transform_compatible D.n (EventuallyRingHom p) →+* transform_compatible D.n ℂ, ∀ a, P.1 * f a = χ.mapMatrix a * P.1 :=
    ⟨(exists_alg_equiv_of_fixed_values P.inv_mul P.mul_inv).comp χ.mapMatrix, fun a => (congrArg _ (mul_assoc _ _ _)).trans (P.mul_inv_cancel_left _)⟩
  have a1 : ∀ a, ProductFieldAutomorphism D.L a → ProductFieldAutomorphism g.H₀.L (f a) := fun a h => ⟨h.1.map f, fun x => P.isUnit.mul_left_cancel (by
    rw [← mul_assoc, hf, mul_assoc, e, ← mul_assoc, ← mul_assoc, e, mulVec_mulVec, hf, mul_assoc _ P.1, hf, ← mulVec_mulVec,
      ← mul_assoc]
    exact congrArg (· * _) (map_ad_intertwining χ h.2 _))⟩
  have a2 : ∀ a, f a ∈ growth_subalgebra.G g.H₀ ⊤ ⊤ → a ∈ grid_data_condition D q := fun a h => let ⟨_, m, k⟩ := exists_intertwiner_of_ad_equivariant P.mul_inv e (standard_growth_le homogeneous_triple_comparison σ h)
    hχ a (Set.mem_of_eq_of_mem (P.isUnit.mul_right_cancel ((hf a).symm.trans k)) m)
  refine ⟨fun a h => a2 _ (by rw [map_pow]; exact (h1 _ (a1 a h)).1), fun a => cl (f a), fun a b h h' k => a2 _ ?_⟩
  rw [map_mul, ← inv_eq_right_inv (show f b * f b⁻¹ = 1 by
    rw [← map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h'.1), map_one])]
  exact h2 _ _ (a1 a h) (a1 b h') k

def local_transform_compatibility (q : prime_matrix_type p) (u : transform_compatible D.n ℚ_[q.1.1]) (τ : transform_compatible D.n (EventuallyRingHom p)) : Prop := τ.map (· q) = u ∧ ∀ q', q' ≠ q → τ.map (· q') = 1
theorem valuation_degree_bound_aux (q : prime_matrix_type p) : (1 : transform_compatible D.n (EventuallyRingHom p)).map (· q) = 1 := map_one (Pi.evalRingHom _ q).mapMatrix
theorem ev_mul_congr (q : prime_matrix_type p) : (a * b).map (· q) = a.map (· q) * b.map (· q) := Matrix.map_mul (f := Pi.evalRingHom _ q)
theorem local_transform_compatibility.mul {u u'} (h : local_transform_compatibility q u τ) (h' : local_transform_compatibility q u' τ') : local_transform_compatibility q (u * u') (τ * τ') :=
  ⟨by rw [ev_mul_congr, h.1, h'.1], fun q' n => by rw [ev_mul_congr, h.2 q' n, h'.2 q' n, mul_one]⟩
theorem exists_local_transform (u : transform_compatible D.n ℚ_[q.1.1]) : ∃ τ, local_transform_compatibility q u τ := by
  classical
  exact ⟨of fun i j => Function.update ((1 : transform_compatible D.n (EventuallyRingHom p)) i j) q (u i j), Matrix.ext fun _ _ => Function.update_self _ _ _,
    fun q' n => (Matrix.ext fun _ _ => Function.update_of_ne n _ _).trans (valuation_degree_bound_aux q')⟩
theorem cartier_operator_sub_one (h : τ.map (· q) = 1) (tendsto_inv_pow_at_top_zero : 0 ≤ r) : CartierOperator q r (τ - 1) := fun i j =>
  (norm_eq_zero.2 (sub_eq_zero.2 (congrFun₂ (h.trans (valuation_degree_bound_aux q).symm) i j))).trans_le tendsto_inv_pow_at_top_zero

variable [Fact p.Prime]
theorem pow_mem_fiber_index (h : a ∈ fib_100 D p) (j : ℕ) : a ^ j ∈ fib_100 D p := by
  induction j with
  | zero => rw [pow_zero]; exact fiber_mem_of_subspace_divisor one_add_sqrt_le_two
  | succ j ih => rw [pow_succ]; exact mul_mem_fiber_index ih h
theorem exists_intertwining_group_element (norm_lt_one_of_trace_bounds : ring_filtration_prime_polynomial_condition) {C : D.LevelIndexedCoordinateFamily} (e : RationalMatrixAlgebraConditions D C p) (h : intermediate_field_of_polynomial_hypotheses α ∈ U D.L ℂ) {c : integral_matrix_polynomial_bound.AnalyticLocalSection e.w C e.s M} {x y E} (on : c.power_series_evaluation_condition x y E) :
    ∃ g ∈ growth_subalgebra.G e.H ⊤ (⊤ : Subring ℂ), E * intermediate_field_of_polynomial_hypotheses α = g * E := by
  have g2 : U e.s.L ℂ ≤ growth_subalgebra.G e.H ⊤ ⊤ := e.hH.2.1 ▸ factor_pos_and_le norm_lt_one_of_trace_bounds e.hH.1
  obtain ⟨f1, f2, -⟩ := (c.fr x y E on).2.1
  obtain ⟨S, s1, -⟩ := exists_etale_factorization_1 (L.killing_det_ne_zero D.mem) (e.hH.2.1 ▸ e.hH.1.scaled_mul_mem_filtration) f1 f2
  exact (exists_intertwiner_of_ad_equivariant s1 f2 h).imp fun _ v => ⟨g2 v.1, v.2⟩
theorem theta_homogeneous_elimination {C : D.LevelIndexedCoordinateFamily} (e : RationalMatrixAlgebraConditions D C p) {y} (h : y ∈ D.X) : ∃ y' u, C.GaloisLevelCompatibility e.v.σ y y' u ∧
    SiegelGeometry.HomogeneousEliminationData (fun i => e.v.σ (C.θ 3 y i)) (C.θ 3 y') :=
  let ⟨a, b⟩ := C.ex 3 _ three_pos dvd_rfl (e.weighted_monomial_mem.fix _ (.inl (ranked_height_criterion e.toLoc))).1
  let ⟨y', u, m, c⟩ := a y h
  ⟨y', u, m, (b _ _ _ m c).2.2⟩
variable (h3 : 3 < p)
include h3
theorem field_automorphism_of_fiber (h : a ∈ fib_100 D p) : ProductFieldAutomorphism D.L a := by
  refine ⟨⟨⟨a, _, mul_inv_of_mem_fiber h3 h, inv_mul_of_mem_fiber h3 h⟩, rfl⟩, ?_⟩
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  refine SurjectiveParabolicLieEndomorphism.mul (map_ad_intertwining (exists_ring_realization_of_stabilizer p) h1.2.1.1) (bounded_ratio_multiplier_of_joint_hypotheses fun i => eq_of_all_level_congruences prod_vars_is_homogeneous h3 fun M l => valuation_condition_iff_cartier_1.2 fun q => ?_)
  obtain ⟨γ, g, e⟩ := h2 M l.1 l.2.2
  replace e := valuation_condition_iff_cartier_1.1 e q
  have a1 := e.symm.coeff_mul_sub_extremes_mem (cartier_sub_self (norm_nonneg _)) (norm_nonneg _) (weighted_homogeneous_integral_criterion h2) (cartier_ad_basis one_out_action_eq_self one_pos.le i)
  have a2 := cartier_ad_basis e (norm_nonneg _) i
  rw [one_mulVec, show skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ) * _ = _ from map_ad_intertwining (exists_ring_realization_of_stabilizer p) (exists_intertwining_congruence_element g).2.1.1 _] at a1
  rw [sub_mulVec, L.ad_sub_1] at a2
  exact a1.trans (a2.coeff_mul_sub_extremes_mem e (norm_nonneg _) (cartier_ad_basis (cartier_operator_of_transform γ) one_pos.le i) (weighted_homogeneous_integral_criterion h2))
theorem fiber_mem_of_contraction (i : τ * τ' = 1) (h : ∀ M, 0 < M → ∃ d α, Nat.Coprime d p ∧ WeightedPullbackData D D d α ∧ matrix_congruent_at_level M (τ' * skew_adjoint_of_hermitian_contraction p α) 1 ∧
    ∀ q, CartierOperator q 1 (skew_adjoint_of_hermitian_contraction p α⁻¹ * τ)) : τ ∈ fib_100 D p := by
  obtain ⟨d₀, α₀, c₀, a1, a2, a3⟩ := h 3 three_pos
  have e : ∀ x y : transform_compatible D.n (EventuallyRingHom p), x * τ * (τ' * y) = x * y := fun x y => by rw [mul_assoc, ← mul_assoc τ, i, one_mul]
  refine ⟨_, _, skew_adjoint_of_hermitian_contraction p α₀⁻¹ * τ, a1, by rw [← mul_assoc, matrix_transform_mul_inverse a1, one_mul], fun M m c => ?_⟩
  obtain ⟨d, α, c₁, evr_100, blm_100, def_100⟩ := h (3 * M) (by positivity)
  have t : ∀ q : prime_matrix_type p, CartierOperator q ‖((3 * M : ℕ) : ℚ_[q.1.1])‖ (skew_adjoint_of_hermitian_contraction p (α₀⁻¹ * α) - skew_adjoint_of_hermitian_contraction p α₀⁻¹ * τ) := fun q => by
    have := (cartier_sub_self (norm_nonneg _)).coeff_mul_sub_extremes_mem (valuation_condition_iff_cartier_1.1 blm_100 q) (norm_nonneg _) (a3 q) one_out_action_eq_self
    rwa [e, mul_one, ← local_matrix_map_mul] at this
  have k := weighted_pullback_comp (exists_left_inverse_pullback a1) evr_100
  obtain ⟨γ, g, e'⟩ := exists_witness_of_equiv_pullbacks k (c₀.mul_left c₁) three_pos (curve_point_vanishing_of_fiber_hypotheses h3) ⟨skew_adjoint_mem_fiber k, valuation_condition_iff_cartier_1.2 fun q => ((t q).mono
    (padic_norm_le_of_dvd q (dvd_mul_right _ _))).trans (cartier_operator_sub_inverses (valuation_condition_iff_cartier_1.1 a2 q) (norm_nonneg _) ((e _ _).trans (pullback_factor_inv_mul a1)) (mul_one 1) (a3 q) one_out_action_eq_self),
    unit_condition_iff_cartier.2 fun q => by
      rw [local_matrix_map_mul, Matrix.mul_inv_rev, inv_skew_adjoint_eq evr_100, inv_eq_left_inv (matrix_transform_mul_inverse a1), ← e]
      exact (def_100 q).definable_matrix_mul_eq_one ((valuation_condition_iff_cartier_1.1 a2 q).cartier_of_sub (padic_inv_norm_le_of_dvd q 3) one_out_action_eq_self)⟩
  exact ⟨γ, g, valuation_condition_iff_cartier_1.2 fun q => e' ▸ (t q).mono (padic_norm_le_of_dvd q (dvd_mul_left _ _))⟩
theorem fiber_transform_compatibility (analytic_polynomial_of_matrix_bounds : E.graded_fraction_analytic_polynomial_bound) (not_countable_image_ball : E.UnitRatioConditions D) {u : transform_compatible D.n ℚ_[q.1.1]} (h : u ∈ U D.L _) : ∃ τ ∈ fib_100 D p, local_transform_compatibility q u τ := by
  refine unipotent_subgroup_induction (P := fun u => ∃ τ ∈ fib_100 D p, local_transform_compatibility q u τ) ⟨1, fiber_mem_of_subspace_divisor one_add_sqrt_le_two, valuation_degree_bound_aux q, fun q' _ => valuation_degree_bound_aux q'⟩ (fun Z z => ?_)
    (fun _ _ _ _ ⟨τ, a, b⟩ ⟨τ', a', b'⟩ => ⟨_, mul_mem_fiber_index a a', b.mul b'⟩) h
  obtain ⟨τ, t⟩ := exists_local_transform (exp (ad D.L _ Z))
  obtain ⟨τ', t'⟩ := exists_local_transform (exp (-ad D.L _ Z))
  have i : τ * τ' = 1 := eq_of_all_level_congruences prod_vars_is_homogeneous h3 fun M _ => valuation_condition_iff_cartier_1.2 fun q' => cartier_operator_sub_one (by
    by_cases c : q' = q
    exacts [c ▸ (t.mul t').1.trans z.exp_mul_exp_neg_self, (t.mul t').2 q' c]) (norm_nonneg _)
  obtain ⟨B, constantZero_1, hB⟩ := (Set.finite_range fun x : Fin D.n × Fin D.n => τ' x.1 x.2 q).isBounded.exists_pos_norm_le
  refine ⟨τ, fiber_mem_of_contraction h3 i fun M m => ?_, t⟩
  obtain ⟨M', m', c', -, n'⟩ := weighted_sum_on_count_fibre q.1.2 m
  have o := padic_norm_nat_cast_pos q (Nat.mul_pos m q.1.2.pos)
  obtain ⟨α, ⟨a1, ⟨j, a2, a3, A, A', le_one_sub_inv_mul, iterate_two_pow_le_ack⟩, iterate_ack_le_higher_ack⟩, a7⟩ := analytic_polynomial_of_matrix_bounds D q.1.1 M' Z not_countable_image_ball m' c' z _ (div_pos o constantZero_1)
  have k := weighted_pullback_self_iff.2 ⟨a2, mul_nonsing_inv _ a3.isUnit, a1, inv_mem_atlas_of_nonzero_value a1 a3, ⟨A, le_one_sub_inv_mul⟩, A', iterate_two_pow_le_ack⟩
  have s : CartierOperator q ‖((M * q.1.1 : ℕ) : ℚ_[q.1.1])‖ (τ' * skew_adjoint_of_hermitian_contraction p α - 1) := by
    rw [← mul_div_cancel₀ ‖_‖ constantZero_1.ne', ← mul_eq_one_comm.1 i, ← mul_sub]
    rw [← t.1] at a7
    exact CartierOperator.mul (fun i j => hB _ ⟨(i, j), rfl⟩) (fun i j => (a7 i j).le) constantZero_1.le (div_pos o constantZero_1).le
  refine ⟨_, α, eventually_distance_bound_of_rationality prod_vars_is_homogeneous q j, k, valuation_condition_iff_cartier_1.2 fun q' => ?_, fun q' => ?_⟩ <;> by_cases c : q' = q
  · exact c ▸ s.mono (padic_norm_le_of_dvd q (dvd_mul_right _ _))
  · have := (cartier_operator_sub_one (t'.2 q' c) (norm_nonneg _)).coeff_mul_sub_extremes_mem (b := skew_adjoint_of_hermitian_contraction p α) (b' := skew_adjoint_of_hermitian_contraction p 1) (fun i j => (matrix_congruent_of_equiv q.1.2 iterate_ack_le_higher_ack i j ⟨q'.1, fun e =>
      c (Subtype.ext (Subtype.ext e))⟩).trans_eq (n' _)) (norm_nonneg _) ((cartier_operator_sub_one (t'.2 q' c) le_rfl).cartier_of_sub one_pos.le one_out_action_eq_self)
      (by rw [endpoint_order_one]; exact one_out_action_eq_self)
    rwa [endpoint_order_one, mul_one] at this
  · exact c ▸ cartier_operator_inverse s o.le ((padic_norm_le_of_dvd q (dvd_mul_left _ _)).trans_lt Padic.norm_p_lt_one) (by
      rw [mul_assoc, ← mul_assoc τ, i, one_mul, pullback_factor_inv_mul k])
  · exact ((cartier_of_period_data (exists_left_inverse_pullback k)).mono (by
      rw [Nat.cast_pow, norm_pow, valuation_eq_uniformizer_pow_2 q.1.2 ⟨q'.1, fun e => c (Subtype.ext (Subtype.ext e))⟩, one_pow, inv_one])).definable_matrix_mul_eq_one
      ((cartier_operator_sub_one (t.2 q' c) le_rfl).cartier_of_sub one_pos.le one_out_action_eq_self)
theorem exists_subgroup_test_function {C : D.LevelIndexedCoordinateFamily} (e : RationalMatrixAlgebraConditions D C p) {y y' u} (h : C.GaloisLevelCompatibility e.v.σ y y' u) : ∃ u' ∈ exists_subgroup_matrix_decomposition D p 3, TwoPointTestFunction u u' := by
  obtain ⟨u', l⟩ := uniform_bound_of_projective_generators prod_vars_is_homogeneous (fun M => skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le (u M))) fun M M' m _ d => hermitian_contraction_identity prod_vars_is_homogeneous ((C.wf _ _ _ _ h).2.2.2.1 M M' m d)
  obtain ⟨⟨j, d1⟩, -, d2, -⟩ := e.weighted_monomial_mem.prime_power_move_estimate
  have k := projection_mem_subgroup d1 d2
  have : u' * (skew_adjoint_of_hermitian_contraction p e.δ)⁻¹ ∈ SubspaceDivisorData D p := fun M m c => by
    obtain ⟨_, -, a⟩ := C.lin (3 * M) _ _ _ _ (by positivity) (dvd_mul_right _ _) h
    obtain ⟨x', v, a1, a2⟩ := (a D.y₀ e.exi_138.1.1).1
    obtain ⟨γ, g, -, b, -⟩ := e.weighted_monomial_mem.symplectic_phase_eq.1 _ _ _ (ranked_height_criterion e.toLoc) a1 M 0 c
    refine ⟨γ, g, valuation_condition_iff_cartier_1.2 fun q => ?_⟩
    have := ((((valuation_condition_iff_cartier_1.1 (matrix_congruent_of_equiv prod_vars_is_homogeneous b) q).trans (valuation_condition_iff_cartier_1.1 (hermitian_contraction_identity prod_vars_is_homogeneous a2) q)).trans (valuation_condition_iff_cartier_1.1 (l _ (by positivity)
      ((curve_point_vanishing_of_fiber_hypotheses h3).mul_left c)) q)).mono (padic_norm_le_of_dvd q (dvd_mul_left M 3))).mul (unit_condition_iff_cartier.1 k.2.2 q) (norm_nonneg _) one_pos.le
    rwa [mul_one, sub_mul, local_matrix_map_mul, mul_assoc, mul_inv_of_mem_fiber h3 k.1, mul_one] at this
  have m := mul_mem_matrix_set (mem_third_level_of_subspace_divisor h3 this) k
  rw [mul_assoc, inv_mul_of_mem_fiber h3 k.1, mul_one] at m
  exact ⟨u', m, l⟩
omit h3 in
theorem exists_homogeneous_monomial_sum : singleton_height_prime_set_condition := fun D C _ _ => ⟨3, three_pos, fun p _ e _ h3 f => by
  induction f with
  | zero =>
    intro y y' u h
    obtain ⟨γ, g, -, k⟩ := (C.one y (C.wf _ _ _ _ h).1 y' u).1 h
    exact ⟨_, mem_third_level_of_subspace_divisor h3 (adjoint_mem_divisor_data g), fun M m _ => hermitian_contraction_identity prod_vars_is_homogeneous (k M m)⟩
  | succ f ih =>
    intro y y' u h
    obtain ⟨y₁, v, m, -⟩ := theta_homogeneous_elimination e (C.wf _ _ _ _ h).1
    obtain ⟨v', m', k⟩ := C.inv _ _ _ _ m
    have t := C.mul _ _ _ _ _ _ _ m' h
    rw [show e.v.σ.symm.trans (e.v.σ ^ (f + 1)) = e.v.σ ^ f from mul_inv_eq_of_eq_mul (pow_succ _ _)] at t
    obtain ⟨a, a1, a2⟩ := ih _ _ _ t
    obtain ⟨b, evr_100, blm_100⟩ := exists_subgroup_test_function h3 e m
    refine ⟨a * b, mul_mem_matrix_set a1 evr_100, fun M m c => valuation_condition_iff_cartier_1.2 fun q => CartierOperator.trans ?_ ((valuation_condition_iff_cartier_1.1 (a2 M m c) q).coeff_mul_sub_extremes_mem
      (valuation_condition_iff_cartier_1.1 (blm_100 M m c) q) (norm_nonneg _) (cartier_operator_of_integer_matrix _) (cartier_operator_and_inv evr_100))⟩
    have := (valuation_condition_iff_cartier_1.1 (hermitian_contraction_identity prod_vars_is_homogeneous (L.congruent_mul_left (u M) (k M m))) q).symm
    rwa [mul_one, ← mul_assoc, coordinate_map_mul_vec, local_matrix_map_mul] at this⟩

variable (wei_130 : growth_subalgebra.witt_coordinate_lift_condition) (homogeneous_triple_comparison : local_number_field_condition_2)
include wei_130 homogeneous_triple_comparison
theorem mem_grid_of_cartier (h : a ∈ fib_100 D p) {j : ℕ} (l : 1 < j * (q.1.1 - 1)) (e : CartierOperator q (‖(q.1.1 : ℚ_[q.1.1])‖ ^ j) (a - 1)) : a ∈ grid_data_condition D q := by
  have n1 := Padic.norm_p_lt_one (p := q.1.1)
  refine mab_100 wei_130 homogeneous_triple_comparison (L.killing_det_ne_zero D.mem) (product_field_automorphism_map (ψ q) (field_automorphism_of_fiber h3 h)) (pow_nonneg (padic_norm_nat_cast_pos q q.1.2.pos).le j) (fun s t => ?_) fun i j => ?_
  · rw [← Nat.cast_succ, ← map_natCast (algebraMap ℚ_[q.1.1] (PadicAlgCl q.1.1)), norm_algebraMap', ← pow_mul]
    by_cases c : q.1.1 = s + 1
    · obtain rfl := Nat.sub_eq_of_eq_add c
      exact (pow_lt_self_of_lt_one₀ (padic_norm_nat_cast_pos q q.1.2.pos) n1 l).trans_eq (congrArg (fun m : ℕ => ‖(m : ℚ_[q.1.1])‖) c)
    · exact (pow_lt_one₀ (norm_nonneg _) n1 (mul_ne_zero (left_ne_zero_of_mul l.ne_bot)
        (Nat.succ_ne_succ_iff.1 t.ne_one))).trans_eq (valuation_eq_uniformizer_pow_2 t ⟨q.1, c⟩).symm
  · rw [← map_one (ψ q).mapMatrix]
    exact ((congrArg norm (map_sub (algebraMap ℚ_[q.1.1] _) _ _).symm).trans (norm_algebraMap' _ _)).trans_le (e i j)
theorem mem_grid_of_level_three (h : k ∈ exists_subgroup_matrix_decomposition D p 3) : k ∈ grid_data_condition D ⟨⟨3, Nat.prime_three⟩, h3.ne⟩ :=
  mem_grid_of_cartier h3 wei_130 homogeneous_triple_comparison h.1 (j := 1) one_lt_two (by rw [pow_one]; exact valuation_condition_iff_cartier_1.1 h.2.1 _)
theorem divisor_mem_grid (h : k ∈ SubspaceDivisorData D p) : k ∈ grid_data_condition D q := by
  obtain ⟨γ, g, e⟩ := h _ (pow_pos q.1.2.pos 2) (eventually_distance_bound_of_rationality prod_vars_is_homogeneous q 2)
  have := mul_mem (mem_fixed_span_iff.2 (mem_fixed_span_iff.1 (mem_grid_of_level_three h3 wei_130 homogeneous_triple_comparison (mem_third_level_of_subspace_divisor h3 (adjoint_mem_divisor_data g))))) (mem_grid_of_cartier h3 wei_130 homogeneous_triple_comparison (q := q) (j := 2)
    (mul_mem_fiber_index (skew_adjoint_mem_fiber (exists_left_inverse_pullback (exists_intertwining_congruence_element g))) (fiber_mem_of_subspace_divisor h)) (by have := q.1.2.two_le; omega) (by
      rw [← pullback_factor_inv_mul (exists_intertwining_congruence_element g), ← mul_sub, ← norm_pow, ← Nat.cast_pow, matrix_mul_inv_and_inv_mul, ← one_mul ‖_‖]
      exact (cartier_operator_of_transform _).mul (valuation_condition_iff_cartier_1.1 e q).symm one_pos.le (norm_nonneg _)))
  rwa [← mul_assoc, matrix_transform_mul_inverse (exists_intertwining_congruence_element g), one_mul] at this
theorem level_subgroup_mem_grid (h : k ∈ exists_subgroup_matrix_decomposition D p 3) : k ∈ grid_data_condition D q := by
  have := mem_grid_of_level_three h3 wei_130 homogeneous_triple_comparison h
  obtain ⟨_, α, k, -, rfl, h2⟩ := h.1
  exact mul_mem (mem_fixed_span_iff.2 (mem_fixed_span_iff.1 (grid_mem_of_mul_mem (divisor_mem_grid h3 wei_130 homogeneous_triple_comparison h2) this))) (divisor_mem_grid h3 wei_130 homogeneous_triple_comparison h2)
theorem mem_fiber_grid_iff (norm_lt_one_of_trace_bounds : ring_filtration_prime_polynomial_condition) (not_countable_image_ball : E.UnitRatioConditions D) {C : D.LevelIndexedCoordinateFamily} (e : RationalMatrixAlgebraConditions D C p) (q : prime_matrix_type p) : a ∈ e.eventual_transform_set ↔ a ∈ fib_100 D p ∧ a ∈ grid_data_condition D q := by
  have hk : (scaled_mul_mem_filtration e.s.L ℚ).det ≠ 0 := e.hH.2.1 ▸ e.hH.1.scaled_mul_mem_filtration
  have g1 : growth_subalgebra.G e.H ⊤ ⊤ ≤ U e.s.L ℂ := e.hH.2.1 ▸ standard_growth_le homogeneous_triple_comparison e.hH.1
  constructor
  · rintro ⟨d, α, k, shifted_commutator_sandwich_eq_zero, a1, rfl, h⟩
    refine ⟨mul_mem_fiber_index (skew_adjoint_mem_fiber a1) shifted_commutator_sandwich_eq_zero.1, mul_mem (mem_fixed_span_iff.2 ?_) (level_subgroup_mem_grid h3 wei_130 homogeneous_triple_comparison shifted_commutator_sandwich_eq_zero)⟩
    obtain ⟨_, _, -, ⟨i, ch, -⟩, -⟩ := e.weighted_monomial_mem.symplectic_phase_eq.2
    obtain ⟨c, m, x, E, on⟩ := e.integral_matrix_bound_data.cover 1 _ (Nat.coprime_one_left p) ⟨i, ch⟩
    obtain ⟨g, m', eg⟩ := h c m x _ E on
    obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp, -⟩ := (c.fr x _ E on).2.1
    obtain ⟨S, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_etale_factorization_1 (L.killing_det_ne_zero D.mem) hk f1 f2
    have determinant_product_equations_of_pos : ∀ x, S * ad e.s.L ℂ x = ad D.L ℂ (S *ᵥ x) * S := fun x => by rw [mul_vec_eq_zero_of_det_ne_zero, Matrix.mul_assoc, s1, Matrix.mul_one]
    obtain ⟨v, v1, v2⟩ := exists_intertwining_element (W := S) (fun x ⟨k, z⟩ => ⟨⟨k + 1, by
      rw [pow_succ, congrArg (_ * ·) (mul_vec_eq_zero_of_det_ne_zero x), ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← intertwines_pow_1 (determinant_product_equations_of_pos x), z, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.zero_mul]⟩, determinant_product_equations_of_pos x⟩) (g1 m')
    have c1 : S * E ∈ eval_two_relation_of_algebraic_coefficients D.L ℂ := chain_matrix_conditions_iff_descends.2 fun x => by rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, ← s2, Matrix.mul_assoc]
    have z : E * (1 - S * E) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, s1, Matrix.one_mul, Matrix.mul_one, sub_self]
    exact exists_idempotent_decomposition not_countable_image_ball (h_loc_230 := 1 - S * E) (fun x => (map_ring_bifiltration_exp_mul_exp _).1 (by rw [mulVec_mulVec, z, zero_mulVec])) ⟨sub_mem (one_mem _) c1, by
      rw [sub_mul, one_mul, Matrix.mul_assoc, z, Matrix.mul_zero, sub_zero], v, v1, by
      rw [sub_sub_cancel, central_matrix_commutes c1 v1, Matrix.mul_assoc, eg, ← Matrix.mul_assoc, v2, Matrix.mul_assoc]⟩
  · rintro ⟨⟨d, α, k, a1, rfl, shifted_commutator_sandwich_eq_zero⟩, h⟩
    exact ⟨d, α, k, mem_third_level_of_subspace_divisor h3 shifted_commutator_sandwich_eq_zero, a1, rfl, fun _ _ _ _ _ => exists_intertwining_group_element norm_lt_one_of_trace_bounds e (mem_fixed_span_iff.1 (grid_mem_of_mul_mem (divisor_mem_grid h3 wei_130 homogeneous_triple_comparison shifted_commutator_sandwich_eq_zero) h))⟩
omit h3

theorem exists_integral_intertwiner_1 (norm_lt_one_of_trace_bounds : ring_filtration_prime_polynomial_condition) : uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ d α, WeightedPullbackData D D d α → skew_adjoint_of_hermitian_contraction p α ∈ exists_subgroup_matrix_decomposition D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.power_series_evaluation_condition x y E →
    ∃ g ∈ growth_subalgebra.G e.H ⊤ (⊤ : Subring ℂ), E * intermediate_field_of_polynomial_hypotheses α = g * E := fun _ _ _ _ =>
  ⟨3, three_pos, fun _ _ e _ h3 _ _ _ m _ _ _ _ _ => exists_intertwining_group_element norm_lt_one_of_trace_bounds e (mem_fixed_span_iff.1 (mem_grid_of_level_three h3 wei_130 homogeneous_triple_comparison m))⟩

theorem split_frame_polynomial_bound (norm_lt_one_of_trace_bounds : ring_filtration_prime_polynomial_condition) (exists_generators_and_derivations : exists_compatible_level_operators) : differential_integrality_property := fun D _ g s => by
  obtain ⟨N, is_compatible_lie_extension, h⟩ := exists_common_coordinate_indexing homogeneous_triple_comparison norm_lt_one_of_trace_bounds g
  refine ⟨N * 3, by positivity, fun p _ e _ l => ?_⟩
  have h3 : 3 < p := by omega
  have k := fun q a => mem_fiber_grid_iff (a := a) h3 wei_130 homogeneous_triple_comparison norm_lt_one_of_trace_bounds (exists_generators_and_derivations D _ s g.exi_138).1 e q
  exact ⟨fun a m q => ((k q a).1 m).2, fun a m => ⟨field_automorphism_of_fiber h3 m, (k (exists_rational_functional_and_solution p).some _).2 ⟨pow_mem_fiber_index m _, by
    rw [pow_mul]; exact pow_mem ((h p _).1 a (field_automorphism_of_fiber h3 m)) 3⟩⟩⟩

theorem rel_index_bound_and_finite_cover (norm_lt_one_of_trace_bounds : ring_filtration_prime_polynomial_condition) (exists_generators_and_derivations : exists_compatible_level_operators) (analytic_polynomial_of_matrix_bounds : E.graded_fraction_analytic_polynomial_bound) (prime_matrix_of_intermediate_field : uniform_good_reduction_at_prime_1) : even_theta_relations_condition_5 := fun D C g s => by
  obtain ⟨c, c0, hc⟩ := homogeneous_triple_comparison _ D.L (L.killing_det_ne_zero D.mem)
  obtain ⟨c', -, prime_matrix_of_intermediate_field⟩ := prime_matrix_of_intermediate_field D C g s
  have not_countable_image_ball := (exists_generators_and_derivations D _ s g.exi_138).1
  refine ⟨(c' + 3) * c, by positivity, fun p _ e eg l => ?_⟩
  replace l := (Nat.le_mul_of_pos_right _ c0).trans_lt l
  have h3 : 3 < p := by omega
  have gi := fun q a => mem_fiber_grid_iff (a := a) h3 wei_130 homogeneous_triple_comparison norm_lt_one_of_trace_bounds not_countable_image_ball e q
  obtain ⟨q⟩ := exists_rational_functional_and_solution p
  refine ⟨?_, fun a m => ((gi q a).1 m).1, fun a m => ⟨?_, ?_⟩, fun _ _ _ => exists_subgroup_test_function h3 e, fun q h z => ?_⟩
  · rintro _ ((rfl | rfl) | ⟨M, rfl⟩)
    · exact ⟨fiber_mem_of_subspace_divisor one_add_sqrt_le_two, fun a m => ⟨(field_automorphism_of_fiber h3 m).1, (fiber_mul_inv_and_mem h3 m).2, fun _ => mul_mem_fiber_index m⟩⟩
    · simp only [gi q]
      exact ⟨⟨fiber_mem_of_subspace_divisor one_add_sqrt_le_two, one_mem _⟩, fun a m => ⟨(field_automorphism_of_fiber h3 m.1).1, ⟨(fiber_mul_inv_and_mem h3 m.1).2, grid_mem_of_mul_mem m.2 (by
        rw [inv_mul_of_mem_fiber h3 m.1]; exact one_mem _)⟩, fun _ m' => ⟨mul_mem_fiber_index m.1 m'.1, mul_mem m.2 m'.2⟩⟩⟩
    · exact ⟨one_mem_matrix_set, fun a m => ⟨(field_automorphism_of_fiber h3 m.1).1, inv_mem_matrix_set h3 m, fun _ => mul_mem_matrix_set m⟩⟩
  · have u := (field_automorphism_of_fiber h3 m).1
    obtain ⟨d, α, k, a1, rfl, shifted_commutator_sandwich_eq_zero⟩ := m
    refine ⟨d, a1.1, u, (ideal_point_iff_norm_bounds a1.1).2 fun q => ?_, (ideal_point_iff_norm_bounds a1.1).2 fun q => ?_⟩
    · simpa only [mul_one] using (cartier_of_period_data a1).mul (weighted_homogeneous_integral_criterion shifted_commutator_sandwich_eq_zero) (by positivity) one_pos.le
    · rw [Matrix.mul_inv_rev, inv_skew_adjoint_eq a1]
      simpa only [one_mul] using (unit_condition_iff_cartier.1 (mem_third_level_of_subspace_divisor h3 shifted_commutator_sandwich_eq_zero).2.2 q).mul (cartier_of_period_data (exists_left_inverse_pullback a1)) one_pos.le (by positivity)
  · obtain ⟨d, α, a1, a2, a3⟩ := exists_extension_matrix_data h3 (prime_matrix_of_intermediate_field p e eg (by omega)) m
    exact ⟨d, _, a1, exists_left_inverse_pullback a2, by rwa [inv_eq_left_inv (matrix_transform_mul_inverse a2)]⟩
  · obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := hc _ h ((q.1.1 : ℚ_[q.1.1]) ^ (c' + 3)) (pow_ne_zero _ (Nat.cast_ne_zero.2 q.1.2.ne_zero)) z
    obtain ⟨τ, t1, rfl, t2⟩ := fiber_transform_compatibility h3 analytic_polynomial_of_matrix_bounds not_countable_image_ball u1
    exact ⟨τ, (gi q τ).2 ⟨t1, map_mem_unipotent (algebraMap _ _) u1⟩, t2, fun x i k => by
      rw [mem_subfield_of_algebraic_sequence x i k, ← _root_.zpow_natCast, ← _root_.zpow_mul, Nat.cast_mul, mul_assoc]⟩

end finite_scale_index.RankedValueSpace.B
