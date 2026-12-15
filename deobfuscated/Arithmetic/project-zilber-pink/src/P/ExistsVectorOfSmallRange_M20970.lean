import P.DotProductSingletonWords_M25802
import P.ValuationCoverOfFiniteFamily_M26673
import P.GraphCoordinatesNormLe_M44147

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.N
open Matrix finite_scale_index PeriodDomainRepresentation
variable {g r : ℕ} {B : PeriodDomainRepresentation g}

theorem exists_vector_of_small_range (a : EmbeddingWeightHypotheses) (b : LieHeightHypotheses) (P : matrix_transformation_group B.E.n) {c : ℝ} (hc : 0 < c) : ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ (N : ℕ) (l : B.L r) p, 1 ≤ N →
    is_admissible_matrix.period_matrix_bound_3 c p.1 → B.E.CompatibleValuationFamily P c (B.image_kernel_factorizations p) → SmallRangeSequence l p → PolynomialExpressionBound l N → ∃ v, ModularDivisibilityData l (C * N ^ (e + 2)) v := by
  obtain ⟨e, ms⟩ := a.l.admissible_submodule_condition g r c hc
  obtain ⟨C, separating_coordinates_smul⟩ := b.exists_quadratic_lattice_bound B.E P c hc
  have c1 : (1 : ℝ) ≤ 3 ^ e := one_le_pow₀ (by norm_num)
  refine ⟨3 ^ e + |C|, e, le_add_of_le_of_nonneg c1 (abs_nonneg C), fun N l p n1 h1 h2 h3 ⟨h4, N', h5, abv_100⟩ => ?_⟩
  obtain ⟨H, L, evr_100, blm_100, def_100⟩ := ms _ _ N h1 h3.1 h4
  obtain ⟨v, v1, v2⟩ := separating_coordinates_smul _ _ N' h2 (finite_family_element.small_range_sequence_spec h3.2) abv_100
  have power_growth_estimate_of_le_pow : (1 : ℝ) ≤ N := Nat.one_le_cast.2 n1
  have y : ∀ z : ℤ, |z| ≤ (N + 2) ^ e → |(z : ℝ)| ≤ (3 ^ e + |C|) * N ^ (e + 2) := fun z h =>
    le_trans (by exact_mod_cast h) (((pow_le_pow_left₀ (by positivity) (show (N : ℝ) + 2 ≤ 3 * N by linarith) e).trans_eq
      (mul_pow _ _ _)).trans (mul_le_mul (le_add_of_nonneg_right (abs_nonneg C)) (pow_le_pow_right₀ power_growth_estimate_of_le_pow le_self_add)
        (by positivity) (by positivity)))
  exact ⟨Sum.elim (fun x => H x.1 x.2.1 x.2.2) fun x => v x.1 x.2, Sum.rec (fun x => y _ (evr_100 _ _ _).1) fun x => (v1 _ _).trans
    (mul_le_mul ((le_abs_self C).trans (le_add_of_nonneg_left (by positivity))) ((pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.2 h5) 2).trans (pow_le_pow_right₀ power_growth_estimate_of_le_pow le_add_self)) (by positivity) (by positivity)),
    (congrArg (Submodule.span ℂ <| Set.range ·) (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans blm_100.symm,
    ⟨L, fun k i j => y _ (evr_100 k i j).2, def_100⟩, N', abv_100.1, v2⟩

theorem polynomial_identity_of_analytic_hypothesis (a : EmbeddingWeightHypotheses) (b : LieHeightHypotheses) (l1 : analytic_regularity_hypothesis_3) (exists_square_decomposition_of_quartic : analytic_hypothesis_2) : analytic_coordinate_hypothesis := fun g r B M δ κ β _ _ θ 𝒯 P 𝔠 c ε hM h3 hθ hc hε => by
  obtain ⟨C₁, e, c1, hd⟩ := exists_vector_of_small_range (r := r) a b P hc
  obtain ⟨n, _, 𝔊, g1, g2⟩ := valuation_cover_of_finite_family (g := g) (r := r) a.G.exists_chart_for_parameter_fiber a.G.analytic_comp_along_curve hM hc
  obtain ⟨n', _, h_arg_13473, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := exists_cover_by_direct_decompositions b.aut b.mem_of_iterate_smul_relation hM b.slice b.norm_sq_mul_pow_le_sum_of_squares b.analytic_exp_bound h3 hθ 𝔠
  obtain ⟨m, hm⟩ : ∃ m, ∀ U (T : SiegelGeometry.WittCoordinateLift (g + r)), is_admissible_matrix.finite_evaluation_comparison U T < m ∧ is_admissible_matrix.matrix_comparison_of_valuative_condition U T < m := ⟨_ + _ + 1, fun U T =>
    ⟨Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_self_add), Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_add_self)⟩⟩
  obtain ⟨C, hC⟩ := prime_transform_condition.exists_ring_model_of_galois_rat_func (fun i : (n × n') × Fin m × Fin m => lie_102 (β := β) (δ := δ) a b (polynomial_matrix_induction_step b.aut b.mem_of_iterate_smul_relation (g1 i.1.1) (lift_compatibility_of_intertwining i.1.2) hc)
    hc (show 0 < ε / (e + 2 : ℕ) by positivity) (i.2.1, i.2.2)) (h_arg_13473 := {q | CompatibleValuationFamily P 𝔠 c q.1}) fun q h =>
      let ⟨i, u⟩ := g2 _ h.1
      let ⟨j, w⟩ := level_subgroup_of_matrix_and_polynomial _ h.2.1
      ⟨((i, j), ⟨_, (hm _ _).1⟩, ⟨_, (hm _ _).2⟩), ⟨u, w, h.1⟩, rfl⟩
  refine ⟨C * C₁ ^ (ε / (e + 2 : ℕ)), fun N F l f n1 hf hF hcard => ?_⟩
  obtain ⟨_, hp, p', hp', Y, v, q, x, d, r1, r2, add_le_mul_add_div, rfl, mul_pow_add_sq_le, polynomial_comparison, diff_integral_of_matrix_bounds, differential_comparison⟩ := hC ⟨f, hf⟩ (C₁ * N ^ (e + 2)) F l
    (one_le_mul_of_one_le_of_one_le c1 (one_le_pow₀ (Nat.one_le_cast.2 n1))) (fun p m =>
      let ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := hF p m
      ⟨u1, u4, u1.1, mem_subfield_of_algebraic_sequence, hd N _ p n1 u1.1 u1.2.2 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero⟩) (by
      rwa [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg,
        mul_div_cancel₀ _ (by positivity), ← mul_assoc])
  obtain ⟨t1, t2⟩ := analytic_germ_growth_estimate a b l1 exists_square_decomposition_of_quartic r1 r2 add_le_mul_add_div mul_pow_add_sq_le polynomial_comparison diff_integral_of_matrix_bounds fun t m => (differential_comparison t m).2
  exact ⟨_, hp, p', hp', ((((l1 g r B).2 _ _).1 (hF p' hp').2.1).2 _).2 (((((l1 g r B).2 _ _).1 r2).2 _).1 t1), x, add_le_mul_add_div, rfl,
    fun t m => (differential_comparison t m).1, t2⟩

end ArithmeticMatrix.N
