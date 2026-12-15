import P.ExistsRescaledParameterBounds_M69084

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.W.DifferentialMeasure_1
open MvPolynomial MeasureTheory ValuedFieldIntegration
open SiegelGeometry.F (Alg_100)

variable {e : ℕ} {R : Type} [CommRing R]
def dehomogenize_ne_zero_of_is_homogeneous : MvPolynomial (Fin (e + 1)) R →ₐ[R] MvPolynomial (Fin e) R := aeval (Fin.cons 1 X)
theorem dehomogenize_monomial (ν : Fin (e + 1) →₀ ℕ) (c : R) : dehomogenize_ne_zero_of_is_homogeneous (monomial ν c) = monomial ν.tail c := by
  rw [dehomogenize_ne_zero_of_is_homogeneous, aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_succ, monomial_eq, Finsupp.prod_pow]
  simp [Finsupp.tail_apply]
theorem eval_dehomogenize_2 (φ : R →+* ℂ) (x : Fin e → ℂ) (p : MvPolynomial (Fin (e + 1)) R) :
    eval₂Hom φ x (dehomogenize_ne_zero_of_is_homogeneous p) = eval₂Hom φ (Fin.cons 1 x) p := by
  refine DFunLike.congr_fun (ringHom_ext (f := (eval₂Hom φ x).comp dehomogenize_ne_zero_of_is_homogeneous.toRingHom) (fun c => ?_) fun i => ?_) p
  · simp [dehomogenize_ne_zero_of_is_homogeneous]
  · cases i using Fin.cases <;> simp [dehomogenize_ne_zero_of_is_homogeneous]
theorem wt {p : MvPolynomial (Fin (e + 1)) R} {d : ℕ} (h : p.IsHomogeneous d) {ν : Fin (e + 1) →₀ ℕ} (hν : ν ∈ p.support) :
    ν 0 + ∑ i, ν.tail i = d := by
  simpa [Finsupp.weight_eq_sum, Fin.sum_univ_succ, Finsupp.tail_apply] using h (mem_support_iff.1 hν)
theorem total_degree_dehomogenize_le {p : MvPolynomial (Fin (e + 1)) R} {d : ℕ} (h : p.IsHomogeneous d) : (dehomogenize_ne_zero_of_is_homogeneous p).totalDegree ≤ d := by
  rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun ν hν => ?_
  rw [dehomogenize_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, ← wt h hν]
  exact Nat.le_add_left _ _
theorem coeff_dehomogenize_of_mem_support {p : MvPolynomial (Fin (e + 1)) R} {d : ℕ} (h : p.IsHomogeneous d) {μ : Fin (e + 1) →₀ ℕ} (hμ : μ ∈ p.support) :
    (dehomogenize_ne_zero_of_is_homogeneous p).coeff μ.tail = p.coeff μ := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
  rw [Finset.sum_eq_single_of_mem μ hμ fun ν hν eva_108 => ?_, dehomogenize_monomial, coeff_monomial, if_pos rfl]
  rw [dehomogenize_monomial, coeff_monomial, if_neg fun ht => eva_108 ?_]
  have h1 := wt h hν
  have h2 := wt h hμ
  rw [ht] at h1
  rw [← Finsupp.cons_tail ν, ← Finsupp.cons_tail μ, ht, show ν 0 = μ 0 by omega]

theorem derivation_height_gap_bound {p : MvPolynomial (Fin (e + 1)) ℂ} {d : ℕ} (h : p.IsHomogeneous d) {M : ℝ}
    (hM : ∀ x : Fin e → ℂ, ‖x‖ ≤ 1 → ‖eval (Fin.cons 1 x) p‖ ≤ M) (x : Fin (e + 1) → ℂ) : ‖eval x p‖ ≤ M * ‖x‖ ^ d := by
  have sc : ∀ (z : ℂ) (y : Fin e → ℂ), ‖y‖ ≤ 1 → ‖eval (fun i => z * (Fin.cons 1 y : Fin (e + 1) → ℂ) i) p‖ ≤ M * ‖z‖ ^ d := by
    intro z y hy
    rw [show eval _ p = z ^ d * eval _ p from IntegralCoordinates_3.eval_two_scale_of_homogeneous (RingHom.id ℂ) h z _, norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM y hy) (by positivity)
  by_cases x0 : x = 0
  · have := sc 0 0 (by simp)
    simp only [zero_mul, norm_zero] at this
    rw [x0, norm_zero]
    exact this
  have tendsto_inv_pow_at_top_zero : 0 < ‖x‖ := norm_pos_iff.2 x0
  have := Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => eval (Fin.cons z (Fin.tail x)) p)
    (Metric.isBounded_ball (x := 0) (r := ‖x‖)) (Differentiable.diffContOnCl (by
      simp only [eval_eq_eval_mv_eval']; exact Polynomial.differentiable _)) (C := M * ‖x‖ ^ d) (z := x 0) (fun z hz => by
      rw [frontier_ball _ tendsto_inv_pow_at_top_zero.ne', mem_sphere_zero_iff_norm] at hz
      have z0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ tendsto_inv_pow_at_top_zero)
      have h1 := sc z (fun i => x i.succ / z) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
        rw [norm_div, hz, div_le_one tendsto_inv_pow_at_top_zero]; exact norm_le_pi_norm x _)
      rw [hz] at h1
      refine le_of_eq_of_le (congrArg (fun y => ‖eval y p‖) (funext fun i => ?_)) h1
      cases i using Fin.cases <;> simp [Fin.tail, mul_div_cancel₀, z0])
    (by rw [closure_ball _ tendsto_inv_pow_at_top_zero.ne', mem_closedBall_zero_iff]; exact norm_le_pi_norm x 0)
  simpa using this

theorem uniform_bound_of_projective_generators {τ ρ K : ℝ} (tendsto_inv_pow_at_top_zero : 0 ≤ ρ) (h : ∀ N : ℕ, τ ^ N ≤ K * ρ ^ N) : τ ≤ ρ := by
  rcases tendsto_inv_pow_at_top_zero.eq_or_lt with rfl | tendsto_inv_pow_at_top_zero
  · simpa using h 1
  by_contra hn
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt K ((one_lt_div tendsto_inv_pow_at_top_zero).2 (not_le.1 hn))
  rw [div_pow, lt_div_iff₀ (pow_pos tendsto_inv_pow_at_top_zero N)] at hN
  exact absurd (h N) (not_le.2 hN)

theorem differential_family_estimate (aut : SiegelGeometry.F.zilber_pink_height_bound_13) (sum_mul_vec_smul : polynomial_bound_off_small_set_transfer) (tb : valued_field_descent) : polynomial_differentiation_condition_1.intermediate_field_valuation_condition_19 := by
  intro e
  obtain ⟨c, hc⟩ := sum_mul_vec_smul e
  refine ⟨|c|, fun t k B a ht hi hO hM => ?_⟩
  have ht' : AlgebraicIndependent Alg_100 t := ht.algebraicClosure
  obtain ⟨n, P, hP⟩ := exists_polynomial_family aut t ht' k a hi
  have := differential_coefficient_eval
  have := scaled_observable_family (Fin e) Alg_100
  obtain ⟨m1, -, dot_product_singleton_words, -, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := hP 1
  have ev : ∀ (σ : ℂ →+* ℂ) x τ, ((P 1).map (map Alg_100.subtype)).eval₂ (eval₂Hom σ x) τ =
      (P 1).eval₂ (eval₂Hom (σ.comp Alg_100.subtype) x) τ := fun σ x τ => by
    rw [Polynomial.eval₂_map]
    exact congrArg (fun f => (P 1).eval₂ f τ) (RingHom.ext fun p => eval₂_map _ _ _ p)
  refine ⟨(P 1).map (map Alg_100.subtype), m1.map _, fun m => ?_, fun _ _ => (ev (RingHom.id ℂ) _ _).trans (by simpa using ad_cube_apply_eq_ad_apply),
    fun σ x τ hτ => ?_⟩
  · rw [Polynomial.coeff_map, m1.natDegree_map]
    refine ⟨by simpa using (dot_product_singleton_words m).map Alg_100.subtype, fun μ => ?_⟩
    rw [coeff_map]
    by_cases hμ : μ ∈ ((P 1).coeff m).support
    swap
    · rw [notMem_support_iff.1 hμ, map_zero]; exact isIntegral_zero
    refine exists_bounded_specializations t ht' _ fun O hG => ?_
    have h1 := (IsAlgClosed.splits ((P 1).map (eval₂Hom Alg_100.subtype (Fin.cons 1 t)))).mem_lift_of_roots_mem_range (m1.map _)
      O.subtype fun z hz => by
        obtain ⟨ψ, p1, p2, projection_eq_of_bracket_eq_zero⟩ := number_field_polynomial_data_2 z ((Polynomial.eval_map _ _).symm.trans (Polynomial.isRoot_of_mem_roots hz))
        exact ⟨⟨ψ a, hO _ (valuation_comparison_comap_1 hG ψ p1 p2)⟩, (pow_one _).symm.trans projection_eq_of_bracket_eq_zero⟩
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 h1 m
    rw [Polynomial.coeff_map, ← eval_dehomogenize_2] at hy
    have h2 := (hG (map Alg_100.subtype (dehomogenize_ne_zero_of_is_homogeneous ((P 1).coeff m))) (fun ν => by rw [coeff_map]; exact (_ : Alg_100).2) 1).1
      (by rw [one_mul, eval_map]; exact (show _ = eval₂ _ _ _ from hy) ▸ y.2) μ.tail
    rwa [one_mul, coeff_map, coeff_dehomogenize_of_mem_support (dot_product_singleton_words m) hμ] at h2
  obtain ⟨S, s1, s2⟩ := hM σ
  rw [ev] at hτ
  set σ' := σ.toRingHom.comp Alg_100.subtype with hσ
  have mul_vec_eq_zero_of_det_ne_zero : 2 * volume (S ∪ {x : Fin e → ℂ | ‖x‖ ≤ 1 ∧ ¬Function.Injective (eval₂Hom σ' x)}) ≤ 1 :=
    le_trans (mul_le_mul' le_rfl ((measure_union_le _ _).trans (by rw [null tb σ', add_zero]))) (by simpa using s1)
  refine uniform_bound_of_projective_generators (K := (n + 1) * n) (by positivity) fun N => ?_
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, -, mixed_sum_le_cube⟩ := hP N
  have h1 := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ eight_mul_sq_le_add_three_cube hτ
  rw [← Polynomial.eval_map, Polynomial.map_expand, Polynomial.expand_eval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
    Finset.sum_range_succ, n1.coeff_natDegree, map_one, one_mul, add_comm] at h1
  have triple_mul_le_cube : ((P N).natDegree : ℝ) ≤ n := by exact_mod_cast power_growth_estimate_of_le_pow
  rw [← norm_pow, mul_assoc]
  refine (IntegralCoordinates_3.coordinate_derivative_of_simple_root _ id _ _ (n * (Real.exp (B + |c| * k) * ‖x‖ ^ k) ^ N) _ (by positivity) (fun m hm => Finset.mem_range.1 hm)
    (fun m hm => ?_) h1).trans (by rw [Finset.card_range]; gcongr)
  have h2 := hc (map σ' (dehomogenize_ne_zero_of_is_homogeneous ((P N).coeff m))) _ ((Real.exp B ^ N) ^ ((P N).natDegree - m) * (P N).natDegree.choose m) mul_vec_eq_zero_of_det_ne_zero
    fun y mixed_anticommutator_eq_scaled_delta y2 => by
      obtain ⟨φ, hφ⟩ := exists_ring_hom_extension_of_integral_2 aut (eval₂Hom Alg_100.subtype t) (eval₂Hom σ' y) ht' (by_contra fun h => y2 (Or.inr ⟨mixed_anticommutator_eq_scaled_delta, h⟩))
      rw [eval_map, ← coe_eval₂Hom, eval_dehomogenize_2, ← Polynomial.coeff_map]
      refine Polynomial.coeff_le_of_roots_le m n1 (IsAlgClosed.splits _) fun z hz => ?_
      obtain ⟨z, rfl⟩ := φ.surjective z
      obtain ⟨ψ, p1, p2, projection_eq_of_bracket_eq_zero⟩ := mixed_sum_le_cube z (φ.injective (by
        rw [map_zero, ← (Polynomial.isRoot_of_mem_roots hz).eq_zero, Polynomial.eval_map]
        refine (Polynomial.hom_eval₂ _ _ φ.toRingHom _).trans (congrArg (fun f => (P N).eval₂ f _) (RingHom.ext fun p => ?_))
        rw [RingHom.comp_apply, ← eval_dehomogenize_2, ← eval_dehomogenize_2]
        exact hφ _))
      have transpose_mul_form_eq_form_mul : (ψ.trans φ) ∘ t = y := funext fun i => by simpa [p2] using hφ (X i)
      rw [← projection_eq_of_bracket_eq_zero, map_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (s2 (ψ.trans φ) (fun c hc => by simpa [p1 c hc, hσ] using hφ (C ⟨c, hc⟩))
        (transpose_mul_form_eq_form_mul ▸ mixed_anticommutator_eq_scaled_delta) (transpose_mul_form_eq_form_mul ▸ fun h => y2 (Or.inl h))) N
  have h3 := derivation_height_gap_bound ((polynomial_bound_by_sixth_power m).map σ') (fun y hy => by
    have := h2 y hy
    rwa [eval_map, ← coe_eval₂Hom, eval_dehomogenize_2, coe_eval₂Hom, ← eval_map] at this) x
  rw [eval_map] at h3
  refine h3.trans ?_
  have h4 : ((map σ' (dehomogenize_ne_zero_of_is_homogeneous ((P N).coeff m))).totalDegree : ℝ) ≤ (((P N).natDegree - m) * (k * N) : ℕ) :=
    Nat.cast_le.2 ((Finset.sup_mono (support_map_subset _ _)).trans (total_degree_dehomogenize_le (polynomial_bound_by_sixth_power m)))
  have h5 : (((P N).natDegree.choose m : ℕ) : ℝ) ≤ n ^ ((P N).natDegree - m) := by
    rw [← Nat.choose_symm (Finset.mem_range.1 hm).le]
    exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left power_growth_estimate_of_le_pow _)
  have abv_100 := Real.exp_le_exp.2 (mul_le_mul (le_abs_self c) h4 (Nat.cast_nonneg _) (abs_nonneg c))
  rw [id]
  generalize (P N).natDegree - m = d at h5 abv_100 ⊢
  rw [mul_comm |c| (_ : ℕ), Real.exp_nat_mul] at abv_100
  calc _ ≤ Real.exp |c| ^ (d * (k * N)) * ((Real.exp B ^ N) ^ d * n ^ d) * ‖x‖ ^ (d * (k * N)) := by gcongr
    _ = _ := by rw [Real.exp_add, mul_comm |c|, Real.exp_nat_mul]; ring

end finite_scale_index.W.DifferentialMeasure_1
