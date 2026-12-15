import P.ContDiffAtSmulFderivApply_M33808
import P.ExistsUniformValuationBoundOfIsAlgebra_M23767

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.K
open Matrix MvPolynomial W W.IntegralPolynomials_2 A Filter Topology
open SiegelGeometry (HomogeneousEliminationData)

theorem det_ne_zero_iff_trivial_kernel {e : ℕ} (x : Fin (e + 1) → ℂ) (l : Fin (e + 1) → Fin e → ℂ) :
    det_scaled_evaluations_eq_smul x l ≠ 0 ↔ ∀ (a : ℂ) (ξ : Fin e → ℂ), (∀ j, x j * a + ∑ i, l j i * ξ i = 0) → a = 0 ∧ ξ = 0 := by
  rw [det_scaled_evaluations_eq_smul, Ne, ← exists_mulVec_eq_zero_iff]
  refine ⟨fun h a ξ h0 => by_contra fun hn => h ⟨Fin.cons a ξ, fun e => hn ⟨congrFun e 0, funext fun i => congrFun e i.succ⟩,
    funext fun j => (Fin.sum_univ_succ _).trans (h0 j)⟩, fun h ⟨v, v0, wed_100⟩ => v0 (funext fun i => ?_)⟩
  have := h (v 0) (Fin.tail v) fun j => (Fin.sum_univ_succ _).symm.trans (congrFun wed_100 j)
  cases i using Fin.cases
  exacts [this.1, congrFun this.2 _]

variable {D : IsHypersurfacePresentation} {M w r Δ : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {y : complex_coordinate_condition D.n ℝ} {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ}
  {cd : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D) → ℂ} {σ : Type} {wt : σ → ℕ} {u : complex_coordinate_condition D.n ℝ → σ → ℂ} {ι : Fin r → σ}
theorem ne_zero_of_order_eq_one (E : TaggedMatrixPreservation D M w z Δ) (hy : y ∈ D.X) : z y ≠ 0 := by
  obtain ⟨a, h, -⟩ := E.exists_nilpotent_stabilizer y hy
  exact fun e => h (by rw [e, dotProduct_zero])
theorem finrank_adjoin_le_card_of_galois_labels (E : TaggedMatrixPreservation D M w z Δ) {M' k : ℕ} (M0 : 0 < M') (com_109 : 0 < k) (h : ∀ o, D.OrthogonalTripotentDecomposition M' (k * wt o) (u · o)) {Δ' : ℕ}
    (hΔ : Δ * M' ^ D.n ^ 2 * k ^ differential_anticommutes_with_action D ≤ Δ') : PolynomialGrowthFiltration D.X wt u (differential_anticommutes_with_action D) Δ' := by
  refine fun j n P a b => (E.dim M' _ n _ M0 (fun i => homogeneous_eval_tripotent_decomposition h (a i)) b).trans (le_trans ?_ (Nat.mul_le_mul_right _ hΔ))
  rw [mul_assoc _ (k ^ _), ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [mul_add]; omega) _)
variable (M z) in
def coordinate_function_condition_2 (j : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ) : Prop :=
  ∀ ε > 0, ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X \ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) K, ‖f y‖ ≤ ε * ‖z y‖ ^ j
variable (M w z wt u ι) in
structure OrthogonalMatrixSplitting : Prop where
  exists_valuation_comparison_family : ∀ o, D.OrthogonalTripotentDecomposition M (w * wt o) (u · o)
  one : ∀ i, wt (ι i) = 1
  eq : ∀ y i, u y (ι i) = z y i
variable (c : ConvexCoordinateChart D β cd)
include c
theorem ConvexCoordinateChart.prime_quotient_substitution_relations {k : ℕ} (h : ∀ o, D.OrthogonalTripotentDecomposition M (k * wt o) (u · o)) : IsDomain (BoundedProductRing D.X wt u) := by
  exact bounded_product_ring_is_domain (fun j j' P P' a b e => c.det_pow_mul_prod_det_eq (homogeneous_eval_tripotent_decomposition h a).1.1 (homogeneous_eval_tripotent_decomposition h b).1.1 fun y hy => (map_mul _ _ _).symm.trans (e y hy))
    ⟨_, analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients⟩
theorem ConvexCoordinateChart.differentiable_germ_auxiliary_polynomial {s : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D + 1) → ℂ} (h : ∀ j, D.DifferentiablePointGerm (s · j)) : D.DifferentiablePointGerm (exists_auxiliary_polynomial_degree_bound D β s) := by
  have : exists_auxiliary_polynomial_degree_bound D β s = ∑ τ : Equiv.Perm (Fin (differential_anticommutes_with_action D + 1)), ((Equiv.Perm.sign τ : ℤ) : _ → ℂ) *
      ∏ i, (Fin.cons (s · (τ i)) fun a => deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (s · (τ i)) : Fin (differential_anticommutes_with_action D + 1) → _ → ℂ) i := funext fun y => by
    rw [exists_auxiliary_polynomial_degree_bound, det_apply', Finset.sum_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Pi.mul_apply, Finset.prod_apply]
    refine congrArg₂ _ rfl (Finset.prod_congr rfl fun i _ => ?_)
    cases i using Fin.cases <;> rfl
  rw [this]
  refine (period_comparison_family D).sum_mem fun τ _ => (period_comparison_family D).mul_mem (intCast_mem _ _) ((period_comparison_family D).prod_mem fun i _ => ?_)
  cases i using Fin.cases
  exacts [h _, c.differentiable_germ_directional_derivative (h _) _]
theorem ConvexCoordinateChart.algebraic_independent_of_adjoin_eq_top {s : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D + 1) → ℂ} (h : ∀ j, D.DifferentiablePointGerm (s · j)) (hy : y ∈ D.X) (h0 : exists_auxiliary_polynomial_degree_bound D β s y ≠ 0) : compatible_level_coordinates D.X s := by
  intro n
  induction n with
  | zero =>
    intro P hP e
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP.totalDegree_le)] at e ⊢
    rw [← eval_C (f := s y) (P.coeff 0), e y hy, map_zero]
  | succ n ih =>
    intro P hP e
    have h1 : ∀ j, pderiv j P = 0 := fun j => ih _ hP.pderiv ((c.det_pow_mul_prod_det_eq (c.differentiable_germ_auxiliary_polynomial h) (differentiable_germ_eval (RingHom.id ℂ) h _) fun x hx => by
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun hw => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hw
        (v := fun j => eval (s x) (pderiv j P)) (funext fun a => ?_)) j)
      cases a using Fin.cases with
      | zero => simpa [vecMul, dotProduct, e x hx, mul_comm] using congrArg (eval (s x)) hP.sum_X_mul_pderiv
      | succ a => exact (c.directional_derivative_eval_eq_sum h P hx a).symm.trans ((c.directional_derivative_congr e hx a).trans (deriv_const _ _))).resolve_left
        fun e => h0 (e y hy))
    have h2 := hP.sum_X_mul_pderiv
    simp only [h1, mul_zero, Finset.sum_const_zero] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left n.succ_ne_zero
theorem ConvexCoordinateChart.derivative_coordinates_apply {κ : Type} [Fintype κ] {s : complex_coordinate_condition D.n ℝ → κ → ℂ} (h : ∀ j, D.DifferentiablePointGerm (s · j)) (hy : y ∈ D.X) (ξ : Fin (differential_anticommutes_with_action D) → ℂ) (j : κ) :
    fderiv ℂ (fun v => s (field_range_le_of_ratios_generate D β v)) (cd y) ξ j = ∑ i, deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) (s · j) y * ξ i := by
  rw [show fderiv ℂ (fun v => s (field_range_le_of_ratios_generate D β v)) (cd y) = _ from
    fderiv_pi fun j => (c.ana_103 (h j) _ (c.inv y hy).1).differentiableAt, ContinuousLinearMap.pi_apply]
  conv_lhs => rw [pi_eq_sum_univ' ξ, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, c.fderiv_block_component (h j) hy, smul_eq_mul, mul_comm]
theorem ConvexCoordinateChart.low (E : TaggedMatrixPreservation D M w z Δ) {K : Set _} (hK : K ⊆ D.X) (dot_product_ad_eq : IsCompact K) : ∃ δ > 0, ∀ k ∈ K, δ ≤ ‖z k‖ := by
  exact dot_product_ad_eq.exists_forall_le' (((continuousOn_pi.2 fun i => c.continuous_at_gram_of_coordinates (E.exists_valuation_comparison_family i).1.1).mono hK).norm) fun k hk =>
    norm_pos_iff.2 (ne_zero_of_order_eq_one E (hK hk))
theorem ConvexCoordinateChart.tagged_matrix_power_bound (E : TaggedMatrixPreservation D M w z Δ) (A : Fin (differential_anticommutes_with_action D + 1) → Fin r → ℂ) (lam : ℂ) :
    coordinate_function_condition_2 M z (w * (differential_anticommutes_with_action D + 1) + 1) fun y => lam * exists_auxiliary_polynomial_degree_bound D β (fun x j => ∑ i, A j i * z x i) y ^ w := by
  intro ε ε0
  let C := ∑ J : Fin (differential_anticommutes_with_action D + 1) → Fin r, ‖∏ j, A j (J j)‖
  have C0 : 0 < ‖lam‖ * C ^ w + 1 := by positivity
  choose K shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection using fun J => E.homogeneous_dehomogenization_bound β J _ (div_pos ε0 C0) c.bs
  refine ⟨⋃ J, K J, Set.iUnion_subset shifted_commutator_sandwich_eq_zero, isCompact_iUnion mul_106, fun y hy => ?_⟩
  obtain ⟨J₀, -⟩ := E.scalar_eq_zero_of_tangent_relation β c.bs y hy.1
  obtain ⟨J, -, blo_104⟩ := Finset.exists_max_image Finset.univ (fun J => ‖exists_auxiliary_polynomial_degree_bound D β (fun x => z x ∘ J) y‖) ⟨J₀, Finset.mem_univ _⟩
  have h1 := ad_mul_vec_eq_inclusion_mul_ad_mul_projection J y ⟨hy.1, fun ⟨γ, a, x, b, e⟩ => hy.2 ⟨γ, a, x, Set.mem_iUnion.2 ⟨J, b⟩, e⟩⟩
  have h2 : ‖exists_auxiliary_polynomial_degree_bound D β (fun x j => ∑ i, A j i * z x i) y‖ ≤ C * ‖exists_auxiliary_polynomial_degree_bound D β (fun x => z x ∘ J) y‖ := by
    rw [c.expand_product_linear_forms (fun i => (E.exists_valuation_comparison_family i).1.1) A hy.1, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun I hI => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (blo_104 I hI) (norm_nonneg _)))
  rw [norm_mul, norm_pow]
  calc _ ≤ ‖lam‖ * (C ^ w * (ε / (‖lam‖ * C ^ w + 1) * ‖z y‖ ^ (w * (differential_anticommutes_with_action D + 1) + 1))) := by
        gcongr
        exact (pow_le_pow_left₀ (norm_nonneg _) h2 w).trans (by rw [mul_pow]; gcongr)
    _ ≤ (‖lam‖ * C ^ w + 1) * (ε / (‖lam‖ * C ^ w + 1) * ‖z y‖ ^ (w * (differential_anticommutes_with_action D + 1) + 1)) := by
        rw [← mul_assoc]; gcongr; linarith
    _ = _ := by field_simp

omit c in
theorem exists_homogeneous_tripotent_polynomial (S : OrthogonalMatrixSplitting M w z wt u ι) {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (b : SiegelGeometry.F.ProjectiveImageCriterion D.X θ 𝒯)
    {k : ℕ} (hk : ∀ j f, D.OrthogonalTripotentDecomposition M ((k + 1) * j) f → ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P)
    {x : σ ⊕ κ → ℂ} (hx : x ∈ hypersurface_coefficient_family D.X (Sum.elim (fun o => w * wt o) fun _ => k + 1) fun y => Sum.elim (u y) (θ y)) {i : Fin r}
    (h1 : x (.inl (ι i)) ≠ 0) (h2 : x ∘ .inr ≠ 0) (h3 : ∃ T ∈ 𝒯, ∏ i ∈ T, x (.inr i) ≠ 0) : x ∘ .inl ∈ PeriodGrowthBounds D.X wt u := by
  obtain ⟨τ, hτ, a, -, ha⟩ := b.image (x ∘ .inr) h2 h3 fun j P hP h0 => by
    rw [← eval_rename]
    refine hx _ ?_
    rintro _ ⟨y, hy, l, rfl⟩
    rw [eval_rename]
    exact (IntegralCoordinates_3.eval_two_scale_of_homogeneous (RingHom.id ℂ) hP (l ^ (k + 1)) (θ y)).trans (mul_eq_zero_of_right _ (h0 y hy))
  have h4 : ∀ o, x (.inl o) * x (.inl (ι i)) ^ (wt o * k) = a ^ (w * wt o) * (u τ o * z τ i ^ (wt o * k)) := fun o => by
    obtain ⟨P, hP, h0⟩ := hk (w * wt o) _ (by
      convert tripotent_decomposition_mul (S.exists_valuation_comparison_family o) (orthogonal_decomposition_pow (S.exists_valuation_comparison_family (ι i)) (wt o * k)) using 1
      rw [S.one]; ring)
    have := hx (X (.inl o) * X (.inl (ι i)) ^ (wt o * k) - rename .inr P) (by
      rintro _ ⟨y, hy, l, rfl⟩
      rw [map_sub, eval_rename]
      refine sub_eq_zero.2 (Eq.trans ?_ ((IntegralCoordinates_3.eval_two_scale_of_homogeneous (RingHom.id ℂ) hP (l ^ (k + 1)) (θ y)).trans (congrArg _ (h0 y hy).symm)).symm)
      simp only [map_mul, map_pow, eval_X, Sum.elim_inl, S.one]
      ring)
    rw [map_sub, eval_rename, ha, show eval (a • θ τ) P = _ * eval _ P from IntegralCoordinates_3.eval_two_scale_of_homogeneous (RingHom.id ℂ) hP a (θ τ), ← h0 τ hτ,
      sub_eq_zero, S.eq] at this
    simpa using this
  have h5 := h4 (ι i)
  rw [S.one, S.eq, one_mul, mul_one, ← pow_succ', ← pow_succ'] at h5
  have z0 : z τ i ≠ 0 := fun e => pow_ne_zero _ h1 (by rw [h5, e]; simp)
  refine ⟨τ, hτ, x (.inl (ι i)) / z τ i, funext fun o => mul_right_cancel₀ (pow_ne_zero (wt o * k) h1) ((h4 o).trans ?_)⟩
  rw [pow_mul a, (eq_div_iff (pow_ne_zero _ z0)).2 h5.symm]
  simp only [div_pow]
  field_simp
  ring
omit c in
theorem integral_of_weighted_coordinates (E : TaggedMatrixPreservation D M w z Δ) (S : OrthogonalMatrixSplitting M w z wt u ι) {κ : Type} {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {k : ℕ} (h_loc_2231 : ∀ i, D.OrthogonalTripotentDecomposition M (k * 1) (θ · i))
    {v : σ → ℂ} (wed_100 : v ∈ hypersurface_coefficient_family D.X wt u) : ∃ v' ∈ hypersurface_coefficient_family D.X (Sum.elim (fun o => w * wt o) fun _ => k) fun y => Sum.elim (u y) (θ y),
      ∀ o, eval v' (X (.inl o)) = v o := by
  have wei_121 := E.pos.2.2.2.1
  have := up (Y := D.X) (w := Sum.elim (fun o => w * wt o) fun _ : κ => k) (u := fun y => Sum.elim (u y) (θ y))
    fun o : σ => (X (Sum.inl o) : MvPolynomial (σ ⊕ κ) ℂ)
  refine this (fun T hT hs => gen T fun o => ?_) v fun F hF => wed_100 F ?_
  · cases o with
    | inl o => exact hs o
    | inr i =>
      refine closure_inverse_power_eq hT wei_121 ?_
      rw [← map_pow (bilinear_indexed_matrix D.X _ _)]
      refine weighted_homogeneous_integral_criterion (a := w) (k := k) (g := fun i : Fin r => (X (Sum.inl (ι i)) : MvPolynomial (σ ⊕ κ) ℂ)) (fun i => ?_) ?_ ?_ hT
        fun i => hs (ι i)
      · have := isWeightedHomogeneous_X ℂ (Sum.elim (fun o => w * wt o) fun _ : κ => k) (.inl (ι i))
        rwa [Sum.elim_inl, S.one, mul_one] at this
      · have := (isWeightedHomogeneous_X ℂ (Sum.elim (fun o => w * wt o) fun _ : κ => k) (.inr i)).pow w
        rwa [Sum.elim_inr, smul_eq_mul] at this
      · have := orthogonal_decomposition_pow (h_loc_2231 i) w
        rw [mul_one] at this
        simp only [map_pow, eval_X, Sum.elim_inl, Sum.elim_inr, S.eq]
        exact E.int M k _ E.pos.2.1 this
  · rintro _ ⟨y, hy, l, rfl⟩
    obtain ⟨l, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l wei_121
    have := cayley_transform_eq_iff.1 hF _ ⟨y, hy, l, rfl⟩
    rw [ev_aeval] at this
    simpa only [eval_X, Sum.elim_inl, pow_mul] using this
theorem ConvexCoordinateChart.prime_degree_bounds_map_cast_int_matrix [Fintype σ] (bs : absolute_value_hypothesis) (exi_145 : field_range_continuous_differential_condition) (E : TaggedMatrixPreservation D M w z Δ) (S : OrthogonalMatrixSplitting M w z wt u ι) :
    hypersurface_coefficient_family D.X wt u ⊆ closure (PeriodGrowthBounds D.X wt u) := by
  classical
  intro v wed_100
  obtain ⟨r', θ, 𝒯, b⟩ := bs D M E.pos.2.1 E.pos.2.2.1
  obtain ⟨k, com_109, hk⟩ := b.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero com_109.ne'
  have wei_121 := E.pos.2.2.2.1
  have h_loc_2231 : ∀ i, D.OrthogonalTripotentDecomposition M ((k + 1) * 1) (θ · i) := fun i => (hk 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩
  set w' : σ ⊕ Fin r' → ℕ := Sum.elim (fun o => w * wt o) fun _ => k + 1 with hw'
  set u' : complex_coordinate_condition D.n ℝ → σ ⊕ Fin r' → ℂ := fun y => Sum.elim (u y) (θ y) with hu'
  have := c.prime_quotient_substitution_relations (M := M) (k := 1) (wt := w') (u := u') fun o => by
    cases o
    · rw [one_mul]; exact S.exists_valuation_comparison_family _
    · rw [mul_comm]; exact h_loc_2231 _
  obtain ⟨v', v1, v2⟩ := integral_of_weighted_coordinates E S h_loc_2231 wed_100
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne_zero_of_order_eq_one E analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (b.model.ne _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)
  obtain ⟨T, t1, t2⟩ := b.model.exists_bounded_eliminant_of_invariant_family _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients
  have h1 := exi_145 _ _ (RingHom.ker_isPrime (bilinear_indexed_matrix D.X w' u')) (X (.inl (ι i)) * X (.inr j) * ∏ i ∈ T, X (.inr i)) (fun h => by
    have := cayley_transform_eq_iff.1 h _ ⟨_, analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients, 1, rfl⟩
    simp only [map_mul, map_prod, eval_X, one_pow, one_mul, hu', Sum.elim_inl, Sum.elim_inr, S.eq] at this
    exact mul_ne_zero (mul_ne_zero hi hj) t2 this) (show v' ∈ _ from fun P hP => v1 P (cayley_transform_eq_iff.1 hP))
  rw [show v = v' ∘ .inl from funext fun o => (v2 o).symm.trans (eval_X _)]
  refine map_mem_closure (f := fun x : σ ⊕ Fin r' → ℂ => x ∘ .inl) (by fun_prop) h1 fun x hx => ?_
  have h2 := hx.2
  simp only [map_mul, map_prod, eval_X] at h2
  exact exists_homogeneous_tripotent_polynomial S b.model (fun j f => (hk j f).1) (fun P hP => hx.1 P (cayley_transform_eq_iff.2 hP)) (left_ne_zero_of_mul (left_ne_zero_of_mul h2))
    (fun e => right_ne_zero_of_mul (left_ne_zero_of_mul h2) (congrFun e j)) ⟨T, t1, right_ne_zero_of_mul h2⟩
theorem ConvexCoordinateChart.etale_solution_iff [Fintype σ] (bs : absolute_value_hypothesis) (exi_145 : field_range_continuous_differential_condition) (E : TaggedMatrixPreservation D M w z Δ) (S : OrthogonalMatrixSplitting M w z wt u ι) {P : MvPolynomial σ ℂ} {j : ℕ}
    (hP : IsWeightedHomogeneous wt P j) (h : coordinate_function_condition_2 M z j fun y => eval (u y) P) {v : σ → ℂ} (wed_100 : v ∈ hypersurface_coefficient_family D.X wt u)
    (h0 : eval v P ≠ 0) : v ∈ PeriodGrowthBounds D.X wt u := by
  have p0 := norm_pos_iff.2 h0
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := h (‖eval v P‖ / (‖v ∘ ι‖ ^ j + 1)) (by positivity)
  have e0 : ‖eval v P‖ / (‖v ∘ ι‖ ^ j + 1) * ‖v ∘ ι‖ ^ j < ‖eval v P‖ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (lt_add_one _) p0
  generalize ‖eval v P‖ / (‖v ∘ ι‖ ^ j + 1) = ε at ad_mul_vec_eq_inclusion_mul_ad_mul_projection e0
  obtain ⟨δ, δ0, hδ⟩ := c.low E shifted_commutator_sandwich_eq_zero mul_106
  have nz : ∀ (l : ℂ) y, ‖(fun o => l ^ wt o * u y o) ∘ ι‖ = ‖l‖ * ‖z y‖ := fun l y => by
    rw [← norm_smul]
    exact congrArg _ (funext fun i => by simp [S.one, S.eq])
  have hO : IsOpen {x : σ → ℂ | ε * ‖x ∘ ι‖ ^ j < ‖eval x P‖ ∧ ‖x ∘ ι‖ < ‖v ∘ ι‖ + 1} :=
    (isOpen_lt (f := fun x : σ → ℂ => ε * ‖x ∘ ι‖ ^ j) (by fun_prop) P.continuous_eval.norm).inter
      (isOpen_lt (f := fun x : σ → ℂ => ‖x ∘ ι‖) (by fun_prop) continuous_const)
  have hC := (mul_106.prod (isCompact_closedBall (0 : ℂ) ((‖v ∘ ι‖ + 1) / δ))).image_of_continuousOn
    (f := fun p o => p.2 ^ wt o * u p.1 o) (continuousOn_pi.2 fun o => (continuousOn_snd.pow _).mul
      ((c.continuous_at_gram_of_coordinates (S.exists_valuation_comparison_family o).1.1).comp continuousOn_fst fun p hp => shifted_commutator_sandwich_eq_zero hp.1))
  obtain ⟨p, hp, e⟩ := hC.isClosed.closure_subset_iff.2 (by
    rintro _ ⟨⟨a1, a2⟩, y, hy, l, rfl⟩
    obtain ⟨γ, hγ, x, hx, rfl⟩ : y ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) K := by
      by_contra hn
      rw [nz, show eval _ P = _ * eval _ P from IntegralCoordinates_3.eval_weighted_homogeneous_scale (RingHom.id ℂ) hP l (u y), norm_mul, norm_pow, mul_pow,
        mul_left_comm] at a1
      exact absurd (mul_le_mul_of_nonneg_left (ad_mul_vec_eq_inclusion_mul_ad_mul_projection y ⟨hy, hn⟩) (by positivity)) (not_le.2 a1)
    have e : (fun o => l ^ wt o * u (arithmeticAction_1 γ x) o) = fun o => (l * D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map Int.cast) x ^ w) ^ wt o * u x o :=
      funext fun o => by rw [show u (arithmeticAction_1 γ x) o = _ from (S.exists_valuation_comparison_family o).2 γ hγ x (shifted_commutator_sandwich_eq_zero hx)]; ring
    rw [e] at a2 ⊢
    rw [nz] at a2
    exact ⟨(x, _), ⟨hx, mem_closedBall_zero_iff.2 ((le_div_iff₀ δ0).2 ((mul_le_mul_of_nonneg_left (hδ x hx)
      (norm_nonneg _)).trans a2.le))⟩, rfl⟩) (hO.inter_closure ⟨⟨e0, lt_add_one _⟩, c.prime_degree_bounds_map_cast_int_matrix bs exi_145 E S wed_100⟩)
  exact ⟨p.1, shifted_commutator_sandwich_eq_zero hp.1, p.2, e.symm⟩

end finite_scale_index.polynomial_differential_condition_15.K
