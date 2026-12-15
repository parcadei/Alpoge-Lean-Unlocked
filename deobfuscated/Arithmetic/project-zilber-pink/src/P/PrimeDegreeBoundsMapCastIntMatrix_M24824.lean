import P.ExistsCombinedThetaData_M85176
import P.FinrankAdjoinLeCardOfGaloisLabels_M71608
import P.FieldTowerPolynomialCriterion_M77839

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.polynomial_map_differential_condition
open finite_scale_index Matrix MvPolynomial finite_scale_index.W finite_scale_index.W.IntegralPolynomials_2 finite_scale_index.polynomial_differential_condition_15 finite_scale_index.polynomial_differential_condition_15.A finite_scale_index.polynomial_differential_condition_15.K Filter Topology
open SiegelGeometry (HomogeneousEliminationData)

theorem lattice_comparison_mem_coeff_family {Y κ : Type} {X : Set Y} {s : Y → κ → ℂ} {p : κ → ℂ} (h : IsSymplecticLatticeComparison X s p) : p ∈ hypersurface_coefficient_family X 1 s := fun P hP => by
  rw [← P.sum_homogeneousComponent, map_sum]
  refine Finset.sum_eq_zero fun j hj => h j _ (homogeneousComponent_isHomogeneous j P) fun y hy => ?_
  have e : (∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval (s y) (homogeneousComponent i P))) = 0 :=
    Polynomial.funext fun l => by
      have := hP _ ⟨y, hy, l, rfl⟩
      rw [← P.sum_homogeneousComponent, map_sum] at this
      rw [Polynomial.eval_finset_sum, Polynomial.eval_zero, ← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_monomial, mul_comm]
      exact (IntegralCoordinates_3.eval_weighted_homogeneous_scale (RingHom.id ℂ) (homogeneousComponent_isHomogeneous i P) l _).symm
  have := congrArg (·.coeff j) e
  simpa only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', hj, if_true, Polynomial.coeff_zero] using this

variable {D : IsHypersurfacePresentation} {M w : ℕ} {σ : Type} [Fintype σ] {u : complex_coordinate_condition D.n ℝ → σ → ℂ} {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ} {cd : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D) → ℂ}
theorem integral_of_weighted_coordinates (wei_121 : 0 < w) {e : ℕ} {L : Matrix (Fin e) σ ℂ} (it : ∀ k f, D.OrthogonalTripotentDecomposition M (w * k) f → Int D.X Set.univ k f fun y => L *ᵥ u y)
    {κ : Type} {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {k : ℕ} (h_loc_2231 : ∀ i, D.OrthogonalTripotentDecomposition M (k * 1) (θ · i)) {v : σ → ℂ} (wed_100 : v ∈ hypersurface_coefficient_family D.X 1 u) :
    ∃ v' ∈ hypersurface_coefficient_family D.X (Sum.elim (fun _ => w * 1) fun _ => k) fun y => Sum.elim (u y) (θ y), ∀ o, eval v' (X (.inl o)) = v o := by
  have := up (Y := D.X) (w := Sum.elim (fun _ => w * 1) fun _ : κ => k) (u := fun y => Sum.elim (u y) (θ y))
    fun o : σ => (X (Sum.inl o) : MvPolynomial (σ ⊕ κ) ℂ)
  refine this (fun T hT hs => gen T fun o => ?_) v fun F hF => wed_100 F ?_
  · cases o with
    | inl o => exact hs o
    | inr i =>
      refine closure_inverse_power_eq hT wei_121 ?_
      rw [← map_pow (bilinear_indexed_matrix D.X _ _)]
      refine weighted_homogeneous_integral_criterion (a := w) (k := k) (g := fun j : Fin e => ∑ o, L j o • (X (Sum.inl o) : MvPolynomial (σ ⊕ κ) ℂ)) (fun j => ?_) ?_ ?_ hT
        fun j => ?_
      · refine (weightedHomogeneousSubmodule ℂ _ w).sum_mem fun o _ => Submodule.smul_mem _ _ ?_
        exact (congrArg _ (mul_one w)).mp (isWeightedHomogeneous_X ℂ (Sum.elim (fun _ : σ => w * 1) fun _ : κ => k) (.inl o))
      · have := (isWeightedHomogeneous_X ℂ (Sum.elim (fun _ : σ => w * 1) fun _ : κ => k) (.inr i)).pow w
        rwa [Sum.elim_inr, smul_eq_mul] at this
      · have := orthogonal_decomposition_pow (h_loc_2231 i) w
        rw [mul_one] at this
        simp only [map_pow, map_sum, smul_eval, eval_X, Sum.elim_inl, Sum.elim_inr]
        exact it k _ this
      · rw [map_sum]
        exact T.sum_mem fun o _ => (map_smul (bilinear_indexed_matrix D.X _ _) _ _).symm ▸ T.smul_mem (hs o) _
  · rintro _ ⟨y, hy, l, rfl⟩
    obtain ⟨l, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l wei_121
    have := cayley_transform_eq_iff.1 hF _ ⟨y, hy, l, rfl⟩
    rw [ev_aeval] at this
    simpa only [eval_X, Sum.elim_inl, pow_mul, Pi.one_apply] using this
theorem prime_degree_bounds_map_cast_int_matrix (c : ConvexCoordinateChart D β cd) (exi_145 : field_range_continuous_differential_condition) {r' : ℕ} {θ : complex_coordinate_condition D.n ℝ → Fin r' → ℂ} {𝒯} (b : D.Base M θ 𝒯) (wei_121 : 0 < w) (exists_valuation_comparison_family : ∀ o, D.OrthogonalTripotentDecomposition M w (u · o))
    {e : ℕ} {L : Matrix (Fin e) σ ℂ} (it : ∀ k f, D.OrthogonalTripotentDecomposition M (w * k) f → Int D.X Set.univ k f fun y => L *ᵥ u y) (n0 : u D.y₀ ≠ 0) :
    hypersurface_coefficient_family D.X 1 u ⊆ closure (PeriodGrowthBounds D.X 1 u) := by
  classical
  intro v wed_100
  obtain ⟨k, com_109, hk⟩ := b.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero com_109.ne'
  have h_loc_2231 : ∀ i, D.OrthogonalTripotentDecomposition M ((k + 1) * 1) (θ · i) := fun i => (hk 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 n0
  have S : polynomial_differential_condition_15.K.OrthogonalMatrixSplitting M w (fun y (_ : Fin 1) => u y i) 1 u fun _ => i := ⟨fun o => (mul_one w).symm ▸ exists_valuation_comparison_family o, fun _ => rfl, fun _ _ => rfl⟩
  set w' : σ ⊕ Fin r' → ℕ := Sum.elim (fun _ => w * 1) fun _ => k + 1 with hw'
  set u' : complex_coordinate_condition D.n ℝ → σ ⊕ Fin r' → ℂ := fun y => Sum.elim (u y) (θ y) with hu'
  have := c.prime_quotient_substitution_relations (M := M) (k := 1) (wt := w') (u := u') fun o => by
    cases o
    · rw [one_mul]; exact S.exists_valuation_comparison_family _
    · rw [mul_comm]; exact h_loc_2231 _
  obtain ⟨v', v1, v2⟩ := integral_of_weighted_coordinates wei_121 it h_loc_2231 wed_100
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (b.model.ne _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)
  obtain ⟨T, t1, t2⟩ := b.model.exists_bounded_eliminant_of_invariant_family _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients
  have h1 := exi_145 _ _ (RingHom.ker_isPrime (bilinear_indexed_matrix D.X w' u')) (X (.inl i) * X (.inr j) * ∏ i ∈ T, X (.inr i)) (fun h => by
    have := cayley_transform_eq_iff.1 h _ ⟨_, analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients, 1, rfl⟩
    simp only [map_mul, map_prod, eval_X, one_pow, one_mul, hu', Sum.elim_inl, Sum.elim_inr] at this
    exact mul_ne_zero (mul_ne_zero hi hj) t2 this) (show v' ∈ _ from fun P hP => v1 P (cayley_transform_eq_iff.1 hP))
  rw [show v = v' ∘ .inl from funext fun o => (v2 o).symm.trans (eval_X _)]
  refine map_mem_closure (f := fun x : σ ⊕ Fin r' → ℂ => x ∘ .inl) (by fun_prop) h1 fun x hx => ?_
  have h2 := hx.2
  simp only [map_mul, map_prod, eval_X] at h2
  exact exists_homogeneous_tripotent_polynomial S b.model (fun j f => (hk j f).1) (fun P hP => hx.1 P (cayley_transform_eq_iff.2 hP)) (i := 0) (left_ne_zero_of_mul (left_ne_zero_of_mul h2) :)
    (fun e => right_ne_zero_of_mul (left_ne_zero_of_mul h2) (congrFun e j)) ⟨T, t1, right_ne_zero_of_mul h2⟩

theorem etale_solution_iff : polynomial_family_condition_23 := fun bs exi_145 exists_integral_commutator_expansion f1 D M w κ _ s M0 d3 wei_121 ⟨exists_valuation_comparison_family, mollify_support_and_fderiv⟩ => by
  obtain ⟨r', θ, 𝒯, b⟩ := bs D M M0 d3
  obtain ⟨β, hβ⟩ := (exists_integral_commutator_expansion D).1
  obtain ⟨cd, c⟩ := ex exists_integral_commutator_expansion hβ
  have nz : ∀ y ∈ D.X, s y ≠ 0 := fun y hy e => by
    obtain ⟨k, com_109, hk⟩ := b.full
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (b.model.ne y hy)
    obtain ⟨C, h⟩ := mollify_support_and_fderiv k _ (mul_one k ▸ orthogonal_decomposition_pow ((hk 1 (θ · j)).2 ⟨X j, isHomogeneous_X _ j, fun _ _ => (eval_X _).symm⟩) w)
    have := h y hy
    rw [e, norm_zero, zero_pow com_109.ne', mul_zero, norm_le_zero_iff] at this
    exact pow_ne_zero w hj this
  let e := Fintype.equivFin κ
  obtain ⟨L, l1, exists_square_decomposition_of_quartic⟩ := f1 D M w _ (fun y => s y ∘ e.symm) M0 d3 wei_121 (fun _ => exists_valuation_comparison_family _) fun k f h => (mollify_support_and_fderiv k f h).imp fun C h y hy => by
    rw [e.symm.surjective.pi_norm_comp]; exact h y hy
  have eL : (fun y => L *ᵥ (s y ∘ e.symm)) = fun y => L.submatrix id e *ᵥ s y := funext fun y => (submatrix_mulVec_equiv L (s y) id e).symm
  rw [eL] at l1 exists_square_decomposition_of_quartic
  refine ⟨nz, ⟨_, l1⟩, fun a p ε K shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection hp e0 => ?_⟩
  have matrix_reduction_of_auxiliary_bounds : ContinuousOn s K := (continuousOn_pi.2 fun i => c.continuous_at_gram_of_coordinates (exists_valuation_comparison_family i).1.1).mono shifted_commutator_sandwich_eq_zero
  obtain ⟨δ, δ0, hδ⟩ := mul_106.exists_forall_le' matrix_reduction_of_auxiliary_bounds.norm fun k hk => norm_pos_iff.2 (nz k (shifted_commutator_sandwich_eq_zero hk))
  have hO : IsOpen {x : κ → ℂ | ε * ‖x‖ < ‖a ⬝ᵥ x‖ ∧ ‖x‖ < ‖p‖ + 1} :=
    (isOpen_lt (f := fun x : κ → ℂ => ε * ‖x‖) (g := fun x => ‖a ⬝ᵥ x‖) (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (f := fun x : κ → ℂ => ‖x‖) continuous_norm continuous_const)
  have hC := (mul_106.prod (isCompact_closedBall (0 : ℂ) ((‖p‖ + 1) / δ))).image_of_continuousOn
    (f := fun q => q.2 • s q.1) (continuousOn_snd.smul (matrix_reduction_of_auxiliary_bounds.comp continuousOn_fst fun q hq => hq.1))
  obtain ⟨q, hq, eq⟩ := hC.isClosed.closure_subset_iff.2 (by
    rintro _ ⟨⟨a1, a2⟩, y, hy, l, rfl⟩
    rw [show (fun o => l ^ (1 : κ → ℕ) o * s y o) = l • s y from funext fun o => by simp] at a1 a2 ⊢
    obtain ⟨γ, hγ, x, hx, rfl⟩ : y ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) K := by
      by_contra hn
      rw [dotProduct_smul, norm_smul, norm_smul, mul_left_comm] at a1
      exact absurd (mul_le_mul_of_nonneg_left (ad_mul_vec_eq_inclusion_mul_ad_mul_projection y ⟨hy, hn⟩) (norm_nonneg _)) (not_le.2 a1)
    rw [show s (arithmeticAction_1 γ x) = D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map Int.cast) x ^ w • s x from funext fun o => (exists_valuation_comparison_family o).2 γ hγ x (shifted_commutator_sandwich_eq_zero hx), smul_smul] at a2 ⊢
    rw [norm_smul] at a2
    exact ⟨(x, _), ⟨hx, mem_closedBall_zero_iff.2 ((le_div_iff₀ δ0).2 ((mul_le_mul_of_nonneg_left (hδ x hx)
      (norm_nonneg _)).trans a2.le))⟩, rfl⟩) (hO.inter_closure ⟨⟨e0, lt_add_one _⟩,
        prime_degree_bounds_map_cast_int_matrix c exi_145 b wei_121 exists_valuation_comparison_family (fun k f h => exists_square_decomposition_of_quartic _ _ k f (is_adjoint_weight_basis.PolynomialRelations_8.field_tower_polynomial_criterion M0 d3) (is_adjoint_weight_basis.PolynomialRelations_8.filtered_section_one_iff.2 h)) (nz _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients) (lattice_comparison_mem_coeff_family hp)⟩)
  refine ⟨q.1, hq.1, q.2, fun z => ?_, eq.symm⟩
  rw [← eq] at e0
  simp [z] at e0

end PolynomialMethods.AdjointGeneratingTriple.polynomial_map_differential_condition
