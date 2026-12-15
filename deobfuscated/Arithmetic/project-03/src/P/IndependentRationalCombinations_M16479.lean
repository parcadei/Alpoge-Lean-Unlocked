module
public import P.MonomialFamilySpan_M91100
public import P.IsIntegralOfMemSubalgebra_M55940
public import P.DerivationMvPolynomialAeval_M99598
public import P.ExpLeNormDerivationDivergence_M61779
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

def bounded_period_subalgebra (g M : ℕ) : Subalgebra ℂ (polynomial_index_space_1 g) := Algebra.adjoin ℂ (rational_polynomial_subalgebra g M : Set (polynomial_index_space_1 g))

structure IndependentRationalCombinations (g M : ℕ) where
  coeff : polynomial_grid g → Der_100 g M → ℚ
  algebraic_independent_of_independent_triple : AlgebraicIndependent ℂ fun i => ∑ a, (coeff i a : ℂ) • theta_constant (g := g) M a
  integral : ∀ a, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (polynomial_grid g) ℂ), 0 < m ∧ (∀ i, (Q i).IsHomogeneous i) ∧
    theta_constant M a ^ m + ∑ i ∈ Finset.range m,
      MvPolynomial.aeval (fun i => ∑ b, (coeff i b : ℂ) • theta_constant (g := g) M b) (Q (m - i)) * theta_constant M a ^ i = 0

def IndependentRationalCombinations.gram_form_eq_quadratic_of_sum {M : ℕ} (N : IndependentRationalCombinations g M) (i : polynomial_grid g) : polynomial_index_space_1 g :=
  ∑ a, (N.coeff i a : ℂ) • theta_constant M a

private theorem homogeneous_substitution_degree {σ : Type*} (y : σ → polynomial_index_space_1 g) (hy : ∀ i, period_degree_condition 1 (y i))
    {P : MvPolynomial σ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) : period_degree_condition k (MvPolynomial.aeval y P) := by
  classical
  have ten_101 : ∀ i (e : ℕ), period_degree_condition e (y i ^ e) := by
    intro i e
    induction e with
    | zero => simpa using constant_has_degree_zero (g := g) 1
    | succ e ih => rw [pow_succ]; exact ih.mul (hy i)
  have height_bound_prod : ∀ (m : σ →₀ ℕ) (s : Finset σ), period_degree_condition (∑ i ∈ s, m i) (∏ i ∈ s, y i ^ m i) := by
    intro m s
    induction s using Finset.induction_on with
    | empty => simpa using constant_has_degree_zero (g := g) 1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (ten_101 a (m a)).mul ih
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_induction _ (period_degree_condition k) (fun _ _ ha hb => ha.add hb) (period_degree_zero k) ?_
  intro m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  have h := (constant_has_degree_zero (g := g) (P.coeff m)).mul (height_bound_prod m m.support)
  rwa [zero_add, ← hP.degree_eq_sum_deg_support hm] at h

private theorem theta_constant_polynomial_relation (M : ℕ) (P : MvPolynomial (Der_100 g M) ℂ)
    (hP : MvPolynomial.aeval (theta_constant (g := g) M) P = 0) (k : ℕ) :
    MvPolynomial.aeval (theta_constant (g := g) M) (MvPolynomial.homogeneousComponent k P) = 0 := by
  have hG : ∀ d, period_degree_condition d (MvPolynomial.aeval (theta_constant (g := g) M)
      (MvPolynomial.homogeneousComponent d P)) := fun d =>
    homogeneous_substitution_degree _ (theta_constant_period_degree M) (MvPolynomial.homogeneousComponent_isHomogeneous d P)
  have hs : ∑ d ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.aeval (theta_constant (g := g) M) (MvPolynomial.homogeneousComponent d P) = 0 := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
  rcases lt_or_ge k (P.totalDegree + 1) with hk | hk
  · exact homogeneous_components_eq_zero hG hs k hk
  · rw [MvPolynomial.homogeneousComponent_eq_zero k P (by omega), map_zero]

private theorem exists_monic_polynomial_relation_1 {A J ι : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Fintype ι]
    (y : J → A) {r : ℕ} (w : Fin r → A) (hw : ∀ i, w i ∈ Algebra.adjoin ℂ (Set.range y))
    (hint : ∀ j, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Fin r) ℂ),
      y j ^ m + ∑ i ∈ Finset.range m, MvPolynomial.aeval w (Q (m - i)) * y j ^ i = 0)
    (f : ι → J) (hf : AlgebraicIndependent ℂ fun s => y (f s)) : Fintype.card ι ≤ r := by
  classical
  set T := Algebra.adjoin ℂ (Set.range y)
  let y' : J → T := fun j => ⟨y j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let w' : Fin r → T := fun i => ⟨w i, hw i⟩
  let R := Algebra.adjoin ℂ (Set.range w')
  have com_102 : ∀ P, ((MvPolynomial.aeval w' P : T) : A) = MvPolynomial.aeval w P := fun P =>
    MvPolynomial.comp_aeval_apply (f := w') T.val P
  have hmem : ∀ P : MvPolynomial (Fin r) ℂ, MvPolynomial.aeval w' P ∈ R := fun P => by
    show _ ∈ Algebra.adjoin ℂ (Set.range w')
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  have h_loc_2761 : ∀ j, IsIntegral R (y' j) := by
    intro j
    obtain ⟨m, Q, hQ⟩ := hint j
    refine ⟨Polynomial.X ^ m + ∑ i : Fin m,
      Polynomial.C (⟨MvPolynomial.aeval w' (Q (m - i)), hmem _⟩ : R) * Polynomial.X ^ (i : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
    apply Subtype.val_injective
    rw [show ((0 : T) : A) = 0 from rfl, ← hQ, ← Fin.sum_univ_eq_sum_range (fun i => MvPolynomial.aeval w (Q (m - i)) * y j ^ i)]
    simp [Polynomial.eval₂_finsetSum, y', com_102]
  have szp_100 : Algebra.IsIntegral R T := by
    constructor
    rintro ⟨t, ht⟩
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact h_loc_2761 j
    | algebraMap c =>
      show IsIntegral R (algebraMap ℂ T c)
      rw [IsScalarTower.algebraMap_apply ℂ R T]
      exact isIntegral_algebraMap
    | add x z hx hz ihx ihz => exact ihx.add ihz
    | mul x z hx hz ihx ihz => exact ihx.mul ihz
  have : Algebra.IsAlgebraic R T := Algebra.IsIntegral.isAlgebraic
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (Set.range w')
  have h2 : Cardinal.mk (Set.range w') ≤ Cardinal.mk (Fin r) := Cardinal.mk_range_le
  have h3 := (AlgebraicIndependent.of_comp T.val (x := fun s => y' (f s)) hf).cardinalMk_le_trdeg
  have h4 := h3.trans (h1.trans h2)
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_fin] at h4
  exact_mod_cast h4

private theorem exists_algebraic_independent_theta_frame {M : ℕ} {c : ℝ} (hL : finite_size_condition g c M) :
    ∃ f : Frame g M, AlgebraicIndependent ℂ fun s => theta_constant (g := g) M (f s) := by
  obtain ⟨K, -, hei_109⟩ := exp_le_norm_derivation_divergence g hL.pos_of_finite_size
  obtain ⟨C, hC, h_loc_21808⟩ := hei_109 M hL.localized_indicator_weight_sub_eq hL.matrix_bound_of_finite_size
  obtain ⟨t, ht⟩ := siegel_coordinates_nonempty (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.matrix_size_of_le le_rfl _ ht
  have hpos := (mul_pos hC (Real.exp_pos _)).trans_le (h_loc_21808 _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, derivation_divergence M (Γ.act (symmetric_matrix_of_upper t)) f ≠ 0 := by
    by_contra! H
    have h0 : derivation_divergence M (Γ.act (symmetric_matrix_of_upper t)) = 0 := funext H
    rw [h0, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hx1⟩ := exists_siegel_lift_with_value hΓ.1 1
  have complex_function_pairing : frame_index M f ≠ 0 := by
    intro h0
    have h := frame_index_apply M f x
    rw [h0, hx, hx1, one_pow, one_mul] at h
    exact hf (h.symm.trans rfl)
  have h_loc_2086 : holomorphic_subalgebra.complement_jacobian (fun s => theta_constant (g := g) M (f s)) ≠ 0 := by
    intro h0
    apply complex_function_pairing
    rw [frame_index, combine_polynomial_indices, h0, mul_zero, smul_zero]
  have hconv : Convex ℝ (complex_coordinate_domain g : Set (polynomial_grid g → ℂ)) :=
    fun x hx y hy a b ha hb hab => convex_siegel_domain_1 hx hy ha hb hab
  exact ⟨f, holomorphic_subalgebra.algebraic_independent_of_jacobian_ne_zero_1 hconv.isPreconnected h_loc_2086⟩

theorem nonempty_independent_combinations {M : ℕ} {c : ℝ} (hL : finite_size_condition g c M) :
    Nonempty (IndependentRationalCombinations g M) := by
  classical
  have trace_bound_of_entry_bounds := level_relation_of_finite_size hL
  obtain ⟨f, hf⟩ := exists_algebraic_independent_theta_frame hL
  obtain ⟨r, l, hind, hint⟩ :=
    homogeneous_kernel_of_component_vanishing (theta_constant (g := g) M) (theta_constant_polynomial_relation M)
  have hle : r ≤ Fintype.card (polynomial_grid g) := by
    have hmem : ∀ i, ∑ a, (l i a : ℂ) • theta_constant (g := g) M a ∈ rational_polynomial_subalgebra g M := fun i =>
      Subalgebra.sum_mem _ fun a _ => by
        rw [Rat.cast_smul_eq_qsmul ℂ]
        exact Subalgebra.smul_mem _ (derivation_matrix_mem M a) _
    let v : Fin r → rational_polynomial_subalgebra g M := fun i => ⟨_, hmem i⟩
    have hq : AlgebraicIndependent ℚ v :=
      AlgebraicIndependent.of_comp (rational_polynomial_subalgebra g M).val
        (hind.restrictScalars (K := ℂ) (algebraMap ℚ ℂ).injective)
    have h1 := hq.cardinalMk_le_trdeg.trans trace_bound_of_entry_bounds
    rw [Cardinal.mk_fintype, Fintype.card_fin] at h1
    exact_mod_cast h1
  have has_independent_restrictions : Fintype.card (polynomial_grid g) ≤ r := by
    refine exists_monic_polynomial_relation_1 (theta_constant (g := g) M) (fun i => ∑ j, (l i j : ℂ) • theta_constant (g := g) M j)
      (fun i => ?_) (fun j => ?_) f hf
    · exact Subalgebra.sum_mem _ fun a _ =>
        Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self a)) _
    · obtain ⟨m, Q, -, -, hQ⟩ := hint j
      exact ⟨m, Q, hQ⟩
  have hr : Fintype.card (polynomial_grid g) = Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    omega
  let e : polynomial_grid g ≃ Fin r := Fintype.equivOfCardEq hr
  refine ⟨⟨fun i a => l (e i) a, hind.comp e e.injective, fun a => ?_⟩⟩
  obtain ⟨m, Q, hm, hQ, hQe⟩ := hint a
  refine ⟨m, fun i => MvPolynomial.rename e.symm (Q i), hm, fun i => (hQ i).rename_isHomogeneous, ?_⟩
  rw [← hQe]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [MvPolynomial.aeval_rename, Function.comp_def, Equiv.apply_symm_apply]

theorem eventually_nonempty_independent_combinations (h : complex_matrix_condition) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    Nonempty (IndependentRationalCombinations g M) := by
  obtain ⟨c, M₀, h_loc_3537⟩ := eventually_finite_size_of_matrix_condition h g
  exact ⟨M₀, fun M hM first_period_eq h4 => nonempty_independent_combinations (h_loc_3537 M hM first_period_eq h4)⟩

end w_arith.AbelianHeights_1
