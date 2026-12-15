module
public import P.EvaluateEisensteinPair_M84196
public import P.ExistsDifferentiableLocalInverse_M49540
public import P.IsConnectedPolynomialNonzeroLocus_M07123
public import P.EventuallyUniqueSimpleRoot_M65071
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

def IndependentRationalCombinations.polynomial_grid_values {M : ℕ} (N : IndependentRationalCombinations g M) (y : polynomial_index_space_1 g) (w₀ : polynomial_grid g → ℂ) :
    Set ℂ :=
  {v | ∃ x : complex_coordinate_domain g, (∀ i, (N.gram_form_eq_quadratic_of_sum i).1 x = w₀ i) ∧ y.1 x = v}

open Classical in
def IndependentRationalCombinations.polynomial_grid_derivative {M : ℕ} (N : IndependentRationalCombinations g M) (y : polynomial_index_space_1 g) (j : ℕ)
    (w₀ : polynomial_grid g → ℂ) : ℂ :=
  if hf : (N.polynomial_grid_values y w₀).Finite then hf.toFinset.val.esymm j else 0

private theorem coordinate_mem_bounded_period_subalgebra {M : ℕ} (N : IndependentRationalCombinations g M) (i : polynomial_grid g) :
    N.gram_form_eq_quadratic_of_sum i ∈ bounded_period_subalgebra g M :=
  Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (derivation_matrix_mem M a)) _

private theorem aeval_mem_period_subalgebra {M : ℕ} (N : IndependentRationalCombinations g M) (p : MvPolynomial (polynomial_grid g) ℂ) :
    MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum p ∈ bounded_period_subalgebra g M :=
  Algebra.adjoin_le (Set.range_subset_iff.2 (coordinate_mem_bounded_period_subalgebra N))
    (by rw [Algebra.adjoin_range_eq_range_aeval]; exact AlgHom.mem_range_self _ p)

private theorem eval₂_mem {M : ℕ} (N : IndependentRationalCombinations g M) (P : Polynomial (MvPolynomial (polynomial_grid g) ℂ))
    {F : polynomial_index_space_1 g} (hF : F ∈ bounded_period_subalgebra g M) :
    P.eval₂ (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom F ∈ bounded_period_subalgebra g M := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact Subalgebra.sum_mem _ fun n _ => Subalgebra.mul_mem _ (aeval_mem_period_subalgebra N _) (Subalgebra.pow_mem _ hF n)

private theorem aeval_apply_eq_eval {M : ℕ} (N : IndependentRationalCombinations g M) (p : MvPolynomial (polynomial_grid g) ℂ)
    (x : complex_coordinate_domain g) : (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum p).1 x = MvPolynomial.eval (fun i => (N.gram_form_eq_quadratic_of_sum i).1 x) p := by
  change holomorphic_subalgebra.value_1 x (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum p) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

private theorem eval_gram_form_apply {M : ℕ} (N : IndependentRationalCombinations g M) (P : Polynomial (MvPolynomial (polynomial_grid g) ℂ))
    (F : polynomial_index_space_1 g) (x : complex_coordinate_domain g) :
    (P.eval₂ (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom F).1 x =
      (P.map (MvPolynomial.eval fun i => (N.gram_form_eq_quadratic_of_sum i).1 x)).eval (F.1 x) := by
  have h : (holomorphic_subalgebra.value_1 x).toRingHom.comp (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom =
      MvPolynomial.eval fun i => (N.gram_form_eq_quadratic_of_sum i).1 x := RingHom.ext fun p => aeval_apply_eq_eval N p x
  change (holomorphic_subalgebra.value_1 x).toRingHom _ = _
  rw [Polynomial.hom_eval₂, h, Polynomial.eval_map]
  rfl

private theorem exists_eval₂_eq_zero {M : ℕ} (N : IndependentRationalCombinations g M) {F : polynomial_index_space_1 g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.gram_form_eq_quadratic_of_sum)) F) :
    ∃ P : Polynomial (MvPolynomial (polynomial_grid g) ℂ), P ≠ 0 ∧ P.eval₂ (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom F = 0 := by
  obtain ⟨p, hp, h_loc_17082⟩ := hF
  have hind : AlgebraicIndependent ℂ N.gram_form_eq_quadratic_of_sum := N.algebraic_independent_of_independent_triple
  let e := hind.aevalEquiv
  refine ⟨p.map e.symm.toAlgHom.toRingHom, fun h => hp (Polynomial.map_injective _ e.symm.injective
    (h.trans (Polynomial.map_zero _).symm)), ?_⟩
  have he : (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom.comp e.symm.toAlgHom.toRingHom =
      algebraMap (Algebra.adjoin ℂ (Set.range N.gram_form_eq_quadratic_of_sum)) (polynomial_index_space_1 g) := by
    refine RingHom.ext fun a => ?_
    have := hind.algebraMap_aevalEquiv (e.symm a)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  rw [Polynomial.eval₂_map, he, ← Polynomial.aeval_def, h_loc_17082]

private theorem independent_family_polynomial_eval {M : ℕ} (N : IndependentRationalCombinations g M) {F : polynomial_index_space_1 g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.gram_form_eq_quadratic_of_sum)) F) (hF0 : F ≠ 0) :
    ∃ q : MvPolynomial (polynomial_grid g) ℂ, q ≠ 0 ∧
      ∀ x : complex_coordinate_domain g, MvPolynomial.eval (fun i => (N.gram_form_eq_quadratic_of_sum i).1 x) q ≠ 0 → F.1 x ≠ 0 := by
  obtain ⟨P, hP, h_loc_22416⟩ := exists_eval₂_eq_zero N hF
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 0
  rw [map_zero, sub_zero] at hPQ hQ
  have hQF : Q.eval₂ (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom F = 0 := by
    rw [hPQ, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h_loc_22416
    exact (mul_eq_zero.1 h_loc_22416).resolve_left (pow_ne_zero _ hF0)
  refine ⟨Q.coeff 0, fun h => hQ (Polynomial.X_dvd_iff.2 h), fun x hx h_ne_zero_818 => hx ?_⟩
  have h := eval_gram_form_apply N Q F x
  rw [hQF, h_ne_zero_818, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
  exact h.symm

private theorem exists_nonzero_period_relation {M : ℕ} (N : IndependentRationalCombinations g M) {F : polynomial_index_space_1 g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.gram_form_eq_quadratic_of_sum)) F) :
    ∃ P : Polynomial (MvPolynomial (polynomial_grid g) ℂ), P ≠ 0 ∧ P.eval₂ (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom F = 0 ∧
      P.derivative.eval₂ (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom F ≠ 0 := by
  classical
  have hex : ∃ n, ∃ P : Polynomial (MvPolynomial (polynomial_grid g) ℂ), P ≠ 0 ∧
      P.eval₂ (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom F = 0 ∧ P.natDegree = n := by
    obtain ⟨P, hP, h_loc_22416⟩ := exists_eval₂_eq_zero N hF
    exact ⟨_, P, hP, h_loc_22416, rfl⟩
  obtain ⟨P, hP, h_loc_22416, h_mem_1963⟩ := Nat.find_spec hex
  refine ⟨P, hP, h_loc_22416, fun hD => ?_⟩
  by_cases hd : P.natDegree = 0
  · have hinj : Function.Injective (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum) := N.algebraic_independent_of_independent_triple
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval₂_C] at h_loc_22416
    have h0 : P.coeff 0 = 0 := hinj (h_loc_22416.trans (map_zero _).symm)
    exact hP (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_zero])
  · have h1 := Nat.find_min' hex ⟨P.derivative, Polynomial.derivative_ne_zero.2 hd, hD, rfl⟩
    have h2 := Polynomial.natDegree_derivative_lt hd
    omega

private theorem derivation_mv_polynomial_aeval (D : Derivation ℂ (polynomial_index_space_1 g) (polynomial_index_space_1 g)) (f : polynomial_grid g → polynomial_index_space_1 g)
    (P : MvPolynomial (polynomial_grid g) ℂ) :
    D (MvPolynomial.aeval f P) = ∑ s, MvPolynomial.aeval f (MvPolynomial.pderiv s P) * D (f s) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h2 : ∑ s, MvPolynomial.aeval f (p * MvPolynomial.pderiv s (MvPolynomial.X i)) * D (f s) =
        MvPolynomial.aeval f p * D (f i) := by
      rw [Finset.sum_eq_single i (fun s _ hs => by rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hs)]; simp)
        (by simp)]
      simp
    simp only [MvPolynomial.pderiv_mul, map_add, add_mul, Finset.sum_add_distrib, h2]
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      add_comm]
    simp only [map_mul, MvPolynomial.aeval_X]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring

private theorem deriv_eval_eq_eval_derivative {M : ℕ} (N : IndependentRationalCombinations g M) (D : Derivation ℂ (polynomial_index_space_1 g) (polynomial_index_space_1 g))
    (P : Polynomial (MvPolynomial (polynomial_grid g) ℂ)) (z : polynomial_index_space_1 g) :
    D (P.eval₂ (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom z) =
      P.derivative.eval₂ (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom z * D z +
        ∑ i, (P.sum fun n a => z ^ n * MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum (MvPolynomial.pderiv i a)) * D (N.gram_form_eq_quadratic_of_sum i) := by
  have has_deriv_at_radial_eval : P.derivative.eval₂ (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom z =
      P.sum fun n a => MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum a * n * z ^ (n - 1) := by
    rw [Polynomial.derivative_apply, Polynomial.eval₂_sum]
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  rw [has_deriv_at_radial_eval, Polynomial.eval₂_eq_sum]
  simp only [Polynomial.sum_def, map_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.leibniz,
    Derivation.leibniz_pow, derivation_mv_polynomial_aeval, smul_eq_mul, nsmul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ)]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem exists_nonzero_polynomial_representation {M : ℕ} (N : IndependentRationalCombinations g M)
    (halg : ∀ F ∈ bounded_period_subalgebra g M, IsAlgebraic (Algebra.adjoin ℂ (Set.range N.gram_form_eq_quadratic_of_sum)) F) (f : Frame g M)
    (hf : frame_index M f ≠ 0) : ∃ q : MvPolynomial (polynomial_grid g) ℂ, q ≠ 0 ∧
      ∀ x : complex_coordinate_domain g, MvPolynomial.eval (fun i => (N.gram_form_eq_quadratic_of_sum i).1 x) q ≠ 0 → (holomorphic_subalgebra.complement_jacobian N.gram_form_eq_quadratic_of_sum).1 x ≠ 0 := by
  have hθ : ∀ s, theta_constant M (f s) ∈ bounded_period_subalgebra g M := fun s => Algebra.subset_adjoin (derivation_matrix_mem M _)
  choose P _ hPz h_loc_13041 using fun s => exists_nonzero_period_relation N (halg _ (hθ s))
  choose q tan_101 hq using fun s => independent_family_polynomial_eval N (halg _ (eval₂_mem N (P s).derivative (hθ s))) (h_loc_13041 s)
  obtain ⟨q₀, h_ne_157, hq₀⟩ := independent_family_polynomial_eval N (halg _ (Algebra.subset_adjoin (frame_index_mem_subalgebra M f))) hf
  refine ⟨q₀ * ∏ s, q s, mul_ne_zero h_ne_157 (Finset.prod_ne_zero_iff.2 fun s _ => tan_101 s), fun x hx blo_104 => ?_⟩
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hx
  let e : polynomial_grid g → polynomial_index_space_1 g := fun s => (P s).derivative.eval₂ (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom (theta_constant M (f s))
  let c : Matrix (polynomial_grid g) (polynomial_grid g) (polynomial_index_space_1 g) := Matrix.of fun s i =>
    -((P s).sum fun n a => theta_constant M (f s) ^ n * MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum (MvPolynomial.pderiv i a))
  have h_loc_21243 : Matrix.diagonal e * Matrix.of (fun s t => holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (theta_constant M (f s))) =
      c * Matrix.of (fun i t => holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (N.gram_form_eq_quadratic_of_sum i)) := by
    refine Matrix.ext fun s t => ?_
    have h := deriv_eval_eq_eval_derivative N (holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1)) (P s) (theta_constant M (f s))
    rw [hPz s, map_zero] at h
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.of_apply, c, neg_mul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left h.symm
  have wed_100 := congrArg (holomorphic_subalgebra.value_1 x) (congrArg Matrix.det h_loc_21243)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_mul, map_prod] at wed_100
  change _ * (holomorphic_subalgebra.complement_jacobian fun s => theta_constant M (f s)).1 x = _ * (holomorphic_subalgebra.complement_jacobian N.gram_form_eq_quadratic_of_sum).1 x at wed_100
  rw [blo_104, mul_zero, mul_eq_zero, Finset.prod_eq_zero_iff] at wed_100
  rcases wed_100 with ⟨s, -, hs⟩ | h_le_4905
  · exact hq s x (hx.2 s (Finset.mem_univ s)) hs
  · apply hq₀ x hx.1
    change holomorphic_subalgebra.value_1 x (combine_polynomial_indices fun s => theta_constant M (f s)) = 0
    rw [combine_polynomial_indices, map_smul, map_mul]
    change _ • (_ * (holomorphic_subalgebra.complement_jacobian fun s => theta_constant M (f s)).1 x) = 0
    rw [h_le_4905, mul_zero, smul_zero]

private theorem exists_frame_index_ne_zero {M : ℕ} {c : ℝ} (hL : finite_size_condition g c M) :
    ∃ f : Frame g M, frame_index M f ≠ 0 := by
  obtain ⟨K, -, hK⟩ := exp_le_norm_derivation_divergence g hL.pos_of_finite_size
  obtain ⟨C, hC, h_le_3681⟩ := hK M hL.localized_indicator_weight_sub_eq hL.matrix_bound_of_finite_size
  obtain ⟨t, ht⟩ := siegel_coordinates_nonempty (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.matrix_size_of_le le_rfl (symmetric_matrix_of_upper t) ht
  have hpos := lt_of_lt_of_le (mul_pos hC (Real.exp_pos _)) (h_le_3681 _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, derivation_divergence M (Γ.act (symmetric_matrix_of_upper t)) f ≠ 0 := by
    by_contra! H
    rw [show derivation_divergence M (Γ.act (symmetric_matrix_of_upper t)) = 0 from funext H, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hκ⟩ := exists_siegel_lift_with_value hΓ.1 1
  refine ⟨f, fun h0 => hf ?_⟩
  have h1 := frame_index_apply M f x
  rw [h0, hκ, hx, one_pow, one_mul] at h1
  exact h1.symm

private theorem eventually_exists_frame_nonzero_index (h : complex_matrix_condition) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∃ f : Frame g M, frame_index M f ≠ 0 := by
  obtain ⟨c, M₀, hL⟩ := eventually_finite_size_of_matrix_condition h g
  exact ⟨M₀, fun M hM first_period_eq h4 => exists_frame_index_ne_zero (hL M hM first_period_eq h4)⟩

theorem IndependentRationalCombinations.generic_fiber_finite {M : ℕ} {c : ℝ} (hL : finite_size_condition g c M) :
    ∀ (N : IndependentRationalCombinations g M) (y : polynomial_index_space_1 g), y ∈ bounded_period_subalgebra g M →
      ∃ (δ : MvPolynomial (polynomial_grid g) ℂ) (K : ℕ), δ ≠ 0 ∧
        (∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∃ hf : (N.polynomial_grid_values y w₀).Finite, hf.toFinset.card = K) ∧
        (∀ j, DifferentiableOn ℂ (N.polynomial_grid_derivative y j) {w₀ | MvPolynomial.eval w₀ δ ≠ 0}) ∧
        ∀ j, ∃ (C : ℝ) (D : ℕ), ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 →
          ‖N.polynomial_grid_derivative y j w₀‖ ≤ C * (1 + ‖w₀‖) ^ D := by
  intro N y hy
  have halg : ∀ F ∈ bounded_period_subalgebra g M, IsAlgebraic (Algebra.adjoin ℂ (Set.range N.gram_form_eq_quadratic_of_sum)) F :=
    fun F hF => IndependentRationalCombinations.mem_bounded_period_subalgebra hL N F hF
  obtain ⟨δ₀, hδ₀, h_loc_758⟩ := IndependentRationalCombinations.tendsto_period_coordinates hL N
  obtain ⟨C, D, hCD⟩ := IndependentRationalCombinations.exists_polynomial_growth_of_mem_period_algebra hL N y hy
  obtain ⟨f, hf⟩ := exists_frame_index_ne_zero hL
  obtain ⟨map_symplectic_form_1, h_arg_6419, h_le_6852⟩ := exists_nonzero_polynomial_representation N halg f hf
  obtain ⟨P, hP0, h_loc_15097, h_loc_13041⟩ := exists_nonzero_period_relation N (halg y hy)
  obtain ⟨period_lattice_transform, hqd0, h_loc_3709⟩ := independent_family_polynomial_eval N (halg _ (eval₂_mem N P.derivative hy)) h_loc_13041
  have hδ : δ₀ * P.leadingCoeff * period_lattice_transform * map_symplectic_form_1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hδ₀ (Polynomial.leadingCoeff_ne_zero.2 hP0)) hqd0) h_arg_6419
  have hUf : ∀ w₀ : polynomial_grid g → ℂ, MvPolynomial.eval w₀ (δ₀ * P.leadingCoeff * period_lattice_transform * map_symplectic_form_1) ≠ 0 →
      MvPolynomial.eval w₀ δ₀ ≠ 0 ∧ MvPolynomial.eval w₀ P.leadingCoeff ≠ 0 ∧
        MvPolynomial.eval w₀ period_lattice_transform ≠ 0 ∧ MvPolynomial.eval w₀ map_symplectic_form_1 ≠ 0 := by
    intro w₀ hw₀
    simp only [map_mul, mul_ne_zero_iff] at hw₀
    exact ⟨hw₀.1.1.1, hw₀.1.1.2, hw₀.1.2, hw₀.2⟩
  have h_le_3214 : ∀ w₀, N.polynomial_grid_values y w₀ = fiber_values (fun x i => (N.gram_form_eq_quadratic_of_sum i).1 x) y.1 w₀ := fun w₀ =>
    Set.ext fun v => by simp only [IndependentRationalCombinations.polynomial_grid_values, fiber_values, Set.mem_ofPred_eq, funext_iff]
  have hU := is_connected_polynomial_nonzero_locus hδ
  obtain ⟨K, hK, hdiff⟩ := polynomial_relation_of_pointwise_roots (fun x i => (N.gram_form_eq_quadratic_of_sum i).1 x) y.1
    (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const) hU.isPreconnected hU.nonempty P
    (fun x => by rw [← eval_gram_form_apply N P y x, h_loc_15097]; rfl)
    (fun w₀ hw₀ h0 => (hUf w₀ hw₀).2.1 (by simpa [Polynomial.coeff_map] using congrArg (·.coeff P.natDegree) h0))
    (fun x hx => by rw [Polynomial.derivative_map, ← eval_gram_form_apply N P.derivative y x]; exact h_loc_3709 x (hUf _ hx).2.2.1)
    (fun x hx => by
      obtain ⟨r, ψ, hr, h_diff_43, h_ne_zero_999, hψ⟩ := holomorphic_subalgebra.exists_differentiable_local_inverse_1 N.gram_form_eq_quadratic_of_sum x (h_le_6852 x (hUf _ hx).2.2.2)
      refine ⟨r, hr, fun v => holomorphic_subalgebra.exists_countable_compatible_extension y (ψ v), fun v wed_100 =>
        (holomorphic_subalgebra.differentiable_at_extension y (hψ v wed_100).1).comp_differentiableWithinAt v (h_diff_43 v wed_100), ?_, ?_⟩
      · change holomorphic_subalgebra.exists_countable_compatible_extension y (ψ fun i => (N.gram_form_eq_quadratic_of_sum i).1 x) = y.1 x
        rw [h_ne_zero_999]
        exact holomorphic_subalgebra.extend_apply_coe_1 y x
      · intro u hu
        obtain ⟨hu', h_integrable_36⟩ := hψ u hu
        exact ⟨⟨ψ u, hu'⟩, funext h_integrable_36, (holomorphic_subalgebra.extend_apply_coe_1 y ⟨ψ u, hu'⟩).symm⟩)
    (fun w₀ hw₀ s hs => by
      obtain ⟨x₀, φ, hφ, hF⟩ := h_loc_758 w₀ (hUf w₀ hw₀).1 s hs
      exact ⟨x₀, funext fun i => tendsto_nhds_unique (hF _ (coordinate_mem_bounded_period_subalgebra N i))
        ((tendsto_pi_nhds.1 hs i).comp hφ.tendsto_atTop), φ, hφ, hF y hy⟩)
  have hfin : ∀ w₀, (fiber_values (fun x i => (N.gram_form_eq_quadratic_of_sum i).1 x) y.1 w₀).Finite → (N.polynomial_grid_values y w₀).Finite :=
    fun w₀ hf => by rw [h_le_3214]; exact hf
  have htf : ∀ w₀ (h1 : (N.polynomial_grid_values y w₀).Finite) (hf : (fiber_values (fun x i => (N.gram_form_eq_quadratic_of_sum i).1 x) y.1 w₀).Finite),
      h1.toFinset = hf.toFinset := fun w₀ h1 hf => Finset.ext fun v => by
    rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, h_le_3214]
  refine ⟨_, K, hδ, fun w₀ hw₀ => ?_, fun j => hdiff j _ fun w₁ _ hf => ?_, fun j => ?_⟩
  · obtain ⟨hf, hc⟩ := hK w₀ hw₀
    exact ⟨hfin w₀ hf, by rw [htf _ _ hf, hc]⟩
  · rw [IndependentRationalCombinations.polynomial_grid_derivative, dite_eq_left (hfin w₁ hf), htf _ _ hf]
  · refine ⟨K.choose j * max C 0 ^ j, D * j, fun w₀ hw₀ => ?_⟩
    obtain ⟨hf, hc⟩ := hK w₀ hw₀
    rw [IndependentRationalCombinations.polynomial_grid_derivative, dite_eq_left (hfin w₀ hf), htf _ _ hf]
    have hb : ∀ v ∈ hf.toFinset, ‖v‖ ≤ max C 0 * (1 + ‖w₀‖) ^ D := by
      intro v wed_100
      rw [Set.Finite.mem_toFinset] at wed_100
      obtain ⟨x, hx, rfl⟩ := wed_100
      calc ‖y.1 x‖ ≤ C * (1 + ‖fun i => (N.gram_form_eq_quadratic_of_sum i).1 x‖) ^ D := hCD x
        _ ≤ max C 0 * (1 + ‖w₀‖) ^ D := by
          rw [show (fun i => (N.gram_form_eq_quadratic_of_sum i).1 x) = w₀ from hx]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    calc _ ≤ (hf.toFinset.card.choose j : ℝ) * (max C 0 * (1 + ‖w₀‖) ^ D) ^ j := elementary_symmetric_norm_bound _ j hb
      _ = _ := by rw [hc, mul_pow, ← pow_mul, mul_assoc]

theorem IndependentRationalCombinations.exists_nonzero_period_exceptional_polynomial (h : complex_matrix_condition) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ (N : IndependentRationalCombinations g M) (y : polynomial_index_space_1 g), y ∈ bounded_period_subalgebra g M →
      ∃ (δ : MvPolynomial (polynomial_grid g) ℂ) (K : ℕ), δ ≠ 0 ∧
        (∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∃ hf : (N.polynomial_grid_values y w₀).Finite, hf.toFinset.card = K) ∧
        (∀ j, DifferentiableOn ℂ (N.polynomial_grid_derivative y j) {w₀ | MvPolynomial.eval w₀ δ ≠ 0}) ∧
        ∀ j, ∃ (C : ℝ) (D : ℕ), ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 →
          ‖N.polynomial_grid_derivative y j w₀‖ ≤ C * (1 + ‖w₀‖) ^ D := by
  obtain ⟨c, M₀, hL⟩ := eventually_finite_size_of_matrix_condition h g
  exact ⟨M₀, fun M hM first_period_eq h4 => IndependentRationalCombinations.generic_fiber_finite (hL M hM first_period_eq h4)⟩

end w_arith.AbelianHeights_1
