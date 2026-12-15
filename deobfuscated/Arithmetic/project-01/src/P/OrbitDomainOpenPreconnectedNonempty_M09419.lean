import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.MemAdjointIffLatticePair_M02552
import P.AdmissibleSubobjectAction_M57335
import P.ContDiffAtSmulFderivApply_M06798

set_option linter.unusedSectionVars false
open Module Matrix ComplexArithmetic.K is_dependent_over_set int_106
noncomputable section
namespace finite_place_sum.K.DifferentialGeneratingSystem

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem polydisc_matrix_is_symm (u : ZeroFreePolydisc g) : (cont_diff_at_smul_fderiv_apply u).IsSymm := IsSymm.ext fun i j => by simp [cont_diff_at_smul_fderiv_apply, Sym2.eq_swap]

theorem adjoint_approximation_iff_im_pos_def {u : ZeroFreePolydisc g} : Adj_101 (cont_diff_at_smul_fderiv_apply u) ↔ ∀ x : Fin g → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (cont_diff_at_smul_fderiv_apply u).map Complex.im *ᵥ x :=
  ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨polydisc_matrix_is_symm u,
    .of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => by simp [cont_diff_at_smul_fderiv_apply, Sym2.eq_swap]) fun x hx => by
      simpa using h x hx⟩⟩

theorem differentiable_jacobian_entry (i j : Fin g) : Differentiable ℂ fun u : ZeroFreePolydisc g => cont_diff_at_smul_fderiv_apply u i j := by
  simp only [cont_diff_at_smul_fderiv_apply, of_apply]; fun_prop

theorem exists_polydisc_of_symmetric (h : Ω.IsSymm) (c : ℂ) : ∃ u : ZeroFreePolydisc g, u.1 = c ∧ cont_diff_at_smul_fderiv_apply u = Ω :=
  ⟨(c, Sym2.lift ⟨fun i j => Ω i j, fun i j => (h.apply i j).symm⟩), rfl, by ext i j; simp [cont_diff_at_smul_fderiv_apply]⟩

theorem orbit_domain_open_preconnected_nonempty : IsOpen {u : ZeroFreePolydisc g | Adj_101 (cont_diff_at_smul_fderiv_apply u)} ∧ IsPreconnected {u : ZeroFreePolydisc g | Adj_101 (cont_diff_at_smul_fderiv_apply u)} ∧
    {u : ZeroFreePolydisc g | Adj_101 (cont_diff_at_smul_fderiv_apply u)}.Nonempty := by
  refine ⟨isOpen_iff_mem_nhds.2 fun u hu => ?_, Convex.isPreconnected fun u hu v wed_100 a b a0 exi_122 norm_bound_operator_action => ?_, ?_⟩
  · obtain ⟨c, c0, hc⟩ := exists_pos_lower_bound_of_pos_def hu.2
    have h1 : ∀ᶠ x in nhds u, ∀ i j, |((cont_diff_at_smul_fderiv_apply x).map Complex.im - (cont_diff_at_smul_fderiv_apply u).map Complex.im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((Complex.continuous_im.comp (differentiable_jacobian_entry i j).continuous).tendsto u) (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    filter_upwards [h1] with v wed_100
    refine adjoint_approximation_iff_im_pos_def.2 fun x hx => ?_
    have h2 : |x ⬝ᵥ ((cont_diff_at_smul_fderiv_apply v).map Complex.im - (cont_diff_at_smul_fderiv_apply u).map Complex.im) *ᵥ x| ≤ c / 2 * (∑ i, |x i|) * ∑ i, |x i| := by
      refine abs_dot_product_le_sum_abs _ _ fun i => ?_
      change |((cont_diff_at_smul_fderiv_apply v).map Complex.im - (cont_diff_at_smul_fderiv_apply u).map Complex.im) i ⬝ᵥ x| ≤ _
      rw [dotProduct_comm]
      exact abs_dot_product_le_sum_abs _ _ fun j => wed_100 i j
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have s : 0 < ∑ i, |x i| := (abs_pos.2 hi).trans_le
      (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    rw [sub_mulVec, dotProduct_sub] at h2
    have := hc x
    have := mul_pos c0 (mul_pos s s)
    nlinarith [neg_abs_le (x ⬝ᵥ (cont_diff_at_smul_fderiv_apply v).map Complex.im *ᵥ x - x ⬝ᵥ (cont_diff_at_smul_fderiv_apply u).map Complex.im *ᵥ x)]
  · refine adjoint_approximation_iff_im_pos_def.2 fun x hx => ?_
    have e : (cont_diff_at_smul_fderiv_apply (a • u + b • v)).map Complex.im = a • (cont_diff_at_smul_fderiv_apply u).map Complex.im + b • (cont_diff_at_smul_fderiv_apply v).map Complex.im := by
      ext i j; simp [cont_diff_at_smul_fderiv_apply]
    have h1 := adjoint_approximation_iff_im_pos_def.1 hu x hx
    have h2 := adjoint_approximation_iff_im_pos_def.1 wed_100 x hx
    rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    rcases a0.eq_or_lt with rfl | a1
    · obtain rfl : b = 1 := by linarith
      simpa using h2
    · positivity
  · obtain ⟨u, -, hu⟩ := exists_polydisc_of_symmetric (Ω := diagonal fun _ : Fin g => Complex.I) (isSymm_diagonal _) 0
    refine ⟨u, polydisc_matrix_is_symm u, ?_⟩
    rw [hu, diagonal_map (by simp)]
    simpa using PosDef.one

theorem adjoint_orbit_locus_eq : common_zero_iff_of_span_eq r '' {u : ZeroFreePolydisc g | Adj_101 (cont_diff_at_smul_fderiv_apply u)} = relation_locus g r := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, _, hu, Complex.exp_ne_zero _, rfl⟩
  · rintro ⟨W, c, h, c0, rfl⟩
    obtain ⟨u, h1, rfl⟩ := exists_polydisc_of_symmetric h.1 (Complex.log c)
    exact ⟨u, h, by rw [common_zero_iff_of_span_eq, h1, Complex.exp_log c0]⟩

theorem analytic_on_nhd_orbit_domain : AnalyticOnNhd ℂ (common_zero_iff_of_span_eq r) {u : ZeroFreePolydisc g | Adj_101 (cont_diff_at_smul_fderiv_apply u)} := by
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, Differentiable ℂ fun u : ZeroFreePolydisc g => eve_101 (cont_diff_at_smul_fderiv_apply u) (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b)) i := by
    intro i
    simp only [eve_101, dotProduct, mulVec, Pi.add_apply]
    exact (Differentiable.fun_sum fun j _ => (differentiable_jacobian_entry i j).mul_const _).add_const _
  simp only [common_zero_iff_of_span_eq, integral_field_realization_norm_of_coords, EvenAutomorphicFunctionConditions, Pi.smul_apply, smul_eq_mul]
  refine AnalyticOnNhd.mul (analytic_on_nhd_of_differentiable_on_1 orbit_domain_open_preconnected_nonempty.1 (by fun_prop))
    (AnalyticOnNhd.mul (analytic_on_nhd_of_differentiable_on_1 orbit_domain_open_preconnected_nonempty.1 ?_) (differentiable_matrix_family orbit_domain_open_preconnected_nonempty.1
      (fun i j => (differentiable_jacobian_entry i j).differentiableOn) (differentiable_pi.2 hp).differentiableOn fun _ h => h))
  refine differentiable_ex_2.comp_differentiableOn ?_
  simp only [dotProduct]
  exact (Differentiable.fun_sum fun i _ => (hp i).const_mul _).differentiableOn

theorem multiple_representative_mem_lattice {m : ℕ} (b : FiniteRelationWitnesses (Fin g) m) : m • exists_coordinate_slice_degree_lt_three b ∈ NondegenerateAdjointRepresentation (Fin g) := by
  refine mem_adjoint_iff_lattice_pair.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [exists_coordinate_slice_degree_lt_three, lattice_pair_index]; field_simp
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [exists_coordinate_slice_degree_lt_three, lattice_pair_index]; field_simp

theorem dyadic_coordinate_reduction {θ : ℂ → auxiliary_index_type (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0, ThetaAdditionLaw (fun t : ℚ => ex t) (θ s)) {j : ℕ}
    (h : ∀ a, 2 ^ (j + 2) • a ∈ NondegenerateAdjointRepresentation _ → HasDerivAt (θ · a) 0 0) {x e : auxiliary_index_type (Fin g)} (hx : 2 ^ (j + 3) • x ∈ NondegenerateAdjointRepresentation _)
    (he : 2 • e ∈ NondegenerateAdjointRepresentation _) : HasDerivAt (fun s => θ s x * θ s (x + e) ^ 3) 0 0 := by
  let a : Fin 4 → auxiliary_index_type (Fin g) := ![(2 : ℚ) • x + (3 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e]
  have m : ∀ i (b : FiniteRelationWitnesses (Fin g) 2), 2 ^ (j + 2) • (a i + exists_coordinate_slice_degree_lt_three b) ∈ NondegenerateAdjointRepresentation _ := fun i b => by
    have shifted_commutator_sandwich_eq_zero : 2 ^ (j + 2) • exists_coordinate_slice_degree_lt_three b ∈ NondegenerateAdjointRepresentation _ := by
      rw [pow_succ, mul_smul]; exact nsmul_mem (multiple_representative_mem_lattice b) _
    have mul_106 : 2 ^ (j + 2) • (1 / 2 : ℚ) • e ∈ NondegenerateAdjointRepresentation _ := by
      convert nsmul_mem he (2 ^ j) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ]; push_cast; module
    rw [smul_add]
    refine add_mem ?_ shifted_commutator_sandwich_eq_zero
    fin_cases i
    · convert add_mem hx (nsmul_mem mul_106 3) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ, a]; simp; module
    all_goals exact mul_106
  have d : HasDerivAt (fun s => ((2 : ℂ) ^ g)⁻¹ * ∑ b : FiniteRelationWitnesses (Fin g) 2, ex (auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (∑ j, a j) : ℚ) *
      ∏ i, θ s (a i + exists_coordinate_slice_degree_lt_three b)) 0 0 := by
    have := (HasDerivAt.fun_sum (u := Finset.univ) fun (b : FiniteRelationWitnesses (Fin g) 2) _ =>
      (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => h _ (m i b)).const_mul
        (ex (auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (∑ j, a j) : ℚ))).const_mul ((2 : ℂ) ^ g)⁻¹
    simpa using this
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [t] with s hs
  have e0 : a 0 - (2 : ℚ)⁻¹ • ∑ j, a j = x := by simp [a, Fin.sum_univ_four]; module
  have e1 : (1 / 2 : ℚ) • e - (2 : ℚ)⁻¹ • ∑ j, a j = -(x + e) := by simp [a, Fin.sum_univ_four]; module
  rw [← hs.exists_shift_norm_prod_ge a, Fin.prod_univ_four, e0]
  change _ = _ * (_ * (_ * θ s ((1 / 2 : ℚ) • e - _) * θ s ((1 / 2 : ℚ) • e - _) * θ s ((1 / 2 : ℚ) • e - _)))
  rw [e1, hs.affine_map_intertwines.even, Fintype.card_fin]
  field_simp

theorem theta_derivative_vanishing {θ : ℂ → auxiliary_index_type (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0, ThetaAdditionLaw (fun t : ℚ => ex t) (θ s))
    (p : coefficient_order_condition 2 (θ 0)) (a : ∀ a, DifferentiableAt ℂ (θ · a) 0)
    (h : ∀ a, 4 • a ∈ NondegenerateAdjointRepresentation _ → deriv (θ · a) 0 = 0) : ∀ a, derivation_y_eq a → deriv (θ · a) 0 = 0 := by
  have key : ∀ (j : ℕ) x, 2 ^ (j + 2) • x ∈ NondegenerateAdjointRepresentation _ → HasDerivAt (θ · x) 0 0 := by
    intro j
    induction j with
    | zero => exact fun x hx => (a x).hasDerivAt.congr_deriv (h x hx)
    | succ j ih =>
      intro x hx
      obtain ⟨e, he, ne⟩ := p x
      have hy : 2 ^ (j + 3) • (x + e) ∈ NondegenerateAdjointRepresentation _ := by
        rw [smul_add, pow_succ 2 (j + 2), mul_smul _ _ e]
        exact add_mem hx (nsmul_mem he _)
      have d1 := dyadic_coordinate_reduction t ih hy (e := 0) (by simp)
      have d2 := dyadic_coordinate_reduction t ih hx he
      simp only [add_zero] at d1
      have u1 := (((a (x + e)).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d1
      have map_zeta_ratio_inv_action : deriv (θ · (x + e)) 0 = 0 := by
        have : 4 * θ 0 (x + e) ^ 3 * deriv (θ · (x + e)) 0 = 0 := by refine Eq.trans ?_ u1; push_cast; ring
        simpa [ne] using this
      have mem_subfield_of_algebraic_sequence := (((a x).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d2
      have determinant_product_equations_of_fintype : deriv (θ · x) 0 = 0 := by simpa [map_zeta_ratio_inv_action, ne] using mem_subfield_of_algebraic_sequence
      exact (a x).hasDerivAt.congr_deriv determinant_product_equations_of_fintype
  rintro x ⟨j, hj⟩
  refine (key j x ?_).deriv
  rw [pow_add, mul_comm, mul_smul]
  exact nsmul_mem hj _

end finite_place_sum.K.DifferentialGeneratingSystem

end
