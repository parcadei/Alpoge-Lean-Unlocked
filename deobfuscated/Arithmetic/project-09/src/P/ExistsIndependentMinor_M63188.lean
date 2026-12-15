import P.SumPullbackEqOfBilinearFormEq_M29184

noncomputable section

open Filter Topology

namespace w_arith.Hyperbolic_1.PolynomialFamily

private lemma mem_theta_kernel_iff_eval_zero {k N : ℕ} (g : Fin k → Space_1 N) (V : Space_1 N) :
    V ∈ LinearMap.ker (Matrix.of g).mulVecLin ↔ ∀ a, g a ⬝ᵥ V = 0 := by
  simp [funext_iff, Matrix.mulVec]

private lemma finrank_mul_vec_range {k N : ℕ} (g : Fin k → Space_1 N) (hg : LinearIndependent ℂ g) :
    Module.finrank ℂ (LinearMap.range (Matrix.of g).mulVecLin) = k := by
  have h := LinearIndependent.rank_matrix (M := Matrix.of g) hg
  simpa [Matrix.rank] using h

theorem mul_vec_surjective_of_independent_rows_1 {k N : ℕ} (g : Fin k → Space_1 N) (hg : LinearIndependent ℂ g) :
    Function.Surjective (Matrix.of g).mulVecLin := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_mul_vec_range g hg, Module.finrank_fin_fun]

theorem finrank_mul_vec_ker {k N : ℕ} (g : Fin k → Space_1 N) (hg : LinearIndependent ℂ g) :
    Module.finrank ℂ (LinearMap.ker (Matrix.of g).mulVecLin) = N - k := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.of g).mulVecLin
  rw [finrank_mul_vec_range g hg, Module.finrank_fin_fun] at h
  omega

theorem exi_129 {k N : ℕ} (g : Fin k → Space_1 N) (hg : LinearIndependent ℂ g) :
    ∃ β : Fin k → Fin N, (Matrix.of fun a b => g a (β b)).det ≠ 0 := by
  let c : Fin N → Fin k → ℂ := fun l a => g a l
  have hlo_136 : Submodule.span ℂ (Set.range c) = ⊤ := by
    rw [eq_top_iff]
    rintro w -
    obtain ⟨v, rfl⟩ := mul_vec_surjective_of_independent_rows_1 g hg w
    have : (Matrix.of g).mulVecLin v = ∑ l, v l • c l := by
      ext a
      simp [Matrix.mulVec, dotProduct, c, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  obtain ⟨κ, a, -, commuting_matrix_polynomial_relation, hli⟩ := exists_linearIndependent' ℂ c
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = k := by
    rw [← finrank_span_eq_card hli, commuting_matrix_polynomial_relation, hlo_136, finrank_top, Module.finrank_fin_fun]
  let e : κ ≃ Fin k := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hcols : LinearIndependent ℂ (Matrix.of fun a' b => g a' ((a ∘ e.symm) b)).col := by
    have := hli.comp e.symm e.symm.injective
    convert this using 1
    funext b a'
    rfl
  rw [Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hcols
  exact hcols

theorem linear_independent_of_eval_det_ne_zero {k N : ℕ} (g : Fin k → Space_1 N) (β : Fin k → Fin N)
    (h : (Matrix.of fun a b => g a (β b)).det ≠ 0) : LinearIndependent ℂ g := by
  have hrows : LinearIndependent ℂ (Matrix.of fun a b => g a (β b)).row := by
    rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact h
  apply LinearIndependent.of_comp (LinearMap.funLeft ℂ ℂ β)
  convert hrows using 1
  funext a b
  rfl

variable {N n : ℕ} (C : Cone N n)

theorem membership_of_selected_equations {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) : ∃ μ : Fin C.order_2 → Fin C.count,
    LinearIndependent ℂ (fun a => prime_factors_at_chart (C.eqn (μ a)) y) ∧
    ∀ᶠ z in 𝓝 y, (∀ a, MvPolynomial.eval z (C.eqn (μ a)) = 0) → z ∈ C.homogeneous_system_of_integral_extension := by
  obtain ⟨μ, hμ, h, hh, h_loc_13933⟩ := C.smooth y hy.1 hy.2
  refine ⟨μ, hμ, ?_⟩
  have h1 : ∀ᶠ z in 𝓝 y, MvPolynomial.eval z h ≠ 0 :=
    ((MvPolynomial.continuous_eval h).continuousAt).eventually_ne hh
  have h2 : ∀ᶠ z in 𝓝 y, z ≠ 0 := continuousAt_id.eventually_ne hy.1
  filter_upwards [h1, h2] with z hz h_loc_8439 house_zero_2
  refine ⟨h_loc_8439, fun j => ?_⟩
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (h_loc_13933 j)
  have := congrArg (MvPolynomial.eval z) hc
  simp only [map_mul, map_sum, house_zero_2, mul_zero, Finset.sum_const_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left hz

private lemma chart_gradient_eq_linear_combination {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) : ∃ μ : Fin C.order_2 → Fin C.count,
    LinearIndependent ℂ (fun a => prime_factors_at_chart (C.eqn (μ a)) y) ∧ ∀ j, ∃ c : Fin C.order_2 → ℂ,
      prime_factors_at_chart (C.eqn j) y = ∑ a, c a • prime_factors_at_chart (C.eqn (μ a)) y := by
  obtain ⟨μ, hμ, h, hh, h_loc_13933⟩ := C.smooth y hy.1 hy.2
  refine ⟨μ, hμ, fun j => ?_⟩
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (h_loc_13933 j)
  refine ⟨fun a => (MvPolynomial.eval y h)⁻¹ * MvPolynomial.eval y (c a), ?_⟩
  ext i
  have := congrArg (fun p => MvPolynomial.eval y (MvPolynomial.pderiv i p)) hc
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, hy.2, zero_mul,
    add_zero] at this
  simp only [prime_factors_at_chart, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum, this, inv_mul_cancel_left₀ hh]

private lemma chart_matrix_kernel_eq {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) : ∃ μ : Fin C.order_2 → Fin C.count,
    LinearIndependent ℂ (fun a => prime_factors_at_chart (C.eqn (μ a)) y) ∧
    LinearMap.ker (Matrix.of fun j => prime_factors_at_chart (C.eqn j) y).mulVecLin =
      LinearMap.ker (Matrix.of fun a => prime_factors_at_chart (C.eqn (μ a)) y).mulVecLin := by
  obtain ⟨μ, hμ, hc⟩ := chart_gradient_eq_linear_combination C hy
  refine ⟨μ, hμ, le_antisymm ?_ ?_⟩
  · intro V hV
    rw [mem_theta_kernel_iff_eval_zero] at hV ⊢
    exact fun a => hV (μ a)
  · intro V hV
    rw [mem_theta_kernel_iff_eval_zero] at hV ⊢
    intro j
    obtain ⟨c, hcj⟩ := hc j
    simp [hcj, sum_dotProduct, smul_dotProduct, hV]

theorem chart_kernel_finrank {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) :
    Module.finrank ℂ (LinearMap.ker (Matrix.of fun j => prime_factors_at_chart (C.eqn j) y).mulVecLin) = n + 1 := by
  obtain ⟨μ, hμ, heq⟩ := chart_matrix_kernel_eq C hy
  rw [heq, finrank_mul_vec_ker _ hμ]
  have := C.dim
  omega

theorem opposite_map_iff_gradient_dot_eq_zero {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (μ : Fin C.order_2 → Fin C.count)
    (hμ : LinearIndependent ℂ fun a => prime_factors_at_chart (C.eqn (μ a)) y) (V : Space_1 N) :
    C.HomogeneousOppositeMap y V ↔ ∀ a, prime_factors_at_chart (C.eqn (μ a)) y ⬝ᵥ V = 0 := by
  have hle : LinearMap.ker (Matrix.of fun j => prime_factors_at_chart (C.eqn j) y).mulVecLin ≤
      LinearMap.ker (Matrix.of fun a => prime_factors_at_chart (C.eqn (μ a)) y).mulVecLin := by
    intro W hW
    rw [mem_theta_kernel_iff_eval_zero] at hW ⊢
    exact fun a => hW (μ a)
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [chart_kernel_finrank C hy, finrank_mul_vec_ker _ hμ]
    have := C.dim
    omega)
  constructor
  · intro hV a
    exact hV (μ a)
  · intro hV
    have hmem : V ∈ LinearMap.ker (Matrix.of fun a => prime_factors_at_chart (C.eqn (μ a)) y).mulVecLin := (mem_theta_kernel_iff_eval_zero _ V).2 hV
    rw [← heq, mem_theta_kernel_iff_eval_zero] at hmem
    exact hmem

end w_arith.Hyperbolic_1.PolynomialFamily
