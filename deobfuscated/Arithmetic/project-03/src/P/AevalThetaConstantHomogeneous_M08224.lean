module
public import P.AevalSmulOfIsHomogeneous_M80592
public import P.WittFiltrationFinsetProd_M50026

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial w_arith.AnalyticHypotheses

variable {g : ℕ}

private theorem radial_aeval_monomial {σ : Type*} (v : σ → ℂ) (m : σ →₀ ℕ) (c : ℚ) :
    (aeval (fun a => Polynomial.C (v a) * Polynomial.X) (monomial m c) : Polynomial ℂ) =
      Polynomial.C (aeval v (monomial m c)) * Polynomial.X ^ m.degree := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.degree_apply]
  simp only [mul_pow, Finset.prod_mul_distrib, ← Polynomial.C_pow, Finset.prod_pow_eq_pow_sum,
    Polynomial.algebraMap_apply, map_mul, map_prod, mul_assoc]

private theorem coeff_radial_aeval_eq_homogeneous_component {σ : Type*} (v : σ → ℂ) (P : MvPolynomial σ ℚ) (k : ℕ) :
    (aeval (fun a => Polynomial.C (v a) * Polynomial.X) P : Polynomial ℂ).coeff k =
      aeval v (homogeneousComponent k P) := by
  classical
  rw [homogeneousComponent_apply, map_sum, Finset.sum_filter]
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [radial_aeval_monomial, Polynomial.coeff_C_mul_X_pow]
  by_cases h : m.degree = k
  · simp only [h, ↓reduceIte]
  · simp only [h, Ne.symm h, ↓reduceIte]

private theorem eval_radial_aeval {σ : Type*} (v : σ → ℂ) (P : MvPolynomial σ ℚ) (t : ℂ) :
    (aeval (fun a => Polynomial.C (v a) * Polynomial.X) P : Polynomial ℂ).eval t =
      aeval (fun a => t * v a) P := by
  have h := comp_aeval_apply (f := fun a => Polynomial.C (v a) * Polynomial.X)
    ((Polynomial.aeval t).restrictScalars ℚ) P
  rw [AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval] at h
  rw [h]
  refine congrArg (fun w => aeval w P) (funext fun a => ?_)
  simp only [AlgHom.restrictScalars_apply, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply]
  exact mul_comm _ _

private theorem aeval_theta_constant_homogeneous {M : ℕ} (P : MvPolynomial (Der_100 g M) ℚ) (x : complex_coordinate_domain g) :
    (aeval (theta_constant M) P).1 x = aeval (fun a => x.1 none * theta_value_at_level M (matrix_of_coordinates x.1) a) P := by
  have h := comp_aeval_apply (f := theta_constant (g := g) M) ((holomorphic_subalgebra.value_1 x).restrictScalars ℚ) P
  rw [AlgHom.restrictScalars_apply] at h
  change holomorphic_subalgebra.value_1 x _ = _
  rw [h]
  exact congrArg (fun w => aeval w P) (funext fun a => theta_coordinate_apply M a x)

private theorem span_theta_constants_eq {M : ℕ} {s : Finset (polynomial_index_space_1 g)}
    (hs : (rational_polynomial_subalgebra g M : Set (polynomial_index_space_1 g)) =
      Submodule.span (Algebra.adjoin ℚ (Set.range (theta_constant (g := g) M))) (s : Set (polynomial_index_space_1 g)))
    (f : Frame g M) :
    ∃ q : Polynomial (MvPolynomial (Der_100 g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (matrix_size_bound_3 g * (q.natDegree - i))) ∧
      ∀ τ, Siegel_1 τ →
        (q.map (aeval (R := ℚ) (theta_value_at_level M τ)).toRingHom).eval (derivation_divergence M τ f) = 0 := by
  classical
  set A := Algebra.adjoin ℚ (Set.range (theta_constant (g := g) M))
  have hint : IsIntegral A (frame_index M f) := by
    refine isIntegral_of_smul_mem_submodule (Submodule.span A (s : Set (polynomial_index_space_1 g))) ?_
      (Submodule.fg_span s.finite_toSet) _ fun n hn => ?_
    · intro h
      have h1 : (1 : polynomial_index_space_1 g) ∈ (rational_polynomial_subalgebra g M : Set (polynomial_index_space_1 g)) := (rational_polynomial_subalgebra g M).one_mem
      rw [hs, h] at h1
      exact one_ne_zero ((Submodule.mem_bot A).mp h1)
    · have hn' : n ∈ (rational_polynomial_subalgebra g M : Set (polynomial_index_space_1 g)) := by rw [hs]; exact hn
      rw [← SetLike.mem_coe, ← hs, smul_eq_mul]
      exact (rational_polynomial_subalgebra g M).mul_mem (frame_index_mem_subalgebra                  M f) hn'
  obtain ⟨p, projection_intertwines_matrix, hp⟩ := hint
  have hrep : ∀ i, ∃ P : MvPolynomial (Der_100 g M) ℚ,
      aeval (theta_constant M) P = ((p.coeff i : A) : polynomial_index_space_1 g) := by
    intro i
    have h : ((p.coeff i : A) : polynomial_index_space_1 g) ∈ Algebra.adjoin ℚ (Set.range (theta_constant (g := g) M)) :=
      (p.coeff i).2
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    obtain ⟨P, hP⟩ := h
    exact ⟨P, hP⟩
  choose P hP using hrep
  set n := p.natDegree with hn
  set d := matrix_size_bound_3 g with hd
  let P' : ℕ → MvPolynomial (Der_100 g M) ℚ := fun i => if i = n then 1 else P i
  have hP' : ∀ i, aeval (theta_constant M) (P' i) = ((p.coeff i : A) : polynomial_index_space_1 g) := by
    intro i
    by_cases hi : i = n
    · rw [hi]
      show aeval (theta_constant M) (if n = n then 1 else P n) = _
      simp only [↓reduceIte, map_one]
      rw [hn, projection_intertwines_matrix.coeff_natDegree, OneMemClass.coe_one]
    · simp only [P', hi, ↓reduceIte, hP]
  set q : Polynomial (MvPolynomial (Der_100 g M) ℚ) :=
    ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (homogeneousComponent (d * (n - i)) (P' i)) with h_arg_1052
  have hq : ∀ j, q.coeff j =
      if j ∈ Finset.range (n + 1) then homogeneousComponent (d * (n - j)) (P' j) else 0 := by
    intro j
    rw [h_arg_1052, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have module_condition_of_extension : q.coeff n = 1 := by
    rw [hq]
    simp [P']
  have log_height_nat_cast_le_finrank_mul : q.natDegree = n := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [module_condition_of_extension]; exact one_ne_zero)
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hq]
    simp only [Finset.mem_range, ite_eq_right_iff]
    intro h
    omega
  refine ⟨q, ?_, fun j => ?_, fun τ hτ => ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, log_height_nat_cast_le_finrank_mul, module_condition_of_extension]
  · rw [hq, log_height_nat_cast_le_finrank_mul]
    split_ifs
    · exact homogeneousComponent_isHomogeneous _ _
    · exact isHomogeneous_zero _ _ _
  · set v := theta_value_at_level M τ
    set J := derivation_divergence M τ f
    let Φ : MvPolynomial (Der_100 g M) ℚ → Polynomial ℂ :=
      fun Q => aeval (fun a => Polynomial.C (v a) * Polynomial.X) Q
    have hR : ∑ i ∈ Finset.range (n + 1), Φ (P' i) * (Polynomial.C J * Polynomial.X ^ d) ^ i = 0 := by
      refine Polynomial.funext fun t => ?_
      obtain ⟨x, h_loc_24550, hxt⟩ := exists_siegel_lift_with_value hτ t
      have h0 := congrArg (holomorphic_subalgebra.value_1 x) hp
      rw [Polynomial.eval₂_eq_sum_range, map_sum, map_zero] at h0
      rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_mul, eval_radial_aeval, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow]
      have h1 := aeval_theta_constant_homogeneous (P' i) x
      rw [h_loc_24550, hxt, hP'] at h1
      have h2 := frame_index_apply M f x
      rw [h_loc_24550, hxt] at h2
      change _ = (((p.coeff i : A) : polynomial_index_space_1 g)).1 x * ((frame_index M f).1 x) ^ i
      rw [h1, h2, mul_comm (t ^ d)]
    have hc := congrArg (fun r : Polynomial ℂ => r.coeff (d * n)) hR
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
    rw [Polynomial.eval_map, Polynomial.eval₂_finsetSum, ← hc]
    refine Finset.sum_congr rfl fun i hi => ?_
    have combine_arithmetic_bounds : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.eval₂_monomial, mul_pow, ← Polynomial.C_pow, ← pow_mul, ← mul_assoc,
      Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C, ← mul_tsub, coeff_radial_aeval_eq_homogeneous_component]
    simp only [Nat.mul_le_mul_left d combine_arithmetic_bounds, ↓reduceIte]
    rfl

theorem matrix_condition_of_finite_submodules {g M : ℕ} (hfin : field_level_condition g M) : matrix_dimension_condition g M := by
  obtain ⟨s, hs⟩ := hfin
  exact dedekind_fiber.exists_homogeneous_annihilator fun f => span_theta_constants_eq hs f

theorem dedekind_fiber_of_intermediate_field (hf : eventual_level_conditions_at_multiples_of_four) : dedekind_fiber.monic_theta_relation_for_divergence := by
  intro g _
  obtain ⟨M₁, hM₁⟩ := hf g
  refine ⟨4 * (M₁ + 1), by positivity, fun M hM hdvd f => ?_⟩
  have h_le_5598 : 4 ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hle : M₁ ≤ M := (by omega : M₁ ≤ 4 * (M₁ + 1)).trans (Nat.le_of_dvd hM hdvd)
  obtain ⟨s, hs⟩ := (hM₁ M hM hle h_le_5598).1
  exact span_theta_constants_eq hs f

theorem abelian_height_bound_of_polynomial_bound (hf : eventual_level_conditions_at_multiples_of_four) : arithmetic_matrix_condition_6 :=
  dedekind_fiber.polynomial_lifting_condition_holds (dedekind_fiber_of_intermediate_field hf)

end w_arith.AbelianHeights_1
