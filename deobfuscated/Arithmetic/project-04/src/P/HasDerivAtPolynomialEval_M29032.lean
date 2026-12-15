import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.EvalSmulOfHomogeneous_M19806

noncomputable section

open Metric Set Filter Topology MvPolynomial

namespace w_arith.Hyperbolic_1.Log_1.PolynomialCurveDerivatives

def coordinate_direction_derivation {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Space_1 R) :
    Derivation ℂ (MvPolynomial (Fin N) ℂ) (MvPolynomial (Fin N) ℂ) :=
  ∑ l, (∑ i, MvPolynomial.C (c i) * σ i l) • pderiv l

theorem directional_derivative_eq_sum {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Space_1 R)
    (P : MvPolynomial (Fin N) ℂ) :
    coordinate_direction_derivation σ c P = ∑ l, (∑ i, MvPolynomial.C (c i) * σ i l) * pderiv l P := by
  simp [coordinate_direction_derivation]

theorem eval_directional_derivative_eq_dot {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Space_1 R)
    (P : MvPolynomial (Fin N) ℂ) (z : Space_1 N) :
    eval z (coordinate_direction_derivation σ c P) = prime_factors_at_chart P z ⬝ᵥ coordinate_representation_binop σ z c := by
  simp only [directional_derivative_eq_sum, map_sum, map_mul, eval_C, prime_factors_at_chart, coordinate_representation_binop, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem eval_directional_derivation {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Space_1 R) (P : MvPolynomial (Fin N) ℂ) (z : Space_1 N) :
    eval z (coordinate_direction_derivation σ c P) = ∑ i, c i * eval z (∑ j, σ i j * pderiv j P) := by
  simp only [directional_derivative_eq_sum, map_sum, map_mul, eval_C, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem has_deriv_at_polynomial_eval {N : ℕ} {g : ℂ → Space_1 N} {V : Space_1 N} {t : ℂ} (hg : HasDerivAt g V t)
    (P : MvPolynomial (Fin N) ℂ) : HasDerivAt (fun s => eval (g s) P) (prime_factors_at_chart P (g t) ⬝ᵥ V) t := by
  obtain ⟨L, hL, h_loc_24748⟩ := AnalyticMaps.exists_strict_fderiv_eval_dot_product P (g t)
  have h := hL.hasFDerivAt.comp_hasDerivAt t hg
  rw [h_loc_24748] at h
  exact h

private theorem iterated_derivative_along_curve {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Space_1 R)
    {g : ℂ → Space_1 N} {U : Set ℂ} (hU : IsOpen U) (hg : ∀ t ∈ U, HasDerivAt g (coordinate_representation_binop σ (g t) c) t)
    (k : ℕ) : ∀ (P : MvPolynomial (Fin N) ℂ), ∀ t ∈ U,
      iteratedDeriv k (fun s => eval (g s) P) t = eval (g t) ((coordinate_direction_derivation σ c)^[k] P) := by
  induction k with
  | zero => intro P t _; simp
  | succ k ih =>
    intro P t ht
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih (coordinate_direction_derivation σ c P) t ht]
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [hU.mem_nhds ht] with s hs
    rw [(has_deriv_at_polynomial_eval (hg s hs) P).deriv, eval_directional_derivative_eq_dot]

private theorem deriv_polynomial_along_flow {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Space_1 R)
    {g : ℂ → Space_1 N} (hg : ∀ t ∈ ball (0 : ℂ) 3, HasDerivAt g (coordinate_representation_binop σ (g t) c) t)
    (P : MvPolynomial (Fin N) ℂ) {a b : ℂ} {r : ℝ} (hsub : ball a r ⊆ ball 0 3) (hb : b ∈ ball a r)
    (h : ∀ k, eval (g a) ((coordinate_direction_derivation σ c)^[k] P) = 0) : eval (g b) P = 0 := by
  have ha : a ∈ ball (0 : ℂ) 3 := hsub (mem_ball_self (pos_of_mem_ball hb))
  have hd : DifferentiableOn ℂ (fun s => eval (g s) P) (ball a r) := fun s hs =>
    (has_deriv_at_polynomial_eval (hg s (hsub hs)) P).differentiableAt.differentiableWithinAt
  rw [← Complex.taylorSeries_eq_on_ball' hb hd]
  simp [iterated_derivative_along_curve σ c isOpen_ball hg _ P a ha, h]

private theorem gradient_dot_tangent_eq_zero (hC : analytic_section_differentiability_condition) {N n : ℕ} (C : Cone N n) {P : MvPolynomial (Fin N) ℂ}
    (hP : ∀ z ∈ C.homogeneous_system_of_integral_extension, eval z P = 0) {z : Space_1 N} (hz : z ∈ C.homogeneous_system_of_integral_extension) {V : Space_1 N} (hV : C.HomogeneousOppositeMap z V) :
    prime_factors_at_chart P z ⬝ᵥ V = 0 := by
  obtain ⟨eval_weighted_homogeneous_smul_1, ⟨V₀, hframe⟩, hlo_136, to_homogeneous_elimination_data, -⟩ := (hC N n C).2.2 z hz
  obtain ⟨L, hL, h_loc_24748⟩ := AnalyticMaps.exists_strict_fderiv_eval_dot_product P z
  obtain ⟨χ, hχ, h_loc_14253, exi_115⟩ := to_homogeneous_elimination_data V₀ hframe
  have h_le_4882 : χ 0 = z := by simpa [first_jet_vectors] using congrFun h_loc_14253 0
  have exists_det_difference_representation : ∀ a, L ((Fin.cons z V₀ : Fin (n + 1) → Space_1 N) a) = 0 := by
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · have h1 : HasDerivAt (fun s : ℂ => s • z) z 1 := by
        simpa using (hasDerivAt_id (1 : ℂ)).smul_const z
      have hd : HasDerivAt (fun s : ℂ => eval (s • z) P) (L z) 1 :=
        hL.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℂ) h1 (by simp)
      have house_zero_2 : (fun s : ℂ => eval (s • z) P) =ᶠ[𝓝 1] fun _ => 0 := by
        filter_upwards [eventually_ne_nhds one_ne_zero] with s hs
        exact hP _ (eval_weighted_homogeneous_smul_1 s hs).1
      simpa using hd.unique ((hasDerivAt_const (1 : ℂ) (0 : ℂ)).congr_of_eventuallyEq house_zero_2)
    · have hj : fderiv ℂ χ 0 (drop_nonpos_of_zero_direction j) = V₀ j := by simpa [first_jet_vectors] using congrFun h_loc_14253 j.succ
      have h1 : HasDerivAt (fun s : ℂ => s • (drop_nonpos_of_zero_direction j : Space_1 n)) (drop_nonpos_of_zero_direction j) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const (drop_nonpos_of_zero_direction j : Space_1 n)
      have h2 : HasDerivAt (fun s : ℂ => χ (s • drop_nonpos_of_zero_direction j)) (fderiv ℂ χ 0 (drop_nonpos_of_zero_direction j)) 0 :=
        hχ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h1 (by simp)
      have hd : HasDerivAt (fun s : ℂ => eval (χ (s    • drop_nonpos_of_zero_direction j)) P) (L (fderiv ℂ χ 0 (drop_nonpos_of_zero_direction j))) 0 :=
        hL.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)   h2 (by simp [h_le_4882])
      have ht : Tendsto (fun s : ℂ => s • (drop_nonpos_of_zero_direction j : Space_1 n)) (𝓝 0) (𝓝 0) := by
        have hc : Continuous fun s : ℂ => s • (drop_nonpos_of_zero_direction j : Space_1 n) := continuous_id.smul continuous_const
        simpa using hc.tendsto 0
      have house_zero_2 : (fun s : ℂ => eval (χ (s • drop_nonpos_of_zero_direction j)) P) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [ht.eventually exi_115] with s hs
        exact hP _ hs.1
      have := hd.unique ((hasDerivAt_const (0 : ℂ) (0  : ℂ)).congr_of_eventuallyEq house_zero_2)
      simpa [hj] using this
  have hle : Submodule.span ℂ (Set.range (Fin.cons z V₀ : Fin (n + 1) → Space_1 N)) ≤
      LinearMap.ker (L : Space_1 N →ₗ[ℂ] ℂ) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact exists_det_difference_representation a
  rw [← h_loc_24748]
  exact hle (hlo_136 _ hframe V hV)

private theorem directional_derivative_vanishes (hC : analytic_section_differentiability_condition) {N n : ℕ} (C : Pair N n) (c : Space_1 C.R)
    {P : MvPolynomial (Fin N) ℂ} (hP : ∀ z ∈ C.homogeneous_system_of_integral_extension, eval z P = 0) :
    ∀ z ∈ C.homogeneous_system_of_integral_extension, eval z (coordinate_direction_derivation C.field c P) = 0 := fun z hz => by
  rw [eval_directional_derivative_eq_dot]
  exact gradient_dot_tangent_eq_zero hC C.toCone hP hz ((C.fibre z hz).1 c)

private theorem eval_iterate_derivation_eq_zero (hC : analytic_section_differentiability_condition) {N n : ℕ} (C : Pair N n) (c : Space_1 C.R) (k : ℕ) :
    ∀ {P : MvPolynomial (Fin N) ℂ}, (∀ z ∈ C.homogeneous_system_of_integral_extension, eval z P = 0) →
      ∀ z ∈ C.homogeneous_system_of_integral_extension, eval z ((coordinate_direction_derivation C.field c)^[k] P) = 0 := by
  induction k with
  | zero => intro P hP; simpa using hP
  | succ k ih =>
    intro P hP
    rw [Function.iterate_succ_apply]
    exact ih (directional_derivative_vanishes hC C c hP)

theorem map_one_mem_insert_zero (hC : analytic_section_differentiability_condition) {N n : ℕ} (C : Pair N n) (c : Space_1 C.R) (g : ℂ → Space_1 N)
    (hg : ∀ t ∈ Metric.ball (0 : ℂ) 3, HasDerivAt g (coordinate_representation_binop C.field (g t) c) t) (h0 : g 0 ∈ C.homogeneous_system_of_integral_extension) :
    g 1 ∈ insert 0 C.homogeneous_system_of_integral_extension := by
  by_cases h1 : g 1 = 0
  · exact Set.mem_insert_iff.mpr (Or.inl h1)
  refine Set.mem_insert_iff.mpr (Or.inr ⟨h1, fun j => ?_⟩)
  have hmem : (1 : ℂ) ∈ ball (0 : ℂ) 3 := by rw [mem_ball, dist_zero_right, norm_one]; norm_num
  exact deriv_polynomial_along_flow C.field c hg _ subset_rfl hmem fun k =>
    eval_iterate_derivation_eq_zero hC C c k (fun z hz => hz.2 j) _ h0

private def pair_polynomials {N n : ℕ} (C : Pair N n) : Set (MvPolynomial (Fin N) ℂ) :=
  {P | ∃ Q ∈ Ideal.span (Set.range C.transform_ideal_list_2), ∀ z ∈ C.homogeneous_system_of_integral_extension, eval z P = eval z Q}

private theorem mem_pair_ideal_of_mem_span {N n : ℕ} {C : Pair N n} {Q : MvPolynomial (Fin N) ℂ}
    (hQ : Q ∈ Ideal.span (Set.range C.transform_ideal_list_2)) : Q ∈ pair_polynomials C :=
  ⟨Q, hQ, fun _ _ => rfl⟩

private theorem mem_of_eq_on_zero_locus {N n : ℕ} {C : Pair N n} {P P' : MvPolynomial (Fin N) ℂ}
    (hP : P ∈ pair_polynomials C) (h : ∀ z ∈ C.homogeneous_system_of_integral_extension, eval z P' = eval z P) : P' ∈ pair_polynomials C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  exact ⟨Q, hQ, fun z hz => (h z hz).trans (hPQ z hz)⟩

private theorem polynomial_space_add_mem {N n : ℕ} {C : Pair N n} {P P' : MvPolynomial (Fin N) ℂ}
    (hP : P ∈ pair_polynomials C) (hP' : P' ∈ pair_polynomials C) : P + P' ∈ pair_polynomials C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  obtain ⟨Q', hQ', hPQ'⟩ := hP'
  exact ⟨Q + Q', add_mem hQ hQ', fun z hz => by simp [hPQ z hz, hPQ' z hz]⟩

private theorem mul_mem_differential_ideal {N n : ℕ} {C : Pair N n} (A : MvPolynomial (Fin N) ℂ)
    {P : MvPolynomial (Fin N) ℂ} (hP : P ∈ pair_polynomials C) : A * P ∈ pair_polynomials C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  exact ⟨A * Q, Ideal.mul_mem_left _ A hQ, fun z hz => by simp [hPQ z hz]⟩

private theorem derivation_generator_mem {N n : ℕ} (C : Pair N n) (c : Space_1 C.R) (l : Fin C.s) :
    coordinate_direction_derivation C.field c (C.transform_ideal_list_2 l) ∈ pair_polynomials C := by
  choose A hA using fun i => C.the_104 i l
  refine mem_of_eq_on_zero_locus (P := ∑ i, MvPolynomial.C (c i) * ∑ l', A i l' * C.transform_ideal_list_2 l')
    (mem_pair_ideal_of_mem_span (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
      (Ideal.sum_mem _ fun l' _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l', rfl⟩)))) fun z hz => ?_
  rw [eval_directional_derivation, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hA i z hz, map_mul, eval_C]

private theorem derivation_mem_of_mem_span {N n : ℕ} (C : Pair N n) (c : Space_1 C.R)
    {Q : MvPolynomial (Fin N) ℂ} (hQ : Q ∈ Ideal.span (Set.range C.transform_ideal_list_2)) :
    coordinate_direction_derivation C.field c Q ∈ pair_polynomials C := by
  induction hQ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact derivation_generator_mem C c l
  | zero => simpa using mem_pair_ideal_of_mem_span (Ideal.zero_mem _)
  | add x y _ _ hx hy => simpa using polynomial_space_add_mem hx hy
  | smul a x hx ih =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact polynomial_space_add_mem (mul_mem_differential_ideal a ih)
      (mem_pair_ideal_of_mem_span (Ideal.mul_mem_right _ _ hx))

private theorem derivation_mem_differential_ideal {N n : ℕ} (hC : analytic_section_differentiability_condition) (C : Pair N n) (c : Space_1 C.R)
    {P : MvPolynomial (Fin N) ℂ} (hP : P ∈ pair_polynomials C) : coordinate_direction_derivation C.field c P ∈ pair_polynomials C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  have hsplit : coordinate_direction_derivation C.field c P = coordinate_direction_derivation C.field c (P - Q) + coordinate_direction_derivation C.field c Q := by
    rw [← map_add, sub_add_cancel]
  rw [hsplit]
  refine polynomial_space_add_mem (mem_of_eq_on_zero_locus (mem_pair_ideal_of_mem_span (Ideal.zero_mem _))
    fun z hz => ?_) (derivation_mem_of_mem_span C c hQ)
  rw [directional_derivative_vanishes hC C c (fun w hw => by simp [hPQ w hw]) z hz, map_zero]

private theorem eval_zero_of_mem_span {N n : ℕ} {C : Pair N n} {Q : MvPolynomial (Fin N) ℂ}
    (hQ : Q ∈ Ideal.span (Set.range C.transform_ideal_list_2)) {z : Space_1 N} (hz : ∀ l, eval z (C.transform_ideal_list_2 l) = 0) : eval z Q = 0 := by
  have hle : Ideal.span (Set.range C.transform_ideal_list_2) ≤ RingHom.ker (eval z) := by
    rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact hz l
  exact hle hQ

theorem solution_at_one_mem_insert_zero (hC : analytic_section_differentiability_condition) {N n : ℕ} (C : Pair N n) (c : Space_1 C.R) (g : ℂ → Space_1 N)
    (hg : ∀ t ∈ Metric.ball (0 : ℂ) 3, HasDerivAt g (coordinate_representation_binop C.field (g t) c) t) (h0 : g 0 ∈ C.paired_bounds_of_parity_reduction) :
    g 1 ∈ insert 0 C.paired_bounds_of_parity_reduction := by
  rcases Set.mem_insert_iff.mp (map_one_mem_insert_zero hC C c g hg h0.1) with h1 | h1
  · exact Set.mem_insert_iff.mpr (Or.inl h1)
  refine Set.mem_insert_iff.mpr (Or.inr ⟨h1, ?_⟩)
  by_contra hb
  simp only [not_exists, ne_eq, not_not] at hb
  obtain ⟨l, hl⟩ := h0.2
  apply hl
  have hsub : ball (1 : ℂ) 2 ⊆ ball 0 3 := by
    intro t ht
    rw [mem_ball, dist_eq_norm] at ht
    rw [mem_ball, dist_zero_right]
    have := norm_sub_norm_le t 1
    rw [norm_one] at this
    linarith
  have hmem : (0 : ℂ) ∈ ball (1 : ℂ) 2 := by rw [mem_ball, dist_comm, dist_zero_right, norm_one]; norm_num
  have h_loc_11490 : ∀ k, (coordinate_direction_derivation C.field c)^[k] (C.transform_ideal_list_2 l) ∈ pair_polynomials C := by
    intro k
    induction k with
    | zero => exact mem_pair_ideal_of_mem_span (Ideal.subset_span ⟨l, rfl⟩)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact derivation_mem_differential_ideal hC C c ih
  refine deriv_polynomial_along_flow C.field c hg (C.transform_ideal_list_2 l) hsub hmem fun k => ?_
  obtain ⟨Q, hQ, hPQ⟩ := h_loc_11490 k
  rw [hPQ _ h1, eval_zero_of_mem_span hQ hb]

end w_arith.Hyperbolic_1.Log_1.PolynomialCurveDerivatives
