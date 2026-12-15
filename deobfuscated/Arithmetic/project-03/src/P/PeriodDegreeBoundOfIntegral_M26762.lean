module
public import P.DifferentiableMvPolynomialEval_M63977
public import P.LinearIndependentComplexOfAdjoin_M31816
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

section Descent

variable {ι : Type} [Fintype ι]

private theorem period_degree_pow {d : ℕ} {F : polynomial_index_space_1 g} (hF : period_degree_condition d F) (n : ℕ) :
    period_degree_condition (d * n) (F ^ n) := by
  induction n with
  | zero => simpa using constant_has_degree_zero (g := g) 1
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one]
    exact ih.mul hF

private theorem period_degree_prod {κ : Type*} (s : Finset κ) {d : κ → ℕ} {G : κ → polynomial_index_space_1 g}
    (h : ∀ i ∈ s, period_degree_condition (d i) (G i)) : period_degree_condition (∑ i ∈ s, d i) (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant_has_degree_zero (g := g) 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem period_degree_sum {κ : Type*} (s : Finset κ) {d : ℕ} {G : κ → polynomial_index_space_1 g}
    (h : ∀ i ∈ s, period_degree_condition d (G i)) : period_degree_condition d (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using period_degree_zero (g := g) d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem homogeneous_substitution_degree {S : Type*} [CommRing S] [Algebra S (polynomial_index_space_1 g)]
    (h0 : ∀ c : S, period_degree_condition 0 (algebraMap S (polynomial_index_space_1 g) c)) {k : ℕ} {F : ι → polynomial_index_space_1 g}
    (hF : ∀ i, period_degree_condition k (F i)) {e : ℕ} {R : MvPolynomial ι S} (hR : R.IsHomogeneous e) :
    period_degree_condition (k * e) (MvPolynomial.aeval F R) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine period_degree_sum _ fun s hs => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, s i = e := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact (hR.degree_eq_sum_deg_support hs).symm
  have h1 := (h0 (R.coeff s)).mul
    (period_degree_prod Finset.univ fun i _ => period_degree_pow (hF i) (s i))
  rwa [zero_add, ← Finset.mul_sum, exists_weighted_homogeneous_monic_relation] at h1

omit [Fintype ι] in
private theorem exists_monic_integral_relation {S : Type*} [CommRing S] [Algebra S (polynomial_index_space_1 g)]
    {F : ι → polynomial_index_space_1 g} {P : polynomial_index_space_1 g} (h : IsIntegral (Algebra.adjoin S (Set.range F)) P) :
    ∃ (m : ℕ) (R : ℕ → MvPolynomial ι S),
      P ^ m + ∑ j ∈ Finset.range m, MvPolynomial.aeval F (R j) * P ^ j = 0 := by
  obtain ⟨p, hp, hpP⟩ := h
  have hc : ∀ j, ∃ R : MvPolynomial ι S, MvPolynomial.aeval F R = (p.coeff j : polynomial_index_space_1 g) := by
    intro j
    have hj : (p.coeff j : polynomial_index_space_1 g) ∈ (MvPolynomial.aeval (R := S) F).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff j).2
    obtain ⟨R, hR⟩ := hj
    exact ⟨R, hR⟩
  choose R hR using hc
  refine ⟨p.natDegree, R, ?_⟩
  rw [hp.as_sum] at hpP
  simpa [Polynomial.eval₂_finsetSum, hR] using hpP

private theorem period_degree_integral_relation {S : Type*} [CommRing S] [Algebra S (polynomial_index_space_1 g)]
    (h0 : ∀ c : S, period_degree_condition 0 (algebraMap S (polynomial_index_space_1 g) c)) {k T : ℕ} (hk : 0 < k)
    {F : ι → polynomial_index_space_1 g} (hF : ∀ i, period_degree_condition k (F i)) {P : polynomial_index_space_1 g} (hP : period_degree_condition (k * T) P)
    {m : ℕ} {R : ℕ → MvPolynomial ι S}
    (h : P ^ m + ∑ j ∈ Finset.range m, MvPolynomial.aeval F (R j) * P ^ j = 0) :
    P ^ m + ∑ j ∈ Finset.range m,
      MvPolynomial.aeval F (MvPolynomial.homogeneousComponent ((m - j) * T) (R j)) * P ^ j = 0 := by
  classical
  set N := ∑ j ∈ Finset.range m, (R j).totalDegree + 1 with hN
  have h_mem_710 : ∀ j ∈ Finset.range m,
      ∑ e ∈ Finset.range N, MvPolynomial.homogeneousComponent e (R j) = R j := by
    intro j hj
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent (R j)]
    refine (Finset.sum_subset (Finset.range_subset_range.2 ?_) fun e he lie_bracket_eq_zero_of_ne => ?_).symm
    · have := Finset.single_le_sum (f := fun j => (R j).totalDegree) (fun _ _ => Nat.zero_le _) hj
      omega
    · refine MvPolynomial.homogeneousComponent_eq_zero _ _ ?_
      simp only [Finset.mem_range] at lie_bracket_eq_zero_of_ne
      omega
  let G : ℕ → polynomial_index_space_1 g := fun d => (if d = k * T * m then P ^ m else 0) +
    ∑ j ∈ Finset.range m, ∑ e ∈ Finset.range N,
      if k * e + k * T * j = d then MvPolynomial.aeval F (MvPolynomial.homogeneousComponent e (R j)) * P ^ j
      else 0
  have hG : ∀ d, period_degree_condition d (G d) := by
    intro d
    refine period_degree_condition.add ?_ (period_degree_sum _ fun j _ => period_degree_sum _ fun e _ => ?_)
    · split_ifs with hd
      · subst hd
        exact period_degree_pow hP m
      · exact period_degree_zero d
    · split_ifs with hd
      · subst hd
        exact (homogeneous_substitution_degree h0 hF (MvPolynomial.homogeneousComponent_isHomogeneous e (R j))).mul
          (period_degree_pow hP j)
      · exact period_degree_zero d
  set D := k * T * m + k * N + 1 with hD
  have hsum : ∑ d ∈ Finset.range D, G d = 0 := by
    refine Eq.trans ?_ h
    simp only [G, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega)), Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.range D)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    conv_rhs => rw [← h_mem_710 j hj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_ite_eq, ite_eq_left]
    simp only [Finset.mem_range] at hj he ⊢
    have h1 : k * e < k * N := Nat.mul_lt_mul_of_pos_left he hk
    have h2 : k * T * j ≤ k * T * m := Nat.mul_le_mul_left _ hj.le
    omega
  have hz := homogeneous_components_eq_zero hG hsum (k * T * m) (by omega)
  simp only [G] at hz
  rw [← hz]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  rw [Finset.sum_eq_single ((m - j) * T)]
  · rw [ite_eq_left]
    have hl : m = j + (m - j) := by omega
    conv_rhs => rw [hl]
    ring
  · intro e _ he
    rw [ite_eq_right]
    intro pullback_vector_eq
    apply he
    have h4 : e + j * T = m * T := Nat.eq_of_mul_eq_mul_left hk (by linarith)
    rw [Nat.sub_mul]
    omega
  · intro he
    simp only [Finset.mem_range, not_lt] at he
    have := Finset.single_le_sum (f := fun j => (R j).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hj)
    rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega)]
    simp

private theorem residue_character_component_integral {M : ℕ} (hM : 0 < M) : IsIntegral ℚ (residue_character_component M) := by
  have hn : 0 < 8 * M ^ 2 := by positivity
  refine IsIntegral.of_pow hn ?_
  have h1 : residue_character_component M ^ (8 * M ^ 2) = 1 := by
    rw [residue_character_component, ← Complex.exp_nat_mul]
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [show ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I by
      push_cast
      field_simp]
    exact Complex.exp_two_pi_mul_I
  rw [h1]
  exact isIntegral_one

private theorem mem_span_adjoin_residue {M : ℕ} (hM : 0 < M) {s : Set (polynomial_index_space_1 g)} (hs : s ⊆ rational_polynomial_subalgebra g M)
    {x : polynomial_index_space_1 g} (hx : x ∈ rational_polynomial_subalgebra g M) (h : x ∈ Submodule.span ℂ s) :
    x ∈ Submodule.span (IntermediateField.adjoin ℚ {residue_character_component M}) s := by
  set K := IntermediateField.adjoin ℚ {residue_character_component M}
  obtain ⟨t, polynomial_criterion_of_level_bounds, hlo_136, hli⟩ := exists_linearIndependent K s
  rw [← hlo_136]
  by_contra hxt
  have h_loc_8862 : x ∉ t := fun hx' => hxt (Submodule.subset_span hx')
  have hK : LinearIndepOn K id (insert x t) := (linearIndepOn_id_insert h_loc_8862).2 ⟨hli, hxt⟩
  have hmem : ∀ y : ↥(insert x t), (y : polynomial_index_space_1 g) ∈ rational_polynomial_subalgebra g M := by
    intro y
    rcases y.2 with hy | hy
    · rw [hy]
      exact hx
    · exact hs (polynomial_criterion_of_level_bounds hy)
  have hC : LinearIndepOn ℂ id (insert x t) :=
    linear_independent_complex_of_adjoin (g := g) hM _ (fun y : ↥(insert x t) => (y : polynomial_index_space_1 g)) hmem hK
  refine ((linearIndepOn_id_insert h_loc_8862).1 hC).2 ?_
  refine Submodule.span_le.2 (fun y hy => ?_) h
  have hy' : y ∈ Submodule.span K t := hlo_136 ▸ Submodule.subset_span hy
  exact Submodule.span_le_restrictScalars K ℂ t hy'

private theorem is_integral_of_pow_mem_span {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {x : B}
    {m : ℕ} (h : x ^ m ∈ Submodule.span A (Set.range fun j : Fin m => x ^ (j : ℕ))) : IsIntegral A x := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
  refine ⟨Polynomial.X ^ m - ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ),
    Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt c), ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, sub_eq_zero, ← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Algebra.smul_def]

private theorem is_integral_of_integral_closure {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {x : B} (h : IsIntegral (integralClosure R B) x) : IsIntegral R x :=
  isIntegral_trans x h

private theorem period_degree_bound_of_integral {M : ℕ} (hM : 0 < M) {k T : ℕ} (hk : 0 < k) {F : ι → polynomial_index_space_1 g}
    {P : polynomial_index_space_1 g} (hF : ∀ i, F i ∈ rational_polynomial_subalgebra g M ∧ period_degree_condition k (F i)) (hP : P ∈ rational_polynomial_subalgebra g M)
    (h_loc_6280 : period_degree_condition (k * T) P) (hInt : IsIntegral (Algebra.adjoin ℂ (Set.range F)) P) :
    ∃ m : ℕ, P ^ m ∈ Submodule.span (IntermediateField.adjoin ℚ {residue_character_component M})
      {y | ∃ (α : ι →₀ ℕ) (j : ℕ), j < m ∧ y = (∏ i, F i ^ α i) * P ^ j} := by
  obtain ⟨m, R, hR⟩ := exists_monic_integral_relation hInt
  have hRh := period_degree_integral_relation (fun c => constant_has_degree_zero c) hk (fun i => (hF i).2) h_loc_6280 hR
  refine ⟨m, mem_span_adjoin_residue hM ?_ (pow_mem hP m) ?_⟩
  · rintro y ⟨α, j, -, rfl⟩
    exact mul_mem (prod_mem fun i _ => pow_mem (hF i).1 _) (pow_mem hP j)
  · rw [eq_neg_of_add_eq_zero_left hRh]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
    refine Submodule.sum_mem _ fun α _ => ?_
    rw [mul_assoc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, j, Finset.mem_range.1 hj, rfl⟩)

private theorem is_integral_of_monomial_span {M : ℕ} (hM : 0 < M) {F : ι → polynomial_index_space_1 g} {P : polynomial_index_space_1 g} {m : ℕ}
    (h : P ^ m ∈ Submodule.span (IntermediateField.adjoin ℚ {residue_character_component M})
      {y | ∃ (α : ι →₀ ℕ) (j : ℕ), j < m ∧ y = (∏ i, F i ^ α i) * P ^ j}) :
    IsIntegral (Algebra.adjoin ℚ (Set.range F)) P := by
  set C := Algebra.adjoin ℚ (Set.range F)
  have h_loc_623 : ∀ c : IntermediateField.adjoin ℚ {residue_character_component M}, IsIntegral C (algebraMap ℂ (polynomial_index_space_1 g) c) := by
    intro c
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {residue_character_component M}) :=
      IntermediateField.adjoin.finiteDimensional (residue_character_component_integral hM)
    have h1 : IsIntegral ℚ (c : ℂ) := (Algebra.IsIntegral.isIntegral c).algebraMap
    have h2 : IsIntegral ℚ (algebraMap ℂ (polynomial_index_space_1 g) c) := h1.algebraMap
    exact h2.tower_top
  have h_mem_1497 : ∀ y ∈ C, IsIntegral C y := fun y hy => isIntegral_algebraMap (x := (⟨y, hy⟩ : C))
  have h_mem_961 : P ^ m ∈ Submodule.span (integralClosure C (polynomial_index_space_1 g))
      (Set.range fun j : Fin m => P ^ (j : ℕ)) := by
    refine Submodule.span_induction ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _) ?_ h
    · rintro y ⟨α, j, hj, rfl⟩
      have hα : (∏ i, F i ^ α i) ∈ integralClosure C (polynomial_index_space_1 g) :=
        h_mem_1497 _ (prod_mem fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _)
      exact Submodule.smul_mem _ (⟨_, hα⟩ : integralClosure C (polynomial_index_space_1 g))
        (Submodule.subset_span (Set.mem_range_self (⟨j, hj⟩ : Fin m)))
    · intro c y _ hy
      have hc : algebraMap ℂ (polynomial_index_space_1 g) c ∈ integralClosure C (polynomial_index_space_1 g) := h_loc_623 c
      have h1 := Submodule.smul_mem _ (⟨_, hc⟩ : integralClosure C (polynomial_index_space_1 g)) hy
      convert h1 using 1
      change (c : ℂ) • y = algebraMap ℂ (polynomial_index_space_1 g) c * y
      exact Algebra.smul_def (c : ℂ) y
  exact is_integral_of_integral_closure (is_integral_of_pow_mem_span h_mem_961)

end Descent

theorem period_polynomial_of_finite_size {g M : ℕ} {c : ℝ} (hL : finite_size_condition g c M) :
    homogeneous_dependence_of_norm_bound g M := by
  intro ι _ k T F P hF hk hP h_loc_6280 noe_100
  have hM : 0 < M := hL.localized_indicator_weight_sub_eq
  have hInt := bounded_period_elimination hL ι k T F P
    (fun i => ⟨Algebra.subset_adjoin (hF i).1, (hF i).2⟩) hk (Algebra.subset_adjoin hP) h_loc_6280 noe_100
  obtain ⟨m, hm⟩ := period_degree_bound_of_integral hM hk hF hP h_loc_6280 hInt
  obtain ⟨m', R', hR'⟩ := exists_monic_integral_relation (is_integral_of_monomial_span hM hm)
  have h_loc_20570 : ∀ c : ℚ, period_degree_condition 0 (algebraMap ℚ (polynomial_index_space_1 g) c) := fun c => by
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (polynomial_index_space_1 g)]
    exact constant_has_degree_zero _
  have h_loc_12771 := period_degree_integral_relation h_loc_20570 hk (fun i => (hF i).2) h_loc_6280 hR'
  refine ⟨m', fun i => MvPolynomial.homogeneousComponent (i * T) (R' (m' - i)),
    fun i => MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩
  rw [← h_loc_12771]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  dsimp only
  rw [Nat.sub_sub_self (Finset.mem_range.1 hj).le]

theorem eventually_polynomial_of_integral_condition (h : complex_matrix_condition) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    homogeneous_dependence_of_norm_bound g M := by
  obtain ⟨c, M₀, h_loc_3537⟩ := eventually_finite_size_of_matrix_condition h g
  exact ⟨M₀, fun M h_loc_1799 hM h4 => period_polynomial_of_finite_size (h_loc_3537 M h_loc_1799 hM h4)⟩

end w_arith.AbelianHeights_1
