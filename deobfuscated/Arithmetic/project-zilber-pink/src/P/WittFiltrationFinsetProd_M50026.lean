module
public import P.CombineIndicesAlgebraMap_M91756
public import P.ConstantHasDegreeZero_M75388

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g : ℕ}

private theorem period_degree_one : period_degree_condition 0 (1 : polynomial_index_space_1 g) :=
  ⟨fun _ => 1, fun x => by rw [pow_zero, one_mul]; rfl⟩

private theorem period_degree_condition.witt_filtration_finset_prod {ι : Type*} (t : Finset ι) (deg : ι → ℕ) (F : ι → polynomial_index_space_1 g)
    (hF : ∀ i ∈ t, period_degree_condition (deg i) (F i)) : period_degree_condition (∑ i ∈ t, deg i) (∏ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact period_degree_one
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem period_degree_condition.pol_100 {ι : Type*} (t : Finset ι) {d : ℕ} (F : ι → polynomial_index_space_1 g)
    (hF : ∀ i ∈ t, period_degree_condition d (F i)) : period_degree_condition d (∑ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact period_degree_zero d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem frame_index_degree_1 (M : ℕ) (f : Frame g M) : period_degree_condition (matrix_size_bound_3 g) (frame_index M f) :=
  ⟨fun τ => derivation_divergence M τ f, frame_index_apply M f⟩

private theorem period_degree_condition.period_degree_nat_mul {d : ℕ} (n : ℤ) {F : polynomial_index_space_1 g} (hF : period_degree_condition d F) :
    period_degree_condition d ((n : polynomial_index_space_1 g) * F) := by
  have h := (constant_has_degree_zero (g := g) (n : ℂ)).mul hF
  rwa [map_intCast, zero_add] at h

theorem period_degree_of_multiplicities (M : ℕ) (n : (Der_100 g 2 → Der_100 g M) → ℤ) :
    period_degree_condition (4 ^ g) (polynomial_index_of_multiplicities M n) := by
  refine period_degree_condition.pol_100 _ _ fun σ _ => period_degree_condition.period_degree_nat_mul _ ?_
  have hσ : (rank_reindex_matrix M σ).1 = ∏ s, theta_constant M (σ s) := by
    rw [rank_reindex_matrix]
    exact SubmonoidClass.coe_finsetProd _ _
  have hc : (∑ _s : Der_100 g 2, (1 : ℕ)) = 4 ^ g := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, ← mul_pow]
    norm_num
  rw [hσ, ← hc]
  exact period_degree_condition.witt_filtration_finset_prod _ _ _ fun s _ => theta_constant_period_degree M (σ s)

private theorem homogeneous_eq_zero_of_sum_eq_zero {s : Finset ℕ} (E : ℕ) {F : ℕ → polynomial_index_space_1 g}
    (hF : ∀ d ∈ s, period_degree_condition (d + E) (F d)) (h : ∑ d ∈ s, F d = 0) : ∀ d ∈ s, F d = 0 := by
  classical
  choose! f hf using hF
  intro d hd
  refine Subtype.ext (funext fun x => ?_)
  have hτ : Siegel_1 (matrix_of_coordinates x.1) := x.2
  have hp : (∑ d ∈ s, Polynomial.C (f d (matrix_of_coordinates x.1)) * Polynomial.X ^ (d + E)) = 0 := by
    refine Polynomial.funext fun κ => ?_
    obtain ⟨y, hy, h_arg_594⟩ := exists_siegel_lift_with_value hτ κ
    have h2 := map_sum (w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 y) F s
    rw [h, map_zero] at h2
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum]
    refine Eq.trans ?_ h2.symm
    refine Finset.sum_congr rfl fun d' hd' => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    change _ = (F d').1 y
    rw [hf d' hd' y, hy, h_arg_594, mul_comm]
  have hc := congrArg (fun p => Polynomial.coeff p (d + E)) hp
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single d (fun d' _ eva_108 => ite_eq_right (by omega)) (fun hn => absurd hd hn), ite_eq_left rfl] at hc
  change (F d).1 x = 0
  rw [hf d hd x, hc, mul_zero]

theorem period_degree_condition.integral_relation_of_relatively_closed {s : Finset ℕ} {F : ℕ → polynomial_index_space_1 g}
    (hF : ∀ d ∈ s, period_degree_condition d (F d)) (h : ∑ d ∈ s, F d = 0) : ∀ d ∈ s, F d = 0 :=
  homogeneous_eq_zero_of_sum_eq_zero 0 hF h

theorem relative_degree_algebra_map {d : ℕ} {F : polynomial_index_space_1 g} (hF : period_degree_condition d F) :
    relative_degree_bound_2 d (algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F) :=
  ⟨0, F, 1, one_ne_zero, hF, period_degree_one, by rw [map_one, mul_one]⟩

private theorem relative_degree_bound_zero (d : ℕ) : relative_degree_bound_2 d (0 : relative_polynomial g) :=
  ⟨0, 0, 1, one_ne_zero, period_degree_zero _, period_degree_one, by rw [zero_mul, map_zero]⟩

private theorem relative_degree_bound_one : relative_degree_bound_2 0 (1 : relative_polynomial g) := by
  have h := relative_degree_algebra_map (g := g) period_degree_one
  rwa [map_one] at h

theorem relative_degree_bound_2.mul {d e : ℕ} {x y : relative_polynomial g} (hx : relative_degree_bound_2 d x)
    (hy : relative_degree_bound_2 e y) : relative_degree_bound_2 (d + e) (x * y) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hxe⟩ := hx
  obtain ⟨e₂, P', Q', hQ', hP', h_arg_7738, h_loc_11337⟩ := hy
  refine ⟨e₁ + e₂, P * P', Q * Q', mul_ne_zero hQ hQ', ?_, hQf.mul h_arg_7738, ?_⟩
  · convert hP.mul hP' using 1
    omega
  · rw [map_mul, map_mul, ← hxe, ← h_loc_11337]
    ring

theorem relative_degree_bound_2.add {d : ℕ} {x y : relative_polynomial g} (hx : relative_degree_bound_2 d x)
    (hy : relative_degree_bound_2 d y) : relative_degree_bound_2 d (x + y) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hxe⟩ := hx
  obtain ⟨e₂, P', Q', hQ', hP', h_arg_7738, h_loc_11337⟩ := hy
  refine ⟨e₁ + e₂, P * Q' + P' * Q, Q * Q', mul_ne_zero hQ hQ', ?_, hQf.mul h_arg_7738, ?_⟩
  · refine period_degree_condition.add ?_ ?_
    · convert hP.mul h_arg_7738 using 1
      omega
    · convert hP'.mul hQf using 1
      omega
  · rw [map_add, map_mul, map_mul, map_mul, ← hxe, ← h_loc_11337]
    ring

theorem relative_degree_bound_2.period_degree_nat_mul {d : ℕ} (n : ℤ) {x : relative_polynomial g} (hx : relative_degree_bound_2 d x) :
    relative_degree_bound_2 d ((n : relative_polynomial g) * x) := by
  obtain ⟨e, P, Q, hQ, hP, hQf, hxe⟩ := hx
  exact ⟨e, (n : polynomial_index_space_1 g) * P, Q, hQ, hP.period_degree_nat_mul n, hQf, by rw [map_mul, map_intCast, mul_assoc, hxe]⟩

private theorem relative_degree_bound_2.witt_filtration_finset_prod {ι : Type*} (t : Finset ι) (deg : ι → ℕ) (x : ι → relative_polynomial g)
    (hx : ∀ i ∈ t, relative_degree_bound_2 (deg i) (x i)) :
    relative_degree_bound_2 (∑ i ∈ t, deg i) (∏ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact relative_degree_bound_one
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).mul (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem relative_degree_bound_2.pol_100 {ι : Type*} (t : Finset ι) {d : ℕ} (x : ι → relative_polynomial g)
    (hx : ∀ i ∈ t, relative_degree_bound_2 d (x i)) : relative_degree_bound_2 d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact relative_degree_bound_zero d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem relative_degree_bound_2.pow {w : ℕ} {x : relative_polynomial g} (hx : relative_degree_bound_2 w x) (n : ℕ) :
    relative_degree_bound_2 (n * w) (x ^ n) := by
  induction n with
  | zero =>
    rw [zero_mul, pow_zero]
    exact relative_degree_bound_one
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hx

theorem relative_degree_of_weighted_homogeneous {σ : Type*} {w : σ → ℕ} {x : σ → relative_polynomial g}
    (hx : ∀ s, relative_degree_bound_2 (w s) (x s)) {G : MvPolynomial σ ℤ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous w d) : relative_degree_bound_2 d (aeval x G) := by
  classical
  rw [aeval_def, eval₂_eq]
  refine relative_degree_bound_2.pol_100 _ _ fun m hm => ?_
  rw [eq_intCast]
  refine relative_degree_bound_2.period_degree_nat_mul _ ?_
  rw [← hG (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
  exact relative_degree_bound_2.witt_filtration_finset_prod _ (fun i => m i • w i) (fun i => x i ^ m i) fun i _ => by
    rw [smul_eq_mul]
    exact (hx i).pow (m i)

theorem relative_degree_bound_2.integral_relation_of_relatively_closed {s : Finset ℕ} {x : ℕ → relative_polynomial g}
    (hx : ∀ d ∈ s, relative_degree_bound_2 d (x d)) (h : ∑ d ∈ s, x d = 0) : ∀ d ∈ s, x d = 0 := by
  classical
  choose! e P Q hQ hP hQf hxq using hx
  have hR : ∀ d ∈ s, period_degree_condition (d + ∑ d' ∈ s, e d') (P d * ∏ d' ∈ s.erase d, Q d') := by
    intro d hd
    convert (hP d hd).mul (period_degree_condition.witt_filtration_finset_prod (s.erase d) e Q fun d' hd' =>
      hQf d' (Finset.mem_of_mem_erase hd')) using 1
    rw [← Finset.add_sum_erase s e hd]
    omega
  have hxR : ∀ d ∈ s, x d * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (∏ d' ∈ s, Q d') =
      algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (P d * ∏ d' ∈ s.erase d, Q d') := by
    intro d hd
    rw [← Finset.mul_prod_erase s Q hd, map_mul, map_mul, ← mul_assoc, hxq d hd]
  have hsum : ∑ d ∈ s, P d * ∏ d' ∈ s.erase d, Q d' = 0 := by
    apply IsFractionRing.injective (polynomial_index_space_1 g) (relative_polynomial g)
    rw [map_sum, map_zero, ← Finset.sum_congr rfl hxR, ← Finset.sum_mul, h, zero_mul]
  have h_ne_zero_368 : algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (∏ d' ∈ s, Q d') ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective (polynomial_index_space_1 g) (relative_polynomial g))]
    exact Finset.prod_ne_zero_iff.mpr hQ
  intro d hd
  have hd' := hxR d hd
  rw [homogeneous_eq_zero_of_sum_eq_zero _ hR hsum d hd, map_zero] at hd'
  exact (mul_eq_zero.mp hd').resolve_right h_ne_zero_368

theorem aeval_weighted_component_eq_zero_2 {σ : Type*} {w : σ → ℕ} {x : σ → relative_polynomial g}
    (hx : ∀ s, relative_degree_bound_2 (w s) (x s)) {G : MvPolynomial σ ℤ} (hG : aeval x G = 0) (m : ℕ) :
    aeval x (weightedHomogeneousComponent w m G) = 0 := by
  classical
  have hsub : (Function.support fun n => weightedHomogeneousComponent w n G) ⊆
      ((G.support.image (Finsupp.weight w) : Finset ℕ) : Set ℕ) := by
    intro n hn
    by_contra hnt
    exact hn (weightedHomogeneousComponent_eq_zero' n G fun d hd hdn =>
      hnt (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdn⟩)))
  have hG' := sum_weightedHomogeneousComponent w G
  rw [finsum_eq_sum_of_support_subset _ hsub] at hG'
  have hsum : ∑ n ∈ G.support.image (Finsupp.weight w), aeval x (weightedHomogeneousComponent w n G) = 0 := by
    rw [← map_sum, hG', hG]
  by_cases hm : m ∈ G.support.image (Finsupp.weight w)
  · exact relative_degree_bound_2.integral_relation_of_relatively_closed
      (fun n _ => relative_degree_of_weighted_homogeneous hx (weightedHomogeneousComponent_isWeightedHomogeneous n G)) hsum m hm
  · rw [weightedHomogeneousComponent_eq_zero' m G fun d hd hdm => hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

end w_arith.AbelianHeights_1
