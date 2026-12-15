module
public import P.WittCoefficientConditionOfVariables_M86053

@[expose] public section

noncomputable section
namespace w_arith.V.local_taylor_congruence.Affine
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.local_taylor_congruence.PolynomialWeights
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)

section affine
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s n : ℕ}

variable (p K s n) in
def analytic_witt_lift : WittCoordinateLift p (Option (Fin s)) (AnalyticCoordinateData K n (Fin s)) := fun o => o.elim 1 (exists_universal_support_polynomial p _ K)

variable (K s n) in
abbrev polynomial_coordinate_index_1 : Type := Pol_101 (AnalyticCoordinateData K n (Fin s)) fun _ : Option (Fin s) => n

variable (p K s n) in
abbrev coordinate_complexity_filtration : MultivariatePolynomial_2.Mri_100 (polynomial_coordinate_index_1 K s n) := MultivariatePolynomial_2.weighted_polynomial_filtration_1 _ fun v => -relation_term_weight_2 p v

variable (p K s n) in
abbrev polynomial_coordinate_complexity_filtration : MultivariatePolynomial_2.Mri_100 (polynomial_coordinate_index_1 K s n) :=
  ring_filtration_of_submodules K (relation_term_weight_2 p) fun v : RelationTerm (fun _ : Option (Fin s) => n) =>
    if v.1.1 = none then 0 else relation_term_weight_2 p v

variable (K s) in
def exists_nonzero_integer_specialization : MvPolynomial (Option (Fin s)) K →ₐ[K] MvPolynomial (Fin s) K := aeval fun o => o.elim 1 X

theorem weight_neg_1 {ι : Type} {dep : ι → ℕ} (a : Mat_100 dep) :
    Finsupp.weight (fun v => -relation_term_weight_2 p v) a = -Finsupp.weight (relation_term_weight_2 p) a := by
  have h := weight_const_mul_2 (-1) (relation_term_weight_2 p) a
  simp only [neg_one_mul] at h
  exact h

theorem mem_coordinate_filtration_zero (f : polynomial_coordinate_index_1 K s n) : f ∈ (coordinate_complexity_filtration p K s n).F 0 := by
  refine MultivariatePolynomial_2.mem_weight_filtration_iff_1.2 fun a _ => ?_
  rw [weight_neg_1]
  linarith [multi_index_weight_nonneg (p := p) a]

theorem neg_le_weight_of_mem_support_1 {f : polynomial_coordinate_index_1 K s n} {x : ℤ} (hf : f ∈ (coordinate_complexity_filtration p K s n).F x)
    {a : Mat_100 fun _ : Option (Fin s) => n} (ha : a ∈ f.support) : -x ≤ Finsupp.weight (relation_term_weight_2 p) a := by
  have h1 := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 hf a ha
  rw [weight_neg_1] at h1
  linarith

theorem algebra_map_mem_coordinate_filtration_zero (c : K) : algebraMap K (polynomial_coordinate_index_1 K s n) c ∈ (coordinate_complexity_filtration p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply]
  exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ _

theorem constants_mem_filtration_zero (c : K) : algebraMap K (polynomial_coordinate_index_1 K s n) c ∈ (polynomial_coordinate_complexity_filtration p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  exact constant_mem_filtration (MultivariatePolynomial_2.constant_mem_weight_zero_2 _ _)

theorem universal_witt_coordinate_bound (o : Option (Fin s)) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (coordinate_complexity_filtration p K s n) (-1) m (exists_universal_support_polynomial p (fun _ : Option (Fin s) => n) (AnalyticCoordinateData K n (Fin s)) o) :=
  witt_coefficient_condition_of_variables _ o m fun v _ => by
    rw [neg_one_mul]
    exact MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration _ v

theorem universal_witt_none_bound (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (polynomial_coordinate_complexity_filtration p K s n) 0 m (exists_universal_support_polynomial p (fun _ : Option (Fin s) => n) (AnalyticCoordinateData K n (Fin s)) none) :=
  witt_coefficient_condition_of_variables _ none m fun v wed_100 => by
    have h := variable_mem_weight_filtration_of_add_eq_zero (K := K) (wz := relation_term_weight_2 (dep := fun _ : Fin s => n) p)
      (ws := fun v : RelationTerm (fun _ : Option (Fin s) => n) => if v.1.1 = none then 0 else relation_term_weight_2 p v) v
    simp only [wed_100, if_true] at h
    rw [zero_mul]
    exact h

theorem universal_witt_some_bound (l : Fin s) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (polynomial_coordinate_complexity_filtration p K s n) 1 m (exists_universal_support_polynomial p (fun _ : Option (Fin s) => n) (AnalyticCoordinateData K n (Fin s)) (some l)) :=
  witt_coefficient_condition_of_variables _ (some l) m fun v wed_100 => by
    have h := variable_mem_weight_filtration_of_add_eq_zero (K := K) (wz := relation_term_weight_2 (dep := fun _ : Fin s => n) p)
      (ws := fun v : RelationTerm (fun _ : Option (Fin s) => n) => if v.1.1 = none then 0 else relation_term_weight_2 p v) v
    simp only [wed_100, reduceCtorEq, if_false] at h
    rw [one_mul]
    exact h

theorem witt_filtration_map_constant (w : WittVector p (AnalyticCoordinateData K n (Fin s))) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (coordinate_complexity_filtration p K s n) 0 m (WittVector.map (C : AnalyticCoordinateData K n (Fin s) →+* polynomial_coordinate_index_1 K s n) w) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ _

theorem universal_witt_map_bound (l : Fin s) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (polynomial_coordinate_complexity_filtration p K s n) 1 m
      (WittVector.map (C : AnalyticCoordinateData K n (Fin s) →+* polynomial_coordinate_index_1 K s n) (exists_universal_support_polynomial p (fun _ : Fin s => n) K l)) := by
  intro j _
  rw [WittVector.map_coeff, one_mul]
  refine constant_mem_filtration ?_
  by_cases hj : j < n
  · have hc : (exists_universal_support_polynomial p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [exists_universal_support_polynomial, hj]
    rw [hc]
    exact MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (relation_term_weight_2 p) _
  · have hc : (exists_universal_support_polynomial p (fun _ : Fin s => n) K l).coeff j = 0 := by simp [exists_universal_support_polynomial, hj]
    rw [hc]
    exact zero_mem _

theorem witt_lift_preserves_weight (hn : 0 < n) {A : AnalyticCoordinateData K n (Option (Fin s))} {c : ℕ} (hA : A ∈ weight_filtration_1 p _ K 1 c) :
    ev K _ (analytic_witt_lift p K s n) A ∈ weight_filtration_1 p _ K 1 c := by
  refine mem_weight_filtration_of_le_1 hn ?_ le_rfl
  unfold ev
  refine MultivariatePolynomial_2.Mri_100.aeval_mem_complexity_filtration _ (MultivariatePolynomial_2.monotone_weight_filtration _) (fun a => ?_) (relation_term_weight_2 p) _ _ A (fun v _ => ?_)
    fun a ha => multi_index_weight_le hn (mem_iff_support_weight_le.1 hA a ha)
  · rw [MvPolynomial.algebraMap_eq]
    exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ _
  · rcases v with ⟨⟨o, j⟩, hj⟩
    cases o with
    | none =>
      show (1 : WittVector p (AnalyticCoordinateData K n (Fin s))).coeff j ∈ _
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [WittVector.one_coeff_zero]
        exact MultivariatePolynomial_2.monotone_weight_filtration _ (by simp [relation_term_weight_2]) (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (relation_term_weight_2 p)).one
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    | some l =>
      show (exists_universal_support_polynomial p (fun _ : Fin s => n) K l).coeff j ∈ _
      have hc : (exists_universal_support_polynomial p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [exists_universal_support_polynomial, hj]
      rw [hc]
      exact MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (relation_term_weight_2 p) _

theorem specialization_average_bound (hn : 0 < n) (f : MvPolynomial (Option (Fin s)) K) :
    ev K _ (analytic_witt_lift p K s n) (disjoint_average_norm_dist_bounds p (fun _ : Option (Fin s) => n) K f) =
      disjoint_average_norm_dist_bounds p (fun _ : Fin s => n) K (exists_nonzero_integer_specialization K s f) := by
  have h : (ev K _ (analytic_witt_lift p K s n)).comp (disjoint_average_norm_dist_bounds p (fun _ : Option (Fin s) => n) K) =
      (disjoint_average_norm_dist_bounds p (fun _ : Fin s => n) K).comp (exists_nonzero_integer_specialization K s) := by
    refine algHom_ext fun o => ?_
    have wed_100 : (exists_universal_support_polynomial p (fun _ : Option (Fin s) => n) K o).coeff 0 = X (MultivariatePolynomialCoefficients.box_parametrization_bot (fun _ => hn) o) := by
      rw [← MultivariatePolynomialCoefficients.support_polynomial_top_coeff (p := p) (A := K) (MultivariatePolynomialCoefficients.box_parametrization_bot (fun _ => hn) o)]
      rfl
    rw [AlgHom.comp_apply, AlgHom.comp_apply, disjoint_average_norm_dist_bounds, aeval_X, map_pow, wed_100, ev_variable]
    cases o with
    | none => simp [MultivariatePolynomialCoefficients.box_parametrization_bot, analytic_witt_lift, exists_nonzero_integer_specialization]
    | some l => simp [MultivariatePolynomialCoefficients.box_parametrization_bot, analytic_witt_lift, exists_nonzero_integer_specialization, disjoint_average_norm_dist_bounds]
  exact DFunLike.congr_fun h f

theorem specialization_eq_aeval_one (f : MvPolynomial (Option (Fin s)) K) :
    exists_nonzero_integer_specialization K s f = Polynomial.aeval (1 : MvPolynomial (Fin s) K) (optionEquivLeft K (Fin s) f) := by
  have h : exists_nonzero_integer_specialization K s = ((Polynomial.aeval (R := MvPolynomial (Fin s) K) (1 : MvPolynomial (Fin s) K)).restrictScalars K).comp
      (optionEquivLeft K (Fin s)).toAlgHom := by
    refine algHom_ext fun o => ?_
    cases o <;> simp [exists_nonzero_integer_specialization, optionEquivLeft_apply]
  rw [h, AlgHom.comp_apply]
  rfl

theorem coeff_eq_sum_option_coeff (f : MvPolynomial (Option (Fin s)) K) (m : Fin s →₀ ℕ) :
    (exists_nonzero_integer_specialization K s f).coeff m = ∑ i ∈ (optionEquivLeft K (Fin s) f).support, f.coeff (m.optionElim i) := by
  rw [specialization_eq_aeval_one, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [optionEquivLeft_coeff_coeff]

theorem weight_option_elim_1 (d : Fin s →₀ ℕ) (i : ℕ) :
    Finsupp.weight 1 (d.optionElim i) = i + Finsupp.weight 1 d := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option,
    Finsupp.optionElim_apply_none]
  simp only [Finsupp.optionElim_apply_some]

theorem dehomogenize_ne_zero {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ} (hf : f.IsHomogeneous δ) (h0 : f ≠ 0) :
    exists_nonzero_integer_specialization K s f ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero h0
  have hae : a.some.optionElim (a none) = a := Finsupp.optionElim_some a
  intro hz
  have hc : (exists_nonzero_integer_specialization K s f).coeff a.some = 0 := by simp [hz]
  rw [coeff_eq_sum_option_coeff] at hc
  rw [Finset.sum_eq_single (a none)] at hc
  · rw [hae] at hc
    exact ha hc
  · intro i _ hi
    by_contra eva_108
    have h1 := hf eva_108
    have h2 := hf ha
    rw [← hae, weight_option_elim_1] at h2
    rw [weight_option_elim_1] at h1
    omega
  · intro hnot
    have h3 : ((optionEquivLeft K (Fin s) f).coeff (a none)).coeff a.some =
        f.coeff (a.some.optionElim (a none)) := by simp [optionEquivLeft_coeff_coeff]
    rw [← h3, Polynomial.notMem_support_iff.1 hnot] <;> simp

theorem specialization_total_degree_le_3 {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    (exists_nonzero_integer_specialization K s f).totalDegree ≤ δ := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  have hc := mem_support_iff.1 hm
  rw [coeff_eq_sum_option_coeff] at hc
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have h1 := hf hi
  rw [weight_option_elim_1] at h1
  have h2 : (m.sum fun _ e => e) = Finsupp.weight 1 m := by simp [Finsupp.weight_apply]
  omega

theorem witt_coordinate_evaluation_relation {k N : ℕ} (hN : 0 < N) {Q : AnalyticCoordinateData K n (Fin s)} {Qs : AnalyticCoordinateData K n (Option (Fin s))}
    (nonvanishing_on_closed_ball_of_frequently : ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : WittCoordinateLift p (Fin s) S),
      ev K _ (fun o : Option (Fin s) => o.elim 1 y * x) Qs = (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y Q)
    (I : Mat_100 fun _ : Option (Fin s) => n) (hI : Finsupp.weight (relation_term_weight_2 p) I < N) :
    ∃ (t : Finset (Mat_100 fun _ : Fin s => n)) (c : (Mat_100 fun _ : Fin s => n) → AnalyticCoordinateData K n (Fin s)),
      ev K _ (analytic_witt_lift p K s n) (D p K I Qs) = ∑ J ∈ t, c J * D p K J Q ∧
      ∀ J, c J ≠ 0 → Finsupp.weight (relation_term_weight_2 p) J ≤ Finsupp.weight (relation_term_weight_2 p) I ∧
        c J ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (relation_term_weight_2 p)).F (Finsupp.weight (relation_term_weight_2 p) J) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : WittCoordinateLift p (Option (Fin s)) (polynomial_coordinate_index_1 K s n), e = exists_universal_support_polynomial p _ _ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : WittCoordinateLift p (Fin s) (polynomial_coordinate_index_1 K s n), z = WittCoordinateLift.map C (exists_universal_support_polynomial p _ K) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : WittVector p (polynomial_coordinate_index_1 K s n), u = ∑ i ∈ Finset.range (M + 1), (-e none) ^ i :=
    ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : WittVector p (polynomial_coordinate_index_1 K s n), x = 1 + e none := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : WittCoordinateLift p (Fin s) (polynomial_coordinate_index_1 K s n), y = fun j => (z j + e (some j)) * u := ⟨_, rfl⟩
  obtain ⟨pt, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ : ∃ pt : WittCoordinateLift p (Option (Fin s)) (polynomial_coordinate_index_1 K s n), pt = fun o => o.elim 1 y * x := ⟨_, rfl⟩
  have m1 : Monotone (coordinate_complexity_filtration p K s n).F := MultivariatePolynomial_2.monotone_weight_filtration _
  have he1 : ∀ o, MultivariatePolynomial_2.witt_coefficient_condition (coordinate_complexity_filtration p K s n) (-1) (n - 1) (e o) := fun o => by
    rw [he]; exact universal_witt_coordinate_bound o _
  have h_loc_8439 : ∀ j, MultivariatePolynomial_2.witt_coefficient_condition (coordinate_complexity_filtration p K s n) 0 (n - 1) (z j) := fun j => by
    rw [hz]; exact witt_filtration_map_constant _ _
  have h_loc_23696 : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_coordinate_complexity_filtration p K s n) 0 (n - 1) (e none) := by
    rw [he]; exact universal_witt_none_bound _
  have h_loc_991 : ∀ j, MultivariatePolynomial_2.witt_coefficient_condition (polynomial_coordinate_complexity_filtration p K s n) 1 (n - 1) (e (some j)) := fun j => by
    rw [he]; exact universal_witt_some_bound j _
  have hzJ : ∀ j, MultivariatePolynomial_2.witt_coefficient_condition (polynomial_coordinate_complexity_filtration p K s n) 1 (n - 1) (z j) := fun j => by
    rw [hz]; exact universal_witt_map_bound j _
  have hu1 : MultivariatePolynomial_2.witt_coefficient_condition (coordinate_complexity_filtration p K s n) (-1) (n - 1) (u - 1) := by
    rw [hu, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun i _ => MultivariatePolynomial_2.witt_coefficient_condition.mono m1 ((he1 none).exi_106.pow (i + 1)) ?_
    have : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    push_cast
    linarith
  have hu0 : MultivariatePolynomial_2.witt_coefficient_condition (coordinate_complexity_filtration p K s n) 0 (n - 1) u := by
    have h := (MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer (Φ := coordinate_complexity_filtration p K s n) (m := n - 1)).add (hu1.mono m1 (by norm_num))
    have h2 : (1 : WittVector p (polynomial_coordinate_index_1 K s n)) + (u - 1) = u := by ring
    rwa [h2] at h
  have h_mem_1419 : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_coordinate_complexity_filtration p K s n) 0 (n - 1) u := by
    rw [hu]
    exact MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun i _ => (h_loc_23696.exi_106.pow i).ideal_morphism_transport (mul_zero _)
  have hxJ : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_coordinate_complexity_filtration p K s n) 0 (n - 1) x := by
    rw [hx]
    exact (MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer (Φ := polynomial_coordinate_complexity_filtration p K s n) (m := n - 1)).add h_loc_23696
  have h_le_3447 : ∀ j, MultivariatePolynomial_2.witt_coefficient_condition (coordinate_complexity_filtration p K s n) (-1) (n - 1) ((y - z) j) := fun j => by
    have h : (y - z) j = z j * (u - 1) + e (some j) * u := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact (((h_loc_8439 j).mul hu1).ideal_morphism_transport (by norm_num)).add (((he1 (some j)).mul hu0).ideal_morphism_transport (by norm_num))
  have h_loc_24110 : ∀ j, MultivariatePolynomial_2.witt_coefficient_condition (polynomial_coordinate_complexity_filtration p K s n) 1 (n - 1) ((y - z) j) := fun j => by
    have h : (y - z) j = (z j + e (some j)) * u + -z j := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact ((((hzJ j).add (h_loc_991 j)).mul h_mem_1419).ideal_morphism_transport (add_zero _)).add (hzJ j).exi_106
  have h_loc_24468 : u * x = 1 - (-e none) ^ (M + 1) := by
    rw [hu, hx]
    have h := geom_sum_mul_neg (-e none) (M + 1)
    rwa [sub_neg_eq_add] at h
  obtain ⟨d, hd⟩ : ∃ d : WittCoordinateLift p (Option (Fin s)) (polynomial_coordinate_index_1 K s n), d = WittCoordinateLift.map C (analytic_witt_lift p K s n) + e - pt :=
    ⟨_, rfl⟩
  have h_loc_2131 : ∀ o, MultivariatePolynomial_2.witt_coefficient_condition (coordinate_complexity_filtration p K s n) (-((M + 1 : ℕ) : ℤ)) (n - 1) (d o) := by
    intro o
    cases o with
    | none =>
      have h0 : d none = 0 := by
        simp only [hd, exists_ad_nilpotent_eigenvector_of_row_pairings, hx, Pi.sub_apply, Pi.add_apply, Option.elim_none, one_mul, WittCoordinateLift.map, analytic_witt_lift, map_one]
        ring
      rw [h0]
      exact MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion
    | some j =>
      have h_loc_114 : WittCoordinateLift.map C (analytic_witt_lift p K s n) (some j) = z j := by rw [hz]; rfl
      have h0 : d (some j) = (z j + e (some j)) * (-e none) ^ (M + 1) := by
        simp only [hd, exists_ad_nilpotent_eigenvector_of_row_pairings, Pi.sub_apply, Pi.add_apply, Option.elim_some, h_loc_114, hy]
        linear_combination (-(z j + e (some j))) * h_loc_24468
      rw [h0]
      exact (((h_loc_8439 j).add ((he1 (some j)).mono m1 (by norm_num))).mul ((he1 none).exi_106.pow (M + 1))).ideal_morphism_transport
        (by push_cast; ring)
  have h1 : ev K _ (analytic_witt_lift p K s n) (D p K I Qs) = (ev K _ (pt + d) Qs).coeff I := by
    have hs : pt + d = WittCoordinateLift.map C (analytic_witt_lift p K s n) + e := by rw [hd]; abel
    rw [hs, he, universal_polynomial_coeff]
  have h2 : (ev K _ (pt + d) Qs).coeff I = (ev K _ pt Qs).coeff I := by
    have hs : (eventually_distance_bound_of_rationality p _ K Qs).support ⊆ insert 0 (eventually_distance_bound_of_rationality p _ K Qs).support := Finset.subset_insert _ _
    have hlo_156 : ev K _ d (monomial (0 : Mat_100 fun _ : Option (Fin s) => n) (1 : K)) = 1 := by
      simp [ev, aeval_monomial]
    rw [exists_eval_sub_eq_sum pt d Qs hs, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _), MvPolynomial.coeff_add, degree_zero_1,
      Module.End.one_apply, hlo_156, mul_one]
    have hmem : (∑ J ∈ (insert 0 (eventually_distance_bound_of_rationality p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)) ∈ (coordinate_complexity_filtration p K s n).F (-((M + 1 : ℕ) : ℤ)) := by
      refine sum_mem fun J blo_104 => ?_
      have hm := eval_monomial_mem_weight_filtration (coordinate_complexity_filtration p K s n) m1 algebra_map_mem_coordinate_filtration_zero h_loc_2131 J
      have hle : -((M + 1 : ℕ) : ℤ) * Finsupp.weight (relation_term_weight_2 p) J ≤ -((M + 1 : ℕ) : ℤ) := by
        have := one_le_weight_of_ne_zero (p := p) (Finset.ne_of_mem_erase blo_104)
        nlinarith
      have h := (coordinate_complexity_filtration p K s n).mul (mem_coordinate_filtration_zero (ev K _ pt (D p K J Qs))) (m1 hle hm)
      rwa [zero_add] at h
    have h_loc_8439 : (∑ J ∈ (insert 0 (eventually_distance_bound_of_rationality p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)).coeff I = 0 := by
      by_contra eva_108
      have := neg_le_weight_of_mem_support_1 hmem (mem_support_iff.2 eva_108)
      push_cast at this hI
      omega
    rw [h_loc_8439, add_zero]
  have h4 : ev K _ y Q = ∑ J ∈ (eventually_distance_bound_of_rationality p _ K Q).support, C (D p K J Q) * ev K _ (y - z) (monomial J 1) := by
    have hyz : y = z + (y - z) := by abel
    conv_lhs => rw [hyz]
    rw [exists_eval_sub_eq_sum z (y - z) Q subset_rfl]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hz, eval_map_const, eval_elimination_coordinate]
  refine ⟨(eventually_distance_bound_of_rationality p _ K Q).support,
    fun J => ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ (y - z) (monomial J 1)).coeff I, ?_, ?_⟩
  · rw [h1, h2, exists_ad_nilpotent_eigenvector_of_row_pairings, nonvanishing_on_closed_ball_of_frequently, h4, Finset.mul_sum, coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, coeff_C_mul, mul_comm]
  · intro J hc
    have h_le_3757 : (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) ∈ (polynomial_coordinate_complexity_filtration p K s n).F 0 := by
      have h0 : x.coeff 0 ∈ (polynomial_coordinate_complexity_filtration p K s n).F 0 := by
        have := hxJ 0 (Nat.zero_le _)
        rwa [zero_mul] at this
      have := MultivariatePolynomial_2.Mri_100.pow _ (MultivariatePolynomial_2.Mri_100.pow _ h0 (p ^ (n - 1))) (n * k)
      rwa [mul_zero, mul_zero] at this
    have h_le_6873 := eval_monomial_mem_weight_filtration (polynomial_coordinate_complexity_filtration p K s n) weighted_filtration_monotone_1 constants_mem_filtration_zero h_loc_24110 J
    have h_loc_16511 := eval_monomial_mem_weight_filtration (coordinate_complexity_filtration p K s n) m1 algebra_map_mem_coordinate_filtration_zero h_le_3447 J
    have h_loc_901 := (polynomial_coordinate_complexity_filtration p K s n).mul h_le_3757 h_le_6873
    have h_loc_17640 := (coordinate_complexity_filtration p K s n).mul (mem_coordinate_filtration_zero ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k))) h_loc_16511
    refine ⟨?_, ?_⟩
    · have := neg_le_weight_of_mem_support_1 h_loc_17640 (mem_support_iff.2 hc)
      linarith
    · have hc' := h_loc_901 I
      refine MultivariatePolynomial_2.monotone_weight_filtration _ ?_ hc'
      have : 0 ≤ Finsupp.weight (fun v : RelationTerm (fun _ : Option (Fin s) => n) =>
          if v.1.1 = none then 0 else relation_term_weight_2 p v) I := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        exact Finset.sum_nonneg fun v _ => by
          split_ifs <;> simp only [relation_term_weight_2, nsmul_eq_mul] <;> positivity
      linarith

end affine

end w_arith.V.local_taylor_congruence.Affine

namespace w_arith.V.local_taylor_congruence
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.local_taylor_congruence.PolynomialWeights w_arith.V.local_taylor_congruence.Affine
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)

theorem polynomial_matrix_condition : polynomial_degree_bound_of_degree_condition := by
  intro clear s n k hn
  obtain ⟨κ, hκ⟩ := exists_large_prime_threshold ((s + 1) * (n - 1)) (n * k)
  refine ⟨κ + 2 * (s + 1) * n, fun p _ hp K _ _ _ Q h_ne_zero_368 h_mem_811 => ?_⟩
  classical
  obtain ⟨Qs, h_arg_6595, nonvanishing_on_closed_ball_of_frequently⟩ := clear p K (Fin s) n k Q hn h_mem_811
  have h_loc_22762 : ev K _ (analytic_witt_lift p K s n) Qs = Q := by
    have h1 := nonvanishing_on_closed_ball_of_frequently (AnalyticCoordinateData K n (Fin s)) 1 (exists_universal_support_polynomial p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, eval_elimination_coordinate] at h1
    exact h1
  have h_ne_zero_758 : Qs ≠ 0 := fun h => h_ne_zero_368 (by rw [← h_loc_22762, h, map_zero])
  obtain ⟨h, δ, log_height_linear_family, hhom, h_loc_10344, h_loc_11879⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s))
    (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) h_ne_zero_758 h_arg_6595 le_rfl
  have hlo_136 := exists_filtered_derivative_representation h_arg_6595 (homogeneous_transform_mem (fun _ => hn) hhom) h_loc_11879
  obtain ⟨G, hG⟩ : ∃ G : Set (AnalyticCoordinateData K n (Fin s)), G = {x | ∃ J : Mat_100 fun _ : Fin s => n,
      finrank_adjoin_le_card_of_galois_labels p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ weight_filtration_1 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} := ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : Mat_100 fun _ : Option (Fin s) => n, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ weight_filtration_1 p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (analytic_witt_lift p K s n) (D p K I Qs * A) ∈ Submodule.span K G := by
    intro I hI A hA
    have hI' : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := multi_index_weight_le (p := p) hn hI'
    obtain ⟨t, c, parabolic_lie_automorphism_exp_of_nilpotent_ad, hc⟩ := witt_coordinate_evaluation_relation (k := k) (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1)
      (Nat.succ_pos _) nonvanishing_on_closed_ball_of_frequently I (by push_cast at hw ⊢; linarith)
    rw [map_mul, parabolic_lie_automorphism_exp_of_nilpotent_ad, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h_loc_7048 : c J = 0
    · rw [h_loc_7048, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J h_loc_7048
    have hA' : A ∈ weight_filtration_1 p _ K 1 (κ : ℝ) := mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hA a ha).trans (by exact_mod_cast h_loc_10344)
    have h1 : c J ∈ weight_filtration_1 p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := mem_weight_filtration_of_le_1 hn hcF (hJI.trans hw)
    have h2 := mul_mem_weight_filtration_add_2 h1 (witt_lift_preserves_weight hn hA')
    refine Submodule.subset_span ?_
    rw [hG]
    refine ⟨J, (rank_le_of_weight_bound hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (analytic_witt_lift p K s n) A, mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (analytic_witt_lift p K s n) (disjoint_average_norm_dist_bounds p (fun _ : Option (Fin s) => n) K h) ∈ Submodule.span K G := by
    refine (Submodule.span_le
      (p := (Submodule.span K G).comap (ev K _ (analytic_witt_lift p K s n)).toLinearMap)).2 ?_ hlo_136
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [specialization_average_bound hn] at hσ
  subst hG
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : Mat_100 fun _ : Fin s => n, finrank_adjoin_le_card_of_galois_labels p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ weight_filtration_1 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : AnalyticCoordinateData K n (Fin s)) = A * D p K J Q := by
    intro i
    exact (g i).2
  choose J blo_104 A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, exists_nonzero_integer_specialization K s h, dehomogenize_ne_zero hhom log_height_linear_family,
    (specialization_total_degree_le_3 hhom).trans (h_loc_10344.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨blo_104 i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end w_arith.V.local_taylor_congruence
