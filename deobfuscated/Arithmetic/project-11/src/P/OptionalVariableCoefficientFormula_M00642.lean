import P.WittCoefficientConditionOfVariables_M76233
import P.WittLiftExtOfAeval_M95777

noncomputable section

namespace ExplicitBounds_1.PolynomialDifferential_3
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open IntegralPolynomialModel (polynomial_coordinate_index polynomial_tower_condition)

section weights
variable {p : ℕ} [Fact p.Prime]

private theorem weight_const_mul_2 {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, mul_left_comm]

theorem multi_index_weight_le {ι : Type} {n : ℕ} (hn : 0 < n) {a : Mat_100 fun _ : ι => n}
    {c : ℕ} (h : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ c) : Finsupp.weight (relation_term_weight_2 p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  exact_mod_cast (normalized_weight_le_iff hn a c).1 h

theorem rank_le_of_weight_bound {ι : Type} {n : ℕ} (hn : 0 < n) {a : Mat_100 fun _ : ι => n}
    {c : ℕ} (h : Finsupp.weight (relation_term_weight_2 p) a ≤ c * (p : ℤ) ^ (n - 1)) : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ c :=
  (normalized_weight_le_iff hn a c).2 (by exact_mod_cast h)

end weights

section affine
variable {p : ℕ} {K : Type} [Field K] {s n : ℕ}

variable (K s n) in
private abbrev polynomial_model : Type := Pol_101 (polynomial_coordinate_index K n (Fin s)) fun _ : Option (Fin s) => n

variable (p K s n) in
private abbrev polynomial_model_complexity_filtration : MultivariatePolynomial_2.Mri_100 (polynomial_model K s n) :=
  MultivariatePolynomial_2.weighted_polynomial_filtration_1 _ fun v => -relation_term_weight_2 p v

variable (p s n) in
private def relation_term_degree_3 (v : RelationTerm fun _ : Option (Fin s) => n) : ℤ :=
  if v.1.1 = none then 0 else relation_term_weight_2 p v

variable (p K s n) in
private abbrev polynomial_model_complexity_filtration_1 : MultivariatePolynomial_2.Mri_100 (polynomial_model K s n) :=
  ring_filtration_of_submodules (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (relation_term_weight_2 p)) (-Finsupp.weight (relation_term_degree_3 p s n))

variable (K s) in
def atlas_endomorphism : MvPolynomial (Option (Fin s)) K →ₐ[K] MvPolynomial (Fin s) K :=
  aeval fun o => o.elim 1 X

private theorem neg_le_weight_of_mem_support {f : polynomial_model K s n} {x : ℤ}
    (hf : f ∈ (polynomial_model_complexity_filtration p K s n).F x) {a : Mat_100 fun _ : Option (Fin s) => n}
    (ha : a ∈ f.support) : -x ≤ Finsupp.weight (relation_term_weight_2 p) a := by
  have h := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 hf a ha
  have := weight_const_mul_2 (-1) (relation_term_weight_2 p) a
  simp only [neg_one_mul] at this
  rw [this] at h
  linarith

private theorem scalar_mem_atlas_filtration_zero (c : K) :
    algebraMap K (polynomial_model K s n) c ∈ (polynomial_model_complexity_filtration p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply]
  exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ _

private theorem algebra_map_mem_filtration_zero (c : K) :
    algebraMap K (polynomial_model K s n) c ∈ (polynomial_model_complexity_filtration_1 p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  exact constant_mem_filtration _ (MultivariatePolynomial_2.constant_mem_weight_zero_2 _ _)

private theorem relation_weight_nonneg (a : Mat_100 fun _ : Option (Fin s) => n) :
    0 ≤ Finsupp.weight (relation_term_degree_3 p s n) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_nonneg fun v _ => ?_
  unfold relation_term_degree_3 relation_term_weight_2
  split_ifs <;> positivity

variable [Fact p.Prime]

variable (p K s n) in
def extend_coordinates_one : WittCoordinateLift p (Option (Fin s)) (polynomial_coordinate_index K n (Fin s)) :=
    fun o => o.elim 1 (exists_universal_support_polynomial p _ K)

omit [Fact p.Prime] in
private theorem mem_atlas_filtration_zero (f : polynomial_model K s n) :
    f ∈ (polynomial_model_complexity_filtration p K s n).F 0 := by
  refine MultivariatePolynomial_2.mem_weight_filtration_iff_1.2 fun a _ => ?_
  have := weight_const_mul_2 (-1) (relation_term_weight_2 p) a
  simp only [neg_one_mul] at this
  rw [this]
  linarith [multi_index_weight_nonneg (p := p) a]

omit [Fact p.Prime] in
private theorem support_polynomial_negative_degree (o : Option (Fin s)) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (polynomial_model_complexity_filtration p K s n) (-1) m (exists_universal_support_polynomial p _ (polynomial_coordinate_index K n (Fin s)) o) :=
  witt_coefficient_condition_of_variables _ o m fun v _ => by
    rw [neg_one_mul]
    exact MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration _ v

omit [Fact p.Prime] in
private theorem support_polynomial_degree_zero (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (polynomial_model_complexity_filtration_1 p K s n) 0 m (exists_universal_support_polynomial p _ (polynomial_coordinate_index K n (Fin s)) none) :=
  witt_coefficient_condition_of_variables _ none m fun v wed_100 => variable_mem_weight_filtration_of_add_eq_zero v (by simp [Finsupp.weight_single, relation_term_degree_3, wed_100])

omit [Fact p.Prime] in
private theorem support_polynomial_degree_one (l : Fin s) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (polynomial_model_complexity_filtration_1 p K s n) 1 m (exists_universal_support_polynomial p _ (polynomial_coordinate_index K n (Fin s)) (some l)) :=
  witt_coefficient_condition_of_variables _ (some l) m fun v wed_100 => variable_mem_weight_filtration_of_add_eq_zero v
    (by simp [Finsupp.weight_single, relation_term_degree_3, wed_100, relation_term_weight_2])

private theorem witt_map_constant_bound (w : WittVector p (polynomial_coordinate_index K n (Fin s))) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (polynomial_model_complexity_filtration p K s n) 0 m
      (WittVector.map (C : polynomial_coordinate_index K n (Fin s) →+* polynomial_model K s n) w) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ _

private theorem map_universal_support_polynomial (l : Fin s) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (polynomial_model_complexity_filtration_1 p K s n) 1 m
      (WittVector.map (C : polynomial_coordinate_index K n (Fin s) →+* polynomial_model K s n) (exists_universal_support_polynomial p _ K l)) := by
  intro j _
  rw [WittVector.map_coeff, one_mul]
  refine constant_mem_filtration _ ?_
  by_cases hj : j < n
  · have hc : (exists_universal_support_polynomial p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [exists_universal_support_polynomial, hj]
    rw [hc]
    exact MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (relation_term_weight_2 p) _
  · have hc : (exists_universal_support_polynomial p (fun _ : Fin s => n) K l).coeff j = 0 := by simp [exists_universal_support_polynomial, hj]
    rw [hc]
    exact zero_mem _

theorem extend_coordinates_preserves_filtration (hn : 0 < n) {A : polynomial_coordinate_index K n (Option (Fin s))} {c : ℕ}
    (hA : A ∈ weight_filtration_1 p _ K 1 c) : ev K _ (extend_coordinates_one p K s n) A ∈ weight_filtration_1 p _ K 1 c := by
  refine mem_weight_filtration_of_le_1 hn ?_ le_rfl
  unfold ev
  refine MultivariatePolynomial_2.Mri_100.aeval_mem_complexity_filtration _ (MultivariatePolynomial_2.monotone_weight_filtration _) (fun a => ?_) (relation_term_weight_2 p) _ _ A (fun v _ => ?_)
    fun a ha => multi_index_weight_le hn (mem_iff_support_weight_le.1 hA a ha)
  · rw [MvPolynomial.algebraMap_eq]
    exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ _
  · rcases v with ⟨⟨o, j⟩, hj⟩
    cases o with
    | none =>
      change (1 : WittVector p (polynomial_coordinate_index K n (Fin s))).coeff j ∈ _
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [WittVector.one_coeff_zero]
        exact MultivariatePolynomial_2.monotone_weight_filtration _ (by simp [relation_term_weight_2]) (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (relation_term_weight_2 p)).one
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    | some l =>
      change (exists_universal_support_polynomial p (fun _ : Fin s => n) K l).coeff j ∈ _
      have hc : (exists_universal_support_polynomial p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [exists_universal_support_polynomial, hj]
      rw [hc]
      exact MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (relation_term_weight_2 p) _

theorem atlas_endomorphism_preserves_norm_bound (hn : 0 < n) (f : MvPolynomial (Option (Fin s)) K) :
    ev K _ (extend_coordinates_one p K s n) (disjoint_average_norm_dist_bounds p (fun _ : Option (Fin s) => n) K f) =
      disjoint_average_norm_dist_bounds p (fun _ : Fin s => n) K (atlas_endomorphism K s f) := by
  have h : (ev K _ (extend_coordinates_one p K s n)).comp (disjoint_average_norm_dist_bounds p (fun _ : Option (Fin s) => n) K) =
      (disjoint_average_norm_dist_bounds p (fun _ : Fin s => n) K).comp (atlas_endomorphism K s) := by
    refine algHom_ext fun o => ?_
    have wed_100 : (exists_universal_support_polynomial p (fun _ : Option (Fin s) => n) K o).coeff 0 =
        X (MultivariatePolynomialCoefficients.box_parametrization_bot (fun _ => hn) o) :=
      MultivariatePolynomialCoefficients.support_polynomial_top_coeff (p := p) (A := K) (MultivariatePolynomialCoefficients.box_parametrization_bot (fun _ => hn) o)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, disjoint_average_norm_dist_bounds, aeval_X, map_pow, wed_100, ev_variable]
    cases o <;> simp [MultivariatePolynomialCoefficients.box_parametrization_bot, extend_coordinates_one, atlas_endomorphism, disjoint_average_norm_dist_bounds]
  exact DFunLike.congr_fun h f

private theorem atlas_endomorphism_eq_aeval_one (f : MvPolynomial (Option (Fin s)) K) :
    atlas_endomorphism K s f =
      Polynomial.aeval (1 : MvPolynomial (Fin s) K) (optionEquivLeft K (Fin s) f) := by
  have h : atlas_endomorphism K s =
      ((Polynomial.aeval (R := MvPolynomial (Fin s) K) (1 : MvPolynomial (Fin s) K)).restrictScalars
        K).comp (optionEquivLeft K (Fin s)).toAlgHom := by
    refine algHom_ext fun o => ?_
    cases o <;> simp [atlas_endomorphism, optionEquivLeft_apply]
  rw [h, AlgHom.comp_apply]
  rfl

private theorem optional_variable_coefficient_formula (f : MvPolynomial (Option (Fin s)) K) (m : Fin s →₀ ℕ) :
    (atlas_endomorphism K s f).coeff m =
      ∑ i ∈ (optionEquivLeft K (Fin s) f).support, f.coeff (m.optionElim i) := by
  rw [atlas_endomorphism_eq_aeval_one, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [optionEquivLeft_coeff_coeff]

private theorem weight_option_elim_1 (d : Fin s →₀ ℕ) (i : ℕ) :
    Finsupp.weight 1 (d.optionElim i) = i + Finsupp.weight 1 d := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
    Fintype.sum_option, Finsupp.optionElim_apply_none]
  simp only [Finsupp.optionElim_apply_some]

theorem atlas_endomorphism_ne_zero {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) (h0 : f ≠ 0) : atlas_endomorphism K s f ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero h0
  have hae : a.some.optionElim (a none) = a := Finsupp.optionElim_some a
  intro hz
  have hc : (atlas_endomorphism K s f).coeff a.some = 0 := by simp [hz]
  rw [optional_variable_coefficient_formula, Finset.sum_eq_single (a none)] at hc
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
    rw [← h3, Polynomial.notMem_support_iff.1 hnot]
    simp

theorem atlas_endomorphism_total_degree_le {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) : (atlas_endomorphism K s f).totalDegree ≤ δ := by
  classical
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (optional_variable_coefficient_formula f m ▸ mem_support_iff.1 hm)
  have h1 := hf hi
  rw [weight_option_elim_1] at h1
  have h2 : (m.sum fun _ e => e) = Finsupp.weight 1 m := by simp [Finsupp.weight_apply]
  omega

theorem witt_coordinate_evaluation_relation {k : ℕ} {Q : polynomial_coordinate_index K n (Fin s)}
    {Qs : polynomial_coordinate_index K n (Option (Fin s))}
    (nonvanishing_on_closed_ball_of_frequently : ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : WittCoordinateLift p (Fin s) S),
      ev K _ (fun o : Option (Fin s) => o.elim 1 y * x) Qs =
        (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y Q)
    (I : Mat_100 fun _ : Option (Fin s) => n) :
    ∃ (t : Finset (Mat_100 fun _ : Fin s => n))
      (c : (Mat_100 fun _ : Fin s => n) → polynomial_coordinate_index K n (Fin s)),
      ev K _ (extend_coordinates_one p K s n) (D p K I Qs) = ∑ J ∈ t, c J * D p K J Q ∧
      ∀ J, c J ≠ 0 → Finsupp.weight (relation_term_weight_2 p) J ≤ Finsupp.weight (relation_term_weight_2 p) I ∧
        c J ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (relation_term_weight_2 p)).F (Finsupp.weight (relation_term_weight_2 p) J) := by
  classical
  obtain ⟨M, hI⟩ : ∃ M : ℕ, Finsupp.weight (relation_term_weight_2 p) I < M + 1 :=
    ⟨(Finsupp.weight (relation_term_weight_2 p) I).toNat, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : WittCoordinateLift p (Option (Fin s)) (polynomial_model K s n), e = exists_universal_support_polynomial p _ _ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : WittCoordinateLift p (Fin s) (polynomial_model K s n), z = WittCoordinateLift.map C (exists_universal_support_polynomial p _ K) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : WittVector p (polynomial_model K s n),
      u = ∑ i ∈ Finset.range (M + 1), (-e none) ^ i := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : WittVector p (polynomial_model K s n), x = 1 + e none := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : WittCoordinateLift p (Fin s) (polynomial_model K s n),
      y = fun j => (z j + e (some j)) * u := ⟨_, rfl⟩
  obtain ⟨pt, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ : ∃ pt : WittCoordinateLift p (Option (Fin s)) (polynomial_model K s n),
      pt = fun o => o.elim 1 y * x := ⟨_, rfl⟩
  have m1 : Monotone (polynomial_model_complexity_filtration p K s n).F := MultivariatePolynomial_2.monotone_weight_filtration _
  have he1 (o) : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_model_complexity_filtration p K s n) (-1) (n - 1) (e o) := he ▸ support_polynomial_negative_degree o _
  have h_loc_8439 (j) : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_model_complexity_filtration p K s n) 0 (n - 1) (z j) := hz ▸ witt_map_constant_bound _ _
  have h_loc_23696 : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_model_complexity_filtration_1 p K s n) 0 (n - 1) (e none) := he ▸ support_polynomial_degree_zero _
  have h_loc_991 (j) : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_model_complexity_filtration_1 p K s n) 1 (n - 1) (e (some j)) :=
    he ▸ support_polynomial_degree_one j _
  have hzJ (j) : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_model_complexity_filtration_1 p K s n) 1 (n - 1) (z j) := hz ▸ map_universal_support_polynomial j _
  have hu1 : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_model_complexity_filtration p K s n) (-1) (n - 1) (u - 1) := by
    rw [hu, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun i _ => MultivariatePolynomial_2.witt_coefficient_condition.mono m1 ((he1 none).exi_106.pow (i + 1)) ?_
    have : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    push_cast
    linarith
  have hu0 : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_model_complexity_filtration p K s n) 0 (n - 1) u := by
    have h := (MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer (Φ := polynomial_model_complexity_filtration p K s n) (m := n - 1)).add
      (hu1.mono m1 (by norm_num))
    rwa [add_sub_cancel] at h
  have h_mem_1419 : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_model_complexity_filtration_1 p K s n) 0 (n - 1) u := by
    rw [hu]
    exact MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun i _ => (h_loc_23696.exi_106.pow i).ideal_morphism_transport (mul_zero _)
  have hxJ : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_model_complexity_filtration_1 p K s n) 0 (n - 1) x := by
    rw [hx]
    exact (MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer (Φ := polynomial_model_complexity_filtration_1 p K s n) (m := n - 1)).add h_loc_23696
  have h_le_3447 (j) : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_model_complexity_filtration p K s n) (-1) (n - 1) ((y - z) j) := by
    have h : (y - z) j = z j * (u - 1) + e (some j) * u := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact (((h_loc_8439 j).mul hu1).ideal_morphism_transport (by norm_num)).add
      (((he1 (some j)).mul hu0).ideal_morphism_transport (by norm_num))
  have h_loc_24110 (j) : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_model_complexity_filtration_1 p K s n) 1 (n - 1) ((y - z) j) := by
    have h : (y - z) j = (z j + e (some j)) * u + -z j := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact ((((hzJ j).add (h_loc_991 j)).mul h_mem_1419).ideal_morphism_transport (add_zero _)).add (hzJ j).exi_106
  have h_loc_24468 : u * x = 1 - (-e none) ^ (M + 1) := by
    rw [hu, hx, ← sub_neg_eq_add 1 (e none)]
    exact geom_sum_mul_neg (-e none) (M + 1)
  obtain ⟨d, hd⟩ : ∃ d : WittCoordinateLift p (Option (Fin s)) (polynomial_model K s n),
      d = WittCoordinateLift.map C (extend_coordinates_one p K s n) + e - pt := ⟨_, rfl⟩
  have h_loc_2131 (o) : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_model_complexity_filtration p K s n) (-((M + 1 : ℕ) : ℤ)) (n - 1) (d o) := by
    cases o with
    | none =>
      have h0 : d none = 0 := by
        simp only [hd, exists_ad_nilpotent_eigenvector_of_row_pairings, hx, Pi.sub_apply, Pi.add_apply, Option.elim_none, one_mul, WittCoordinateLift.map,
          extend_coordinates_one, map_one]
        ring
      rw [h0]
      exact MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion
    | some j =>
      have h_loc_114 : WittCoordinateLift.map C (extend_coordinates_one p K s n) (some j) = z j := by rw [hz]; rfl
      have h0 : d (some j) = (z j + e (some j)) * (-e none) ^ (M + 1) := by
        simp only [hd, exists_ad_nilpotent_eigenvector_of_row_pairings, Pi.sub_apply, Pi.add_apply, Option.elim_some, h_loc_114, hy]
        linear_combination (-(z j + e (some j))) * h_loc_24468
      rw [h0]
      exact (((h_loc_8439 j).add ((he1 (some j)).mono m1 (by norm_num))).mul
        ((he1 none).exi_106.pow (M + 1))).ideal_morphism_transport (by push_cast; ring)
  have h1 : ev K _ (extend_coordinates_one p K s n) (D p K I Qs) = (ev K _ (pt + d) Qs).coeff I := by
    have hs : pt + d = WittCoordinateLift.map C (extend_coordinates_one p K s n) + e := by rw [hd]; abel
    rw [hs, he, universal_polynomial_coeff]
  have h2 : (ev K _ (pt + d) Qs).coeff I = (ev K _ pt Qs).coeff I := by
    have hlo_156 : ev K _ d (monomial (0 : Mat_100 fun _ : Option (Fin s) => n) (1 : K)) = 1 := by
      simp [ev]
    rw [exists_eval_sub_eq_sum pt d Qs (Finset.subset_insert 0 _),
      ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _), degree_zero_1,
      Module.End.one_apply, hlo_156, mul_one]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_eq_left]
    have hmem : (∑ J ∈ (insert 0 (eventually_distance_bound_of_rationality p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)) ∈
          (polynomial_model_complexity_filtration p K s n).F (-((M + 1 : ℕ) : ℤ)) := by
      refine sum_mem fun J blo_104 => ?_
      have hm := eval_monomial_mem_weight_filtration _ m1 scalar_mem_atlas_filtration_zero h_loc_2131 J
      have hle : -((M + 1 : ℕ) : ℤ) * Finsupp.weight (relation_term_weight_2 p) J ≤ -((M + 1 : ℕ) : ℤ) := by
        have := one_le_weight_of_ne_zero (p := p) (Finset.ne_of_mem_erase blo_104)
        nlinarith
      simpa using (polynomial_model_complexity_filtration p K s n).mul
        (mem_atlas_filtration_zero (ev K _ pt (D p K J Qs))) (m1 hle hm)
    by_contra eva_108
    have := neg_le_weight_of_mem_support hmem (mem_support_iff.2 eva_108)
    push_cast at this hI
    omega
  have h4 : ev K _ y Q =
      ∑ J ∈ (eventually_distance_bound_of_rationality p _ K Q).support, C (D p K J Q) * ev K _ (y - z) (monomial J 1) := by
    conv_lhs => rw [← add_sub_cancel z y]
    rw [exists_eval_sub_eq_sum z (y - z) Q subset_rfl]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hz, eval_map_const, eval_elimination_coordinate]
  refine ⟨(eventually_distance_bound_of_rationality p _ K Q).support,
    fun J => ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ (y - z) (monomial J 1)).coeff I, ?_, ?_⟩
  · rw [h1, h2, exists_ad_nilpotent_eigenvector_of_row_pairings, nonvanishing_on_closed_ball_of_frequently, h4, Finset.mul_sum, coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, coeff_C_mul, mul_comm]
  · intro J hc
    have h_le_3757 : (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) ∈ (polynomial_model_complexity_filtration_1 p K s n).F 0 := by
      have h0 : x.coeff 0 ∈ (polynomial_model_complexity_filtration_1 p K s n).F 0 := by simpa using hxJ 0 (Nat.zero_le _)
      simpa using MultivariatePolynomial_2.Mri_100.pow _ (MultivariatePolynomial_2.Mri_100.pow _ h0 (p ^ (n - 1))) (n * k)
    have h_le_6873 := eval_monomial_mem_weight_filtration _ (weighted_filtration_monotone_1 (MultivariatePolynomial_2.monotone_weight_filtration _) _)
      algebra_map_mem_filtration_zero h_loc_24110 J
    have h_loc_16511 := eval_monomial_mem_weight_filtration _ m1 scalar_mem_atlas_filtration_zero h_le_3447 J
    have h_loc_901 := (polynomial_model_complexity_filtration_1 p K s n).mul h_le_3757 h_le_6873
    have h_loc_17640 := (polynomial_model_complexity_filtration p K s n).mul
      (mem_atlas_filtration_zero ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k))) h_loc_16511
    refine ⟨by linarith [neg_le_weight_of_mem_support h_loc_17640 (mem_support_iff.2 hc)], ?_⟩
    refine MultivariatePolynomial_2.monotone_weight_filtration _ ?_ (mem_weighted_polynomials_iff.1 h_loc_901 I)
    have := relation_weight_nonneg (p := p) I
    simp only [AddMonoidHom.neg_apply]
    linarith

end affine

theorem exists_bounded_eliminant (growth_duality_hypotheses_of_size_bounds : polynomial_tower_condition) (s n k : ℕ) (hn : 0 < n) :
    ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : polynomial_coordinate_index K n (Fin s)), Q ≠ 0 →
        Q ∈ weight_filtration_1 p _ K 1 k →
        ∃ (m : ℕ) (J : Fin m → Mat_100 fun _ : Fin s => n) (A : Fin m → polynomial_coordinate_index K n (Fin s))
          (h : MvPolynomial (Fin s) K), h ≠ 0 ∧ h.totalDegree ≤ e ∧
          disjoint_average_norm_dist_bounds p _ K h = ∑ i, A i * D p K (J i) Q ∧
          ∀ i, finrank_adjoin_le_card_of_galois_labels p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ weight_filtration_1 p _ K 1 e := by
  obtain ⟨κ, hκ⟩ := exists_large_prime_threshold ((s + 1) * (n - 1)) (n * k)
  refine ⟨κ + 2 * (s + 1) * n, fun p _ hp K _ _ _ Q h_ne_zero_368 h_mem_811 => ?_⟩
  classical
  obtain ⟨Qs, h_arg_6595, nonvanishing_on_closed_ball_of_frequently⟩ := extend_polynomial_index growth_duality_hypotheses_of_size_bounds p K (Fin s) n k Q hn h_mem_811
  have h_loc_22762 : ev K _ (extend_coordinates_one p K s n) Qs = Q := by
    have h := nonvanishing_on_closed_ball_of_frequently (polynomial_coordinate_index K n (Fin s)) 1 (exists_universal_support_polynomial p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, eval_elimination_coordinate] at h
    exact h
  have h_ne_zero_758 : Qs ≠ 0 := fun h => h_ne_zero_368 (by rw [← h_loc_22762, h, map_zero])
  obtain ⟨h, δ, log_height_linear_family, hhom, h_loc_10344, h_loc_11879⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K
    (Option (Fin s)) (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) h_ne_zero_758 h_arg_6595 le_rfl
  have hlo_136 := exists_filtered_derivative_representation h_arg_6595 (homogeneous_transform_mem (fun _ => hn) hhom) h_loc_11879
  set G : Set (polynomial_coordinate_index K n (Fin s)) := {x | ∃ J : Mat_100 fun _ : Fin s => n,
      finrank_adjoin_le_card_of_galois_labels p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ weight_filtration_1 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q}
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.sub_le n 1)
  have key (I : Mat_100 fun _ : Option (Fin s) => n)
      (hI : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ)) (A)
      (hA : A ∈ weight_filtration_1 p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ)) :
      ev K _ (extend_coordinates_one p K s n) (D p K I Qs * A) ∈ Submodule.span K G := by
    have hw := multi_index_weight_le (p := p) (c := 2 * ((s + 1) * (n - 1))) hn (by exact_mod_cast hI)
    obtain ⟨t, c, parabolic_lie_automorphism_exp_of_nilpotent_ad, hc⟩ := witt_coordinate_evaluation_relation (k := k) nonvanishing_on_closed_ball_of_frequently I
    rw [map_mul, parabolic_lie_automorphism_exp_of_nilpotent_ad, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h_loc_7048 : c J = 0
    · simp [h_loc_7048]
    obtain ⟨hJI, hcF⟩ := hc J h_loc_7048
    have hA' : A ∈ weight_filtration_1 p _ K 1 (κ : ℝ) :=
      mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hA a ha).trans (by exact_mod_cast h_loc_10344)
    have h2 := mul_mem_weight_filtration_add_2 (mem_weight_filtration_of_le_1 hn hcF (hJI.trans hw)) (extend_coordinates_preserves_filtration hn hA')
    refine Submodule.subset_span ⟨J, (rank_le_of_weight_bound hn (hJI.trans hw)).trans
      (by exact_mod_cast hc0), c J * ev K _ (extend_coordinates_one p K s n) A,
      mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : disjoint_average_norm_dist_bounds p (fun _ : Fin s => n) K (atlas_endomorphism K s h) ∈ Submodule.span K G := by
    rw [← atlas_endomorphism_preserves_norm_bound hn]
    refine (Submodule.span_le
      (p := (Submodule.span K G).comap (ev K _ (extend_coordinates_one p K s n)).toLinearMap)).2 ?_ hlo_136
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  choose J blo_104 A hA hgA using fun i => (g i).2
  refine ⟨m, J, fun i => f i • A i, atlas_endomorphism K s h, atlas_endomorphism_ne_zero hhom log_height_linear_family,
    (atlas_endomorphism_total_degree_le hhom).trans (h_loc_10344.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨blo_104 i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  exact Finset.sum_congr rfl fun i _ => by rw [hgA i, smul_mul_assoc]

end ExplicitBounds_1.PolynomialDifferential_3
