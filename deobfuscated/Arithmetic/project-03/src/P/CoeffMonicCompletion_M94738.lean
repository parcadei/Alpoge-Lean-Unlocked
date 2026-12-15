module
public import P.AuxiliaryRelationPolynomial_M00268
public import P.CoeffOneMul_M69226
public import P.PolynomialBranchSpec_M14313
public import P.TotalDegreeXLeOne_M03634

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2 number_field_polynomial_2

variable {𝒞 : Cone} {d₀ d' : ℕ}

private theorem not_has_tag_of_ne {c c' : Bool} {t : number_field_polynomial_2 𝒞 d₀ d'}
    (h : has_boolean_tag c t) (hc : c' ≠ c) : ¬ has_boolean_tag c' t := by
  rcases t with ⟨c'', _ | _⟩ | _ <;>
    (simp_all only [ne_eq, has_boolean_tag]; try exact fun h' => hc h'.symm)

private def coordinate_relation_term_3 (t : number_field_polynomial_2 𝒞 d₀ d') : RelationTerm (finite_ball_iteration_bound 𝒞 d₀ d') :=
  ⟨(t, 0), by simp [finite_ball_iteration_bound]⟩

private def binary_chart_polynomial (K : Type) [CommRing K] (c : Bool) :
    Polynomial (Pol_101 K (finite_ball_iteration_bound 𝒞 d₀ d')) :=
  Polynomial.X ^ d' + ∑ k : Fin d', Polynomial.C (X (coordinate_relation_term_3 (block_coordinate_poly c k)) *
    X (coordinate_relation_term_3 (den c)) ^ (d' - 1 - (k : ℕ))) * Polynomial.X ^ (k : ℕ)

private def transform_atlas_polynomial {K : Type} [CommRing K] (c : Bool) (D : ℕ)
    (H : Polynomial (Pol_101 K (finite_ball_iteration_bound 𝒞 d₀ d'))) : Polynomial (Pol_101 K (finite_ball_iteration_bound 𝒞 d₀ d')) :=
  ∑ k ∈ Finset.range (D + 1),
    Polynomial.C (H.coeff k * X (coordinate_relation_term_3 (den c)) ^ (D - k)) * Polynomial.X ^ k

private theorem weighted_coeff_map {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    {c : Polynomial R} (hc : c.Monic) (d : ℕ) (h : Polynomial R) :
    weighted_coeff (c.map f) d (h.map f) = f (weighted_coeff c d h) := by
  unfold weighted_coeff
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [polynomial_multiplication_matrix, truncated_coefficient_vector, Matrix.of_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

private theorem weighted_coeff_eq_det_left_mul {R : Type*} [CommRing R] {c : Polynomial R}
    (hc : c.Monic)
    {d : ℕ} (hd : c.natDegree = d) (h : Polynomial R) :
    weighted_coeff c d h = (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hc).basis
      (AdjoinRoot.mk c h)).det := by
  subst hd
  have hM : polynomial_multiplication_matrix c c.natDegree h =
      Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hc).basis (AdjoinRoot.mk c h) := by
    refine Matrix.ext fun i j => ?_
    erw [Algebra.leftMulMatrix_eq_repr_mul]
    erw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
    rw [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X]
    beta_reduce
    rw [← map_pow, ← map_mul, AdjoinRoot.modByMonicHom_mk, mul_comm]
    rfl
  rw [weighted_coeff, hM]
  rfl

private theorem det_polynomial_eval_eq_prod {L : Type*} [Field L] [IsAlgClosed L] {n : Type*}
    [Fintype n] [DecidableEq n] {d : ℕ} (hn : Fintype.card n = d) (A : Matrix n n L)
    (r : Fin d → L)
    (hA : A.charpoly = ∏ σ, (Polynomial.X - Polynomial.C (r σ))) (h : Polynomial L) :
    (Polynomial.aeval A h).det = ∏ σ, h.eval (r σ) := by
  have hsplit : Polynomial.C h.leadingCoeff *
      (h.roots.map fun β => Polynomial.X - Polynomial.C β).prod = h :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree)
  obtain ⟨a, s, rfl⟩ : ∃ (a : L) (s : Multiset L), h = Polynomial.C a *
      (s.map fun β => Polynomial.X - Polynomial.C β).prod := ⟨_, _, hsplit.symm⟩
  have hβ : ∀ β : L, (A - Polynomial.aeval A (Polynomial.C β)).det =
      ∏ σ, (r σ - β) := by
    intro β
    have h1 := Matrix.eval_charpoly A β
    rw [hA, Polynomial.eval_prod] at h1
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
    rw [Polynomial.aeval_C, show algebraMap L (Matrix n n L) β = Matrix.scalar n β from rfl,
      show A - Matrix.scalar n β = -(Matrix.scalar n β - A) by abel, Matrix.det_neg, ← h1, hn,
      show (fun σ => r σ - β) = fun σ => -(β - r σ) by funext σ; ring, Finset.prod_neg,
      Finset.card_univ, Fintype.card_fin]
  clear hsplit
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, Polynomial.aeval_C,
      Polynomial.eval_C, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show algebraMap L (Matrix n n L) a = Matrix.scalar n a from rfl, Matrix.scalar_apply,
      Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, hn]
  | cons β s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, map_mul, Matrix.det_mul, ih,
      map_sub, Polynomial.aeval_X, hβ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

private theorem weighted_coeff_prod_linear_factors {K : Type*} [Field K] {d : ℕ} (r : Fin d → K)
    (h : Polynomial K) :
    weighted_coeff (∏ σ, (Polynomial.X - Polynomial.C (r σ))) d h = ∏ σ, h.eval (r σ) := by
  apply (algebraMap K (AlgebraicClosure K)).injective
  have h_monic_17 : (∏ σ, (Polynomial.X - Polynomial.C (r σ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C (r σ)
  rw [← weighted_coeff_map _ h_monic_17, map_prod]
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  set c' := ∏ σ, (Polynomial.X - Polynomial.C (algebraMap K (AlgebraicClosure K) (r σ)))
  have hc' : c'.Monic := Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  have hd : c'.natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _]
    simp
  rw [weighted_coeff_eq_det_left_mul hc' hd, ← AdjoinRoot.aeval_eq,
    ← Polynomial.aeval_algHom_apply,
    det_polynomial_eval_eq_prod (by simp [hd]) _ (fun σ => algebraMap K (AlgebraicClosure K) (r σ))]
  · simp only [Polynomial.eval_map, Polynomial.eval₂_hom]
  · rw [← AdjoinRoot.powerBasis'_gen hc', charpoly_leftMulMatrix,
      AdjoinRoot.powerBasis'_gen, AdjoinRoot.minpoly_root hc'.ne_zero, hc'.leadingCoeff, inv_one,
      map_one, mul_one]

private theorem exists_atlas_eliminant (𝒞 : Cone) (d₀ d' g e b a : ℕ) (a₀ : 𝒞.θ) (p : ℕ)
    [Fact p.Prime] (P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth) (hP : 𝒞.cone_polynomial_condition p g e b P)
    (c : Bool) : ∃ H : Polynomial (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound 𝒞 d₀ d')),
      H.natDegree ≤ p * polynomial_degree_bound_of_parameters d₀ d' g e a ∧
      (∀ k, ∀ v ∈ (H.coeff k).vars, has_left_tag c v.1.1) ∧
      ∀ (S : Type) [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S)
        (ρ : WittVector p S),
        (∀ i, witt_eval_hom x
          (polynomial_block_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0) →
        IsUnit ((x (den c)).coeff 0) →
        ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x)).eval ρ = 0 →
        (x (den c)).coeff 0 ^ (p * polynomial_degree_bound_of_parameters d₀ d' g e a) * eval_witt_coordinate_1 g a b a₀ c P x ρ =
          (H.map (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x).toRingHom).eval (ρ.coeff 0) := by
  obtain ⟨H, exists_weighted_homogeneous_monic_relation, wed_100, hH⟩ := coordinate_polynomial_degree_bound c (p * polynomial_degree_bound_of_parameters d₀ d' g e a)
    (prime_polynomial_atlas (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (PrimeLocalAnalysis.padic_matrix_set_transform p) p g a b a₀ c P)
    (fun u => degree_of_atlas_boolean_variable 𝒞 d₀ d' g e b a p a₀ c P hP u) prime_atlas_variable_condition
  refine ⟨H, exists_weighted_homogeneous_monic_relation, wed_100, fun S _ _ x ρ log_height_rat_cast_le_1 hu hρ => ?_⟩
  rw [hH x (ρ.coeff 0) hu.ne_zero, witt_lift_prime_atlas_eval hP x ρ log_height_rat_cast_le_1 hu hρ]

private theorem coeff_monic_completion {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R) (i : ℕ) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff i =
      if h : i < d then f ⟨i, h⟩ else if i = d then 1 else 0 := by
  classical
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : i < d
  · rw [dite_eq_left h, ite_eq_right (Nat.ne_of_lt h), zero_add, Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro k _ hk
      rw [ite_eq_right]
      intro hik
      exact hk (Fin.ext hik.symm)
    · simp
  · rw [dite_eq_right h, Finset.sum_eq_zero]
    · simp only [add_zero]
    · intro k _
      rw [ite_eq_right]
      intro hk
      exact h (hk ▸ k.2)

private theorem binary_chart_polynomial_identity (K : Type) [CommRing K] (c : Bool) :
    (binary_chart_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c).Monic := by
  unfold binary_chart_polynomial
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem polynomial_witt_coordinate_of_tag {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) {c : Bool} {t : number_field_polynomial_2 𝒞 d₀ d'}
    (h : has_boolean_tag c t) : polynomial_witt_coordinate x t = x t * Ring.inverse (x (den c)) := by
  unfold polynomial_witt_coordinate
  cases c
  · rw [ite_eq_right (not_has_tag_of_ne h (by decide)), ite_eq_left h]
  · rw [ite_eq_left h]

private theorem branch_root_of_unit_denominator {p : ℕ} [Fact p.Prime] {S : Type} [Field S]
    [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (c : Bool) (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S)
    (ρ : Fin d' → WittVector p S) (hu : IsUnit ((x (den c)).coeff 0))
    (hs : (branch_polynomial c).map (witt_eval_hom x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ))) :
    (binary_chart_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) c).map
        (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound 𝒞 d₀ d') x).toRingHom =
      ∏ σ, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0 * (x (den c)).coeff 0)) := by
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
  have form_nonneg_of_mem : (x (den c)).coeff 0 ≠ 0 := hu.ne_zero
  have hw : IsUnit (x (den c)) := WittVector.isUnit_of_coeff_zero_ne_zero _ form_nonneg_of_mem
  have hinv : (Ring.inverse (x (den c))).coeff 0 = ((x (den c)).coeff 0)⁻¹ := by
    have h1 : (Ring.inverse (x (den c))).coeff 0 * (x (den c)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, Ring.inverse_mul_cancel _ hw, WittVector.one_coeff_zero]
    exact eq_inv_of_mul_eq_one_left h1
  have hφ : ∀ t,
      (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound 𝒞 d₀ d') x).toRingHom (X (coordinate_relation_term_3 t)) =
        (x t).coeff 0 := by
    intro t
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, MvPolynomial.aeval_X]
    rfl
  set q := ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x)).map
    (WittVector.constantCoeff (p := p) (R := S)) with hq
  have h_loc_24810 : q = ∏ σ, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0)) := by
    rw [hq, hs, Polynomial.map_prod]
    simp [Polynomial.map_sub, WittVector.constantCoeff_apply]
  have h_loc_14663 : q.natDegree = d' := by
    rw [h_loc_24810, Polynomial.natDegree_prod_of_monic _ _ (fun σ _ => Polynomial.monic_X_sub_C _)]
    simp
  have eval_weighted_homogeneous_smul_1 : ∀ s : Finset (Fin d'),
      (∏ σ ∈ s, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0))).scaleRoots
          ((x (den c)).coeff 0) =
        ∏ σ ∈ s, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0 * (x (den c)).coeff 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Polynomial.one_scaleRoots]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Polynomial.mul_scaleRoots_of_noZeroDivisors, ih, Polynomial.X_sub_C_scaleRoots]
  rw [← eval_weighted_homogeneous_smul_1 Finset.univ, ← h_loc_24810]
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots, h_loc_14663, hq, Polynomial.coeff_map,
    Polynomial.coeff_map]
  unfold binary_chart_polynomial branch_polynomial
  rw [coeff_monic_completion, coeff_monic_completion]
  by_cases h : i < d'
  · rw [dite_eq_left h, dite_eq_left h]
    simp only [map_mul, map_pow, hφ]
    rw [witt_eval_hom, MvPolynomial.eval₂Hom_X',
      polynomial_witt_coordinate_of_tag x (c := c) (t := block_coordinate_poly c ⟨i, h⟩) rfl,
      WittVector.constantCoeff_apply, WittVector.mul_coeff_zero, hinv]
    have he : d' - i = (d' - 1 - i) + 1 := by omega
    rw [he, pow_succ]
    field_simp
  · rw [dite_eq_right h, dite_eq_right h]
    split_ifs with h2
    · subst h2
      simp
    · simp

private theorem eval_transform_atlas_polynomial {K S : Type} [CommRing K] [CommRing S]
    (φ : Pol_101 K (finite_ball_iteration_bound 𝒞 d₀ d') →+* S)
    (c : Bool) {D : ℕ} {H : Polynomial (Pol_101 K (finite_ball_iteration_bound 𝒞 d₀ d'))} (hD : H.natDegree ≤ D)
    (r : S) :
    ((transform_atlas_polynomial c D H).map φ).eval (r * φ (X (coordinate_relation_term_3 (den c)))) =
      φ (X (coordinate_relation_term_3 (den c))) ^ D * (H.map φ).eval r := by
  unfold transform_atlas_polynomial
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum,
    Polynomial.eval_eq_sum_range' (n := D + 1)
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_of_le hD)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul,
    map_pow, Polynomial.coeff_map]
  have hp : φ (X (coordinate_relation_term_3 (den c))) ^ D =
      φ (X (coordinate_relation_term_3 (den c))) ^ (D - k) * φ (X (coordinate_relation_term_3 (den c))) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  rw [hp, mul_pow]
  ring

private theorem weighted_coeff_vars_left_tag {K : Type} [CommRing K] (c : Bool) (D : ℕ)
    (H : Polynomial (Pol_101 K (finite_ball_iteration_bound 𝒞 d₀ d')))
    (hH : ∀ k, ∀ v ∈ (H.coeff k).vars, has_left_tag c v.1.1) :
    ∀ v ∈ (weighted_coeff (binary_chart_polynomial K c) d' (transform_atlas_polynomial c D H)).vars, has_left_tag c v.1.1 := by
  set A := MvPolynomial.supported K {v : RelationTerm (finite_ball_iteration_bound 𝒞 d₀ d') | has_left_tag c v.1.1} with hA
  set ι : A →+* Pol_101 K (finite_ball_iteration_bound 𝒞 d₀ d') := A.val.toRingHom with hι
  have hX : ∀ t : number_field_polynomial_2 𝒞 d₀ d', has_left_tag c t → (X (coordinate_relation_term_3 t) : Pol_101 K _) ∈ A :=
    fun t ht => by
      rcases subsingleton_or_nontrivial K with hK | hK
      · rw [Subsingleton.elim (X (coordinate_relation_term_3 t) : Pol_101 K (finite_ball_iteration_bound 𝒞 d₀ d')) 0]
        exact A.zero_mem
      · exact MvPolynomial.X_mem_supported.2 ht
  have hC : ∀ a ∈ A, Polynomial.C a ∈ Polynomial.lifts ι :=
    fun a ha => Polynomial.C_mem_lifts ι ⟨a, ha⟩
  have hm : binary_chart_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c ∈ Polynomial.lifts ι := by
    unfold binary_chart_polynomial
    refine Subsemiring.add_mem _ (Polynomial.X_pow_mem_lifts ι _)
      (Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _ (hC _ (A.mul_mem
        (hX (block_coordinate_poly c k) rfl) (A.pow_mem (hX (den c) rfl) _))) (Polynomial.X_pow_mem_lifts ι _))
  have hh : transform_atlas_polynomial c D H ∈ Polynomial.lifts ι := by
    unfold transform_atlas_polynomial
    refine Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _
      (hC _ (A.mul_mem ?_ (A.pow_mem (hX (den c) rfl) _))) (Polynomial.X_pow_mem_lifts ι _)
    exact MvPolynomial.mem_supported.2 fun v wed_100 => hH k v wed_100
  obtain ⟨q', hq', -, h_monic_17⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hm (binary_chart_polynomial_identity K c)
  obtain ⟨h', hh'⟩ := (Polynomial.mem_lifts _).1 hh
  have key : weighted_coeff (binary_chart_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c) d'
      (transform_atlas_polynomial c D H) ∈ A := by
    rw [← hq', ← hh', weighted_coeff_map ι h_monic_17]
    exact (weighted_coeff q' d' h').2
  intro v wed_100
  exact MvPolynomial.mem_supported.1 key wed_100

private theorem exists_uniform_branch_polynomial (𝒞 : Cone) (d₀ d' g e b a k : ℕ) (a₀ : 𝒞.θ) (p : ℕ)
    [Fact p.Prime] (P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth) (hP : 𝒞.cone_polynomial_condition p g e b P)
    (c : Bool) : ∃ R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound 𝒞 d₀ d'),
      witt_eval_eq_scaled_root_product (d₀ := d₀) (d' := d') p g a b
        (2 * polynomial_degree_bound_of_parameters d₀ d' g e a * d' + k) a₀ c P R ∧
        ∀ v ∈ R.vars, has_left_tag c v.1.1 := by
  set a₁ := polynomial_degree_bound_of_parameters d₀ d' g e a with ha₁
  obtain ⟨H, exists_weighted_homogeneous_monic_relation, h_loc_22190, hH⟩ := exists_atlas_eliminant 𝒞 d₀ d' g e b a a₀ p P hP c
  rw [← ha₁] at exists_weighted_homogeneous_monic_relation hH
  refine ⟨weighted_coeff (binary_chart_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) c) d' (transform_atlas_polynomial c (p * a₁) H) *
    X (coordinate_relation_term_3 (den c)) ^ (p * k), ?_, ?_⟩
  · intro S _ _ x ρ log_height_rat_cast_le_1 hu hs
    set φ := (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound 𝒞 d₀ d') x).toRingHom with hφ
    have hn : φ (X (coordinate_relation_term_3 (den c))) = (x (den c)).coeff 0 := by
      rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, MvPolynomial.aeval_X]
      rfl
    have scaled_root_bound : ∀ σ,
        ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x)).eval (ρ σ) = 0 := by
      intro σ
      rw [hs, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
    have h1 : (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound 𝒞 d₀ d') x)
        (weighted_coeff (binary_chart_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) c) d' (transform_atlas_polynomial c (p * a₁) H) *
          X (coordinate_relation_term_3 (den c)) ^ (p * k)) =
        φ (weighted_coeff (binary_chart_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) c) d' (transform_atlas_polynomial c (p * a₁) H)) *
          φ (X (coordinate_relation_term_3 (den c))) ^ (p * k) := by
      rw [← map_pow, ← map_mul]
      rfl
    rw [h1, hn, ← weighted_coeff_map φ (binary_chart_polynomial_identity _ c), branch_root_of_unit_denominator c x ρ hu hs,
      weighted_coeff_prod_linear_factors]
    have h2 : ∀ σ,
        ((transform_atlas_polynomial c (p * a₁) H).map φ).eval ((ρ σ).coeff 0 * (x (den c)).coeff 0) =
        (x (den c)).coeff 0 ^ (p * a₁) * ((x (den c)).coeff 0 ^ (p * a₁) *
          eval_witt_coordinate_1 g a b a₀ c P x (ρ σ)) := by
      intro σ
      rw [← hn, eval_transform_atlas_polynomial φ c exists_weighted_homogeneous_monic_relation, hn, hH S x (ρ σ) log_height_rat_cast_le_1 hu (scaled_root_bound σ)]
    simp_rw [h2]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · classical
    intro v wed_100
    rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ wed_100) with h | h
    · exact weighted_coeff_vars_left_tag c _ H h_loc_22190 v h
    · have h' := MvPolynomial.vars_pow _ _ h
      rw [MvPolynomial.vars_X, Finset.mem_singleton] at h'
      subst h'
      rfl

private theorem primrec_scaled_degree_bound :
    Primrec₂ fun N a : ℕ => 2 * polynomial_degree_bound_of_parameters N N N N a * N := by
  have log_height_add_le_of_finrank_le : ∀ {f h : ℕ × ℕ → ℕ}, Primrec f → Primrec h → Primrec fun x => f x + h x :=
    fun hf hh => Primrec.nat_add.comp hf hh
  have hmul : ∀ {f h : ℕ × ℕ → ℕ}, Primrec f → Primrec h → Primrec fun x => f x * h x :=
    fun hf hh => Primrec.nat_mul.comp hf hh
  change Primrec fun x : ℕ × ℕ => 2 * polynomial_degree_bound_of_parameters x.1 x.1 x.1 x.1 x.2 * x.1
  unfold polynomial_degree_bound_of_parameters
  repeat (first | exact Primrec.fst | exact Primrec.snd | exact Primrec.const _ |
    refine log_height_add_le_of_finrank_le ?_ ?_ | refine hmul ?_ ?_)

theorem computable_polynomial_bound_6 : skolem_polynomial_condition := by
  refine ⟨fun N a => 2 * polynomial_degree_bound_of_parameters N N N N a * N, fun _ _ => 0,
    primrec_scaled_degree_bound.to_comp, (Primrec₂.const 0).to_comp, ?_⟩
  intro 𝒞 N d₀ d' g e b a a₀ h₀ h' hg he _ p _ _ _ P hP c
  have hle : 2 * polynomial_degree_bound_of_parameters d₀ d' g e a * d' ≤ 2 * polynomial_degree_bound_of_parameters N N N N a * N :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2
      (polynomial_degree_bound_mono h₀ h' hg he le_rfl)) h'
  obtain ⟨R, hR, wed_100⟩ := exists_uniform_branch_polynomial 𝒞 d₀ d' g e b a
    (2 * polynomial_degree_bound_of_parameters N N N N a * N - 2 * polynomial_degree_bound_of_parameters d₀ d' g e a * d') a₀ p P hP c
  rw [Nat.add_sub_cancel' hle] at hR
  exact prime_atlas_variable_comparison hR wed_100

end w_arith.AbelianHeights_1
