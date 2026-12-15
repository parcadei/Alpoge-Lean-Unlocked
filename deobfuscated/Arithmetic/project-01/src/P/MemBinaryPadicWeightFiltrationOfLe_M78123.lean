module
public import P.DifferentialGenericPoint_M19796
public import P.MemIffSupportWeightLe_M28137
public import P.DisjointAverageNormDistBounds_M58801

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.TaylorExpansion

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

section NormalizedMomentBounds

variable {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime]

def constant_degree_atlas (l : ι) : RelationTerm (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩

def cone_relation_term (l : ι) : RelationTerm (fun _ : ι => 2) := ⟨(l, 1), by norm_num⟩

def integer_polynomial_lift : MvPolynomial ι ℤ →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) :=
  eval₂Hom (Int.castRingHom _) fun l => X (constant_degree_atlas l)

def padic_coordinate_derivation (l : ι) :
    Derivation (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2))
      (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) :=
  pderiv (constant_degree_atlas l) - (X (constant_degree_atlas l) ^ (p - 1) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) •
    pderiv (cone_relation_term l)

theorem mapped_equation_eq (V : JacobianSystem ι) (i : V.dependent) :
    (V.witt_constraint_polynomials p i).coeff 0 = integer_polynomial_lift p (V.eqn i) := by
  have h : (WittVector.constantCoeff (p := p)
      (R := Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2))).comp
      (aeval (exists_universal_support_polynomial p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p))).toRingHom = integer_polynomial_lift p := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · simp
    · simp [integer_polynomial_lift, constant_degree_atlas, exists_universal_support_polynomial]
  exact DFunLike.congr_fun h (V.eqn i)

omit [DecidableEq ι] in
theorem constant_index_eq_iff {l m : ι} : constant_degree_atlas m = constant_degree_atlas l ↔ m = l := by
  constructor
  · intro h
    have := congrArg (fun v : RelationTerm (fun _ : ι => 2) => v.1.1) h
    simpa [constant_degree_atlas] using this
  · rintro rfl; rfl

omit [DecidableEq ι] in
theorem cone_index_eq_iff {l m : ι} : cone_relation_term m = cone_relation_term l ↔ m = l := by
  constructor
  · intro h
    have := congrArg (fun v : RelationTerm (fun _ : ι => 2) => v.1.1) h
    simpa [cone_relation_term] using this
  · rintro rfl; rfl

omit [DecidableEq ι] in
theorem cone_term_ne_constant (l m : ι) : cone_relation_term m ≠ constant_degree_atlas l := by
  intro h
  have := congrArg (fun v : RelationTerm (fun _ : ι => 2) => v.1.2) h
  simp [constant_degree_atlas, cone_relation_term] at this

def weighted_coordinate_derivation (l : ι) :
    Derivation ℤ (Pol_101 ℤ (fun _ : ι => 2)) (Pol_101 ℤ (fun _ : ι => 2)) :=
  pderiv (constant_degree_atlas l) - (X (constant_degree_atlas l) ^ (p - 1) : Pol_101 ℤ (fun _ : ι => 2)) • pderiv (cone_relation_term l)

omit [DecidableEq ι] in
theorem eval_universal_variable (l : ι) :
    exists_universal_support_polynomial p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) l =
      WittVector.map (MvPolynomial.map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)))
        (exists_universal_support_polynomial p (fun _ : ι => 2) ℤ l) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  unfold exists_universal_support_polynomial
  rw [WittVector.coeff_mk, WittVector.coeff_mk]
  split_ifs
  · exact (map_X _ _).symm
  · exact (map_zero _).symm

theorem aeval_int_comp_ring_hom {σ R S : Type} [CommRing R] [CommRing S] (k : R →+* S)
    (x : σ → R) (f : MvPolynomial σ ℤ) : k (aeval x f) = aeval (fun s => k (x s)) f := by
  have := MvPolynomial.comp_aeval (R := ℤ) x k.toIntAlgHom
  exact DFunLike.congr_fun this f

theorem eval_universal_equation (V : JacobianSystem ι) (i : V.dependent) :
    V.witt_constraint_polynomials p i = WittVector.map (MvPolynomial.map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)))
      (aeval (exists_universal_support_polynomial p (fun _ : ι => 2) ℤ) (V.eqn i)) := by
  unfold JacobianSystem.witt_constraint_polynomials
  rw [aeval_int_comp_ring_hom]
  exact congrArg (fun x => aeval x (V.eqn i)) (funext (eval_universal_variable p))

theorem ghost_component_one {R : Type} [CommRing R] (w : WittVector p R) :
    WittVector.ghostComponent 1 w = w.coeff 0 ^ p + (p : R) * w.coeff 1 := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_one]
  simp
  ring

omit [DecidableEq ι] [Fact p.Prime] in
theorem eval_cone_relation_zero (l m : ι) :
    weighted_coordinate_derivation p l (X (constant_degree_atlas m) ^ p + (p : Pol_101 ℤ (fun _ : ι => 2)) * X (cone_relation_term m)) = 0 := by
  classical
  by_cases h : m = l
  · subst h
    simp [weighted_coordinate_derivation, Derivation.leibniz_pow, pderiv_X, cone_term_ne_constant]
    ring
  · simp [weighted_coordinate_derivation, Derivation.leibniz_pow, pderiv_X, Pi.single_apply, constant_index_eq_iff, h,
      cone_term_ne_constant]
    intro hmn
    exact absurd (cone_index_eq_iff.1 hmn) h

omit [DecidableEq ι] [Fact p.Prime] in
theorem eval_cone_mul_zero (l : ι) (f : MvPolynomial ι ℤ) :
    weighted_coordinate_derivation p l (aeval (fun m => X (constant_degree_atlas m) ^ p +
      (p : Pol_101 ℤ (fun _ : ι => 2)) * X (cone_relation_term m)) f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f m hf =>
    rw [map_mul, Derivation.leibniz, hf, aeval_X, eval_cone_relation_zero]
    simp

omit [DecidableEq ι] in
theorem coeff_universal_eval (l : ι) (f : MvPolynomial ι ℤ) :
    weighted_coordinate_derivation p l ((aeval (exists_universal_support_polynomial p (fun _ : ι => 2) ℤ) f).coeff 1) =
      -((aeval (exists_universal_support_polynomial p (fun _ : ι => 2) ℤ) f).coeff 0 ^ (p - 1) *
        weighted_coordinate_derivation p l ((aeval (exists_universal_support_polynomial p (fun _ : ι => 2) ℤ) f).coeff 0)) := by
  set w := aeval (exists_universal_support_polynomial p (fun _ : ι => 2) ℤ) f
  have hg : WittVector.ghostComponent 1 w = aeval (fun m => X (constant_degree_atlas m) ^ p +
      (p : Pol_101 ℤ (fun _ : ι => 2)) * X (cone_relation_term m)) f := by
    rw [aeval_int_comp_ring_hom]
    refine congrArg (fun x => aeval x f) (funext fun m => ?_)
    rw [ghost_component_one]
    unfold exists_universal_support_polynomial
    rw [WittVector.coeff_mk]
    simp [constant_degree_atlas, cone_relation_term]
  rw [ghost_component_one] at hg
  have h0 := congrArg (weighted_coordinate_derivation p l) hg
  rw [eval_cone_mul_zero, map_add, Derivation.leibniz_pow, Derivation.leibniz,
    Derivation.map_natCast] at h0
  have hp : (p : Pol_101 ℤ (fun _ : ι => 2)) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 : (p : Pol_101 ℤ (fun _ : ι => 2)) * (w.coeff 0 ^ (p - 1) * weighted_coordinate_derivation p l (w.coeff 0) +
      weighted_coordinate_derivation p l (w.coeff 1)) = 0 := by
    rw [← h0]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  have h2 := (mul_eq_zero.1 h1).resolve_left hp
  linear_combination h2

omit [DecidableEq ι] in
theorem mapped_local_polynomial (l : ι) (c : Pol_101 ℤ (fun _ : ι => 2)) :
    padic_coordinate_derivation p l (MvPolynomial.map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) c) =
      MvPolynomial.map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) (weighted_coordinate_derivation p l c) := by
  simp [padic_coordinate_derivation, weighted_coordinate_derivation, pderiv_map]

theorem witt_constraint_coeff (V : JacobianSystem ι) (i : V.dependent) (l : ι) :
    padic_coordinate_derivation p l ((V.witt_constraint_polynomials p i).coeff 1) =
      -((V.witt_constraint_polynomials p i).coeff 0 ^ (p - 1) * padic_coordinate_derivation p l ((V.witt_constraint_polynomials p i).coeff 0)) := by
  rw [eval_universal_equation, WittVector.map_coeff, WittVector.map_coeff, mapped_local_polynomial, mapped_local_polynomial,
    coeff_universal_eval]
  simp

omit [DecidableEq ι] in
theorem constant_degree_atlas_injective : Function.Injective (constant_degree_atlas (ι := ι)) := by
  intro a b h
  simpa [constant_degree_atlas] using congrArg (fun v : RelationTerm (fun _ : ι => 2) => v.1.1) h

omit [DecidableEq ι] in
theorem padic_map_constant_degree (f : MvPolynomial ι ℤ) :
    integer_polynomial_lift p f = rename constant_degree_atlas (map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) f) := by
  have h : (integer_polynomial_lift p : MvPolynomial ι ℤ →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) =
      (rename constant_degree_atlas : MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p) →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p]
        Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)).toRingHom.comp
                (map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [integer_polynomial_lift]
    · intro i
      simp [integer_polynomial_lift]
  exact RingHom.congr_fun h f

omit [DecidableEq ι] in
theorem derivative_integer_lift (l : ι) (f : MvPolynomial ι ℤ) :
    padic_coordinate_derivation p l (integer_polynomial_lift p f) = integer_polynomial_lift p (pderiv l f) := by
  classical
  rw [padic_map_constant_degree, padic_map_constant_degree]
  simp only [padic_coordinate_derivation, Derivation.coe_sub, Pi.sub_apply, Derivation.smul_apply, smul_eq_mul]
  rw [pderiv_rename constant_degree_atlas_injective, pderiv_map]
  have h : pderiv (cone_relation_term l)
      (rename constant_degree_atlas (map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) f)) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro wed_100
    obtain ⟨m, _, hm⟩ := Finset.mem_image.1 (vars_rename _ _ wed_100)
    have := congrArg (fun v : RelationTerm (fun _ : ι => 2) => v.1.2) hm
    simp [constant_degree_atlas, cone_relation_term] at this
  rw [h, mul_zero, sub_zero]

theorem quadratic_atlas_eq_frobenius (V : JacobianSystem ι) : V.quadratic_polynomial_atlas p = integer_polynomial_lift p V.Δ ^ p := by
  have h : (disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)).toRingHom.comp
      (MvPolynomial.map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p))) =
      (frobenius (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) p).comp (integer_polynomial_lift p) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · simp
    · simp [integer_polynomial_lift, constant_degree_atlas, disjoint_average_norm_dist_bounds, exists_universal_support_polynomial, frobenius_def]
  exact DFunLike.congr_fun h V.Δ

omit [DecidableEq ι] in
theorem transform_variable (u : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X u) = X (constant_degree_atlas u) ^ p := by
  simp [disjoint_average_norm_dist_bounds, exists_universal_support_polynomial, constant_degree_atlas]

omit [DecidableEq ι] in
theorem eval_integer_polynomial_lift (z : ι → ℤ) (f : MvPolynomial ι ℤ) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) (integer_polynomial_lift p f) =
      (eval z f : PrimeLocalAnalysis.padic_matrix_set_transform p) := by
  have h : (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z)).toRingHom.comp
      (integer_polynomial_lift p) = (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)).comp (MvPolynomial.eval z) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · simp
    · simp only [RingHom.coe_comp, Function.comp_apply, integer_polynomial_lift, coe_eval₂Hom, eval₂_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, aeval_X, eval_X, eq_intCast]
      exact map_intCast (WittVector.constantCoeff (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p)) (z l)
  exact DFunLike.congr_fun h f

omit [DecidableEq ι] in
theorem coordinate_weight_eq_inv_pow (l : ι) : exists_monic_division_degree_bound p (constant_degree_atlas l) = 1 / p := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [exists_monic_division_degree_bound, constant_degree_atlas]
  field_simp
  ring

omit [DecidableEq ι] in
theorem cone_term_degree_eq_one (l : ι) : exists_monic_division_degree_bound p (cone_relation_term l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [exists_monic_division_degree_bound, cone_relation_term]
  field_simp

omit [DecidableEq ι] in
theorem padic_transform_degree_bound {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1)
    (f : MvPolynomial ι ℤ) :
    integer_polynomial_lift p f ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω (f.totalDegree / p) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [padic_map_constant_degree, mem_iff_support_weight_le]
  intro a ha
  rw [support_rename_of_injective constant_degree_atlas_injective] at ha
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ha
  have h_le_3987 := le_totalDegree (support_map_subset _ _ hm)
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  calc (m.sum fun l c => c • (ω (constant_degree_atlas l).1.1 * exists_monic_division_degree_bound p (constant_degree_atlas l)))
      ≤ m.sum fun _ c => (c : ℝ) / p := by
        unfold Finsupp.sum
        refine Finset.sum_le_sum fun l _ => ?_
        dsimp only
        rw [coordinate_weight_eq_inv_pow, nsmul_eq_mul]
        have h1 : ω (constant_degree_atlas l).1.1 * (1 / (p : ℝ)) ≤ 1 / p :=
          mul_le_of_le_one_left (by positivity) (hω l).2
        calc (m l : ℝ) * (ω (constant_degree_atlas l).1.1 * (1 / p)) ≤ (m l : ℝ) * (1 / p) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ = (m l : ℝ) / p := by ring
    _ = ((m.sum fun _ c => c : ℕ) : ℝ) / p := by
        unfold Finsupp.sum
        rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ f.totalDegree / p := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast h_le_3987) hp.le

omit [DecidableEq ι] in
theorem mem_binary_padic_weight_filtration_of_le {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ')
    {F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)}
    (hF : F ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω γ) :
    F ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hF a ha).trans h

omit [DecidableEq ι] in
theorem local_weight_filtration {ω : ι → ℝ} {γ : ℝ} (s : Mat_100 (fun _ : ι => 2))
    (c : PrimeLocalAnalysis.padic_matrix_set_transform p) (h : finrank_adjoin_le_card_of_galois_labels p ω s ≤ γ) :
    monomial s c ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω γ := by
  classical
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact h

omit [DecidableEq ι] in
theorem variable_mem_weight_filtration_const_two {ω : ι → ℝ} (v : RelationTerm (fun _ : ι => 2)) :
    (X v : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) ∈
      weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω (ω v.1.1 * exists_monic_division_degree_bound p v) :=
  local_weight_filtration p _ _ (by simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single])

omit [DecidableEq ι] in
theorem pderiv_mem_weight_filtration {ω : ι → ℝ} (v : RelationTerm (fun _ : ι => 2))
    {F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω d) :
    pderiv v F ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω (d - ω v.1.1 * exists_monic_division_degree_bound p v) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [pderiv_monomial]
  by_cases intermediate_field_valuation_condition_holds_3 : s v = 0
  · simp [intermediate_field_valuation_condition_holds_3]
  · apply local_weight_filtration
    have h1 : Finsupp.single v 1 ≤ s := by
      simpa [Finsupp.single_le_iff] using Nat.one_le_iff_ne_zero.2 intermediate_field_valuation_condition_holds_3
    have h2 := support_partial_degree_add (p := p) ω (s - Finsupp.single v 1) (Finsupp.single v 1)
    rw [tsub_add_cancel_of_le h1] at h2
    have h3 : finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single v 1) = ω v.1.1 * exists_monic_division_degree_bound p v := by
      simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single]
    have h4 := mem_iff_support_weight_le.1 hF s hs
    linarith

omit [DecidableEq ι] in
theorem derivative_mem_weight_filtration_1 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l) (l : ι)
    {F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω d) :
    padic_coordinate_derivation p l F ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω d := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp : (0 : ℝ) < p := by linarith
  simp only [padic_coordinate_derivation, Derivation.coe_sub, Pi.sub_apply, Derivation.smul_apply, smul_eq_mul]
  refine Submodule.sub_mem _ ?_ ?_
  · refine mem_binary_padic_weight_filtration_of_le p ?_ (pderiv_mem_weight_filtration p (constant_degree_atlas l) hF)
    have : 0 ≤ ω (constant_degree_atlas l).1.1 * exists_monic_division_degree_bound p (constant_degree_atlas l) :=
      mul_nonneg (hω l) (monic_division_degree_bound_pos (p := p) _).le
    linarith
  · have h := mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (variable_mem_weight_filtration_const_two p (ω := ω) (constant_degree_atlas l)) (p - 1))
      (pderiv_mem_weight_filtration p (cone_relation_term l) hF)
    refine mem_binary_padic_weight_filtration_of_le p ?_ h
    rw [coordinate_weight_eq_inv_pow, cone_term_degree_eq_one, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
    have h0 : ω (constant_degree_atlas l).1.1 = ω l := rfl
    have h_loc_23187 : ω (cone_relation_term l).1.1 = ω l := rfl
    rw [h0, h_loc_23187]
    have e : ((p : ℝ) - 1) * (ω l * (1 / p)) = ω l - ω l / p := by
      field_simp
    have : 0 ≤ ω l / p := div_nonneg (hω l) hp.le
    rw [e]
    linarith

omit [DecidableEq ι] in
theorem variable_pow_mem_weight_filtration_1 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (u : ι)
    (a : ℕ) :
    (X (constant_degree_atlas u) ^ p) ^ a ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine mem_binary_padic_weight_filtration_of_le p ?_ (pow_mem_weight_filtration_4 (pow_mem_weight_filtration_4 (variable_mem_weight_filtration_const_two p (ω := ω) (constant_degree_atlas u)) p) a)
  rw [coordinate_weight_eq_inv_pow]
  have h0 : ω (constant_degree_atlas u).1.1 = ω u := rfl
  rw [h0]
  have e : (p : ℝ) * (ω u * (1 / p)) = ω u := by
    field_simp
  rw [e]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hω u).2

end NormalizedMomentBounds

section linear_system_solution_quot_size_bound

variable {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (V : JacobianSystem ι)

def complement_jacobian : Matrix V.dependent V.dependent (MvPolynomial ι ℤ) :=
  Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)

def integral_constraint_polynomial : MvPolynomial ι ℤ := Classical.choose V.mul_right_compatibility

def dependency_polynomial (l i : V.dependent) : MvPolynomial ι ℤ :=
  integral_constraint_polynomial V * (complement_jacobian V).adjugate l i

theorem adjugate_mul_jacobian (i j : V.dependent) :
    ∑ l, dependency_polynomial V l i * pderiv (l : ι) (V.eqn j) = if i = j then V.Δ else 0 := by
  have hc := Classical.choose_spec V.mul_right_compatibility
  have hm : ∑ l, (complement_jacobian V).adjugate l i * complement_jacobian V j l =
      ((complement_jacobian V) * (complement_jacobian V).adjugate) j i := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hm
  have hs : ∑ l, dependency_polynomial V l i * pderiv (l : ι) (V.eqn j) =
      integral_constraint_polynomial V * ∑ l, (complement_jacobian V).adjugate l i * complement_jacobian V j l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [dependency_polynomial, complement_jacobian, mul_assoc]
  rw [hs, hm]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, mul_one]
    rw [mul_comm]
    exact hc.symm
  · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]

def dependent_derivation [Fintype V.dependent] (i : V.dependent) :
    Derivation (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2))
      (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) :=
  ∑ l, integer_polynomial_lift p (dependency_polynomial V l i) • padic_coordinate_derivation p (l : ι)

theorem finite_derivation_apply {s : Finset V.dependent}
    (f : V.dependent → Derivation (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2))
      (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2))) (x : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) :
    (∑ l ∈ s, f l) x = ∑ l ∈ s, f l x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem witt_constraint_constant_coeff [Fintype V.dependent] (i j : V.dependent) :
    dependent_derivation p V i ((V.witt_constraint_polynomials p j).coeff 0) = if i = j then integer_polynomial_lift p V.Δ else 0 := by
  obtain rfl : ‹Fintype V.dependent› = Finset.Subtype.fintype V.dependent :=
    Subsingleton.elim _ _
  rw [dependent_derivation, finite_derivation_apply, mapped_equation_eq]
  simp_rw [Derivation.smul_apply, derivative_integer_lift, smul_eq_mul, ← map_mul, ← map_sum,
    adjugate_mul_jacobian, apply_ite (integer_polynomial_lift p), map_zero]

theorem witt_constraint_linear_coeff [Fintype V.dependent] (i j : V.dependent) :
    dependent_derivation p V i ((V.witt_constraint_polynomials p j).coeff 1) =
      if i = j then -((V.witt_constraint_polynomials p j).coeff 0 ^ (p - 1) * integer_polynomial_lift p V.Δ) else 0 := by
  obtain rfl : ‹Fintype V.dependent› = Finset.Subtype.fintype V.dependent :=
    Subsingleton.elim _ _
  have h0 := witt_constraint_constant_coeff p V i j
  rw [dependent_derivation, finite_derivation_apply] at h0 ⊢
  simp_rw [Derivation.smul_apply, witt_constraint_coeff, smul_eq_mul, mul_neg,
    Finset.sum_neg_distrib, mul_left_comm _ ((V.witt_constraint_polynomials p j).coeff 0 ^ (p - 1)),
    ← Finset.mul_sum]
  simp_rw [Derivation.smul_apply, smul_eq_mul] at h0
  rw [h0]
  split_ifs <;> simp

theorem dependent_transform_weight_bound [Fintype V.dependent] {ω : ι → ℝ}
    (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (i : V.dependent) {e : ℕ}
    (he : ∀ l, (dependency_polynomial V l i).totalDegree ≤ e) {F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)}
    {d : ℝ} (hF : F ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω d) :
    dependent_derivation p V i F ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω (d + e / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [dependent_derivation, finite_derivation_apply]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul]
  refine mem_binary_padic_weight_filtration_of_le p ?_ (mul_mem_weight_filtration_add_2 (padic_transform_degree_bound p hω (dependency_polynomial V l i))
    (derivative_mem_weight_filtration_1 p (fun l => (hω l).1) (l : ι) hF))
  have : ((dependency_polynomial V l i).totalDegree : ℝ) / p ≤ e / p :=
    div_le_div_of_nonneg_right (by exact_mod_cast he l) hp.le
  linarith

end linear_system_solution_quot_size_bound

end w_arith.AbelianHeights_1.TaylorExpansion
