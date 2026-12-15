module
public import P.PolynomialExpressionBoundMapOfMonomial_M56476

@[expose] public section

noncomputable section

namespace w_arith.V.CoprimeSumHypotheses

open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)

section Weight

variable {σ τ S : Type} [CommRing S] (wt : σ → ℕ)

private def mv_polynomial_degree_condition_7 (n : ℕ) (P : MvPolynomial σ S) : Prop :=
  ∀ a ∈ P.support, n ≤ Finsupp.weight wt a

private lemma weighted_degree_zero (n : ℕ) : mv_polynomial_degree_condition_7 wt n (0 : MvPolynomial σ S) := by
  simp [mv_polynomial_degree_condition_7]

private lemma weighted_degree_add {n : ℕ} {P Q : MvPolynomial σ S} (hP : mv_polynomial_degree_condition_7 wt n P)
    (hQ : mv_polynomial_degree_condition_7 wt n Q) : mv_polynomial_degree_condition_7 wt n (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  exacts [hP a h, hQ a h]

private lemma degree_condition_mono {n n' : ℕ} (h : n ≤ n') {P : MvPolynomial σ S}
    (hP : mv_polynomial_degree_condition_7 wt n' P) : mv_polynomial_degree_condition_7 wt n P :=
  fun a ha => h.trans (hP a ha)

private lemma weighted_degree_condition_mul {n n' : ℕ} {P Q : MvPolynomial σ S} (hP : mv_polynomial_degree_condition_7 wt n P)
    (hQ : mv_polynomial_degree_condition_7 wt n' Q) : mv_polynomial_degree_condition_7 wt (n + n') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)

private lemma weighted_degree_finset_sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ S) {n : ℕ}
    (h : ∀ i ∈ s, mv_polynomial_degree_condition_7 wt n (f i)) : mv_polynomial_degree_condition_7 wt n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weighted_degree_zero wt n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact weighted_degree_add wt (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private lemma weighted_degree_condition_of_homogeneous {n : ℕ} {P : MvPolynomial σ S}
    (h : IsWeightedHomogeneous wt P n) : mv_polynomial_degree_condition_7 wt n P :=
  fun _ ha => (h (mem_support_iff.1 ha)).ge

private lemma weighted_component_eq_zero_of_degree_condition {n : ℕ} {P : MvPolynomial σ S} (h : mv_polynomial_degree_condition_7 wt (n + 1) P) :
    weightedHomogeneousComponent wt n P = 0 := by
  classical
  ext d
  by_cases hd : Finsupp.weight wt d = n
  · have hP : P.coeff d = 0 := by
      by_contra eva_108
      have := h d (mem_support_iff.2 eva_108)
      omega
    simp [coeff_weightedHomogeneousComponent, hd, hP]
  · simp [coeff_weightedHomogeneousComponent, hd]

private def PadicPointProximity (n : ℕ) (P Q : MvPolynomial σ S) : Prop :=
  IsWeightedHomogeneous wt Q n ∧ mv_polynomial_degree_condition_7 wt (n + 1) (P - Q)

private lemma PadicPointProximity.exists_field_extension_of_integral {n : ℕ} {P Q : MvPolynomial σ S} (h : PadicPointProximity wt n P Q) :
    mv_polynomial_degree_condition_7 wt n P := by
  have := weighted_degree_add wt (weighted_degree_condition_of_homogeneous wt h.1) (degree_condition_mono wt n.le_succ h.2)
  simpa using this

private lemma PadicPointProximity.mul {n n' : ℕ} {P Q P' Q' : MvPolynomial σ S} (h : PadicPointProximity wt n P Q)
    (h' : PadicPointProximity wt n' P' Q') : PadicPointProximity wt (n + n') (P * P') (Q * Q') := by
  refine ⟨h.1.mul h'.1, ?_⟩
  have e : P * P' - Q * Q' = (P - Q) * P' + Q * (P' - Q') := by ring
  rw [e]
  refine weighted_degree_add wt ?_ ?_
  · exact degree_condition_mono wt (by omega) (weighted_degree_condition_mul wt h.2 (h'.exists_field_extension_of_integral wt))
  · exact degree_condition_mono wt (by omega) (weighted_degree_condition_mul wt (weighted_degree_condition_of_homogeneous wt h.1) h'.2)

private lemma PadicPointProximity.pow {n : ℕ} {P Q : MvPolynomial σ S} (h : PadicPointProximity wt n P Q) (k : ℕ) :
    PadicPointProximity wt (k * n) (P ^ k) (Q ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact ⟨isWeightedHomogeneous_one S wt, by rw [sub_self]; exact weighted_degree_zero wt _⟩
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul wt h

variable (coordinate_absolute_weight : τ → ℕ)

private lemma monomial_image_proximity (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, PadicPointProximity coordinate_absolute_weight (wt v) (f (X v)) (g (X v))) (a : σ →₀ ℕ) (c : S) :
    PadicPointProximity coordinate_absolute_weight (Finsupp.weight wt a) (f (monomial a c)) (g (monomial a c)) := by
  induction a using Finsupp.induction with
  | zero =>
    simp only [map_zero, monomial_zero', algHom_C, algebraMap_eq]
    exact ⟨isWeightedHomogeneous_C coordinate_absolute_weight c, by rw [sub_self]; exact weighted_degree_zero coordinate_absolute_weight _⟩
  | single_add v k a _ _ ih =>
    rw [monomial_single_add, map_mul, map_mul, map_pow, map_pow, map_add, Finsupp.weight_single,
      smul_eq_mul]
    exact ((hX v).pow coordinate_absolute_weight k).mul coordinate_absolute_weight ih

private lemma mapped_monomial_weighted_component (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, PadicPointProximity coordinate_absolute_weight (wt v) (f (X v)) (g (X v))) {n : ℕ} (a : σ →₀ ℕ) (c : S)
    (ha : n ≤ Finsupp.weight wt a) :
    mv_polynomial_degree_condition_7 coordinate_absolute_weight n (f (monomial a c)) ∧ weightedHomogeneousComponent coordinate_absolute_weight n (f (monomial a c)) =
      g (weightedHomogeneousComponent wt n (monomial a c)) := by
  classical
  have hc := monomial_image_proximity wt coordinate_absolute_weight f g hX a c
  refine ⟨degree_condition_mono coordinate_absolute_weight ha (hc.exists_field_extension_of_integral coordinate_absolute_weight), ?_⟩
  rcases ha.eq_or_lt with h | h
  · rw [weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_monomial wt a c h.symm)]
    rw [← h] at hc
    have e : f (monomial a c) = g (monomial a c) + (f (monomial a c) - g (monomial a c)) := by
      ring
    rw [e, map_add, weightedHomogeneousComponent_eq_self hc.1, weighted_component_eq_zero_of_degree_condition coordinate_absolute_weight hc.2,
      add_zero]
  · rw [weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial wt a c rfl)),
]
    simp only [h.ne, ↓reduceIte, map_zero]
    exact weighted_component_eq_zero_of_degree_condition coordinate_absolute_weight (degree_condition_mono coordinate_absolute_weight h (hc.exists_field_extension_of_integral coordinate_absolute_weight))

private lemma weighted_component_image_compatibility (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, PadicPointProximity coordinate_absolute_weight (wt v) (f (X v)) (g (X v))) {n : ℕ} {P : MvPolynomial σ S}
    (hP : mv_polynomial_degree_condition_7 wt n P) :
    mv_polynomial_degree_condition_7 coordinate_absolute_weight n (f P) ∧
      weightedHomogeneousComponent coordinate_absolute_weight n (f P) = g (weightedHomogeneousComponent wt n P) := by
  classical
  rw [P.as_sum]
  simp only [map_sum]
  exact ⟨weighted_degree_finset_sum coordinate_absolute_weight _ _ fun a ha => (mapped_monomial_weighted_component wt coordinate_absolute_weight f g hX a _ (hP a ha)).1,
    Finset.sum_congr rfl fun a ha => (mapped_monomial_weighted_component wt coordinate_absolute_weight f g hX a _ (hP a ha)).2⟩

end Weight

private lemma add_coeff_eq_of_first_two_eq {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ)
    (A B B' : WittVector p R) (h : ∀ i < n, B.coeff i = B'.coeff i) (j : ℕ) (hj : j < n) :
    (A + B).coeff j = (A + B').coeff j := by
  have hB : WittVector.truncate n B = WittVector.truncate n B' := by
    ext i
    simp only [WittVector.coeff_truncate]
    exact h i i.2
  have e : WittVector.truncate n (A + B) = WittVector.truncate n (A + B') := by
    rw [map_add, map_add, hB]
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) e
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

private lemma truncated_polynomial_hom_fixes_constants {p : ℕ} [Fact p.Prime] {m : ℕ} {S ι κ : Type} [CommRing S]
    (x : WittCoordinateLift p ι S) (x' : WittCoordinateLift p ι (Pol_101 S fun _ : κ => m + 1))
    (φ : Pol_101 S (fun _ : ι => m + 1) →+* Pol_101 S fun _ : κ => m + 1) (hC : ∀ s, φ (C s) = C s)
    (h_loc_5661 : ∀ v : RelationTerm (fun _ : ι => m + 1),
      φ (X v) = (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2)
    (l : ι) (j : ℕ) (hj : j < m + 1) :
    (WittVector.map φ (WittVector.map C (x l) + exists_universal_support_polynomial p (fun _ : ι => m + 1) S l)).coeff j =
      (x' l).coeff j := by
  have hA : WittVector.map φ (WittVector.map C (x l)) = WittVector.map C (x l) :=
    WittVector.ext fun n => by simp [WittVector.map_coeff, hC]
  have e : x' l = WittVector.map C (x l) + (x' l - WittVector.map C (x l)) := by ring
  rw [map_add, hA, e]
  refine add_coeff_eq_of_first_two_eq (m + 1) _ _ _ (fun i hi => ?_) j hj
  simp only [WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk, hi, ↓reduceDIte]
  exact h_loc_5661 ⟨(l, i), hi⟩

theorem polynomial_relation_condition_holds_10 : polynomial_relation_condition_13 := by
  intro p _ m K S ι κ _ _ _ _ Q x J x' w hQ coefficient_linear_map_3
  let φ : Pol_101 S (fun _ : ι => m + 1) →ₐ[S] Pol_101 S fun _ : κ => m + 1 :=
    aeval fun v => (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2
  have exi_115 : ev K _ x' Q = φ (shift p m x Q) := by
    have h1 : φ (shift p m x Q) = (φ.restrictScalars K) (shift p m x Q) := rfl
    rw [h1, shift, map_coordinate_eval]
    unfold ev
    congr 2
    funext v
    exact (truncated_polynomial_hom_fixes_constants x x' φ (fun s => by simp [φ]) (fun v => by simp [φ]) v.1.1 v.1.2
      v.2).symm
  have hX : ∀ v : RelationTerm (fun _ : ι => m + 1),
      PadicPointProximity (fun v : RelationTerm (fun _ : κ => m + 1) => relation_term_weight_2 p m v.1.2) (relation_term_weight_2 p m v.1.2)
        (φ (X v)) (polynomial_expression_bound_map_of_monomials p m J (X v)) := by
    intro v
    refine ⟨?_, ?_⟩
    · simp only [polynomial_expression_bound_map_of_monomials, aeval_X]
      exact IsWeightedHomogeneous.sum _ _ _ fun k _ =>
        (isWeightedHomogeneous_X S (fun v : RelationTerm (fun _ : κ => m + 1) => relation_term_weight_2 p m v.1.2)
          _).C_mul _
    · change UniformSectionFrameBounds p m (relation_term_weight_2 p m v.1.2 + 1) (φ (X v) - polynomial_expression_bound_map_of_monomials p m J (X v))
      simpa [φ, aeval_X] using coefficient_linear_map_3 v
  rw [exi_115]
  exact weighted_component_image_compatibility (fun v : RelationTerm (fun _ : ι => m + 1) => relation_term_weight_2 p m v.1.2) _ φ (polynomial_expression_bound_map_of_monomials p m J)
    hX hQ

end w_arith.V.CoprimeSumHypotheses
