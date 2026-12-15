import P.PolynomialExpressionBoundMapOfMonomial_M25788
import P.CoordinateRelationTerm_M23031
import P.ExistsBoundedCounterexampleCondition_M18600
import P.EvalWittCoordinate_M01435

section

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

end

end

section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2

section affine_ratio_cover_point_coordinates
variable {F Ω V : Type}

private def map_coeff_linear_1 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F) :
    MvPolynomial V Ω →+ MvPolynomial V F where
  toFun := AddMonoidAlgebra.map l.toAddMonoidHom
  map_zero' := AddMonoidAlgebra.map_zero _
  map_add' := AddMonoidAlgebra.map_add _

private theorem coeff_map_linear_2 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (q : MvPolynomial V Ω) (n : V →₀ ℕ) : (map_coeff_linear_1 l q).coeff n = l (q.coeff n) :=
  rfl

private theorem coefficient_projection_mul_map [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (c : MvPolynomial V Ω) (g : MvPolynomial V F) :
    map_coeff_linear_1 l (c * map (algebraMap F Ω) g) = map_coeff_linear_1 l c * g := by
  classical
  ext n
  rw [coeff_map_linear_2, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_map, coeff_map_linear_2, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul,
    mul_comm]

open Classical in
private theorem polynomial_extension_basis_expansion [Field F] [Field Ω] [Algebra F Ω] (q : MvPolynomial V Ω) :
    let b := Module.Basis.ofVectorSpace F Ω
    q = ∑ k ∈ q.support.biUnion fun n => (b.repr (q.coeff n)).support,
      C (b k) * map (algebraMap F Ω) (map_coeff_linear_1 (b.coord k) q) := by
  intro b
  ext n
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_map, coeff_map_linear_2, Module.Basis.coord_apply]
  have hsub : (b.repr (q.coeff n)).support ⊆
      q.support.biUnion fun n => (b.repr (q.coeff n)).support := by
    by_cases hn : n ∈ q.support
    · exact Finset.subset_biUnion_of_mem (fun n => (b.repr (q.coeff n)).support) hn
    · rw [notMem_support_iff.mp hn, map_zero, Finsupp.support_zero]
      exact Finset.empty_subset _
  conv_lhs => rw [← b.linearCombination_repr (q.coeff n), Finsupp.linearCombination_apply]
  rw [Finsupp.sum_of_support_subset _ hsub (fun i a => a • b i) fun i _ => zero_smul F (b i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, mul_comm]

open Classical in
private theorem ideal_span_descent_field_extension [Field F] [Field Ω] [Algebra F Ω]
    (S : Set (MvPolynomial V F)) (f₀ : MvPolynomial V F) (s : MvPolynomial V Ω) (a : V → Ω)
    (hs : eval a s ≠ 0)
    (hmem : s * map (algebraMap F Ω) f₀ ∈ Ideal.span (map (algebraMap F Ω) '' S)) :
    ∃ q : MvPolynomial V F, eval a (map (algebraMap F Ω) q) ≠ 0 ∧ q * f₀ ∈ Ideal.span S := by
  set b := Module.Basis.ofVectorSpace F Ω
  have hk : ∃ k, eval a (map (algebraMap F Ω) (map_coeff_linear_1 (b.coord k) s)) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hs
    rw [polynomial_extension_basis_expansion (F := F) s, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_mul, h k, mul_zero]
  obtain ⟨k, hk⟩ := hk
  refine ⟨map_coeff_linear_1 (b.coord k) s, hk, ?_⟩
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  rw [← coefficient_projection_mul_map, ← hc, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [smul_eq_mul, coefficient_projection_mul_map]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (ht i.2))

end affine_ratio_cover_point_coordinates

section height_inequality_condition
variable {R F Ω V : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  [Field Ω] [Algebra F Ω]

omit [IsDomain R] [IsFractionRing R F] in
private theorem exists_polynomial_common_denominator (b : R) (q : MvPolynomial V F)
    (hq : ∀ y ∈ q.coeffs, IsLocalization.IsInteger R (b • y)) :
    ∃ q' : MvPolynomial V R, map (algebraMap R F) q' = C (algebraMap R F b) * q := by
  have hr : C (algebraMap R F b) * q ∈ Set.range (map (algebraMap R F)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hy
    rw [mem_support_iff, coeff_C_mul] at hn
    rw [coeff_C_mul]
    have module_condition_of_extension : q.coeff n ∈ q.coeffs :=
      coeff_mem_coeffs n (right_ne_zero_of_mul hn)
    obtain ⟨r, hr⟩ := hq _ module_condition_of_extension
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  exact hr

open Classical in
private theorem exists_multiplier_of_fraction_span (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (q : MvPolynomial V F) (a : V → Ω) (hq : eval a (map (algebraMap F Ω) q) ≠ 0)
    (hmem : q * map (algebraMap R F) f₀ ∈ Ideal.span (map (algebraMap R F) '' S)) :
    ∃ t : MvPolynomial V R, eval a (map ((algebraMap F Ω).comp (algebraMap R F)) t) ≠ 0 ∧
      t * f₀ ∈ Ideal.span S := by
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨u, hu, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    ((insert q (Finset.univ.image c)).biUnion fun y => y.coeffs)
  have hint : ∀ y ∈ insert q (Finset.univ.image c), ∃ y' : MvPolynomial V R,
      map (algebraMap R F) y' = C (algebraMap R F b) * y := fun y hy =>
    exists_polynomial_common_denominator (b : R) y fun z hz => hb z (Finset.mem_biUnion.mpr ⟨y, hy, hz⟩)
  obtain ⟨t, ht⟩ := hint q (Finset.mem_insert_self _ _)
  choose c' hc' using fun i => hint (c i)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i)))
  have analytic_polynomial_condition_of_special_linear : algebraMap R F b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (nonZeroDivisors.coe_ne_zero b)
  refine ⟨t, ?_, ?_⟩
  · rw [← map_map, ht, map_mul, map_C, map_mul, eval_C]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap F Ω).injective).mpr analytic_polynomial_condition_of_special_linear) hq
  · have heq : t * f₀ = ∑ i, c' i * (i : MvPolynomial V R) := by
      apply map_injective _ (IsFractionRing.injective R F)
      rw [map_mul, ht, map_sum, mul_assoc, ← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hc' i, smul_eq_mul, mul_assoc]
    rw [heq]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (hu i.2))

end height_inequality_condition

open Classical in
private theorem ideal_span_descent_of_eval_ne_zero {R Ω V : Type} [CommRing R] [IsDomain R] [Field Ω]
    (e : R →+* Ω) (he : Function.Injective e) (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (s : MvPolynomial V Ω) (a : V → Ω) (hs : eval a s ≠ 0)
    (hmem : s * map e f₀ ∈ Ideal.span (map e '' S)) :
    ∃ t : MvPolynomial V R, eval a (map e t) ≠ 0 ∧ t * f₀ ∈ Ideal.span S := by
  let _ : Algebra (FractionRing R) Ω := (IsFractionRing.lift he).toAlgebra
  have hcomp : (algebraMap (FractionRing R) Ω).comp (algebraMap R (FractionRing R)) = e :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap he r
  have is_unit_of_matrix_base_change : ∀ q : MvPolynomial V R, map e q =
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := fun q => by
    rw [map_map, hcomp]
  have h_loc_24996 : ⇑(map e : MvPolynomial V R →+* MvPolynomial V Ω) = fun q =>
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := funext is_unit_of_matrix_base_change
  rw [is_unit_of_matrix_base_change, h_loc_24996] at hmem
  obtain ⟨q, hq, h_mem_1694⟩ := ideal_span_descent_field_extension
    (map (algebraMap R (FractionRing R)) '' S) _ s a hs (by simpa only [Set.image_image] using hmem)
  obtain ⟨t, ht, h_loc_8941⟩ := exists_multiplier_of_fraction_span S f₀ q a hq h_mem_1694
  exact ⟨t, by rwa [hcomp] at ht, h_loc_8941⟩

section Variables
variable {m : ℕ} {K ι : Type} [Field K] (T : Finset ι)

private def restrict_relation_term (v : RelationTerm fun _ : ι => m + 1) (h : v.1.1 ∈ T) : RelationTerm fun _ : T => m + 1 :=
  ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩

private def extend_relation_term_1 (w : RelationTerm fun _ : T => m + 1) : RelationTerm fun _ : ι => m + 1 :=
  ⟨(w.1.1.1, w.1.2), w.2⟩

private def relation_term_substitution [DecidableEq ι] :
    MvPolynomial (RelationTerm fun _ : ι => m + 1) K →ₐ[K]
      MvPolynomial (RelationTerm fun _ : ι => m + 1) (MvPolynomial (RelationTerm fun _ : T => m + 1) K) :=
  aeval fun v => if h : v.1.1 ∈ T then C (X (restrict_relation_term T v h)) else X v

private def specialize_nested_coefficients :
    MvPolynomial (RelationTerm fun _ : ι => m + 1) (MvPolynomial (RelationTerm fun _ : T => m + 1) K) →+*
      MvPolynomial (RelationTerm fun _ : ι => m + 1) K :=
  eval₂Hom (rename (extend_relation_term_1 T)).toRingHom X

private theorem specialize_relation_substitution [DecidableEq ι] (q : MvPolynomial (RelationTerm fun _ : ι => m + 1) K) :
    specialize_nested_coefficients T (relation_term_substitution T q) = q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [relation_term_substitution, specialize_nested_coefficients, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [relation_term_substitution, specialize_nested_coefficients, aeval_X, h, dite_true, coe_eval₂Hom, eval₂_C]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
      rfl
    · simp [relation_term_substitution, specialize_nested_coefficients, h]

end Variables

private theorem ev_variable {p : ℕ} {ι : Type} (K : Type) [Field K] (d : ι → ℕ) {S : Type} [CommRing S]
    [Algebra K S] (z : WittCoordinateLift p ι S) (v : RelationTerm d) : ev K d z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

private theorem witt_coordinate_eval_eq_map {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω]
    [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : WittCoordinateLift p ι Ω)
    (q : MvPolynomial (RelationTerm fun _ : ι => m + 1) K) :
    witt_coordinate_eval_2 T x q =
      map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (relation_term_substitution T q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [witt_coordinate_eval_2, relation_term_substitution, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [witt_coordinate_eval_2, eval_relation_term, aeval_X, h, ↓reduceIte, AlgHom.toRingHom_eq_coe,
        relation_term_substitution, restrict_relation_term, ↓reduceDIte, map_C, RingHom.coe_coe, C_inj]
      exact (ev_variable K (fun _ : T => m + 1) (fun l => x l) ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩).symm
    · simp [witt_coordinate_eval_2, relation_term_substitution, h]

private theorem eval_restricted_witt_polynomial {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (T : Finset ι) (x : WittCoordinateLift p ι Ω)
    (u : MvPolynomial (RelationTerm fun _ : ι => m + 1) (MvPolynomial (RelationTerm fun _ : T => m + 1) K)) :
    ev K (fun _ : ι => m + 1) x (specialize_nested_coefficients T u) =
      eval (eval_relation_term x) (map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom u) := by
  induction u using MvPolynomial.induction_on with
  | C r =>
    have hr : (ev K (fun _ : ι => m + 1) x).comp (rename (extend_relation_term_1 T)) =
        ev K (fun _ : T => m + 1) fun l => x l := by
      apply MvPolynomial.algHom_ext
      intro w
      simp only [AlgHom.comp_apply, rename_X, ev_variable]
      rfl
    simp only [specialize_nested_coefficients, coe_eval₂Hom, eval₂_C, map_C, eval_C]
    exact DFunLike.congr_fun hr r
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    simp [specialize_nested_coefficients, ev, eval_relation_term]

theorem polynomial_filtration_estimate : exists_multiplier_mem_span_of_witt_eval := by
  intro p _ m K Ω ι _ _ _ _ T x hInj G f s hs hmem
  obtain ⟨t, ht, h_loc_8941⟩ := ideal_span_descent_of_eval_ne_zero
    (ev K (fun _ : T => m + 1) fun l => x l).toRingHom hInj (relation_term_substitution T '' G) (relation_term_substitution T f) s
    (eval_relation_term x) hs (by
      have h_loc_24996 : ⇑(witt_coordinate_eval_2 T x) = fun q =>
          map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (relation_term_substitution T q) :=
        funext (witt_coordinate_eval_eq_map T x)
      rw [h_loc_24996] at hmem
      simpa only [Set.image_image] using hmem)
  refine ⟨specialize_nested_coefficients T t, ?_, ?_⟩
  · rw [eval_restricted_witt_polynomial]
    exact ht
  · have h := Ideal.mem_map_of_mem (specialize_nested_coefficients T) h_loc_8941
    rw [Ideal.map_span, Set.image_image] at h
    simp only [specialize_relation_substitution, Set.image_id'] at h
    rwa [map_mul, specialize_relation_substitution] at h

end w_arith.V.CoprimeSumHypotheses

end

end

section

namespace w_arith.V.CoprimeSumHypotheses

theorem auxiliary_poly_property : substitution_condition_of_polynomial_frame :=
  witt_coordinate_condition_holds_1 polynomial_system_condition_holds_1 polynomial_filtration_estimate

end w_arith.V.CoprimeSumHypotheses

end
