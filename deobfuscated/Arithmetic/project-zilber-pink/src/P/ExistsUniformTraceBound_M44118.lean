module
public import P.WittCoordinateLift_M36453
import P.CompatibleLevelOperatorBound_M26744
import P.RankPreservingEvaluationBound_M59446

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

omit [Fact p.Prime] in
theorem ev_variable (z : WittCoordinateLift p ι S) (v : RelationTerm dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _
theorem ev_eq_of_truncate_eq {z z' : WittCoordinateLift p ι S}
    (h : ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) :
    ev K dep z = ev K dep z' :=
  algHom_ext fun v => by rw [ev_variable, ev_variable]; exact MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.1 (h _) _ v.2
theorem map_coordinate_eval (φ : S →ₐ[K] S') (z : WittCoordinateLift p ι S) (Q : Pol_101 K dep) :
    φ (ev K dep z Q) = ev K dep (WittCoordinateLift.map (φ : S →+* S') z) Q := by
  rw [← AlgHom.comp_apply]; congr 1; ext v; simp [ev_variable, WittCoordinateLift.map]
theorem WittCoordinateLift.witt_lift_map_add (f : S →+* S') (x y : WittCoordinateLift p ι S) :
    WittCoordinateLift.map f (x + y) = WittCoordinateLift.map f x + WittCoordinateLift.map f y :=
  _root_.funext fun _ => _root_.map_add (WittVector.map f) _ _
theorem WittCoordinateLift.map_integer_witt_lift (f : S →+* S') (z : ι → ℤ) : WittCoordinateLift.map f (integer_witt_lift p S z) = integer_witt_lift p S' z :=
  _root_.funext fun _ => _root_.map_intCast (WittVector.map f) _
theorem truncate_eval_universal_witt (z : WittCoordinateLift p ι S) (l : ι) :
    WittVector.truncate (dep l) (WittCoordinateLift.map (ev K dep z : Pol_101 K dep →+* S) (exists_universal_support_polynomial p dep K) l) =
      WittVector.truncate (dep l) (z l) :=
  MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j h => by
    simp [WittCoordinateLift.map, MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt h, MultivariatePolynomialTheory.relation_term_of_lt]; exact ev_variable _ _
theorem eval_elimination_coordinate (Q : Pol_101 K dep) : ev K dep (exists_universal_support_polynomial p dep K) Q = Q := by
  simp [ev, MultivariatePolynomialTheory.support_polynomial_top_coeff]
theorem finite_place_approximation (Q : Pol_101 K dep) : ev K dep (0 : WittCoordinateLift p ι K) Q = constantCoeff Q := by
  simp [ev]
theorem witt_lift_truncate_congr [CharP S p] {z z' : ι → ℤ} {l : ι} {n : ℕ}
    (h : z l ≡ z' l [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (integer_witt_lift p S z l) = WittVector.truncate n (integer_witt_lift p S z' l) := by
  have := TruncatedWittVector.charP_zmod p n
  have e : WittVector.truncate n (z l : WittVector p (ZMod p)) =
      WittVector.truncate n (z' l : WittVector p (ZMod p)) := by
    rw [_root_.map_intCast, _root_.map_intCast, CharP.intCast_eq_intCast _ (p ^ n)]
    exact_mod_cast h
  simp only [integer_witt_lift, ← _root_.map_intCast (WittVector.map (p := p) (ZMod.castHom dvd_rfl S)) (z l),
    ← _root_.map_intCast (WittVector.map (p := p) (ZMod.castHom dvd_rfl S)) (z' l)]
  exact MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j hj => by
    simp only [WittVector.map_coeff, MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.1 e j hj]
theorem integer_witt_lift_coeff_zero (z : ι → ℤ) (l : ι) : (integer_witt_lift p S z l).coeff 0 = (z l : S) :=
  _root_.map_intCast (WittVector.constantCoeff (p := p)) (z l)
theorem derivation_eq_sum_pderiv_1 (I : Mat_100 dep) (Q : Pol_101 K dep) : D p K I Q = (eventually_distance_bound_of_rationality p dep K Q).coeff I := rfl
private theorem WittCoordinateLift.ring_map_comp_compatible {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E)
    (f : A →+* B) (z : WittCoordinateLift p ι A) : WittCoordinateLift.map g (WittCoordinateLift.map f z) = WittCoordinateLift.map (g.comp f) z := rfl
private theorem WittCoordinateLift.map_zero_1 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    WittCoordinateLift.map f (0 : WittCoordinateLift p ι A) = 0 :=
  _root_.funext fun _ => _root_.map_zero (WittVector.map f)
private theorem map_universal_support_polynomial_1 {A B : Type} [CommRing A] [CommRing B] (f : Pol_101 A dep →+* Pol_101 B dep)
    (hf : ∀ v, f (X v) = X v) : WittCoordinateLift.map f (exists_universal_support_polynomial p dep A) = exists_universal_support_polynomial p dep B := by
  refine _root_.funext fun l => WittVector.ext fun j => ?_
  simp only [WittCoordinateLift.map, exists_universal_support_polynomial, WittVector.map_coeff, WittVector.coeff_mk]
  split_ifs
  exacts [hf _, _root_.map_zero f]
omit [Fact p.Prime] in
private theorem eval_universal_support_eq_map (Q : Pol_101 K dep) :
    ev K dep (exists_universal_support_polynomial p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  induction Q using MvPolynomial.induction_on <;>
    simp_all [ev_variable, MultivariatePolynomialTheory.support_polynomial_top_coeff, MvPolynomial.algebraMap_apply]
private theorem eval_map_const (y : WittCoordinateLift p ι S) (R : Pol_101 K dep) :
    ev K dep (WittCoordinateLift.map (C : S →+* Pol_101 S dep) y) R = C (ev K dep y R) := by
  induction R using MvPolynomial.induction_on <;>
    simp_all [ev_variable, WittCoordinateLift.map, MvPolynomial.algebraMap_apply]
omit [Fact p.Prime] in
private theorem alg_hom_comp_constant (φ : Pol_101 K dep →ₐ[K] S) : (φ : Pol_101 K dep →+* S).comp C = algebraMap K S :=
  RingHom.ext (algHom_C φ)
variable (K dep) in
private def exi_114 (x η : WittCoordinateLift p ι S) : Pol_101 (Pol_101 K dep) dep →ₐ[K] S :=
  aevalTower (ev K dep x) fun v => (η v.1.1).coeff v.1.2

private theorem eval_translation (x η : WittCoordinateLift p ι S) (Q : Pol_101 K dep) :
    exi_114 dep K x η (eventually_distance_bound_of_rationality p dep K Q) = ev K dep (x + η) Q := by
  rw [eventually_distance_bound_of_rationality, map_coordinate_eval, WittCoordinateLift.witt_lift_map_add, WittCoordinateLift.ring_map_comp_compatible, show ((exi_114 dep K x η : Pol_101 (Pol_101 K dep) dep →+* S).comp C)
    = (ev K dep x : Pol_101 K dep →+* S) from RingHom.ext fun q => by simp [exi_114]]
  refine congr($(ev_eq_of_truncate_eq fun l => ?_) Q)
  rw [Pi.add_apply, Pi.add_apply, _root_.map_add, _root_.map_add, truncate_eval_universal_witt]
  exact congrArg _ (MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j h => by
    simp only [WittCoordinateLift.map, WittVector.map_coeff, MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt h]
    exact aevalTower_X _ _ _)
omit [Fact p.Prime] in
private theorem trace_bound_monomial (x η : WittCoordinateLift p ι S) (I : Mat_100 dep) (R : Pol_101 K dep) :
    exi_114 dep K x η (monomial I R) = ev K dep x R * ev K dep η (monomial I 1) := by
  rw [show monomial I R = C R * monomial I 1 by rw [C_mul_monomial, mul_one], _root_.map_mul]
  congr 1
  · exact aevalTower_C _ _ _
  · show eval₂ _ _ _ = aeval _ _
    rw [eval₂_monomial, aeval_monomial, _root_.map_one, _root_.map_one]
omit [Fact p.Prime] in
private theorem trace_bound_eq_sum_coeff_eval (x η : WittCoordinateLift p ι S) {G : Pol_101 (Pol_101 K dep) dep} {s : Finset (Mat_100 dep)}
    (hs : G.support ⊆ s) :
    exi_114 dep K x η G = ∑ I ∈ s, ev K dep x (G.coeff I) * ev K dep η (monomial I 1) := by
  conv_lhs => rw [G.as_sum]
  simp only [_root_.map_sum, trace_bound_monomial]
  exact Finset.sum_subset hs fun I _ h => by simp only [mem_support_iff, not_not] at h; simp [h]
theorem exists_eval_sub_eq_sum (x η : WittCoordinateLift p ι S) (Q : Pol_101 K dep) {s : Finset (Mat_100 dep)}
    (hs : (eventually_distance_bound_of_rationality p dep K Q).support ⊆ s) :
    ev K dep (x + η) Q = ∑ I ∈ s, ev K dep x (D p K I Q) * ev K dep η (monomial I 1) := by
  rw [← eval_translation, trace_bound_eq_sum_coeff_eval _ _ hs]; rfl
private theorem universal_polynomial_coeff (x : WittCoordinateLift p ι S) (I : Mat_100 dep) (Q : Pol_101 K dep) :
    (ev K dep (WittCoordinateLift.map (C : S →+* Pol_101 S dep) x + exists_universal_support_polynomial p dep S) Q).coeff I =
      ev K dep x (D p K I Q) := by
  classical
  rw [exists_eval_sub_eq_sum _ _ Q (Finset.subset_insert I _)]
  simp [eval_map_const, eval_universal_support_eq_map, coeff_sum, coeff_monomial]
theorem degree_zero_1 : D p K (0 : Mat_100 dep) = 1 := by
  classical
  refine LinearMap.ext fun Q => ?_
  have := exists_eval_sub_eq_sum (exists_universal_support_polynomial p dep K) 0 Q (Finset.subset_insert 0 (eventually_distance_bound_of_rationality p dep K Q).support)
  simp only [add_zero, eval_elimination_coordinate] at this
  simp only [ev, Pi.zero_apply, WittVector.zero_coeff, aeval_zero',
    constantCoeff_monomial] at this
  simpa using this.symm
theorem constant_coeff_atlas_polynomial (I : Mat_100 dep) (Q : Pol_101 K dep) :
    constantCoeff (D p K I Q) = Q.coeff I := by
  rw [← finite_place_approximation (p := p), ← universal_polynomial_coeff, WittCoordinateLift.map_zero_1, zero_add, eval_elimination_coordinate]
theorem derivative_mul_antidiagonal [DecidableEq ι] (I : Mat_100 dep) (Q R : Pol_101 K dep) :
    D p K I (Q * R) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, D p K q.1 Q * D p K q.2 R := by
  simp only [derivation_eq_sum_pderiv_1, _root_.map_mul, coeff_mul]
theorem exists_support_of_derivative_support [DecidableEq ι] {I a : Mat_100 dep} {Q : Pol_101 K dep} (ha : a ∈ (D p K I Q).support) :
    ∃ b ∈ Q.support, exists_ring_maps_with_nilpotent_images p b = exists_ring_maps_with_nilpotent_images p a + exists_ring_maps_with_nilpotent_images p I :=
  MultivariatePolynomialTheory.filtration_weight_add ha
theorem finite_bounded_valuation_indices [Finite ι] [DecidableEq ι] (w : ι → ℕ) :
    {a : Mat_100 dep | exists_ring_maps_with_nilpotent_images p a = w}.Finite :=
  (Set.finite_Icc 0 (Finsupp.equivFunOnFinite.symm fun v : RelationTerm dep => w v.1.1)).subset
    fun a ha => ⟨zero_le, fun v => by
      show a v ≤ w v.1.1
      rw [← show exists_ring_maps_with_nilpotent_images p a = w from ha]
      exact Finsupp.le_weight _ (by simp [(Fact.out : p.Prime).ne_zero]) a⟩
private theorem iterated_derivative_eq_sum (I J : Mat_100 dep) (Q : Pol_101 K dep) {s : Finset (Mat_100 dep)}
    (hs : (eventually_distance_bound_of_rationality p dep K Q).support ⊆ s) :
    D p K I (D p K J Q) = ∑ L ∈ s, (D p K J (monomial L 1)).coeff I • D p K L Q := by
  rw [← eval_elimination_coordinate (p := p) (D p K I (D p K J Q)), ← universal_polynomial_coeff, ← universal_polynomial_coeff, WittCoordinateLift.witt_lift_map_add,
    add_assoc, exists_eval_sub_eq_sum _ _ Q hs]
  simp [coeff_sum, eval_map_const, eval_elimination_coordinate, universal_polynomial_coeff, eval_universal_support_eq_map, coeff_map, smul_eq_C_mul,
    mul_comm]
private theorem coeff_derivative_symm (I J : Mat_100 dep) (R : Pol_101 K dep) :
    (D p K J R).coeff I = (D p K I R).coeff J := by
  classical
  conv_lhs => rw [derivation_eq_sum_pderiv_1, eventually_distance_bound_of_rationality, add_comm, exists_eval_sub_eq_sum _ _ R (Finset.subset_insert I _)]
  simp [eval_map_const, eval_elimination_coordinate, eval_universal_support_eq_map, coeff_sum, coeff_map, coeff_monomial, mul_comm _ (C _)]
theorem adjoint_basis_mul_expansion [Finite ι] [DecidableEq ι] (I J : Mat_100 dep) :
    D p K I * D p K J =
      ∑ L ∈ (finite_bounded_valuation_indices (p := p) (exists_ring_maps_with_nilpotent_images p I + exists_ring_maps_with_nilpotent_images p J)).toFinset,
        (D p K J (monomial L 1)).coeff I • D p K L := by
  refine LinearMap.ext fun Q => ?_
  simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    iterated_derivative_eq_sum I J Q (Finset.subset_union_right
      (s₁ := (finite_bounded_valuation_indices (p := p) (dep := dep) (exists_ring_maps_with_nilpotent_images p I + exists_ring_maps_with_nilpotent_images p J)).toFinset))]
  refine (Finset.sum_subset Finset.subset_union_left fun L _ hL => ?_).symm
  by_cases h : (D p K J (monomial L 1)).coeff I = 0
  · simp [h]
  obtain ⟨b, hb, e⟩ := exists_support_of_derivative_support (mem_support_iff.2 h)
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hb)
  exact (hL (by simpa using e)).elim
theorem derivatives_commute (I J : Mat_100 dep) : Commute (D p K I) (D p K J) :=
  LinearMap.ext fun Q => by simp only [Module.End.mul_apply, iterated_derivative_eq_sum _ _ Q subset_rfl, coeff_derivative_symm I J]
theorem differential_relation_under_embedding {A : Type} [CommRing A] (f : K →+* A) (I : Mat_100 dep) (Q : Pol_101 K dep) :
    D p A I (MvPolynomial.map f Q) = MvPolynomial.map f (D p K I Q) := by
  have exists_ad_nilpotent_eigenvector_of_row_pairings : WittCoordinateLift.map (MvPolynomial.map (MvPolynomial.map f))
      (WittCoordinateLift.map C (exists_universal_support_polynomial p dep K) + exists_universal_support_polynomial p dep (Pol_101 K dep)) =
        WittCoordinateLift.map C (exists_universal_support_polynomial p dep A) + exists_universal_support_polynomial p dep (Pol_101 A dep) := by
    rw [WittCoordinateLift.witt_lift_map_add, WittCoordinateLift.ring_map_comp_compatible, map_comp_C, ← WittCoordinateLift.ring_map_comp_compatible, map_universal_support_polynomial_1 _ fun _ => map_X _ _,
      map_universal_support_polynomial_1 _ fun _ => map_X _ _]
  rw [derivation_eq_sum_pderiv_1, derivation_eq_sum_pderiv_1, ← coeff_map]
  refine congrArg (fun P : Pol_101 (Pol_101 A dep) dep => P.coeff I) ?_
  induction Q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add Q R hQ hR => simp [hQ, hR]
  | mul_X Q v ih =>
    rw [_root_.map_mul, _root_.map_mul, map_X, _root_.map_mul, ih, eventually_distance_bound_of_rationality, eventually_distance_bound_of_rationality, ev_variable, ev_variable, ← exists_ad_nilpotent_eigenvector_of_row_pairings,
      _root_.map_mul]; rfl
theorem eval_translate_witt (y : WittCoordinateLift p ι K) (x : WittCoordinateLift p ι S) (Q : Pol_101 K dep) :
    ev K dep x (trdeg_of_independent_coordinate_polynomials dep K y Q) = ev K dep (WittCoordinateLift.map (algebraMap K S) y + x) Q := by
  rw [trdeg_of_independent_coordinate_polynomials, map_coordinate_eval, WittCoordinateLift.witt_lift_map_add, WittCoordinateLift.ring_map_comp_compatible, alg_hom_comp_constant]
  refine congr($(ev_eq_of_truncate_eq fun l => ?_) Q)
  rw [Pi.add_apply, Pi.add_apply, _root_.map_add, _root_.map_add, truncate_eval_universal_witt]
theorem period_action_zero : trdeg_of_independent_coordinate_polynomials dep K (0 : WittCoordinateLift p ι K) = AlgHom.id K _ :=
  AlgHom.ext fun Q => by simp [trdeg_of_independent_coordinate_polynomials, WittCoordinateLift.map_zero_1, eval_elimination_coordinate]
theorem period_uniformization_add (y y' : WittCoordinateLift p ι K) (Q : Pol_101 K dep) :
    trdeg_of_independent_coordinate_polynomials dep K (y + y') Q = trdeg_of_independent_coordinate_polynomials dep K y (trdeg_of_independent_coordinate_polynomials dep K y' Q) := by
  simp only [trdeg_of_independent_coordinate_polynomials]
  rw [map_coordinate_eval, WittCoordinateLift.witt_lift_map_add, WittCoordinateLift.witt_lift_map_add, WittCoordinateLift.ring_map_comp_compatible, alg_hom_comp_constant, algebraMap_eq]
  refine congr($(ev_eq_of_truncate_eq fun l => ?_) Q)
  simp only [Pi.add_apply, _root_.map_add, truncate_eval_universal_witt]; abel
theorem valuation_bound_range_eq {y y' : WittCoordinateLift p ι K}
    (h : ∀ l, WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    trdeg_of_independent_coordinate_polynomials dep K y = trdeg_of_independent_coordinate_polynomials dep K y' :=
  ev_eq_of_truncate_eq fun l => by
    simp only [Pi.add_apply, _root_.map_add]
    congr 1
    exact MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j hj => by
      simp only [WittCoordinateLift.map, WittVector.map_coeff, MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.1 (h l) j hj]
theorem coeff_eq_eval_derivative (y : WittCoordinateLift p ι K) (I : Mat_100 dep) (Q : Pol_101 K dep) :
    (trdeg_of_independent_coordinate_polynomials dep K y Q).coeff I = ev K dep y (D p K I Q) :=
  universal_polynomial_coeff y I Q
theorem valuation_bound_commutes_derivative (y : WittCoordinateLift p ι K) (I : Mat_100 dep) (Q : Pol_101 K dep) :
    trdeg_of_independent_coordinate_polynomials dep K y (D p K I Q) = D p K I (trdeg_of_independent_coordinate_polynomials dep K y Q) := by
  rw [← eval_elimination_coordinate (p := p) (trdeg_of_independent_coordinate_polynomials dep K y (D p K I Q)), ← eval_elimination_coordinate (p := p) (D p K I (trdeg_of_independent_coordinate_polynomials dep K y Q)), eval_translate_witt,
    ← universal_polynomial_coeff, ← universal_polynomial_coeff, eval_translate_witt]
  simp only [WittCoordinateLift.witt_lift_map_add, WittCoordinateLift.ring_map_comp_compatible, IsScalarTower.algebraMap_eq K (Pol_101 K dep) (Pol_101 (Pol_101 K dep) dep),
    algebraMap_eq, add_assoc]
theorem valuation_refinement_congr [DecidableEq ι] {y : WittCoordinateLift p ι K} {a : Mat_100 dep} {Q : Pol_101 K dep}
    (ha : a ∈ (trdeg_of_independent_coordinate_polynomials dep K y Q).support) :
    ∃ b ∈ Q.support, (∀ l, exists_ring_maps_with_nilpotent_images p a l ≤ exists_ring_maps_with_nilpotent_images p b l) ∧ ∀ l, y l = 0 → exists_ring_maps_with_nilpotent_images p a l = exists_ring_maps_with_nilpotent_images p b l := by
  rw [mem_support_iff, coeff_eq_eval_derivative, ev, aeval_def, eval₂_eq] at ha
  obtain ⟨c, hc, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨b, hb, e⟩ := exists_support_of_derivative_support hc
  refine ⟨b, hb, fun l => by simp [e], fun l hl => ?_⟩
  suffices exists_ring_maps_with_nilpotent_images p c l = 0 by simp [e, this]
  simp only [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v wed_100 => ?_
  split_ifs with h
  · exact (eva_108 (by rw [Finset.prod_eq_zero wed_100 (by simp [h, hl, Finsupp.mem_support_iff.1 wed_100]),
      mul_zero])).elim
  · simp
theorem relation_derivative_variable [DecidableEq ι] (v u : RelationTerm dep) :
    (u = v → D p K (Finsupp.single v 1) (X u) = 1) ∧
    (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 → D p K (Finsupp.single v 1) (X u) = 0) ∧
    D p K (Finsupp.single v 1) (X u) ∈
      supported K {t : RelationTerm dep | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2} := by
  rw [derivation_eq_sum_pderiv_1, MultivariatePolynomialTheory.linear_coeff_eq_delta_add]
  refine ⟨fun h => ?_, fun h => ?_, add_mem ?_ (MultivariatePolynomialTheory.coeff_compare_local_sections_mem u _)⟩
  · subst h; rw [if_pos rfl, MultivariatePolynomialTheory.linear_coeff_compare_sections_zero (by simp [MultivariatePolynomialTheory.rank_preserving_evaluation_bound]), add_zero]
  · rw [if_neg (by rintro rfl; simp at h), zero_add,
      MultivariatePolynomialTheory.linear_coeff_compare_sections_zero (by
        rintro ⟨h1, h2⟩; rcases h with h | h; exacts [h h1.symm, by omega])]
  · split_ifs
    exacts [one_mem _, zero_mem _]
private theorem first_derivative_mul [DecidableEq ι] (v : RelationTerm dep) (Q R : Pol_101 K dep) :
    D p K (Finsupp.single v 1) (Q * R) =
      D p K (Finsupp.single v 1) Q * R + Q * D p K (Finsupp.single v 1) R := by
  rw [derivative_mul_antidiagonal, Finsupp.antidiagonal_single, Finset.sum_map,
    show Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} from rfl]
  simp [degree_zero_1, add_comm]
theorem derivation_eq_sum_pderiv_3 [Finite ι] [DecidableEq ι] (v : RelationTerm dep) (Q : Pol_101 K dep) :
    D p K (Finsupp.single v 1) Q =
      ∑ u : RelationTerm dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [derivation_eq_sum_pderiv_1, MvPolynomial.algebraMap_apply, coeff_C, eq_comm (a := (0 : Mat_100 dep))]
  | add Q R hQ hR => simp [hQ, hR, mul_add, Finset.sum_add_distrib]
  | mul_X Q w h =>
    rw [first_derivative_mul, h]
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_comm, mul_left_comm, add_comm]
theorem partial_derivative_eq_zero_of_label [Finite ι] [DecidableEq ι] {l : ι} {Q : Pol_101 K dep}
    (h : ∀ v : RelationTerm dep, v.1.1 = l → D p K (Finsupp.single v 1) Q = 0) (v : RelationTerm dep)
    (wed_100 : v.1.1 = l) : pderiv v Q = 0 := by
  suffices ∀ k, ∀ v : RelationTerm dep, v.1.1 = l → dep l - v.1.2 = k → pderiv v Q = 0 from
    this _ v wed_100 rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v wed_100 hk
    have key : ∑ u : RelationTerm dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q =
        D p K (Finsupp.single v 1) (X v) * pderiv v Q := by
      refine Finset.sum_eq_single v (fun u _ huv => ?_) (by simp)
      by_cases hb : u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2
      · rw [(relation_derivative_variable v u).2.1 hb, zero_mul]
      push_neg at hb
      have eva_108 : v.1.2 ≠ u.1.2 := fun e => huv (MultivariatePolynomialTheory.relation_term_ext hb.1 e.symm)
      have hu := u.2
      rw [hb.1, wed_100] at hu
      rw [ih _ (by omega) u (hb.1.trans wed_100) rfl, mul_zero]
    have := h v wed_100
    rwa [derivation_eq_sum_pderiv_3, key, (relation_derivative_variable v v).1 rfl, one_mul] at this
end Ari_102.Pri_101.PolynomialElimination_2
