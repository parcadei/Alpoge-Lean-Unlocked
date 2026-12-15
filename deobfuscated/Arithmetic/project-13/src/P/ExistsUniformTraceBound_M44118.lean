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
theorem ev_variable (z : WittCoordinateLift p ι S) (v : RelationTerm dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := aeval_X _ _

theorem ev_eq_of_truncate_eq {z z' : WittCoordinateLift p ι S}
    (h : ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) :
    ev K dep z = ev K dep z' := by
  refine algHom_ext fun v => ?_
  rw [ev_variable, ev_variable]
  exact MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.1 (h v.1.1) v.1.2 v.2

theorem map_coordinate_eval (φ : S →ₐ[K] S') (z : WittCoordinateLift p ι S) (Q : Pol_101 K dep) :
    φ (ev K dep z Q) = ev K dep (WittCoordinateLift.map (φ : S →+* S') z) Q := by
  have : φ.comp (ev K dep z) = ev K dep (WittCoordinateLift.map (φ : S →+* S') z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, ev_variable, ev_variable, WittCoordinateLift.map, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem WittCoordinateLift.witt_lift_map_add (f : S →+* S') (x y : WittCoordinateLift p ι S) : WittCoordinateLift.map f (x + y) = WittCoordinateLift.map f x + WittCoordinateLift.map f y := by
  funext l
  exact _root_.map_add (WittVector.map f) (x l) (y l)

theorem WittCoordinateLift.map_integer_witt_lift (f : S →+* S') (z : ι → ℤ) : WittCoordinateLift.map f (integer_witt_lift p S z) = integer_witt_lift p S' z := by
  funext l
  exact map_intCast (WittVector.map f) (z l)

theorem truncate_eval_universal_witt (z : WittCoordinateLift p ι S) (l : ι) :
    WittVector.truncate (dep l) (WittCoordinateLift.map (ev K dep z : Pol_101 K dep →+* S) (exists_universal_support_polynomial p dep K) l) =
      WittVector.truncate (dep l) (z l) := by
  refine MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j hj => ?_
  rw [WittCoordinateLift.map, WittVector.map_coeff, MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt hj]
  exact ev_variable z _

theorem eval_elimination_coordinate (Q : Pol_101 K dep) : ev K dep (exists_universal_support_polynomial p dep K) Q = Q := by
  have : ev K dep (exists_universal_support_polynomial p dep K) = AlgHom.id K _ := by
    refine algHom_ext fun v => ?_
    rw [ev_variable, MultivariatePolynomialTheory.support_polynomial_top_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem finite_place_approximation (Q : Pol_101 K dep) : ev K dep (0 : WittCoordinateLift p ι K) Q = constantCoeff Q := by
  have : ev K dep (0 : WittCoordinateLift p ι K) = aeval (0 : RelationTerm dep → K) := by
    refine algHom_ext fun v => ?_
    rw [ev_variable, aeval_X]
    exact WittVector.zero_coeff _ _ _
  rw [this, aeval_zero]
  rfl

theorem witt_lift_truncate_congr [CharP S p] {z z' : ι → ℤ} {l : ι} {n : ℕ} (h : z l ≡ z' l [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (integer_witt_lift p S z l) = WittVector.truncate n (integer_witt_lift p S z' l) := by
  have hp : WittVector.truncate n ((p : WittVector p S) ^ n) = WittVector.truncate n 0 := by
    refine MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j hj => ?_
    rw [WittVector.coeff_p_pow_eq_zero p S hj.ne, WittVector.zero_coeff]
  obtain ⟨c, hc⟩ := h.dvd
  have e : integer_witt_lift p S z' l = integer_witt_lift p S z l + (p : WittVector p S) ^ n * (c : WittVector p S) := by
    rw [integer_witt_lift, integer_witt_lift, eq_add_of_sub_eq' hc]
    push_cast
    rfl
  rw [e, map_add, map_mul, hp, map_zero, zero_mul, add_zero]

theorem integer_witt_lift_coeff_zero (z : ι → ℤ) (l : ι) : (integer_witt_lift p S z l).coeff 0 = (z l : S) := by
  exact map_intCast (WittVector.constantCoeff (p := p) (R := S)) (z l)

theorem derivation_eq_sum_pderiv_1 (I : Mat_100 dep) (Q : Pol_101 K dep) : D p K I Q = (eventually_distance_bound_of_rationality p dep K Q).coeff I := rfl

private theorem WittCoordinateLift.ring_map_comp_compatible {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f : A →+* B)
    (z : WittCoordinateLift p ι A) : WittCoordinateLift.map g (WittCoordinateLift.map f z) = WittCoordinateLift.map (g.comp f) z := by
  funext l
  ext j
  simp only [WittCoordinateLift.map, WittVector.map_coeff, RingHom.comp_apply]

private theorem WittCoordinateLift.map_zero_1 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    WittCoordinateLift.map f (0 : WittCoordinateLift p ι A) = 0 := by
  funext l
  exact _root_.map_zero (WittVector.map f)

private theorem map_universal_support_polynomial_1 {A B : Type} [CommRing A] [CommRing B] (f : Pol_101 A dep →+* Pol_101 B dep)
    (hf : ∀ v, f (X v) = X v) : WittCoordinateLift.map f (exists_universal_support_polynomial p dep A) = exists_universal_support_polynomial p dep B := by
  funext l
  ext1 j
  rw [WittCoordinateLift.map, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt hj, MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt hj, hf]
  · simp [exists_universal_support_polynomial, hj]

omit [Fact p.Prime] in
private theorem eval_universal_support_eq_map (Q : Pol_101 K dep) :
    ev K dep (exists_universal_support_polynomial p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (exists_universal_support_polynomial p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [ev_variable, MultivariatePolynomialTheory.support_polynomial_top_coeff, mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

variable (K dep) in
private def exi_114 (x η : WittCoordinateLift p ι S) : Pol_101 (Pol_101 K dep) dep →ₐ[K] S :=
  aevalTower (ev K dep x) fun v => (η v.1.1).coeff v.1.2

private theorem eval_translation (x η : WittCoordinateLift p ι S) (Q : Pol_101 K dep) :
    exi_114 dep K x η (eventually_distance_bound_of_rationality p dep K Q) = ev K dep (x + η) Q := by
  rw [eventually_distance_bound_of_rationality, map_coordinate_eval, WittCoordinateLift.witt_lift_map_add, WittCoordinateLift.ring_map_comp_compatible]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, exi_114, aevalTower_comp_C, truncate_eval_universal_witt]
  congr 1
  refine MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j hj => ?_
  rw [WittCoordinateLift.map, WittVector.map_coeff, MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt hj]
  exact aevalTower_X _ _ _

omit [Fact p.Prime] in
private theorem trace_bound_monomial (x η : WittCoordinateLift p ι S) (I : Mat_100 dep) (R : Pol_101 K dep) :
    exi_114 dep K x η (monomial I R) = ev K dep x R * ev K dep η (monomial I 1) := by
  rw [monomial_eq, monomial_eq, C_1, one_mul, map_mul, map_finsuppProd, map_finsuppProd, exi_114, aevalTower_C]
  simp only [map_pow, aevalTower_X, ev_variable]

omit [Fact p.Prime] in
private theorem trace_bound_eq_sum_coeff_eval (x η : WittCoordinateLift p ι S) {G : Pol_101 (Pol_101 K dep) dep} {s : Finset (Mat_100 dep)} (hs : G.support ⊆ s) :
    exi_114 dep K x η G = ∑ I ∈ s, ev K dep x (G.coeff I) * ev K dep η (monomial I 1) := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum, ← Finset.sum_subset hs]
  · exact Finset.sum_congr rfl fun I _ => trace_bound_monomial x η I _
  · intro I _ hI
    rw [notMem_support_iff.1 hI, map_zero, zero_mul]

theorem exists_eval_sub_eq_sum (x η : WittCoordinateLift p ι S) (Q : Pol_101 K dep) {s : Finset (Mat_100 dep)} (hs : (eventually_distance_bound_of_rationality p dep K Q).support ⊆ s) :
    ev K dep (x + η) Q = ∑ I ∈ s, ev K dep x (D p K I Q) * ev K dep η (monomial I 1) := by
  rw [← eval_translation, trace_bound_eq_sum_coeff_eval x η hs]
  rfl

private theorem universal_polynomial_coeff (x : WittCoordinateLift p ι S) (I : Mat_100 dep) (Q : Pol_101 K dep) :
    (ev K dep (WittCoordinateLift.map (C : S →+* Pol_101 S dep) x + exists_universal_support_polynomial p dep S) Q).coeff I = ev K dep x (D p K I Q) := by
  have h : mapAlgHom (ev K dep x) (eventually_distance_bound_of_rationality p dep K Q) =
      ev K dep (WittCoordinateLift.map (C : S →+* Pol_101 S dep) x + exists_universal_support_polynomial p dep S) Q := by
    rw [eventually_distance_bound_of_rationality, map_coordinate_eval, WittCoordinateLift.witt_lift_map_add, WittCoordinateLift.ring_map_comp_compatible,
      map_universal_support_polynomial_1 (A := Pol_101 K dep) (B := S) _ fun v => by rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j hj => ?_
    rw [WittCoordinateLift.map, WittCoordinateLift.map, WittVector.map_coeff, WittVector.map_coeff, MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt hj]
    exact (map_C _ _).trans (congrArg C (ev_variable x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl

theorem degree_zero_1 : D p K (0 : Mat_100 dep) = 1 := by
  refine LinearMap.ext fun Q => ?_
  have h : (exi_114 dep K (exists_universal_support_polynomial p dep K) 0 : Pol_101 (Pol_101 K dep) dep →+* Pol_101 K dep) = constantCoeff := by
    refine ringHom_ext (fun R => ?_) fun v => ?_
    · rw [RingHom.coe_coe, exi_114, aevalTower_C, eval_elimination_coordinate, constantCoeff_C]
    · rw [RingHom.coe_coe, exi_114, aevalTower_X, constantCoeff_X]
      exact WittVector.zero_coeff _ _ _
  have h' := eval_translation (exists_universal_support_polynomial p dep K) 0 Q
  rw [add_zero, eval_elimination_coordinate, ← RingHom.coe_coe, h] at h'
  exact h'

theorem constant_coeff_atlas_polynomial (I : Mat_100 dep) (Q : Pol_101 K dep) : constantCoeff (D p K I Q) = Q.coeff I := by
  rw [← finite_place_approximation (p := p), ← universal_polynomial_coeff, WittCoordinateLift.map_zero_1, zero_add, eval_elimination_coordinate]

theorem derivative_mul_antidiagonal [DecidableEq ι] (I : Mat_100 dep) (Q R : Pol_101 K dep) :
    D p K I (Q * R) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, D p K q.1 Q * D p K q.2 R := by
  rw [derivation_eq_sum_pderiv_1, map_mul, coeff_mul]
  rfl

theorem exists_support_of_derivative_support [DecidableEq ι] {I a : Mat_100 dep} {Q : Pol_101 K dep} (ha : a ∈ (D p K I Q).support) :
    ∃ b ∈ Q.support, exists_ring_maps_with_nilpotent_images p b = exists_ring_maps_with_nilpotent_images p a + exists_ring_maps_with_nilpotent_images p I := by
  exact MultivariatePolynomialTheory.filtration_weight_add ha

theorem finite_bounded_valuation_indices [Finite ι] [DecidableEq ι] (w : ι → ℕ) : {a : Mat_100 dep | exists_ring_maps_with_nilpotent_images p a = w}.Finite := by
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v : RelationTerm dep => w v.1.1)).subset ?_
  rintro a rfl v
  refine Finsupp.le_weight (fun u : RelationTerm dep => if u.1.1 = v.1.1 then p ^ u.1.2 else 0) ?_ a
  simp [(Fact.out : p.Prime).ne_zero]

private theorem iterated_derivative_eq_sum (I J : Mat_100 dep) (Q : Pol_101 K dep) {s : Finset (Mat_100 dep)} (hs : (eventually_distance_bound_of_rationality p dep K Q).support ⊆ s) :
    D p K I (D p K J Q) = ∑ L ∈ s, (D p K J (monomial L 1)).coeff I • D p K L Q := by
  have hw : ∀ R : Pol_101 K dep, ev K dep (WittCoordinateLift.map (C : Pol_101 (Pol_101 K dep) dep →+* Pol_101 (Pol_101 (Pol_101 K dep) dep) dep)
      (WittCoordinateLift.map (C : Pol_101 K dep →+* Pol_101 (Pol_101 K dep) dep) (exists_universal_support_polynomial p dep K))) R = C (C R) := fun R => by
    rw [WittCoordinateLift.ring_map_comp_compatible]
    have h := map_coordinate_eval (IsScalarTower.toAlgHom K (Pol_101 K dep) (Pol_101 (Pol_101 (Pol_101 K dep) dep) dep)) (exists_universal_support_polynomial p dep K) R
    rw [eval_elimination_coordinate] at h
    exact h.symm
  rw [derivation_eq_sum_pderiv_1 I, eventually_distance_bound_of_rationality, ← universal_polynomial_coeff, WittCoordinateLift.witt_lift_map_add, add_assoc, exists_eval_sub_eq_sum _ _ Q hs, coeff_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [hw, coeff_C_mul, coeff_C_mul, universal_polynomial_coeff, eval_universal_support_eq_map, coeff_map, algebraMap_eq, mul_comm,
    smul_eq_C_mul]

private theorem coeff_derivative_symm (I J : Mat_100 dep) (R : Pol_101 K dep) : (D p K J R).coeff I = (D p K I R).coeff J := by
  classical
  have hw : ∀ T : Pol_101 K dep, ev K dep (WittCoordinateLift.map (C : Pol_101 K dep →+* Pol_101 (Pol_101 K dep) dep) (exists_universal_support_polynomial p dep K)) T = C T := fun T => by
    have h := map_coordinate_eval (IsScalarTower.toAlgHom K (Pol_101 K dep) (Pol_101 (Pol_101 K dep) dep)) (exists_universal_support_polynomial p dep K) T
    rw [eval_elimination_coordinate] at h
    exact h.symm
  rw [derivation_eq_sum_pderiv_1 J, eventually_distance_bound_of_rationality, add_comm, exists_eval_sub_eq_sum _ _ R (s := insert I (eventually_distance_bound_of_rationality p dep K R).support) (Finset.subset_insert _ _),
    coeff_sum, coeff_sum, Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _)]
  · rw [hw, mul_comm, coeff_C_mul, eval_universal_support_eq_map, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp
  · intro L _ hL
    rw [hw, mul_comm, coeff_C_mul, eval_universal_support_eq_map, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp [hL]

theorem adjoint_basis_mul_expansion [Finite ι] [DecidableEq ι] (I J : Mat_100 dep) :
    D p K I * D p K J =
      ∑ L ∈ (finite_bounded_valuation_indices (p := p) (exists_ring_maps_with_nilpotent_images p I + exists_ring_maps_with_nilpotent_images p J)).toFinset, (D p K J (monomial L 1)).coeff I • D p K L := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, LinearMap.sum_apply,
    iterated_derivative_eq_sum I J Q (s := (finite_bounded_valuation_indices (p := p) (exists_ring_maps_with_nilpotent_images p I + exists_ring_maps_with_nilpotent_images p J)).toFinset ∪ (eventually_distance_bound_of_rationality p dep K Q).support)
      Finset.subset_union_right]
  refine (Finset.sum_subset Finset.subset_union_left fun L _ hL => ?_).symm
  have h0 : (D p K J (monomial L 1)).coeff I = 0 := by
    by_contra h
    obtain ⟨b, hb, e⟩ := exists_support_of_derivative_support (mem_support_iff.2 h)
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)] at e
    exact hL ((Set.Finite.mem_toFinset _).2 e)
  rw [h0, zero_smul]

theorem derivatives_commute (I J : Mat_100 dep) : Commute (D p K I) (D p K J) := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, iterated_derivative_eq_sum I J Q subset_rfl, iterated_derivative_eq_sum J I Q subset_rfl]
  exact Finset.sum_congr rfl fun L _ => by rw [coeff_derivative_symm]

theorem differential_relation_under_embedding {A : Type} [CommRing A] (f : K →+* A) (I : Mat_100 dep) (Q : Pol_101 K dep) :
    D p A I (MvPolynomial.map f Q) = MvPolynomial.map f (D p K I Q) := by
  let _ : Algebra K A := f.toAlgebra
  have h := universal_polynomial_coeff (exists_universal_support_polynomial p dep A) I Q
  rw [eval_universal_support_eq_map] at h
  refine Eq.trans ?_ h
  rw [derivation_eq_sum_pderiv_1, eventually_distance_bound_of_rationality, ev, ev]
  exact congrArg (fun G : Pol_101 (Pol_101 A dep) dep => G.coeff I) (aeval_map_algebraMap A _ Q)

theorem eval_translate_witt (y : WittCoordinateLift p ι K) (x : WittCoordinateLift p ι S) (Q : Pol_101 K dep) :
    ev K dep x (trdeg_of_independent_coordinate_polynomials dep K y Q) = ev K dep (WittCoordinateLift.map (algebraMap K S) y + x) Q := by
  rw [trdeg_of_independent_coordinate_polynomials, map_coordinate_eval, WittCoordinateLift.witt_lift_map_add, WittCoordinateLift.ring_map_comp_compatible]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  have hC : (ev K dep x : Pol_101 K dep →+* S).comp C = algebraMap K S := (ev K dep x).comp_algebraMap
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, truncate_eval_universal_witt, hC]

theorem period_action_zero : trdeg_of_independent_coordinate_polynomials dep K (0 : WittCoordinateLift p ι K) = AlgHom.id K _ := by
  refine AlgHom.ext fun Q => ?_
  rw [trdeg_of_independent_coordinate_polynomials, WittCoordinateLift.map_zero_1, zero_add, eval_elimination_coordinate]
  rfl

theorem period_uniformization_add (y y' : WittCoordinateLift p ι K) (Q : Pol_101 K dep) : trdeg_of_independent_coordinate_polynomials dep K (y + y') Q = trdeg_of_independent_coordinate_polynomials dep K y (trdeg_of_independent_coordinate_polynomials dep K y' Q) := by
  conv_rhs => rw [trdeg_of_independent_coordinate_polynomials, eval_translate_witt]
  rw [trdeg_of_independent_coordinate_polynomials, WittCoordinateLift.witt_lift_map_add, add_comm (WittCoordinateLift.map _ y), add_assoc]
  rfl

theorem valuation_bound_range_eq {y y' : WittCoordinateLift p ι K}
    (h : ∀ l, WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    trdeg_of_independent_coordinate_polynomials dep K y = trdeg_of_independent_coordinate_polynomials dep K y' := by
  refine ev_eq_of_truncate_eq fun l => ?_
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
  congr 1
  refine MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j hj => ?_
  rw [WittCoordinateLift.map, WittCoordinateLift.map, WittVector.map_coeff, WittVector.map_coeff, MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.1 (h l) j hj]

theorem coeff_eq_eval_derivative (y : WittCoordinateLift p ι K) (I : Mat_100 dep) (Q : Pol_101 K dep) :
    (trdeg_of_independent_coordinate_polynomials dep K y Q).coeff I = ev K dep y (D p K I Q) := by
  exact universal_polynomial_coeff y I Q

theorem valuation_bound_commutes_derivative (y : WittCoordinateLift p ι K) (I : Mat_100 dep) (Q : Pol_101 K dep) :
    trdeg_of_independent_coordinate_polynomials dep K y (D p K I Q) = D p K I (trdeg_of_independent_coordinate_polynomials dep K y Q) := by
  rw [derivation_eq_sum_pderiv_1 I (trdeg_of_independent_coordinate_polynomials dep K y Q), eventually_distance_bound_of_rationality, eval_translate_witt, trdeg_of_independent_coordinate_polynomials, ← universal_polynomial_coeff, WittCoordinateLift.witt_lift_map_add, WittCoordinateLift.ring_map_comp_compatible, add_assoc]
  rfl

theorem valuation_refinement_congr [DecidableEq ι] {y : WittCoordinateLift p ι K} {a : Mat_100 dep} {Q : Pol_101 K dep} (ha : a ∈ (trdeg_of_independent_coordinate_polynomials dep K y Q).support) :
    ∃ b ∈ Q.support, (∀ l, exists_ring_maps_with_nilpotent_images p a l ≤ exists_ring_maps_with_nilpotent_images p b l) ∧ ∀ l, y l = 0 → exists_ring_maps_with_nilpotent_images p a l = exists_ring_maps_with_nilpotent_images p b l := by
  rw [mem_support_iff, coeff_eq_eval_derivative, (D p K a Q).as_sum, map_sum] at ha
  obtain ⟨c, hc, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨b, hb, e⟩ := exists_support_of_derivative_support hc
  refine ⟨b, hb, fun l => by rw [e]; exact Nat.le_add_left _ _, fun l hl => ?_⟩
  have h0 : exists_ring_maps_with_nilpotent_images p c l = 0 := by
    rw [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v wed_100 => ?_
    have h_ne_zero_17 : v.1.1 ≠ l := by
      rintro rfl
      refine eva_108 ?_
      rw [ev, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero wed_100, mul_zero]
      rw [hl, WittVector.zero_coeff, zero_pow (Finsupp.mem_support_iff.1 wed_100)]
    simp [h_ne_zero_17]
  rw [e, Pi.add_apply, h0, zero_add]

theorem relation_derivative_variable [DecidableEq ι] (v u : RelationTerm dep) :
    (u = v → D p K (Finsupp.single v 1) (X u) = 1) ∧
    (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 → D p K (Finsupp.single v 1) (X u) = 0) ∧
    D p K (Finsupp.single v 1) (X u) ∈ supported K {t : RelationTerm dep | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2} := by
  rw [derivation_eq_sum_pderiv_1, MultivariatePolynomialTheory.linear_coeff_eq_delta_add]
  refine ⟨?_, fun h => ?_, add_mem ?_ (MultivariatePolynomialTheory.coeff_compare_local_sections_mem u _)⟩
  · rintro rfl
    rw [MultivariatePolynomialTheory.linear_coeff_compare_sections_zero fun h => lt_irrefl _ h.2]
    simp
  · have eva_108 : u ≠ v := by
      rintro rfl
      simp at h
    rw [MultivariatePolynomialTheory.linear_coeff_compare_sections_zero fun wed_100 => h.elim (fun h => h wed_100.1.symm) fun h => lt_asymm h wed_100.2]
    simp [eva_108]
  · split_ifs
    exacts [one_mem _, zero_mem _]

private theorem first_derivative_mul [DecidableEq ι] (v : RelationTerm dep) (Q R : Pol_101 K dep) :
    D p K (Finsupp.single v 1) (Q * R) =
      D p K (Finsupp.single v 1) Q * R + Q * D p K (Finsupp.single v 1) R := by
  rw [derivative_mul_antidiagonal, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
  simp [degree_zero_1, add_comm]

theorem derivation_eq_sum_pderiv_3 [Finite ι] [DecidableEq ι] (v : RelationTerm dep) (Q : Pol_101 K dep) :
    D p K (Finsupp.single v 1) Q = ∑ u : RelationTerm dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have h0 : (0 : Mat_100 dep) ≠ Finsupp.single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
    rw [derivation_eq_sum_pderiv_1, algHom_C]
    change (C (C c) : Pol_101 (Pol_101 K dep) dep).coeff _ = _
    simp [coeff_C, h0]
  | add Q R hQ hR => simp only [map_add, hQ, hR, mul_add, Finset.sum_add_distrib]
  | mul_X Q u hQ =>
    rw [first_derivative_mul, hQ, Finset.sum_mul]
    have h : Q * D p K (Finsupp.single v 1) (X u) =
        ∑ t : RelationTerm dep, D p K (Finsupp.single v 1) (X t) * (Q * pderiv t (X u)) := by
      rw [Finset.sum_eq_single u]
      · rw [pderiv_X_self, mul_one, mul_comm]
      · intro t _ ht
        rw [pderiv_X_of_ne ht.symm, mul_zero, mul_zero]
      · simp
    rw [h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pderiv_mul]
    ring

theorem partial_derivative_eq_zero_of_label [Finite ι] [DecidableEq ι] {l : ι} {Q : Pol_101 K dep}
    (h : ∀ v : RelationTerm dep, v.1.1 = l → D p K (Finsupp.single v 1) Q = 0) (v : RelationTerm dep) (wed_100 : v.1.1 = l) :
    pderiv v Q = 0 := by
  induction hn : dep l - v.1.2 using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    have e := derivation_eq_sum_pderiv_3 (p := p) v Q
    rw [h v wed_100, Finset.sum_eq_single v, (relation_derivative_variable v v).1 rfl, one_mul] at e
    · exact e.symm
    · intro u _ hu
      by_cases hlt : u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2
      · rw [(relation_derivative_variable v u).2.1 hlt, zero_mul]
      · push Not at hlt
        have hul : u.1.1 = l := hlt.1.trans wed_100
        have h_loc_9611 : v.1.2 < u.1.2 := lt_of_le_of_ne hlt.2 fun e' => hu (MultivariatePolynomialTheory.relation_term_ext hlt.1 e'.symm)
        have hu2 : u.1.2 < dep l := hul ▸ u.2
        rw [ih (dep l - u.1.2) (by omega) u hul rfl, mul_zero]
    · simp

end Ari_102.Pri_101.PolynomialElimination_2
