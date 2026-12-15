import P.ContDiffAtComplexLinearApply_M90400
import P.SeparatingFormFamily_M24717
import P.ExistsQuarticDuplicationMatrix_M61875
import P.ContDiffAtSmulFderivApply_M99259
import P.ExistsRingMapsWithNilpotentImages_M05921
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.ValuedPolynomialExtension_1.W
open MvPolynomial Set UniformPoints_1.W
variable {k : Type} [Field k] {N σ : ℕ}

theorem exists_nonzero_coeff_expansion {A : MvPolynomial (Fin N) k} (h : A.totalDegree ≤ σ) : ∃ c : (Fin N → Fin (σ + 1)) → k, ∀ x, eval x A = ∑ w, c w * ∏ j, x j ^ (w j : ℕ) := by
  classical
  let e : (Fin N → Fin (σ + 1)) → Fin N →₀ ℕ := fun w => Finsupp.equivFunOnFinite.symm fun j => (w j : ℕ)
  have i : Function.Injective e := fun v w z => _root_.funext fun j => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨fun w => A.coeff (e w), fun x => ?_⟩
  rw [eval_eq', Finset.sum_subset (s₂ := Finset.univ.image e) (fun d m => Finset.mem_image.2 ⟨fun j => ⟨d j, Nat.lt_succ_of_le
    ((monomial_le_degreeOf j m).trans ((degreeOf_le_totalDegree A j).trans h))⟩, Finset.mem_univ _, Finsupp.ext fun _ => rfl⟩)
    (fun d _ n => by rw [notMem_support_iff.1 n, zero_mul]), Finset.sum_image i.injOn]
  rfl

def exists_universal_support_polynomial (N σ : ℕ) {ι : Type} (i : ι) : MvPolynomial (ι × (Fin N → Fin (σ + 1)) ⊕ Fin N) ℤ :=
  ∑ w : Fin N → Fin (σ + 1), monomial (Finsupp.single (.inl (i, w)) 1 + ∑ j, Finsupp.single (.inr j) (w j : ℕ)) 1
theorem universal_polynomial_eq_sum {ι : Type} (i : ι) : exists_universal_support_polynomial N σ i = ∑ w : Fin N → Fin (σ + 1), X (.inl (i, w)) * ∏ j, X (.inr j) ^ (w j : ℕ) :=
  Finset.sum_congr rfl fun w _ => by
    rw [monomial_single_add, pow_one, monomial_sum_one]
    simp only [X_pow_eq_monomial]
theorem total_degree_support_polynomial {ι : Type} (i : ι) : (exists_universal_support_polynomial N σ i).totalDegree ≤ 1 + N * σ := by
  rw [universal_polynomial_eq_sum]
  refine totalDegree_finsetSum_le fun w _ => (totalDegree_mul _ _).trans (add_le_add (totalDegree_X _).le ((totalDegree_finset_prod _ _).trans ?_))
  exact (Finset.sum_le_card_nsmul _ _ σ fun j _ => (totalDegree_X_pow _ _).trans_le (w j).is_le).trans (by simp)
theorem coeff_support_polynomial_le {ι : Type} (i : ι) (m) : ((exists_universal_support_polynomial N σ i).coeff m).natAbs ≤ (σ + 1) ^ N := by
  classical
  rw [exists_universal_support_polynomial, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun w _ => ?_).trans (by simp))
  rw [coeff_monomial]
  split_ifs <;> simp

theorem comp [IsAlgClosed k] {T : Set (MvPolynomial (Fin N) k)} {X : Set (Fin N → k)} (hX : X = {x | ∀ A ∈ T, eval x A = 0}) {B : ℕ}
    (h1 : (vanishingIdeal k X).minimalPrimes.ncard ≤ B) (h2 : ∀ q ∈ (vanishingIdeal k X).minimalPrimes, q = Ideal.span {P ∈ q | P.totalDegree ≤ B}) :
    ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, DynamicalSetting_1.Irred_1 X Z ∧ UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 B Z := by
  have f := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal k X)
  have s : ∀ q ∈ (vanishingIdeal k X).minimalPrimes, zeroLocus k q ⊆ X := fun q m x p => hX.ge fun A a => p A (m.1.2 fun y r => hX.le r A a)
  refine ⟨zeroLocus k '' (vanishingIdeal k X).minimalPrimes, (encard_image_le _ _).trans (f.cast_ncard_eq.ge.trans (Nat.cast_le.2 h1)),
    (sUnion_subset (forall_mem_image.2 s)).antisymm fun x m => ?_, forall_mem_image.2 fun q m => ?_⟩
  · obtain ⟨q, a, b⟩ := Ideal.exists_minimalPrimes_le (vanishingIdeal_anti_mono (k := k) (singleton_subset_iff.2 m))
    exact ⟨_, ⟨q, a, rfl⟩, fun p r => b r x rfl⟩
  have p := m.1.1
  have e := IsPrime.vanishingIdeal_zeroLocus (K := k) q
  refine ⟨⟨⟨q, Set.ext fun x => ⟨fun r => ⟨s q m r, r⟩, fun r => r.2⟩⟩, nonempty_iff_ne_empty.2 fun z => p.ne_top ?_, fun A A' r =>
    (p.mem_or_mem (e.le r)).imp (fun a x r => r A a) fun a x r => r A' a⟩, {P ∈ q | P.totalDegree ≤ B}, fun _ r => r.2, ?_⟩
  · rw [← e, z, vanishingIdeal_empty]
  · exact (congrArg (zeroLocus k) (h2 q m)).trans (zeroLocus_span _)

def hom_100 (σ : ℕ) : ℕ := (σ + 1) ^ σ * (σ + 1) ^ σ + σ * σ + σ + 1
theorem le_sub_inv_mul_of_margin (y : ℕ) : FieldCoordinates_2.A 3 y ≤ AdicFiberLiftingHypotheses 7 (20 + 1) y :=
  ((FieldCoordinates_2.AckermannBounds_2.prime_specialization_of_uniformizer 3 y).trans (ack_mono_right 7 (((FieldCoordinates_2.AckermannBounds_2.polynomial_expression_bound_map_of_monomials y).trans_eq (ackermann_iteration_eq_iterate (k := 3) (j := 20)).symm).trans (adic_fiber_bound_mono (by omega) le_rfl le_rfl)))).trans_eq adic_iteration_succ.symm
theorem factor_pos_and_le (i g : ℕ) : IntegralPolynomialRelations_3.U i g ≤ AdicFiberLiftingHypotheses 7 ((20 + 1) * i) g := by
  unfold IntegralPolynomialRelations_3.U
  exact has_normalized_inverse_data.circle_phase_recursion (fun i => (FieldCoordinates_2.A 3)^[i] g) (fun i => (Function.iterate_succ_apply' _ i g).trans_le (le_sub_inv_mul_of_margin _)) i
theorem vanishing_bound_le_of_approx (σ : ℕ) : IntegralPolynomialRelations_3.U 9 (hom_100 σ) ≤ E (100 ^ 2) σ := by
  have m : has_normalized_inverse_data 7 2 σ ((σ + 1) ^ σ) := .pow (.resolution_step_of_smooth .measure_singleton_eq_zero) .measure_singleton_eq_zero
  have g : has_normalized_inverse_data 7 6 σ (hom_100 σ) := .resolution_step_of_smooth (.add (.add (.mul m m) (.mul .measure_singleton_eq_zero .measure_singleton_eq_zero)) .measure_singleton_eq_zero)
  exact (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (factor_pos_and_le 9 _) g).mono

theorem exists_prime_vanishing_ideal_1 (h_arg_4023 : IntegralPolynomialRelations_3.valuation_tuple_number_field_condition_1) [IsAlgClosed k] [CharZero k] (u : Uncountable k) (l : N ≤ σ) {X : Set (Fin N → k)} (c : UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 σ X) :
    ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ IntegralPolynomialRelations_3.U 9 (hom_100 σ) ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, DynamicalSetting_1.Irred_1 X Z ∧ UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 (IntegralPolynomialRelations_3.U 9 (hom_100 σ)) Z := by
  obtain ⟨T, d, hX⟩ := c
  obtain ⟨n, hn, g, coordinate_valuation_data, hg⟩ := UniformPoints_1.ComputableDegreeBounds.integral_coordinate_specialization T d
  choose a ha using fun i => exists_nonzero_coeff_expansion (d _ (coordinate_valuation_data i))
  have : Algebra.IsAlgebraic ℚ E291425.base_field := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra E291425.base_field k := (IsAlgClosed.lift (R := ℚ) (S := E291425.base_field) (M := k)).toRingHom.toAlgebra
  have p : (σ + 1) ^ N ≤ (σ + 1) ^ σ := Nat.pow_le_pow_right σ.succ_pos l
  have p2 := Nat.mul_le_mul (hn.trans p) p
  have projection_eq_of_bracket_eq_zero := Nat.le_mul_self ((σ + 1) ^ σ)
  have transpose_mul_form_eq_form_mul := Nat.mul_le_mul_right σ l
  have zero_free_polydisc_iff_ring_bifiltration : ∀ i : Fin n, IntegralPolynomialRelations_3.ZeroFreePolydisc (hom_100 σ) (map (Int.castRingHom E291425.base_field) (exists_universal_support_polynomial N σ i)) := fun i =>
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((total_degree_support_polynomial i).trans (by unfold hom_100; omega)), fun m => by
      rw [coeff_map]
      exact IntegralPolynomialRelations_3.rational_weight_normalization ((coeff_support_polynomial_le i m).trans_lt (by unfold hom_100; omega))⟩
  have ev : ∀ i x, aeval (Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) x) (map (Int.castRingHom E291425.base_field) (exists_universal_support_polynomial N σ i)) = eval x (g i) := fun i x => by
    rw [ha, universal_polynomial_eq_sum]
    simp
  have h := (h_arg_4023 k (Fin N) (Fin n × (Fin N → Fin (σ + 1))) (hom_100 σ) (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    unfold hom_100
    omega) inferInstance).1 {z | ∀ i, aeval z (map (Int.castRingHom E291425.base_field) (exists_universal_support_polynomial N σ i)) = 0} (fun q => a q.1 q.2) u fun z z' s h i => (s _ (zero_free_polydisc_iff_ring_bifiltration i)).1 (h i)
  have e : {x | Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) x ∈ {z | ∀ i, aeval z (map (Int.castRingHom E291425.base_field) (exists_universal_support_polynomial N σ i)) = 0}} = X :=
    Set.ext fun x => ⟨fun r => hX.ge (hg x fun i => (ev i x).symm.trans (r i)), fun r i => (ev i x).trans (hX.le r _ (coordinate_valuation_data i))⟩
  rw [e] at h
  exact comp hX h.1 fun q m => (h.2 q (.inr m)).1

end UniformPoints_1.ValuedPolynomialExtension_1.W
