module
public import P.RegularValuationLift_M09498
public import P.CancelNonzeroDifferentiableFactor_M51890

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1
open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial prime_poly_ring
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (prime_poly_ring p k) A] [CharP K p] [IsAlgClosed k] [Mie_100 k K]

def eval_prime_polynomial (a : prime_poly_ring p k) (t : K) : K :=
  algebraMap k K (residue_polynomial_value a) + compare_local_sections p (t - algebraMap k K (prime_polynomial_eval a)) (algebraMap k K (prime_polynomial_eval a))

open Classical in
def local_rational_function (t : K) (a : k) (f : K) : PadicComplexValuation k K → K := fun P => if P.1 (t - algebraMap k K a) < 1 then f else 0

variable {M : LocalReductionData p k K A} {E : α → A}

omit [CharP K p] [IsAlgClosed k] [Mie_100 k K] in
theorem local_profile_eq_reduction {φ : M.Lift} {t : A} {a : prime_poly_ring p k}
    (h : φ.compare_local_measure_profiles (t - algebraMap (prime_poly_ring p k) A a) = 0) : φ.compare_local_measure_profiles t = eval_prime_polynomial a (M.red t) := by
  conv_lhs => rw [← sub_add_cancel t (algebraMap (prime_poly_ring p k) A a)]
  rw [φ.local_profile_comparison, h, φ.residue_polynomial_map_1, map_sub, M.residue_expansion_of_constant, zero_add, eval_prime_polynomial]

theorem RegularValuationLift.prime_polynomial_eval_injective_family (F : RegularValuationLift M E) (hx : valuation_tuple_condition k M.exists_valuation_adapted_coordinates)
    (hc : ∀ P : PadicComplexValuation k K, M.relative_derivation_value_attainment E P) {t : A} (ht : valuation_tuple_condition k (M.red t)) {ι : Type} [Fintype ι]
    {a : ι → prime_poly_ring p k} (ha : Function.Injective fun i => prime_polynomial_eval (a i))
    (h_loc_1534 : ∀ (i : ι) (P : PadicComplexValuation k K), P.1 (M.red t - algebraMap k K (prime_polynomial_eval (a i))) < 1 →
      M.valuation_subring_derivation_condition E P (t - algebraMap (prime_poly_ring p k) A (a i)) ∧
        ((P.valuation_pow_degree_le_of_total_degree_le (M.red t - algebraMap k K (prime_polynomial_eval (a i))) : ℤ) : k) ≠ 0)
    (h_loc_23654 : ∀ P : PadicComplexValuation k K, 1 < P.1 (M.red t) → M.valuation_subring_derivation_condition E P t ∧ ((P.valuation_pow_degree_le_of_total_degree_le (M.red t) : ℤ) : k) ≠ 0)
    (h_mem_588 : ∀ P : PadicComplexValuation k K, (∀ i, P.1 (M.red t - algebraMap k K (prime_polynomial_eval (a i))) = 1) → P.1 (M.red t) ≤ 1 →
      t ∈ M.valuation_subalgebra E P ∧ relative_derivation_at k (M.red t) P = 0)
    {h : K} (hh : h ∈ power_span_1 k M.exists_valuation_adapted_coordinates (p + 1)) :
    F.valuation_coefficient h = ∑ i, valuation_scalar_value k (M.red t) (local_rational_function (M.red t) (prime_polynomial_eval (a i))
      (h / rat_func_derivation k M.exists_valuation_adapted_coordinates (M.red t) ^ (p + 1) * eval_prime_polynomial (a i) (M.red t))) := by
  classical
  have h_loc_10644 : ∀ i, M.red (t - algebraMap (prime_poly_ring p k) A (a i)) = M.red t - algebraMap k K (prime_polynomial_eval (a i)) :=
    fun i => by rw [map_sub, M.residue_expansion_of_constant]
  have hdt : rat_func_derivation k M.exists_valuation_adapted_coordinates (M.red t) ≠ 0 := (parameter_iff_derivation_ne_zero hx).1 ht
  have hdi : ∀ i, rat_func_derivation k M.exists_valuation_adapted_coordinates (M.red (t - algebraMap (prime_poly_ring p k) A (a i))) ≠ 0 := fun i => by
    rwa [h_loc_10644, map_sub, Derivation.map_algebraMap, sub_zero]
  have eva_108 : ∀ i, M.red t - algebraMap k K (prime_polynomial_eval (a i)) ≠ 0 := fun i h0 => hdi i (by rw [h_loc_10644, h0, map_zero])
  have hconst : ∀ (P : PadicComplexValuation k K) (c : k), P.1 (algebraMap k K c) ≤ 1 := fun P c => by
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · exact (P.2.2 c hc0).le
  have huniq : ∀ (P : PadicComplexValuation k K) (i j : ι), P.1 (M.red t - algebraMap k K (prime_polynomial_eval (a i))) < 1 →
      P.1 (M.red t - algebraMap k K (prime_polynomial_eval (a j))) < 1 → i = j := by
    intro P i j hi hj
    refine ha (sub_eq_zero.mp (by_contra fun hij => ?_))
    have h2 : algebraMap k K (prime_polynomial_eval (a i) - prime_polynomial_eval (a j)) =
        (M.red t - algebraMap k K (prime_polynomial_eval (a j))) - (M.red t - algebraMap k K (prime_polynomial_eval (a i))) := by
      rw [map_sub]; ring
    have h3 := lt_of_le_of_lt (Valuation.map_sub P.1 _ _) (max_lt hj hi)
    rw [← h2, P.2.2 _ hij] at h3
    exact lt_irrefl _ h3
  obtain ⟨h_loc_4844, hφt⟩ := M.exists_lift_vanishing hdt
  choose φ hφ using fun i => M.exists_lift_vanishing (hdi i)
  obtain ⟨ψ, h_inj_64, h_loc_792⟩ : ∃ ψ : PadicComplexValuation k K → M.Lift,
      (∀ P i, P.1 (M.red t - algebraMap k K (prime_polynomial_eval (a i))) < 1 → ψ P = φ i) ∧
      ∀ P, (∀ i, ¬P.1 (M.red t - algebraMap k K (prime_polynomial_eval (a i))) < 1) → ψ P = h_loc_4844 := by
    refine ⟨fun P => if hP : ∃ i, P.1 (M.red t - algebraMap k K (prime_polynomial_eval (a i))) < 1 then φ hP.choose else h_loc_4844,
      fun P i hi => ?_, fun P hP => ?_⟩
    · have hP : ∃ j, P.1 (M.red t - algebraMap k K (prime_polynomial_eval (a j))) < 1 := ⟨i, hi⟩
      simp only [hP, ↓reduceDIte]
      exact congrArg φ (huniq P _ _ hP.choose_spec hi)
    · have hP' : ¬∃ j, P.1 (M.red t - algebraMap k K (prime_polynomial_eval (a j))) < 1 := not_exists.mpr hP
      simp only [hP', ↓reduceDIte]
  have hψ : ∀ P, M.plane_parametrization_condition E P (ψ P) := by
    intro P
    have hex : ∃ φ' : M.Lift, M.plane_parametrization_condition E P φ' := ⟨F.lift P, F.isRegular P⟩
    by_cases hP : ∃ i, P.1 (M.red t - algebraMap k K (prime_polynomial_eval (a i))) < 1
    · obtain ⟨i, hi⟩ := hP
      have hb := h_loc_1534 i P hi
      rw [← h_loc_10644 i] at hb
      rw [h_inj_64 P i hi]
      exact LocalReductionData.valuation_subring_derivation_condition.plane_parametrization_of_vanishing hx hb.1 hb.2 hex (hφ i)
    · rw [not_exists] at hP
      rw [h_loc_792 P hP]
      by_cases mat_106 : 1 < P.1 (M.red t)
      · exact LocalReductionData.valuation_subring_derivation_condition.plane_parametrization_of_vanishing hx (h_loc_23654 P mat_106).1 (h_loc_23654 P mat_106).2 hex hφt
      · rw [not_lt] at mat_106
        have h1 : ∀ i, P.1 (M.red t - algebraMap k K (prime_polynomial_eval (a i))) = 1 := fun i =>
          le_antisymm (P.1.map_sub_le mat_106 (hconst P _)) (not_lt.mp (hP i))
        obtain ⟨hmem, height_ratio_le⟩ := h_mem_588 P h1 mat_106
        refine LocalReductionData.plane_parametrization_condition.plane_parametrization_of_vanishing_1 hx (F.isRegular P) hmem ?_ hφt
        have := congrArg (fun D : Isr_100 k K => D P) (relative_derivation_change hx ht)
        simp only [Finsupp.add_apply, local_order_eq_valuation_exponent, height_ratio_le] at this
        rw [P.valuation_eq_exp_neg_valuation_exponent hdt]
        congr 1
        omega
  have hfin : {P | (ψ P).compare_local_measure_profiles t ≠ 0}.Finite := by
    refine (Set.finite_iUnion fun i => finite_valuation_ne_one (eva_108 i)).subset fun P hP => ?_
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hno hP
    exact hP (by rw [h_loc_792 P fun i => by rw [hno i]; exact lt_irrefl _, hφt])
  have hmem : ∀ i, local_rational_function (M.red t) (prime_polynomial_eval (a i))
      (h / rat_func_derivation k M.exists_valuation_adapted_coordinates (M.red t) ^ (p + 1) * eval_prime_polynomial (a i) (M.red t)) ∈ valuation_algebra_map k K := fun i =>
    mem_valuation_algebra_of_finite_exceptions ((finite_valuation_ne_one (eva_108 i)).subset fun P hP => by
      simp only [Set.mem_ofPred_eq] at hP ⊢
      intro h1
      apply hP
      simp only [local_rational_function, h1, lt_irrefl, ↓reduceIte, map_zero, zero_le])
  rw [F.power_span_valuation_bound hx hc hh ht hψ hfin]
  refine Eq.trans ?_ (valuation_scalar_value_sum ht Finset.univ fun i _ => hmem i)
  congr 1
  funext P
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hP : ∃ i, P.1 (M.red t - algebraMap k K (prime_polynomial_eval (a i))) < 1
  · obtain ⟨i, hi⟩ := hP
    rw [Finset.sum_eq_single i]
    · simp only [local_rational_function, hi, ↓reduceIte, h_inj_64 P i hi, local_profile_eq_reduction (hφ i)]
    · intro j _ hji
      have hj : ¬P.1 (M.red t - algebraMap k K (prime_polynomial_eval (a j))) < 1 := fun hj => hji (huniq P j i hj hi)
      simp only [local_rational_function, hj, ↓reduceIte]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  · rw [not_exists] at hP
    rw [h_loc_792 P hP, hφt, mul_zero]
    exact (Finset.sum_eq_zero fun i _ => by simp only [local_rational_function, hP i, ↓reduceIte]).symm

end w_arith.scalar_extension_condition_1
