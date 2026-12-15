import P.ProjectiveImageCriterion_M51939
import P.FgAdjoinAndIsTranscendenceBasis_M69164

noncomputable section

namespace w_arith.EffectiveForm_1.polynomial_descent_condition_5

open Module IntermediateFieldIndependence_2 IntermediateField DynamicalSetting_1 ValuedFieldExtensions_5 ValuedFieldExtensions_5.Data_1 ValuedFieldExtensions_5.IntegralZeroSetBounds
open scoped Classical

theorem linear_map_pow_mul_eq_zero {L K : Type} [Field L] [Field K] [Algebra L K] [FiniteDimensional L K] (μ : K →ₗ[L] L) (u c : K)
    (h : ∀ i ≤ finrank L K, μ (u ^ i * c) = 0) (a : ℕ) : μ (u ^ a * c) = 0 := by
  have hu : IsIntegral L u := Algebra.IsIntegral.isIntegral u
  have h1 : u ^ a = Polynomial.aeval u (Polynomial.X ^ a %ₘ minpoly L u) := by
    rw [minpoly.aeval_modByMonic_minpoly]; simp
  have h2 : (Polynomial.X ^ a %ₘ minpoly L u).natDegree ≤ finrank L K :=
    (Polynomial.natDegree_modByMonic_le _ (minpoly.monic hu)).trans (minpoly.natDegree_le u)
  rw [h1, Polynomial.aeval_eq_sum_range, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [smul_mul_assoc, map_smul, h i (by have := Finset.mem_range.mp hi; omega), smul_zero]

variable {k K : Type} [Field k] [Field K] [Algebra k K] (pd : RelativeHeightLaws k K)
include pd

theorem pole_degree_prod_le {ι : Type} (S : Finset ι) (f : ι → K) {n : ℕ} (h : ∀ i, frobenius_filtration_independence_bound k (f i) ≤ n) :
    frobenius_filtration_independence_bound k (∏ i ∈ S, f i) ≤ S.card * n := by
  induction S using Finset.induction_on with
  | empty => simpa using pd.const 1
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (pd.mul _ _).trans (add_le_add (h i) ih)

theorem filtration_bound_pow {f : K} {n a m : ℕ} (h : frobenius_filtration_independence_bound k f ≤ n) (ha : a ≤ m) : frobenius_filtration_independence_bound k (f ^ a) ≤ m * n :=
  le_trans (by simpa using pole_degree_prod_le pd (Finset.range a) (fun _ => f) fun _ => h) (Nat.mul_le_mul_right n ha)

theorem pole_degree_sub_constant_le (f : K) (c : k) : frobenius_filtration_independence_bound k (f - algebraMap k K c) ≤ frobenius_filtration_independence_bound k f := by
  rw [sub_eq_add_neg, ← map_neg]
  exact (pd.add _ _).trans (by rw [pd.const]; rfl)

theorem exists_index_of_distinct_coordinates [IsCurveFunctionField k K] (cl : Bou_101) (va : Val.EquivariantRadialContraction) (re : Regular_1) {X : Frame k K} {s : ℕ} {b : Fin s → k}
    (hb : PolynomialIdentityWitness X b) {z : Fin 2 → K} {w n e N : ℕ} (hz : adjoin k (Set.range z) = ⊤) (hn : ∀ j, frobenius_filtration_independence_bound k (z j) ≤ n)
    (hx : frobenius_filtration_independence_bound k X.x ≤ n) {φ : K} (hφ : φ ∈ X.R w 0) (he : frobenius_filtration_independence_bound k φ ≤ e)
    (hN : e + w * (s * n) + (n * (n + n * (2 * n * n)) + n * (n + n * (2 * n * n))) + (s + 2 * n) ≤ N)
    (h0 : ∀ J : ℕ × ℕ × ℕ, J ≤ (N, N, N) → (J.1 : k) ∉ Set.range b → exists_eq_of_mixed_moments X z J φ = 0) : φ = 0 := by
  have := IsCurveFunctionField.field_identity_eq (k := k) K
  have : CharZero k⟮X.x⟯ := algebraRat.charZero _
  obtain ⟨-, _, -, fin, -⟩ := va.relation_of_nonmembership k K X s b hb
  obtain ⟨-, -, r1, r2⟩ := re k K X s b hb w φ hφ
  have hP (j) : {y : Place_1 k K | ¬y.finrank_le_sum_local_contributions 0 (z j)}.Finite ∧ {y : Place_1 k K | ¬y.finrank_le_sum_local_contributions 0 (z j)}.ncard ≤ n := by
    by_cases h : z j = 0
    · simp [h, Place_1.finrank_le_sum_local_contributions]
    · exact ⟨(pd.zeros _ h).2.2.1, (pd.zeros _ h).2.2.2.trans (hn j)⟩
  let T : Finset k := ((hP 0).1.toFinset ∪ (hP 1).1.toFinset).image fun y => y.val X.x
  have hT : T.card ≤ 2 * n := by
    refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
    rw [← Set.ncard_eq_toFinset_card _ (hP 0).1, ← Set.ncard_eq_toFinset_card _ (hP 1).1, two_mul]
    exact add_le_add (hP 0).2 (hP 1).2
  have hN' (y : Place_1 k K) (j) : y.finrank_le_sum_local_contributions (-n) (z j) := .inr (by have := (pd.ord (z j) y).trans (hn j); omega)
  let m : K := (∏ c ∈ T, (X.x - algebraMap k K c)) ^ n
  have mollify_support_and_fderiv (j) : frobenius_filtration_independence_bound k (z j * m) ≤ n + n * (2 * n * n) := (pd.mul _ _).trans (add_le_add (hn j) (filtration_bound_pow pd
    ((pole_degree_prod_le pd T _ fun c => (pole_degree_sub_constant_le pd _ c).trans hx).trans (Nat.mul_le_mul_right n hT)) le_rfl))
  have exists_continuous_polynomial_divided_difference : frobenius_filtration_independence_bound k (φ * exists_real_invertible_intertwiner X b ^ w) ≤ e + w * (s * n) := (pd.mul _ _).trans (add_le_add he (filtration_bound_pow pd
    ((pole_degree_prod_le pd Finset.univ _ fun i => (pole_degree_sub_constant_le pd _ (b i)).trans hx).trans (by simp)) le_rfl))
  have hm (y : Place_1 k K) (hy : y.finrank_le_sum_local_contributions 0 X.x) (U : Finset k) :=
    BaseChangeCompatibility.witt_filtration_finset_prod cl U fun c _ => BaseChangeCompatibility.fg_adjoin_and_is_transcendence_basis cl ⟨hy, rfl⟩ (.const cl c)
  have off (y : Place_1 k K) (h : y.val X.x ∉ T) (j) : y.finrank_le_sum_local_contributions 0 (z j) :=
    by_contra fun h' => h (Finset.mem_image.mpr ⟨y, by
      fin_cases j
      exacts [Finset.mem_union_left _ ((hP 0).1.mem_toFinset.mpr h'),
        Finset.mem_union_right _ ((hP 1).1.mem_toFinset.mpr h')], rfl⟩)
  have reg (y : Place_1 k K) (hy : y.finrank_le_sum_local_contributions 0 X.x) (j) : BaseChangeCompatibility y (z j * m) (y.val (z j * m)) := by
    refine ⟨?_, rfl⟩
    by_cases h : y.val X.x ∈ T
    · have := y.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (cl.field_extension_condition_31 k K y _ hy) (hm y hy (T.erase (y.val X.x))).1
      rw [Finset.mul_prod_erase T (fun c => X.x - algebraMap k K c) h] at this
      simpa using y.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (hN' y j) (local_bound_pow_1 cl this n)
    · exact (BaseChangeCompatibility.mul cl ⟨off y h j, rfl⟩ ((hm y hy T).pow cl n)).1
  have low (a a' : ℕ) (ha : a ≤ n) (ha' : a' ≤ n) :
      Algebra.trace k⟮X.x⟯ K (φ * exists_real_invertible_intertwiner X b ^ w * ((z 0 * m) ^ a * (z 1 * m) ^ a')) = 0 := by
    have h1 (y : Place_1 k K) (hy : y.finrank_le_sum_local_contributions 0 X.x) :=
      (BaseChangeCompatibility.mul cl ⟨r1 y hy, rfl⟩ (((reg y hy 0).pow cl a).mul cl ((reg y hy 1).pow cl a'))).1
    have d1 := (pd.mul _ _).trans (add_le_add exists_continuous_polynomial_divided_difference ((pd.mul _ _).trans
      (add_le_add (filtration_bound_pow pd (mollify_support_and_fderiv 0) ha) (filtration_bound_pow pd (mollify_support_and_fderiv 1) ha'))))
    have d2 := (va.elimination_polynomial k K X _ h1).2 (frobenius_filtration_independence_bound k (φ * exists_real_invertible_intertwiner X b ^ w * ((z 0 * m) ^ a * (z 1 * m) ^ a'))) fun y hy => by
      have h2 : y.valuation_pow_degree_le_of_total_degree_le X.x ≤ -1 := by
        by_contra h
        exact hy (.inr (by omega))
      have h3 := pd.ord (φ * exists_real_invertible_intertwiner X b ^ w * ((z 0 * m) ^ a * (z 1 * m) ^ a')) y
      refine .inr ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans ?_)
      omega
    rw [← (va.elimination_polynomial k K X _ h1).1, Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (trdeg_of_independent_coordinate_polynomials X _)
      ((Finset.range (N + 1)).image Nat.cast \ (Finset.univ.image b ∪ T)), map_zero]
    · intro c hc
      obtain ⟨c1, c2⟩ := Finset.mem_sdiff.mp hc
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp c1
      have n1 : (l : k) ∉ Set.range b := fun ⟨i, hi⟩ =>
        c2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩))
      have power_growth_estimate_of_le_pow : (l : k) ∉ T := fun h => c2 (Finset.mem_union_right _ h)
      have h2 : ∑ y ∈ (fin l).toFinset, y.val φ * y.val (z 0) ^ a * y.val (z 1) ^ a' = 0 :=
        (finsum_mem_eq_finite_toFinset_sum _ (fin l)).symm.trans (h0 (l, a, a')
          ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hl), (by omega : a ≤ N), (by omega : a' ≤ N)⟩ n1)
      refine (va.absolute_value_compatibility_18 k K X s b hb _ h1 l n1).trans ((finsum_mem_eq_finite_toFinset_sum _ (fin l)).trans ?_)
      rw [← mul_zero ((∏ i, (l - b i)) ^ w * ((∏ c ∈ T, ((l : k) - c)) ^ n) ^ (a + a')), ← h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hx := BaseChangeCompatibility.base_change_of_local_bound cl ((fin _).mem_toFinset.mp hy)
      have h3 (j) := BaseChangeCompatibility.mul cl ⟨off y (hx.2 ▸ power_growth_estimate_of_le_pow) j, rfl⟩ ((hm y hx.1 T).pow cl n)
      rw [((BaseChangeCompatibility.mul cl ⟨(r2 y hx.1 (hx.2 ▸ n1)).1, rfl⟩ ((hx.exists_real_invertible_intertwiner cl b).pow cl w)).mul cl
        (((h3 0).pow cl a).mul cl ((h3 1).pow cl a'))).2, hx.2]
      ring
    · refine lt_of_lt_of_le ?_ (Finset.le_card_sdiff _ _)
      have c1 := Finset.card_union_le (Finset.univ.image b) T
      have c2 : (Finset.univ.image b).card ≤ s := Finset.card_image_le.trans (by simp)
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      omega
  have rk : finrank k⟮X.x⟯ K ≤ n := (pd.rank _ (frame_ne_constant X)).1 ▸ hx
  have mon (a a' : ℕ) : Algebra.traceForm k⟮X.x⟯ K (φ * exists_real_invertible_intertwiner X b ^ w) ((z 0 * m) ^ a * (z 1 * m) ^ a') = 0 := by
    refine linear_map_pow_mul_eq_zero _ _ _ (fun i hi => ?_) a
    rw [mul_comm ((z 0 * m) ^ i)]
    refine linear_map_pow_mul_eq_zero _ _ _ (fun i' hi' => ?_) a'
    rw [mul_comm ((z 1 * m) ^ i')]
    exact low i i' (hi.trans rk) (hi'.trans rk)
  have ne (c) : X.x - algebraMap k K c ≠ 0 := sub_ne_zero.mpr (frame_ne_constant X c)
  have m0 : m ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun c _ => ne c)
  have m1 : m ∈ k⟮X.x⟯ :=
    pow_mem (prod_mem fun c _ => sub_mem (mem_adjoin_simple_self k X.x) (k⟮X.x⟯.algebraMap_mem c)) n
  have top (f : K) : f ∈ adjoin k⟮X.x⟯ {z 0 * m, z 1 * m} := by
    have : adjoin k (Set.range z) ≤ (adjoin k⟮X.x⟯ {z 0 * m, z 1 * m}).restrictScalars k := by
      refine adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun j => ?_)
      rw [← mul_div_cancel_right₀ (z j) m0]
      refine (adjoin k⟮X.x⟯ {z 0 * m, z 1 * m}).div_mem (subset_adjoin _ _ ?_)
        ((adjoin k⟮X.x⟯ {z 0 * m, z 1 * m}).algebraMap_mem ⟨m, m1⟩)
      fin_cases j <;> simp
    exact this (hz ▸ IntermediateField.mem_top)
  have : φ * exists_real_invertible_intertwiner X b ^ w = 0 := (traceForm_nondegenerate k⟮X.x⟯ K).1 _ fun f => by
    have h1 : f ∈ Subalgebra.toSubmodule (adjoin k⟮X.x⟯ {z 0 * m, z 1 * m}).toSubalgebra := top f
    rw [adjoin_toSubalgebra_of_isAlgebraic fun x _ => Algebra.IsAlgebraic.isAlgebraic x, Algebra.adjoin_eq_span] at h1
    refine (Submodule.span_le (p := LinearMap.ker (Algebra.traceForm k⟮X.x⟯ K (φ * exists_real_invertible_intertwiner X b ^ w)))).mpr ?_ h1
    intro g hg
    obtain ⟨a, a', rfl⟩ := (Submonoid.mem_closure_pair _ _ _).mp hg
    exact mon a a'
  exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => ne _))

end w_arith.EffectiveForm_1.polynomial_descent_condition_5
