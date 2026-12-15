import P.ProjectiveImageCriterion_M51939

noncomputable section

namespace w_arith.EffectiveForm_1.FieldGenerators_2

open Module IntermediateFieldIndependence_2 IntermediateField DynamicalSetting_1 ValuedFieldExtensions_5 ValuedFieldExtensions_5.Data_1 ValuedFieldExtensions_5.IntegralZeroSetBounds
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem not_mem_range_of_order_neg (X : Frame k K) (c : k) : X.x ≠ algebraMap k K c := fun h => by
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem map_ne_zero_and_degree_eq (h : intermediate_field_polynomial_condition_8) [IsCurveFunctionField k K] (X : Frame k K) : frobenius_filtration_independence_bound k X.x = finrank_adjoin_le_card_of_galois_labels X :=
  ((h k K).rank X.x (not_mem_range_of_order_neg X)).1

theorem invariant_pair_approximation_iff (X : Frame k K) (s w L : ℕ) : InvariantPairApproximation X s w L ↔ ∃ d ≤ L, finrank_adjoin_le_card_of_galois_labels X ≤ d ∧ s * w * d + s + d ≤ L := by
  unfold InvariantPairApproximation
  refine ⟨fun h => ⟨finrank_adjoin_le_card_of_galois_labels X, by omega, le_rfl, h⟩, fun ⟨d, _, h1, h2⟩ => ?_⟩
  have := Nat.mul_le_mul_left (s * w) h1
  omega

theorem exponent_le_sum_exponent_of_injective {n₀ n₁ w : ℕ} (h : w ∈ homogeneous_elimination_estimate n₀ n₁) : w ≤ 2 * n₀ + n₁ + 2 := by
  simp only [homogeneous_elimination_estimate, Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem partial_fraction_coeff_unique [Infinite k] {s : ℕ} {b r r' : Fin s → k} (hb : Function.Injective b)
    (h : ∀ c ∉ Set.range b, ∑ i, r i / (c - b i) = ∑ i, r' i / (c - b i)) : r = r' := by
  have ev : ∀ (r : Fin s → k) c, (Val.exists_valuation_extension_adjoin b r).eval c = ∑ i, r i * ∏ j ∈ Finset.univ.erase i, (c - b j) := by
    intro r c
    simp [Val.exists_valuation_extension_adjoin, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  have off : ∀ (r : Fin s → k), ∀ c ∉ Set.range b, (Val.exists_valuation_extension_adjoin b r).eval c = (∑ i, r i / (c - b i)) * ∏ j, (c - b j) := by
    intro r c hc
    rw [ev, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : c - b i ≠ 0 := sub_ne_zero.2 fun e => hc ⟨i, e.symm⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    field_simp
  have on : ∀ (r : Fin s → k) i, (Val.exists_valuation_extension_adjoin b r).eval (b i) = r i * ∏ j ∈ Finset.univ.erase i, (b i - b j) := by
    intro r i
    rw [ev]
    refine Finset.sum_eq_single i (fun l _ hl => ?_) (by simp)
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hl.symm, Finset.mem_univ i⟩) (sub_self _), mul_zero]
  have e : Val.exists_valuation_extension_adjoin b r = Val.exists_valuation_extension_adjoin b r' := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_range b).infinite_compl.mono fun c hc => ?_)
    show _ = _
    rw [off r c hc, off r' c hc, h c hc]
  funext i
  have := on r i
  rw [e, on] at this
  exact (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun j hj =>
    sub_ne_zero.2 fun e => (Finset.mem_erase.1 hj).1 (hb e).symm) this).symm

theorem trace_bound_eq_iff (h : Val.EquivariantRadialContraction) [IsCurveFunctionField k K] [Infinite k] {X : Frame k K} {s : ℕ} {b : Fin s → k} (hb : PolynomialIdentityWitness X b)
    {φ : K} (hφ : φ ∈ X.R 2 0) (u : Fin s → k) (a : k) : a = exi_114 X b u φ ↔ ∃ r : Fin s → k,
      (∀ c, c ∉ Set.range b → (pointwise_sum_mem X c fun y => y.val φ) = ∑ i, r i / (c - b i)) ∧ a = ∑ i, u i * r i := by
  have h1 := (h.abs_value_valuation_condition k K X s b hb φ hφ).2
  rw [(h.traceForm k K X s b hb φ hφ).2.2.2 u]
  refine ⟨fun e => ⟨_, h1, e⟩, fun ⟨r, h2, e⟩ => ?_⟩
  rw [e, partial_fraction_coeff_unique hb.inj fun c hc => (h2 c hc).symm.trans (h1 c hc)]

theorem exists_dual_moment_family (X : Frame k K) (z : Fin 2 → K) {s r : ℕ} (b : Fin s → k) (f : Fin r → K) (N : ℕ) :
    (∃ J : Fin r → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range b) ∧
      ∀ i j, exists_eq_of_mixed_moments X z (J j) (f i) = if i = j then 1 else 0) ↔
    ∀ j, ∃ t : Fin (N + 1) × Fin (N + 1) × Fin (N + 1), ((t.1 : ℕ) : k) ∉ Set.range b ∧
      ∀ i, exists_eq_of_mixed_moments X z (t.1, t.2.1, t.2.2) (f i) = ((if i = j then 1 else 0 : ℕ) : k) := by
  constructor
  · rintro ⟨J, h1, h2⟩ j
    obtain ⟨⟨a, a', a''⟩, c⟩ := h1 j
    exact ⟨(⟨_, Nat.lt_succ_of_le a⟩, ⟨_, Nat.lt_succ_of_le a'⟩, ⟨_, Nat.lt_succ_of_le a''⟩), c, fun i => by
      simpa using h2 i j⟩
  · intro h
    choose t h1 h2 using h
    exact ⟨fun j => ((t j).1, (t j).2.1, (t j).2.2), fun j => ⟨⟨Nat.le_of_lt_succ (t j).1.2,
      Nat.le_of_lt_succ (t j).2.1.2, Nat.le_of_lt_succ (t j).2.2.2⟩, h1 j⟩, fun i j => by simpa using h2 j i⟩

def filtration_polynomial_data {g n₀ n₁ : ℕ} (f : branch_index_type g n₀ n₁ → K) (w : ℕ) (i : Fin (dim g w)) : K :=
  if h : w ∈ homogeneous_elimination_estimate n₀ n₁ then f ⟨⟨w, h⟩, i⟩ else 0

theorem filtration_polynomial_data_apply {g n₀ n₁ : ℕ} (f : branch_index_type g n₀ n₁ → K) (j : branch_index_type g n₀ n₁) : filtration_polynomial_data f j.1 j.2 = f j :=
  dite_eq_left j.1.2

theorem branch_filtration_polynomial_estimate {g n₀ n₁ N L s : ℕ} {z : Fin 2 → K} {X : Frame k K} {b : Fin s → k}
    {e : ∀ w, Fin (dim g w) → K} (h : FunctionFieldFrameBounds g n₀ n₁ N L z X b e) :
    FunctionFieldFrameBounds g n₀ n₁ N L z X b (filtration_polynomial_data fun j : branch_index_type g n₀ n₁ => e j.1 j.2) := by
  refine ⟨h.low, h.prime_matrix_condition_of_siegel_geometry, h.x, h.branch, h.ne, h.exists_integral_tuple_of_valuation_bound, fun w hw => ?_⟩
  have : filtration_polynomial_data (fun j : branch_index_type g n₀ n₁ => e j.1 j.2) w = e w := funext fun i => dite_eq_left hw
  rw [this]
  exact h.basis w hw

theorem branch_function_height_bound (h : intermediate_field_polynomial_condition_8) (hf : submodule_model_field_polynomial_condition) [IsCurveFunctionField k K] {g n₀ n₁ N s : ℕ} {z : Fin 2 → K} {X : Frame k K}
    {b : Fin s → k} {f : branch_index_type g n₀ n₁ → K} (F : FunctionFieldFrameBounds g n₀ n₁ N N z X b (filtration_polynomial_data f)) (j : branch_index_type g n₀ n₁) :
    frobenius_filtration_independence_bound k (f j) ≤ (2 * n₀ + n₁ + 2) * (2 * g + 2 * N) := by
  have m : f j ∈ X.R (j.1 : ℕ) 0 := by
    rw [← (F.basis j.1 j.1.2).1.2, ← filtration_polynomial_data_apply f j]
    exact Submodule.subset_span ⟨j.2, rfl⟩
  refine ((hf k K).form X j.1 _ m).trans (Nat.mul_le_mul (exponent_le_sum_exponent_of_injective j.1.2) ?_)
  have := F.card
  rw [F.prime_matrix_condition_of_siegel_geometry, map_ne_zero_and_degree_eq h]
  omega

open MvPolynomial in
theorem pderiv_vanishing_bound {σ : Type} (p : MvPolynomial σ ℤ) (i : σ) {a : ℕ} (h : primrec_homogeneous_vanishing_bound p ≤ a) :
    primrec_homogeneous_vanishing_bound (pderiv i p) ≤ a + a * a := by
  unfold primrec_homogeneous_vanishing_bound at h ⊢
  have mem : ∀ m ∈ (pderiv i p).support, m + Finsupp.single i 1 ∈ p.support := fun m hm => by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [coeff_pderiv] at hm
    exact left_ne_zero_of_mul hm
  have le : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ a := fun m hm => by
    have := le_totalDegree (mem m hm)
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl] at this
    omega
  refine Nat.add_le_add (Finset.sup_le fun m hm => Nat.le_of_succ_le (le m hm)) ?_
  calc _ ≤ ∑ m ∈ (pderiv i p).support, (p.coeff (m + Finsupp.single i 1)).natAbs * a :=
        Finset.sum_le_sum fun m hm => by
          rw [coeff_pderiv, Int.natAbs_mul]
          refine Nat.mul_le_mul_left _ (le_trans ?_ (le m hm))
          have : m i ≤ m.sum fun _ e => e := Finsupp.le_degree i m
          omega
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      refine Nat.mul_le_mul_right _ (le_trans ?_ ((Nat.le_add_left _ _).trans h))
      rw [← Finset.sum_image (f := fun m => (p.coeff m).natAbs) (g := fun m => m + Finsupp.single i 1)
        fun _ _ _ _ e => add_right_cancel e]
      exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 mem)

end w_arith.EffectiveForm_1.FieldGenerators_2
