import P.Bounded_M94421

namespace w_arith.UniformTestBounds.separates_subsets
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate NumberField Height Module IntermediateField
namespace UniformValuationTests_1
variable {K M : Type} [Field K] [Field M] {n₁ n₂ n₃ n₄ k k' : ℕ} {a : Fin n₁ → M} {b : Fin n₂ → M} {a' : Fin n₃ → M}
  {b' : Fin n₄ → M} {l : M}

theorem ten_variable_degree_induction (τ : M →+* K) {s : Set K} (ha : a ≠ 0) (hb' : b' ≠ 0) (hl : l ≠ 0)
    (h : Le s k k' (τ l) (τ ∘ a) (τ ∘ b) (τ ∘ a') (τ ∘ b')) : Le (τ ⁻¹' s) k k' l a b a' b' := by
  obtain ⟨j, i', H⟩ := h
  simp only [Function.comp_apply, ← map_pow, ← map_mul] at H
  have ne : b j ^ k' * a' i' ^ k ≠ 0 := fun z => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    obtain ⟨j', hj⟩ := Function.ne_iff.1 hb'
    obtain ⟨G, -, e⟩ := H i j'
    rw [z, map_zero, mul_zero, map_eq_zero] at e
    exact mul_ne_zero hl (mul_ne_zero (pow_ne_zero _ hi) (pow_ne_zero _ hj)) e
  refine ⟨j, i', fun i j' => ⟨_, ?_, (div_mul_cancel₀ _ ne).symm⟩⟩
  obtain ⟨G, m, e⟩ := H i j'
  rwa [Set.mem_preimage, map_div₀, e, mul_div_cancel_right₀ _ ((map_ne_zero τ).2 ne)]

def ring [NumberField M] (v : FinitePlace M) : ValuationSubring M where
  carrier := {x | v x ≤ 1}
  mul_mem' := fun {x y} h h' => by
    rw [Set.mem_ofPred_eq, map_mul]; exact (mul_le_of_le_one_left (apply_nonneg v y) h).trans h'
  one_mem' := (map_one v).le
  add_mem' := fun {x y} h h' => (v.add_le x y).trans (max_le h h')
  zero_mem' := (map_zero v).trans_le zero_le_one
  neg_mem' := fun {x} h => (map_neg_eq_map v x).trans_le h
  mem_or_inv_mem' := fun x => (le_total (v x) 1).imp id fun h => (map_inv₀ v x).trans_le (inv_le_one_of_one_le₀ h)

theorem exists_countable_compatible_extension (τ : M →+* K) (W : ValuationSubring M) : ∃ A : ValuationSubring K, ∀ x, τ x ∈ A → x ∈ W := by
  obtain ⟨A, h, loc⟩ := IsLocalRing.exists_factor_valuationRing (τ.comp W.subtype)
  refine ⟨A, fun x m => (W.mem_or_inv_mem x).elim id fun i => ?_⟩
  by_cases x0 : x = 0
  · exact x0 ▸ W.zero_mem
  have u : IsUnit (⟨x⁻¹, i⟩ : W) := loc.1 _ (.of_mul_eq_one ⟨τ x, m⟩ (Subtype.ext (by
    change τ x⁻¹ * τ x = 1
    rw [← map_mul, inv_mul_cancel₀ x0, map_one])))
  have := (W.valuation_eq_one_iff _).1 u
  rw [map_inv₀, inv_eq_one] at this
  exact (W.valuation_le_one_iff _).1 this.le

theorem exists_complex_embedding_extension [CharZero K] [Algebra.IsAlgebraic ℚ K] [NumberField M] (τ : M →+* K) (φ : M →+* ℂ) :
    ∃ χ : K →+* ℂ, ∀ x, χ (τ x) = φ x := by
  let _ := τ.toAlgebra
  let _ := φ.toAlgebra
  have : Algebra.IsAlgebraic M K := Algebra.IsAlgebraic.tower_top (K := ℚ) M
  let χ : K →ₐ[M] ℂ := IsAlgClosed.lift
  exact ⟨χ, χ.commutes⟩

def sum_bilinear_columns_mul_transpose {n n' : ℕ} (k k' : ℕ) (x : Fin n → M) (y : Fin n' → M) : Fin (n * n') → M :=
  (fun p : Fin n × Fin n' => (x ^ k) p.1 * (y ^ k') p.2) ∘ finProdFinEquiv.symm

theorem irreducible_map_pow_ne_zero {n : ℕ} {x : Fin n → M} (h : x ≠ 0) (k : ℕ) : x ^ k ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Function.ne_iff.2 ⟨i, pow_ne_zero k hi⟩

theorem bilinear_coordinates_ne_zero (ha : a ≠ 0) (hb : b ≠ 0) : sum_bilinear_columns_mul_transpose k k' a b ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
  refine Function.ne_iff.2 ⟨finProdFinEquiv (i, j), ?_⟩
  simp only [sum_bilinear_columns_mul_transpose, Function.comp_apply, Equiv.symm_apply_apply]
  exact mul_ne_zero (pow_ne_zero k hi) (pow_ne_zero k' hj)

theorem log_height_bilinear_coordinates [NumberField M] (ha : a ≠ 0) (hb : b ≠ 0) :
    logHeight (sum_bilinear_columns_mul_transpose k k' a b) = k * logHeight a + k' * logHeight b := by
  rw [sum_bilinear_columns_mul_transpose, logHeight_comp_equiv, logHeight_fun_mul_eq (irreducible_map_pow_ne_zero ha k) (irreducible_map_pow_ne_zero hb k'), logHeight_pow, logHeight_pow]

theorem exists_multiplier_of_le_of_subset {s t : Set M} (st : s ⊆ t) (h : Le s k k' l a b a' b') : ∃ j, ∀ i, ∃ G ∈ t,
    l * sum_bilinear_columns_mul_transpose k' k a b' i ^ 1 = G * sum_bilinear_columns_mul_transpose k' k b a' j ^ 1 * 1 ^ 0 := by
  obtain ⟨j, i', H⟩ := h
  refine ⟨finProdFinEquiv (j, i'), fun p => ?_⟩
  obtain ⟨⟨i, j'⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨G, m, e⟩ := H i j'
  refine ⟨G, st m, ?_⟩
  simp only [sum_bilinear_columns_mul_transpose, Function.comp_apply, Equiv.symm_apply_apply, pow_one, pow_zero, mul_one]
  exact e

theorem exists_quartic_duplication_matrix [CharZero K] [Algebra.IsAlgebraic ℚ K] [NumberField M] (τ : M →+* K) (N : ℕ+) (ha : a ≠ 0) (hb : b ≠ 0)
    (ha' : a' ≠ 0) (hb' : b' ≠ 0) (hl : l ≠ 0)
    (h : ∀ β, InvariantBoundaryPotential β → Le (β N) k k' (τ l) (τ ∘ a) (τ ∘ b) (τ ∘ a') (τ ∘ b')) :
    k' * (logHeight a - logHeight b) ≤ k * (logHeight a' - logHeight b') + 2 * finrank ℚ M * Real.log (N : ℕ) := by
  have := bound_index.witt_matrix_data M _ _ 1 0 N (sum_bilinear_columns_mul_transpose k' k a b') (sum_bilinear_columns_mul_transpose k' k b a') l (fun _ => 1) (fun _ => 1) one_pos N.pos
    (bilinear_coordinates_ne_zero ha hb') (bilinear_coordinates_ne_zero hb ha') hl Set.finite_range_const (fun v => ⟨one_ne_zero, ?_⟩) fun v => ⟨one_ne_zero, ?_⟩
  · rw [log_height_bilinear_coordinates ha hb', log_height_bilinear_coordinates hb ha'] at this
    simp only [Nat.cast_one, Nat.cast_zero, zero_mul] at this
    linarith
  · obtain ⟨χ, e⟩ := exists_complex_embedding_extension τ v.embedding
    refine exists_multiplier_of_le_of_subset (t := {G | v G ≤ (N : ℕ)}) (fun x m => ?_)
      (ten_variable_degree_induction τ ha hb' hl (h _ ((bound_index.witt_valuation_condition_1 K).2.1 χ)))
    rwa [Set.mem_preimage, Set.mem_ofPred_eq, e, InfinitePlace.norm_embedding_eq] at m
  · obtain ⟨A, e⟩ := exists_countable_compatible_extension τ (ring v)
    refine exists_multiplier_of_le_of_subset (t := {G | v ((N : ℕ) * G) ≤ 1}) (fun x m => e _ ?_)
      (ten_variable_degree_induction τ ha hb' hl (h _ ((bound_index.witt_valuation_condition_1 K).1 A)))
    rwa [map_mul, map_natCast]

theorem exists_invertible_matrix_of_composition {E : Type} [Field E] [NumberField E] [NumberField M] (ι : E →+* M) {n : ℕ} (x : Fin n → E) :
    logHeight (ι ∘ x) = finrank ℚ M * (logHeight x / finrank ℚ E) := by
  let _ := ι.toAlgebra
  have p : (finrank ℚ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  refine (bound_index.rational_place_condition_3 E M _ x).trans ?_
  rw [← finrank_mul_finrank ℚ E M, Nat.cast_mul]
  field_simp

theorem comp_ring_hom_ne_zero {E : Type} [Field E] (ι : E →+* M) {n : ℕ} {x : Fin n → E} (h : x ≠ 0) : ι ∘ x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Function.ne_iff.2 ⟨i, (map_ne_zero ι).2 hi⟩

theorem exists_common_field_of_same_relations [CharZero K] [Algebra.IsAlgebraic ℚ K] {E E' : Type} [Field E] [NumberField E] [Field E']
    [NumberField E'] (σ : E →+* K) (σ' : E' →+* K) (l : K) : ∃ M : IntermediateField ℚ K, NumberField M ∧
      (∀ x, σ x ∈ M) ∧ (∀ x, σ' x ∈ M) ∧ l ∈ M := by
  have : FiniteDimensional ℚ σ.toRatAlgHom.fieldRange := σ.toRatAlgHom.toLinearMap.finiteDimensional_range
  have : FiniteDimensional ℚ σ'.toRatAlgHom.fieldRange := σ'.toRatAlgHom.toLinearMap.finiteDimensional_range
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) l)
  refine ⟨σ.toRatAlgHom.fieldRange ⊔ σ'.toRatAlgHom.fieldRange ⊔ ℚ⟮l⟯, .of_module_finite ℚ _, fun x => ?_,
    fun x => ?_, le_sup_right (a := _ ⊔ _) (b := ℚ⟮l⟯) (mem_adjoin_simple_self ℚ l)⟩
  · exact (le_sup_left.trans le_sup_left : σ.toRatAlgHom.fieldRange ≤ _) ⟨x, rfl⟩
  · exact (le_sup_right.trans le_sup_left : σ'.toRatAlgHom.fieldRange ≤ _) ⟨x, rfl⟩

end UniformValuationTests_1
open UniformValuationTests_1

theorem sharp_mordell_bounds_of_abs_value_and_growth (_h : UniformBasisHypotheses) : number_field_zeta_condition := by
  intro k k' N hk hk'
  refine ⟨2 * Real.log (N : ℕ) / (k * k'), ?_⟩
  intro K E E' _ _ _ _ _ _ _ σ σ' n₁ n₂ n₃ n₄ a b a' b' l ha hb ha' hb' hl H
  obtain ⟨M, _, m, m', scaled_det_eq_of_mem_span⟩ := exists_common_field_of_same_relations σ σ' l
  have := exists_quartic_duplication_matrix (k := k) (k' := k') (algebraMap M K) N (comp_ring_hom_ne_zero (σ.codRestrict M m) ha) (comp_ring_hom_ne_zero (σ.codRestrict M m) hb)
    (comp_ring_hom_ne_zero (σ'.codRestrict M m') ha') (comp_ring_hom_ne_zero (σ'.codRestrict M m') hb') (l := (⟨l, scaled_det_eq_of_mem_span⟩ : M))
    (fun z => hl (congrArg Subtype.val z)) (by exact H)
  simp only [UniformValuationTests_1.exists_invertible_matrix_of_composition] at this
  have p : (0 : ℝ) < finrank ℚ M := Nat.cast_pos.2 finrank_pos
  have q : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have q' : (0 : ℝ) < k' := Nat.cast_pos.2 hk'
  refine le_of_mul_le_mul_left ?_ (mul_pos p (mul_pos q q'))
  convert this using 1 <;> field_simp

end w_arith.UniformTestBounds.separates_subsets
