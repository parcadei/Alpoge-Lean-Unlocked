import P.WeightedIrreducibilityBounds_M89907
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.K
open MvPolynomial Module
open E291425 (base_field)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over sup_coordinate_valuation)
open ValuedFieldExtensions_6.D
variable {N : ℕ} {ι κ Ω : Type} [Field Ω] [Algebra base_field Ω] {E : IntermediateField ℚ base_field}
def polynomial_subring_over_intermediate_field (E : IntermediateField ℚ base_field) (ι : Type) : Subring (MvPolynomial ι base_field) where
  carrier := {A | LocalAutomorphismCompatibility E A}
  zero_mem' := fun _ => zero_mem E
  one_mem' := fun m => by classical rw [coeff_one]; split_ifs; exacts [one_mem E, zero_mem E]
  add_mem' := fun h k m => add_mem (h m) (k m)
  neg_mem' := fun h m => neg_mem (h m)
  mul_mem' := fun h k m => by classical rw [coeff_mul]; exact sum_mem fun _ _ => mul_mem (h _) (k _)
theorem constant_mem_interfield_polynomials {c : base_field} (h : c ∈ E) : C c ∈ polynomial_subring_over_intermediate_field E ι := fun m => by
  classical rw [coeff_C]; split_ifs; exacts [h, zero_mem E]
theorem variable_in_intermediate_field (i : ι) : X i ∈ polynomial_subring_over_intermediate_field E ι := fun m => by
  classical rw [X, coeff_monomial]; split_ifs; exacts [one_mem E, zero_mem E]
theorem local_compatibility_bind {u : ι → MvPolynomial κ base_field} {q : MvPolynomial ι base_field} (h : LocalAutomorphismCompatibility E q) (k : ∀ i, LocalAutomorphismCompatibility E (u i)) :
    LocalAutomorphismCompatibility E (bind₁ u q) := by
  rw [bind₁, aeval_def, eval₂_eq]
  exact sum_mem (S := polynomial_subring_over_intermediate_field E κ) fun m _ => mul_mem (constant_mem_interfield_polynomials (h m)) (prod_mem fun i _ => pow_mem (k i) _)
theorem eval_mem_of_local_compatibility {q : MvPolynomial ι base_field} (h : LocalAutomorphismCompatibility E q) {a : ι → base_field} (k : ∀ i, a i ∈ E) : eval a q ∈ E := by
  rw [eval_eq]; exact sum_mem fun m _ => mul_mem (h m) (prod_mem fun i _ => pow_mem (k i) _)
theorem total_degree_product_le {u : ι → MvPolynomial κ base_field} {δ : ℕ} (h : ∀ i, (u i).totalDegree ≤ δ) (c : base_field) (m : ι →₀ ℕ) :
    (C c * ∏ i ∈ m.support, u i ^ m i).totalDegree ≤ (∑ i ∈ m.support, m i) * δ := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finset.sum_mul]
  exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h i)))
theorem total_degree_bind_le_mul {u : ι → MvPolynomial κ base_field} {δ : ℕ} (h : ∀ i, (u i).totalDegree ≤ δ) (q : MvPolynomial ι base_field) :
    (bind₁ u q).totalDegree ≤ q.totalDegree * δ := by
  rw [bind₁, aeval_def, eval₂_eq]
  exact totalDegree_finsetSum_le fun m hm => (total_degree_product_le h _ m).trans (Nat.mul_le_mul_right _ (le_totalDegree hm))
theorem exists_common_denominator (u : ι → MvPolynomial κ base_field) (w : MvPolynomial κ base_field) (q : MvPolynomial ι base_field) {t δ : ℕ}
    (hq : q.totalDegree ≤ t) (hu : ∀ i, (u i).totalDegree ≤ δ) (hw : w.totalDegree ≤ δ) : ∃ p : MvPolynomial κ base_field,
    p.totalDegree ≤ t * δ ∧ (∀ E, LocalAutomorphismCompatibility E q → (∀ i, LocalAutomorphismCompatibility E (u i)) → LocalAutomorphismCompatibility E w → LocalAutomorphismCompatibility E p) ∧ ∀ (Ω : Type) [Field Ω] [Algebra base_field Ω]
      (y : κ → Ω), aeval y w ≠ 0 → aeval y p = aeval y w ^ t * aeval (fun i => aeval y (u i) / aeval y w) q := by
  have h : ∀ m ∈ q.support, ∑ i ∈ m.support, m i ≤ t := fun m hm => (le_totalDegree hm).trans hq
  refine ⟨∑ m ∈ q.support, C (q.coeff m) * (∏ i ∈ m.support, u i ^ m i) * w ^ (t - ∑ i ∈ m.support, m i),
    totalDegree_finsetSum_le fun m hm => (totalDegree_mul _ _).trans ((add_le_add (total_degree_product_le hu _ m)
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hw))).trans_eq ?_), fun E a b c => sum_mem (S := polynomial_subring_over_intermediate_field E κ)
      fun m _ => mul_mem (mul_mem (constant_mem_interfield_polynomials (a m)) (prod_mem fun i _ => pow_mem (b i) _)) (pow_mem c _), fun Ω _ _ y hy => ?_⟩
  · rw [← add_mul, Nat.add_sub_cancel' (h m hm)]
  · rw [aeval_def (p := q), eval₂_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (h m hm)
    simp only [map_mul, map_prod, map_pow, aeval_C, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
      Nat.add_sub_cancel_left, pow_add]
    field_simp
def is_homogeneous_det_1 (Φ : E291425.DifferentialLieComparison base_field N) (i : Fin (N + 1)) : scaled_corrections_mem_valuation_subring N := bind₁ (rational_matrix_bound_base X) (Φ.F i)
theorem eval_scaled_correction (Φ : E291425.DifferentialLieComparison base_field N) (i) (a : Fin N → Ω) : aeval a (is_homogeneous_det_1 Φ i) = Φ.cont_diff_at_complex_linear_apply (rational_matrix_bound_base a) i := by
  rw [is_homogeneous_det_1, aeval_bind₁, show (fun i => aeval a (rational_matrix_bound_base (X : Fin N → scaled_corrections_mem_valuation_subring N) i)) = rational_matrix_bound_base a from
    funext fun i => by cases i using Fin.cases <;> simp [rational_matrix_bound_base]]
  rfl
theorem specialized_total_degree_le (Φ : E291425.DifferentialLieComparison base_field N) (i) : (is_homogeneous_det_1 Φ i).totalDegree ≤ Φ.d :=
  (total_degree_bind_le_mul (δ := 1) (fun i => by cases i using Fin.cases <;> simp [rational_matrix_bound_base]) _).trans (by simpa using (Φ.hom i).totalDegree_le)
theorem local_automorphism_compatibility_det {Φ : E291425.DifferentialLieComparison base_field N} (h : ∀ i, LocalAutomorphismCompatibility E (Φ.F i)) (i) : LocalAutomorphismCompatibility E (is_homogeneous_det_1 Φ i) := local_compatibility_bind (h i) fun i => by
  cases i using Fin.cases
  exacts [one_mem (polynomial_subring_over_intermediate_field E _), variable_in_intermediate_field _]
theorem automorphism_compatibility_criterion (Φ : E291425.DifferentialLieComparison base_field N) (q : scaled_corrections_mem_valuation_subring N) {t : ℕ} (hq : q.totalDegree ≤ t) : ∃ p : scaled_corrections_mem_valuation_subring N, p.totalDegree ≤ t * Φ.d ∧
    (∀ E, LocalAutomorphismCompatibility E q → (∀ i, LocalAutomorphismCompatibility E (Φ.F i)) → LocalAutomorphismCompatibility E p) ∧ ∀ (Ω : Type) [Field Ω] [Algebra base_field Ω] (y : Fin N → Ω), den Φ y ≠ 0 →
      aeval y p = den Φ y ^ t * aeval (arithmeticAction_1 Φ y) q := by
  obtain ⟨p, a, b, c⟩ := exists_common_denominator (fun l => is_homogeneous_det_1 Φ l.succ) (is_homogeneous_det_1 Φ 0) q hq (fun _ => specialized_total_degree_le _ _) (specialized_total_degree_le _ _)
  simp only [eval_scaled_correction] at c
  exact ⟨p, a, fun E h k => b E h (fun _ => local_automorphism_compatibility_det k _) (local_automorphism_compatibility_det k _), c⟩
theorem total_degree_rename_mul_le {d : ℕ} {A B : scaled_corrections_mem_valuation_subring N} (a : A.totalDegree ≤ d) (b : B.totalDegree ≤ d) (e e' : Fin N → ι) :
    (rename e A * rename e' B).totalDegree ≤ 2 * d :=
  (totalDegree_mul _ _).trans (by have := totalDegree_rename_le e A; have := totalDegree_rename_le e' B; omega)
theorem differential_comparison_of_equal_degree {Φ Φ' : E291425.DifferentialLieComparison base_field N} (h : Φ'.d = Φ.d) (q : BinaryPolynomial_1 N) : ∃ p : BinaryPolynomial_1 N, p.totalDegree ≤ q.totalDegree * (2 * Φ.d) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra base_field Ω] (x y : Fin N → Ω), den Φ x ≠ 0 → den Φ' y ≠ 0 →
      (aeval (Sum.elim x y) p = 0 ↔ aeval (Sum.elim (arithmeticAction_1 Φ x) (arithmeticAction_1 Φ' y)) q = 0) := by
  have d := fun i j => total_degree_rename_mul_le (specialized_total_degree_le Φ i) ((specialized_total_degree_le Φ' j).trans h.le) Sum.inl Sum.inr
  obtain ⟨p, a, -, c⟩ := exists_common_denominator (Sum.elim (fun l => rename Sum.inl (is_homogeneous_det_1 Φ l.succ) * rename Sum.inr (is_homogeneous_det_1 Φ' 0))
    fun l => rename Sum.inl (is_homogeneous_det_1 Φ 0) * rename Sum.inr (is_homogeneous_det_1 Φ' l.succ)) _ q le_rfl (by rintro (l | l) <;> exact d _ _) (d 0 0)
  refine ⟨p, a, fun Ω _ _ x y hx hy => ?_⟩
  have e : ∀ i j, aeval (Sum.elim x y) (rename Sum.inl (is_homogeneous_det_1 Φ i) * rename Sum.inr (is_homogeneous_det_1 Φ' j) : BinaryPolynomial_1 N) =
      Φ.cont_diff_at_complex_linear_apply (rational_matrix_bound_base x) i * Φ'.cont_diff_at_complex_linear_apply (rational_matrix_bound_base y) j := fun i j => by simp [aeval_rename, eval_scaled_correction]
  have h0 := (e 0 0).trans_ne (mul_ne_zero hx hy)
  rw [c Ω _ h0, mul_eq_zero, or_iff_right (pow_ne_zero _ h0)]
  refine Eq.congr_left (congrArg (aeval · q) (funext ?_))
  rintro (l | l)
  · rw [Sum.elim_inl, e, e]; exact mul_div_mul_right _ _ hy
  · rw [Sum.elim_inr, e, e]; exact mul_div_mul_left _ _ hx
theorem arithmetic_action_composition {Φ : E291425.DifferentialLieComparison base_field N} (g : E291425.DifferentialLieComparison base_field N) {a : Fin N → Ω} (h : den Φ a ≠ 0) :
    den (Φ.differential_lie_comparison g) a = den Φ a ^ g.d * den g (arithmeticAction_1 Φ a) ∧ arithmeticAction_1 (Φ.differential_lie_comparison g) a = arithmeticAction_1 g (arithmeticAction_1 Φ a) := by
  have e : Φ.cont_diff_at_complex_linear_apply (rational_matrix_bound_base a) = den Φ a • rational_matrix_bound_base (arithmeticAction_1 Φ a) := funext fun i => by
    cases i using Fin.cases
    · exact (mul_one _).symm
    · exact (mul_div_cancel₀ _ h).symm
  have k : ∀ i, (Φ.differential_lie_comparison g).cont_diff_at_complex_linear_apply (rational_matrix_bound_base a) i = den Φ a ^ g.d * g.cont_diff_at_complex_linear_apply (rational_matrix_bound_base (arithmeticAction_1 Φ a)) i := fun i =>
    (Φ.aeval_pull _ _).trans (by rw [e]; exact congrFun (g.eval_homogeneous_smul _ _) i)
  exact ⟨k 0, funext fun l => by rw [arithmeticAction_1, den, k, k]; exact mul_div_mul_left _ _ (pow_ne_zero _ h)⟩
variable {f : ℕ → E291425.DifferentialLieComparison base_field N} {j n : ℕ}
def valuation_le_aeval_pow (f : ℕ → E291425.DifferentialLieComparison base_field N) (j n : ℕ) : E291425.DifferentialLieComparison base_field N := Nat.rec (.tendsto_of_flat_valuation_transfer _ _) (fun n Φ => Φ.differential_lie_comparison (f (j + n))) n
theorem iterate_shift_add (a : Fin N → Ω) (i n : ℕ) : mem_of_iterate_smul_relation f j a (i + n) = mem_of_iterate_smul_relation f (j + i) (mem_of_iterate_smul_relation f j a i) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg₂ arithmeticAction_1 (congrArg f (add_assoc j i n).symm) ih
theorem AffineRelationSystem.le {a : Fin N → Ω} (h : AffineRelationSystem f j n a) {i : ℕ} (k : i ≤ n) : AffineRelationSystem f j i a := fun t ht => h t (ht.trans_le k)
theorem AffineRelationSystem.shift {a : Fin N → Ω} (h : AffineRelationSystem f j n a) {i t : ℕ} (k : i + t ≤ n) : AffineRelationSystem f (j + i) t (mem_of_iterate_smul_relation f j a i) := fun s hs => by
  rw [← iterate_shift_add, add_assoc]; exact h _ (by omega)
theorem AffineRelationSystem.valuation_le_aeval_pow {a : Fin N → Ω} (h : AffineRelationSystem f j n a) : den (valuation_le_aeval_pow f j n) a ≠ 0 ∧ arithmeticAction_1 (valuation_le_aeval_pow f j n) a = mem_of_iterate_smul_relation f j a n := by
  induction n with
  | zero => simp [K.valuation_le_aeval_pow, den, arithmeticAction_1, mem_of_iterate_smul_relation, E291425.DifferentialLieComparison.tendsto_of_flat_valuation_transfer, E291425.DifferentialLieComparison.cont_diff_at_complex_linear_apply, rational_matrix_bound_base, funext_iff]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (h.le n.le_succ)
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := arithmetic_action_composition (f (j + n)) h1
    rw [h2] at shifted_commutator_sandwich_eq_zero mul_106
    exact ⟨shifted_commutator_sandwich_eq_zero.trans_ne (mul_ne_zero (pow_ne_zero _ h1) (h n n.lt_succ_self)), mul_106⟩
def scaled_product_le (f : ℕ → E291425.DifferentialLieComparison base_field N) (j n : ℕ) : scaled_corrections_mem_valuation_subring N := ∏ i ∈ Finset.range n, is_homogeneous_det_1 (valuation_le_aeval_pow f j (i + 1)) 0
theorem affine_relations_iff_aeval_ne_zero {a : Fin N → Ω} : AffineRelationSystem f j n a ↔ aeval a (scaled_product_le f j n) ≠ 0 := by
  simp only [scaled_product_le, map_prod, Finset.prod_ne_zero_iff, Finset.mem_range, eval_scaled_correction]
  refine ⟨fun h i hi => (h.le hi).valuation_le_aeval_pow.1, fun h i => ?_⟩
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := AffineRelationSystem.valuation_le_aeval_pow (n := i) fun t ht => ih t ht (ht.trans hi)
    have := (arithmetic_action_composition (f (j + i)) h1).1.symm.trans_ne (h i hi)
    rw [h2] at this
    exact right_ne_zero_of_mul this
theorem local_automorphism_compatibility_iterate (h : ∀ i < n, ∀ l, LocalAutomorphismCompatibility E ((f (j + i)).F l)) : ∀ l, LocalAutomorphismCompatibility E ((valuation_le_aeval_pow f j n).F l) := by
  induction n with
  | zero => exact variable_in_intermediate_field
  | succ n ih => exact fun l => local_compatibility_bind (h n n.lt_succ_self l) (ih fun i hi => h i (by omega))
theorem scaled_product_compatible (h : ∀ i < n, ∀ l, LocalAutomorphismCompatibility E ((f (j + i)).F l)) : LocalAutomorphismCompatibility E (scaled_product_le f j n) := prod_mem (S := polynomial_subring_over_intermediate_field E _) fun i hi =>
  local_automorphism_compatibility_det (local_automorphism_compatibility_iterate fun t ht => h t (by have := Finset.mem_range.1 hi; omega)) 0
theorem valuation_transform_scaled_power {f' : ℕ → E291425.DifferentialLieComparison base_field N} (h : ∀ i < n, (f' (j + i)).d = (f (j + i)).d) : (valuation_le_aeval_pow f' j n).d = (valuation_le_aeval_pow f j n).d := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg₂ (· * ·) (ih fun i hi => h i (by omega)) (h n n.lt_succ_self)
structure HeightGrowthBounds (f : ℕ → E291425.DifferentialLieComparison base_field N) (L W : ℕ) (U : ℝ) : Prop where
  two : 2 ≤ W
  one : 1 ≤ U
  nn : ∀ a : Fin N → base_field, 0 ≤ computable_triple_fst a
  deg : ∀ j < L, W ≤ (f j).d ∧ (f j).d ≤ W ^ 2
  cr : ∀ j < L, ∀ a, den (f j) a ≠ 0 → W * computable_triple_fst a ≤ computable_triple_fst (arithmeticAction_1 (f j) a) + U
namespace HeightGrowthBounds
variable {L W : ℕ} {U : ℝ} (s : HeightGrowthBounds f L W U) {a : Fin N → base_field}
include s
theorem degree_between_power_bounds (h : j + n ≤ L) : W ^ n ≤ (valuation_le_aeval_pow f j n).d ∧ (valuation_le_aeval_pow f j n).d ≤ W ^ (2 * n) := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    obtain ⟨c, d⟩ := s.deg (j + n) (by omega)
    exact ⟨Nat.mul_le_mul a c, (Nat.mul_le_mul b d).trans_eq (by ring)⟩
theorem total_degree_scaled_product_le (h : j + n ≤ L) : (scaled_product_le f j n).totalDegree ≤ W ^ (3 * n) := by
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ (W ^ (2 * n)) fun i hi => ?_).trans ?_)
  · have := Finset.mem_range.1 hi
    exact (specialized_total_degree_le _ _).trans ((s.degree_between_power_bounds (by omega)).2.trans (Nat.pow_le_pow_right (by have := s.two; omega) (by omega)))
  · rw [Finset.card_range, smul_eq_mul, show 3 * n = n + 2 * n by ring, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self s.two).le
theorem exi_145 (t : ℕ) {V : ℝ} (h : j + (n + t) ≤ L) (k : AffineRelationSystem f j (n + t) a) (e : computable_triple_fst (mem_of_iterate_smul_relation f j a (n + t)) ≤ W ^ t * V + U) :
    computable_triple_fst (mem_of_iterate_smul_relation f j a n) ≤ V + U := by
  induction t with
  | zero => simpa using e
  | succ t ih =>
    have w : (2 : ℝ) ≤ W := by exact_mod_cast s.two
    refine ih (by omega) (k.le (by omega)) (le_of_mul_le_mul_left ((s.cr _ (by omega) _ (k (n + t) (by omega))).trans
      ((add_le_add e le_rfl).trans ?_)) (by linarith))
    rw [pow_succ]; nlinarith [s.one]
theorem dynamical_setting_of_local_bounds {V : ℝ} (v : 0 ≤ V) (h : j + n ≤ L) (k : AffineRelationSystem f j n a) (e : computable_triple_fst (mem_of_iterate_smul_relation f j a n) ≤ V + U) {i : ℕ} (hi : i ≤ n) :
    computable_triple_fst (mem_of_iterate_smul_relation f j a i) ≤ V + U := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact s.exi_145 t h k (e.trans (add_le_add (le_mul_of_one_le_left v
    (one_le_pow₀ (by exact_mod_cast one_le_two.trans s.two))) le_rfl))
theorem cont_diff_at_smul_fderiv_apply (h : j + n ≤ L) (k : AffineRelationSystem f j n a) (e : computable_triple_fst (mem_of_iterate_smul_relation f j a n) ≤ U + U) : WeightedIrreducibilityBounds (valuation_le_aeval_pow f j n) (U + U) a :=
  ⟨k.valuation_le_aeval_pow.1, s.dynamical_setting_of_local_bounds (zero_le_one.trans s.one) h k e n.zero_le, k.valuation_le_aeval_pow.2 ▸ e⟩
theorem coordinate_field_condition_matrix (h : j + n ≤ L) (k : AffineRelationSystem f j n a) : IsTerm (valuation_le_aeval_pow f j n) U a :=
  ⟨k.valuation_le_aeval_pow.1, k.valuation_le_aeval_pow.2 ▸ s.dynamical_setting_of_local_bounds (s.nn _) h k (by linarith [s.one]) n.zero_le⟩
end HeightGrowthBounds

end AlgebraicCoordinates_1.K
