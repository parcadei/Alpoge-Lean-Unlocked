import P.SquareCornerBounds_M28939
import P.NaturalScalarFamilyCondition_M31695
import P.AdjugateEntryMem_M64233
import P.ExistsSymplecticActionWithShift_M15912
import P.AevalPderivPolynomialAeval_M95799

set_option autoImplicit false

noncomputable section
namespace differentiable_function_integral_estimate.P
open SiegelGeometry is_admissible_matrix Matrix Complex MvPolynomial
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E exists_ring_maps_with_nilpotent_images Le)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 ht definable_coordinate_bounds complex_vector_height integral_differential_tensor_lattice)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def transfer_derivation_bounds (x : ℂ) : ℝ := complex_vector_height ![x, 1]
def ideal_tuple_condition {ι : Type} (x : ι → ℂ) (d : ℕ) : Prop := ∃ (k : Equ_100) (_ : NumberField k), Module.finrank ℚ k ≤ d ∧ ∀ i, x i ∈ k
def finite_feature_condition {ι : Type} (x : ι → ℂ) (t : ℝ) : Prop := ∀ i, transfer_derivation_bounds (x i) ≤ t

section
variable {ι κ : Type} {x : ι → ℂ} {y : κ → ℂ} {d e : ℕ} {t : ℝ}

theorem ideal_tuple_condition.reindex_bounded_family (h : ideal_tuple_condition x d) (he : d ≤ e) (hy : ∀ k : Equ_100, (∀ i, x i ∈ k) → ∀ j, y j ∈ k) : ideal_tuple_condition y e :=
  let ⟨k, n, a, b⟩ := h
  ⟨k, n, a.trans he, hy k b⟩

theorem ideal_tuple_condition.elim (h : ideal_tuple_condition x d) (h' : ideal_tuple_condition y e) : ideal_tuple_condition (Sum.elim x y) (d * e) := by
  obtain ⟨k, _, a, b⟩ := h
  obtain ⟨k', _, a', b'⟩ := h'
  refine ⟨k ⊔ k', NumberField.of_module_finite ℚ _, (IntermediateField.finrank_sup_le k k').trans
    (Nat.mul_le_mul a a'), ?_⟩
  rintro (i | i)
  exacts [le_sup_left (b := k') (b i), le_sup_right (a := k) (b' i)]

theorem ideal_tuple_condition.map (h : ideal_tuple_condition x d) (σ : ℂ ≃+* ℂ) : ideal_tuple_condition (fun i => σ (x i)) d := by
  obtain ⟨k, _, a, b⟩ := h
  let f := k.equivMap (σ : ℂ →+* ℂ).toRatAlgHom
  have := f.toLinearEquiv.finiteDimensional
  exact ⟨k.map (σ : ℂ →+* ℂ).toRatAlgHom, NumberField.of_module_finite ℚ _, f.toLinearEquiv.finrank_eq.symm.trans_le a,
    fun i => ⟨x i, b i, rfl⟩⟩

theorem ideal_tuple_condition.hypersurface_bound_of_jacobian (h : ideal_tuple_condition x d) (i : ι) : x i ∈ F.Alg_100 :=
  let ⟨k, _, _, b⟩ := h
  mem_algebraic_numbers_iff_1.2 ((Algebra.IsAlgebraic.isAlgebraic (⟨x i, b i⟩ : k)).algHom k.val)

variable (h0 : integral_differential_tensor_lattice)
include h0
theorem block_entry_formulas (k : Equ_100) [NumberField k] (x : k) : transfer_derivation_bounds x = Height.logHeight₁ x / Module.finrank ℚ k :=
  ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun c => by simpa using congrFun c 1,
    fun i => by fin_cases i <;> simp, by
      rw [div_mul_cancel₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne', Height.logHeight₁_eq_logHeight]⟩).1

theorem derivation_bound_aut_invariant (σ : ℂ ≃+* ℂ) (x : ℂ) : transfer_derivation_bounds (σ x) = transfer_derivation_bounds x := by
  rw [transfer_derivation_bounds, transfer_derivation_bounds, ← (h0.1 _ ![x, 1]).2.2.1 σ]
  congr 1
  funext i
  fin_cases i <;> simp

theorem conjugate_integral_order_spec [Fintype ι] (h : ConjugateIntegralOrder x d t) : ideal_tuple_condition x d ∧ finite_feature_condition x t ∧ 0 ≤ t := by
  obtain ⟨k, _, z, a, b, c⟩ := h
  have n : ∀ i ∈ Finset.univ, 0 ≤ Height.logHeight₁ (z i) := fun _ _ => Height.zero_le_logHeight₁ _
  refine ⟨⟨k, inferInstance, a, fun i => b i ▸ (z i).2⟩, fun i => le_trans ?_ c,
    (div_nonneg (Finset.sum_nonneg n) (Nat.cast_nonneg _)).trans c⟩
  rw [← b, block_entry_formulas h0]
  exact div_le_div_of_nonneg_right (Finset.single_le_sum n (Finset.mem_univ i)) (Nat.cast_nonneg _)

theorem conjugate_order_sum_bound [Fintype ι] (h : ideal_tuple_condition x d) : ConjugateIntegralOrder x d (∑ i, transfer_derivation_bounds (x i)) := by
  obtain ⟨k, _, a, b⟩ := h
  refine ⟨k, inferInstance, fun i => ⟨x i, b i⟩, a, fun _ => rfl, le_of_eq ?_⟩
  rw [ht, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => (block_entry_formulas h0 k ⟨x i, b i⟩).symm

theorem conjugate_order_of_bounded_features [Fintype ι] (h : ideal_tuple_condition x d) (h' : finite_feature_condition x t) (t0 : 0 ≤ t) {U : ℕ} (hU : Fintype.card ι ≤ U) : ConjugateIntegralOrder x d (U * t) := by
  obtain ⟨k, n, z, a, b, c⟩ := conjugate_order_sum_bound h0 h
  refine ⟨k, n, z, a, b, c.trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h' i).trans ?_)⟩
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hU) t0

theorem finite_feature_double (h : ideal_tuple_condition x d) (h' : finite_feature_condition x t) : finite_feature_condition (definable_coordinate_bounds x) (2 * t) := fun i => by
  obtain ⟨k, _, -, b⟩ := h
  have a := Height.logHeight₁_mul_le (⟨_, b i.1⟩ : k) (⟨_, b i.2⟩ : k)⁻¹
  rw [Height.logHeight₁_inv] at a
  have c := div_le_div_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k))
  rw [add_div, ← block_entry_formulas h0, ← block_entry_formulas h0, ← block_entry_formulas h0] at c
  have e : transfer_derivation_bounds (x i.1 * (x i.2)⁻¹) ≤ transfer_derivation_bounds (x i.1) + transfer_derivation_bounds (x i.2) := c
  rw [definable_coordinate_bounds, div_eq_mul_inv]
  linarith [h' i.1, h' i.2]

theorem coordinate_derivative_of_simple_root {n : ℕ} (hn : 0 < n) : ideal_tuple_condition (fun _ : Unit => ex (1 / n)) n ∧ transfer_derivation_bounds (ex (1 / n)) = 0 := by
  have h : ex (1 / n) ^ n = 1 := by
    have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [ex, ← exp_nat_mul]
    exact Eq.trans (congrArg exp (by field_simp)) exp_two_pi_mul_I
  generalize ex (1 / n) = z at h
  have r : Polynomial.aeval z (Polynomial.X ^ n - Polynomial.C (1 : ℚ)) = 0 := by simp [h]
  have i : IsIntegral ℚ z := ⟨_, Polynomial.monic_X_pow_sub_C 1 hn.ne', r⟩
  have := IntermediateField.adjoin.finiteDimensional i
  have exists_extension_matrix_data : NumberField (IntermediateField.adjoin ℚ {z}) := NumberField.of_module_finite ℚ _
  have m := IntermediateField.mem_adjoin_simple_self ℚ z
  refine ⟨⟨_, exists_extension_matrix_data, ?_, fun _ => m⟩, ?_⟩
  · rw [IntermediateField.adjoin.finrank i]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z r) (Polynomial.X_pow_sub_C_ne_zero hn 1)).trans_eq
      Polynomial.natDegree_X_pow_sub_C
  · have a := Height.logHeight₁_pow (⟨z, m⟩ : IntermediateField.adjoin ℚ {z}) n
    rw [show (⟨z, m⟩ : IntermediateField.adjoin ℚ {z}) ^ n = 1 from Subtype.ext (by simpa using h),
      Height.logHeight₁_one] at a
    rw [show transfer_derivation_bounds z = _ from block_entry_formulas h0 _ ⟨z, m⟩, (mul_eq_zero.1 a.symm).resolve_left (by positivity), zero_div]
end

theorem coordinate_estimate_eq {κ : Type} {x y : κ → ℂ} (h : HomogeneousEliminationData x y) : definable_coordinate_bounds y = definable_coordinate_bounds x := by
  obtain ⟨s, s0, rfl⟩ := h
  exact funext fun _ => mul_div_mul_left _ _ s0

theorem projective_ratio_map {A κ : Type} {θ : A → κ → ℂ} {p : A} {c : κ} (h : θ p c ≠ 0) : HomogeneousEliminationData (θ p) (F.exists_intermediate_field_with_indep_generators θ c p) :=
  ⟨_, inv_ne_zero h, funext fun _ => div_eq_inv_mul _ _⟩

theorem homogeneous_eval_zero_iff {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) {x y : κ → ℂ} (e : HomogeneousEliminationData x y) :
    eval y P = 0 ↔ eval x P = 0 :=
  vanishes_iff_of_homogeneous_elimination (θ := id) (K := Set.univ) ⟨k, P, h, fun _ => trivial, rfl⟩ e

theorem polynomial_over_rename {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (f : σ → τ) : Over K (rename f P) :=
  let ⟨Q, e⟩ := spec_stalk_over_iff.1 h
  spec_stalk_over_iff.2 ⟨rename f Q, by rw [map_rename, e]⟩

theorem over_variable_sub_constant {σ : Type} {K : Subfield ℂ} (i : σ) {c : ℂ} (h : c ∈ K) : Over K (X i - C c) :=
  spec_stalk_over_iff.2 ⟨X i - C ⟨c, h⟩, by simp⟩

theorem eval_map_int_eq_aeval {σ : Type} (x : σ → ℂ) (f : MvPolynomial σ ℤ) : eval x (map (Int.castRingHom ℂ) f) = aeval x f := by
  rw [eval_map, aeval_def, algebraMap_int_eq]

section
variable {μ κ : Type}
abbrev wt (μ κ : Type) : μ ⊕ κ → ℕ := Sum.elim (fun _ => 0) fun _ => 1
def sum_mul_map_sub_sum (a : μ → ℂ) : MvPolynomial (μ ⊕ κ) ℂ →ₐ[ℂ] MvPolynomial κ ℂ := bind₁ (Sum.elim (fun i => C (a i)) X)

theorem eval_partial_substitution (a : μ → ℂ) (y : κ → ℂ) (P : MvPolynomial (μ ⊕ κ) ℂ) : eval y (sum_mul_map_sub_sum a P) = eval (Sum.elim a y) P := by
  rw [sum_mul_map_sub_sum, eval_bind_2]
  congr 2
  funext i
  rcases i with i | i <;> simp

theorem homogeneous_sum_mul_sub (a : μ → ℂ) {P : MvPolynomial (μ ⊕ κ) ℤ} {k : ℕ} (h : P.IsWeightedHomogeneous (wt μ κ) k) :
    (sum_mul_map_sub_sum a (map (Int.castRingHom ℂ) P)).IsHomogeneous k := by
  rw [P.as_sum, map_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  rw [map_monomial, sum_mul_map_sub_sum, bind₁_monomial, ← h (mem_support_iff.1 hm), Finsupp.weight_apply]
  refine (IsHomogeneous.prod _ _ _ fun i _ => ?_).C_mul _
  show IsHomogeneous _ (m i * wt μ κ i)
  rw [mul_comm]
  refine IsHomogeneous.pow ?_ _
  rcases i with i | i
  exacts [isHomogeneous_C _ _, isHomogeneous_X _ _]

theorem weighted_homogeneous_eval_proportional (a : μ → ℂ) {P : MvPolynomial (μ ⊕ κ) ℤ} {k : ℕ} (h : P.IsWeightedHomogeneous (wt μ κ) k) {x y : κ → ℂ}
    (e : HomogeneousEliminationData x y) : aeval (Sum.elim a y) P = 0 ↔ aeval (Sum.elim a x) P = 0 := by
  rw [← eval_map_int_eq_aeval, ← eval_map_int_eq_aeval, ← eval_partial_substitution, ← eval_partial_substitution, homogeneous_eval_zero_iff (homogeneous_sum_mul_sub a h) e]

variable [Fintype μ] [Fintype κ]
theorem finsupp_weight_bound {P : MvPolynomial (μ ⊕ κ) ℤ} {b : ℕ} {B : ℝ} (h : scalar_extension_condition_1.ClosedProjectiveEmbedding P b B) {m : μ ⊕ κ →₀ ℕ} (hm : P.coeff m ≠ 0) :
    Finsupp.weight (wt μ κ) m ≤ b := by
  refine le_trans ?_ ((le_totalDegree (mem_support_iff.2 hm)).trans (scalar_extension_condition_1.level_subgroup.analytic_composition_bound _ P b B h).1)
  rw [Finsupp.weight_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases i with i | i <;> simp

theorem filtration_family_bound {A : Type} (X : Set A) (θ : A → κ → ℂ) {R R' : ℕ} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)} (h : FiniteMatrixPresentation R 𝒢)
    (hR : R ≤ R') {a : μ → ℂ} {K : Subfield ℂ} (ha : ∀ i, a i ∈ K) : PolynomialMatrix_4.is_relative_polynomial_zero_locus X θ K R' (EquivariantFiltrationFamily X θ 𝒢 a) := by
  refine ⟨(fun P => sum_mul_map_sub_sum a (map (Int.castRingHom ℂ) P)) '' 𝒢, ?_, by simp only [EquivariantFiltrationFamily, Set.forall_mem_image, eval_partial_substitution, eval_map_int_eq_aeval]⟩
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨p, k, hk⟩ := h P hP
  refine ⟨?_, over_bind (fun m => by rw [coeff_map]; exact intCast_mem K _) _ ?_⟩
  · by_cases z : P = 0
    · exact ⟨0, Nat.zero_le _, by simp only [z, map_zero]; exact isHomogeneous_zero _ _ _⟩
    · obtain ⟨m, hm⟩ := ne_zero_iff.1 z
      exact ⟨k, ((hk hm).symm.trans_le (finsupp_weight_bound p hm)).trans hR, homogeneous_sum_mul_sub a hk⟩
  · rintro (i | i)
    exacts [constant_over_subfield (ha i), variable_over_subfield K i]

theorem polynomial_embedding_bound (p2 : scalar_extension_condition_1.BinaryPolynomial_1) {f : MvPolynomial (μ ⊕ κ) ℤ} {b : ℕ} (h : scalar_extension_condition_1.ClosedProjectiveEmbedding f b (2 ^ b)) (c : κ) :
    ∃ P : MvPolynomial (μ ⊕ κ) ℤ, scalar_extension_condition_1.ClosedProjectiveEmbedding P (b + b) (((b + 1) * ((b + 1) ^ Fintype.card (μ ⊕ κ) * 2 ^ b) : ℕ) : ℝ) ∧
      P.IsWeightedHomogeneous (wt μ κ) b ∧
      ∀ (a : μ → ℂ) (y : κ → ℂ), y c = 1 → aeval (Sum.elim a y) P = aeval (Sum.elim a y) f := by
  classical
  obtain ⟨h1, h2⟩ := scalar_extension_condition_1.level_subgroup.analytic_composition_bound _ f b _ h
  refine ⟨∑ k ∈ Finset.range (b + 1), X (.inr c) ^ (b - k) * weightedHomogeneousComponent (wt μ κ) k f, ?_,
    IsWeightedHomogeneous.sum _ _ _ fun k hk => ?_, fun a y hy => ?_⟩
  · refine (scalar_extension_condition_1.ClosedProjectiveEmbedding.pol_100 _ fun k _ => (((scalar_extension_condition_1.ClosedProjectiveEmbedding.X _).pow (b - k)).mul (p2 _ _ b (2 ^ b) (le_trans
      (totalDegree_le_of_support_subset fun m hm => ?_) h1) fun m => ?_)).mono (by omega)
      (by rw [one_pow, one_mul])).mono le_rfl (by simp)
    · rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hm
      exact mem_support_iff.2 fun z => hm (by simp [z])
    · rw [coeff_weightedHomogeneousComponent]
      split_ifs
      exacts [h2 m, by simp]
  · have := ((isWeightedHomogeneous_X ℤ (wt μ κ) (.inr c)).pow (b - k)).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := wt μ κ) k f)
    rwa [show wt μ κ (.inr c) = 1 from rfl, smul_eq_mul, mul_one, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))] at this
  · simp only [map_sum, map_mul, map_pow, aeval_X, Sum.elim_inr, hy, one_pow, one_mul]
    rw [← map_sum]
    congr 1
    ext m
    simp only [coeff_sum, coeff_weightedHomogeneousComponent, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with k
    · rfl
    · exact (by_contra fun z => k (Nat.lt_succ_of_le (finsupp_weight_bound h z)) : f.coeff m = 0).symm
end

theorem closed_embedding_of_bounds_le {σ : Type} {f : MvPolynomial σ ℤ} {b b' R : ℕ} (h : scalar_extension_condition_1.ClosedProjectiveEmbedding f b (2 ^ b')) (h1 : b ≤ R) (h2 : b' ≤ R) :
    scalar_extension_condition_1.ClosedProjectiveEmbedding f R (2 ^ R) := h.mono h1 (pow_le_pow_right₀ one_le_two h2)

theorem zero_free_polydisc_rename_2 {σ τ : Type} {f : MvPolynomial σ ℤ} {b : ℕ} {B : ℝ} (h : scalar_extension_condition_1.ClosedProjectiveEmbedding f b B) (k : σ → τ) :
    scalar_extension_condition_1.ClosedProjectiveEmbedding (rename k f) b B := fun t ρ h1 h2 => by
  rw [aeval_rename]
  exact h _ ρ h1 fun i => h2 _

theorem zero_free_polydisc_monomial_1 {σ : Type} (α : σ →₀ ℕ) : scalar_extension_condition_1.ClosedProjectiveEmbedding (monomial α 1) α.degree 1 := fun t ρ _ h2 => by
  rw [aeval_monomial, map_one, one_mul, one_mul, Finsupp.prod, norm_prod, Finsupp.degree_apply,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
    (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (h2 i) _)

theorem exists_exponential_counting_parameters {U : ℕ} (hU : ContainsSpecialLinear_1 U) {X x : ℝ} (hX : 2 ≤ X) (h : x ≤ 2 * (U * (U * (U * X) ^ U + 1))) : x ≤ X ^ E 1 U := by
  have u1 : (1 : ℝ) ≤ U := Nat.one_le_cast.2 (le_trans (by norm_num) hU)
  have x1 : 1 ≤ X := by linarith
  have a : (U : ℝ) ≤ X ^ U := (show (U : ℝ) ≤ 2 ^ U by exact_mod_cast Nat.lt_two_pow_self.le).trans
    (pow_le_pow_left₀ zero_le_two hX U)
  have b : 1 ≤ U * (U * X) ^ U := one_le_mul_of_one_le_of_one_le u1 (one_le_pow₀ (one_le_mul_of_one_le_of_one_le u1 x1))
  calc x ≤ 2 * (U * (2 * (U * (U * X) ^ U))) := h.trans (by gcongr; linarith)
    _ ≤ X * (X ^ U * (X * (X ^ U * (X ^ U * X) ^ U))) := by gcongr
    _ = X ^ ((U + 1) * (U + 2)) := by ring
    _ ≤ _ := pow_le_pow_right₀ x1 (PolynomialMatrix_4.valuation_comparison_of_relations hU ((Le.mul (Le.add (Le.measure_singleton_eq_zero le_rfl) Le.exists_exponential_counting_parameters)
        (Le.add (Le.measure_singleton_eq_zero le_rfl) Le.exists_exponential_counting_parameters) : Le 2 U _).mono))

end differentiable_function_integral_estimate.P
