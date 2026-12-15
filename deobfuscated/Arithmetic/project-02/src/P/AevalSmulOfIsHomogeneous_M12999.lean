module
public import P.ReducedPeriodMatrix_M26525
public import P.ExistsEmbeddingTensorRetraction_M91723
public import P.CoordinateDerivationX_M81607

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial PolynomialComposition_4 w_arith.V.PolynomialFieldExtensions

namespace ValuationRestriction_14
variable {t : ℕ}

private theorem aeval_smul_of_is_homogeneous {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

variable (t) in
def period_variable (a : Fin t) : (rational_function_field_over_rat t)ˣ :=
  Units.mk0 (algebraMap (MvPolynomial (Fin t) ℚ) (rational_function_field_over_rat t) (X a))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero a))

theorem parameter_map_variable (a : Fin t) :
    (period_variable t a : rational_function_field_over_rat t) = algebraMap (MvPolynomial (Fin t) ℚ) (rational_function_field_over_rat t) (X a) := rfl

variable (t) in
def symmetric_index_map : Fin (t + t + 1) → rational_function_field_over_rat t := exists_embedding_tensor_retraction (period_variable t)

variable (t) in
def rational_coordinate_family : Fin (t + t + 1) → MvPolynomial (Fin t) ℚ :=
  Fin.cons (∏ i, X i) (Fin.append (fun i => X i * ∏ j, X j) fun i => ∏ j ∈ Finset.univ.erase i, X j)

theorem eval_eq_prod_smul_embedding {L : Type} [Field L] [Algebra ℚ L] (w : Fin t → Lˣ) :
    (fun l => aeval (fun i => (w i : L)) (rational_coordinate_family t l)) = (∏ i, (w i : L)) • exists_embedding_tensor_retraction w := by
  refine ext_double_index ?_ (fun i => ?_) fun i => ?_
  · simp [rational_coordinate_family, map_prod]
  · rw [Pi.smul_apply, retraction_block_index, smul_eq_mul]
    simp [rational_coordinate_family, block_index_2, map_prod, mul_comm]
  · rw [Pi.smul_apply, retraction_double_index, smul_eq_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [rational_coordinate_family, double_index_embedding, Fin.cons_succ, Fin.append_right, map_prod, aeval_X]
    field_simp

theorem aeval_embedding_eq_zero {q : MvPolynomial (Fin (t + t + 1)) ℚ} {m : ℕ} (hq : q.IsHomogeneous m)
    (h : aeval (symmetric_index_map t) q = 0) {L : Type} [Field L] [Algebra ℚ L] (w : Fin t → Lˣ) :
    aeval (exists_embedding_tensor_retraction w) q = 0 := by
  have hM : aeval (rational_coordinate_family t) q = 0 := by
    refine (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin t) ℚ) (rational_function_field_over_rat t))).1 ?_
    have h1 := comp_aeval_apply (rational_coordinate_family t) (IsScalarTower.toAlgHom ℚ _ (rational_function_field_over_rat t)) q
    have h2 : ∀ p, IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin t) ℚ) (rational_function_field_over_rat t) p =
        aeval (fun i => (period_variable t i : rational_function_field_over_rat t)) p := fun p => by
      conv_lhs => rw [← aeval_X_left_apply p]
      exact comp_aeval_apply X _ p
    simp only [IsScalarTower.coe_toAlgHom'] at h1 h2
    rw [h1]
    simp only [h2]
    rw [eval_eq_prod_smul_embedding, aeval_smul_of_is_homogeneous hq, ← symmetric_index_map, h, mul_zero]
  have h3 := comp_aeval_apply (rational_coordinate_family t) (aeval fun i => (w i : L)) q
  rw [hM, map_zero, eval_eq_prod_smul_embedding, aeval_smul_of_is_homogeneous hq] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (w i).ne_zero))

private theorem algebra_map_mem_adjoin_of_generators (p : MvPolynomial (Fin t) ℚ) :
    algebraMap (MvPolynomial (Fin t) ℚ) (rational_function_field_over_rat t) p ∈
      IntermediateField.adjoin ℚ (Set.range (symmetric_index_map t)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨block_index_2 i, by simp [symmetric_index_map, parameter_map_variable]⟩)

variable (t) in
theorem cyclotomic_coordinate_criterion : (filtered_piece_le_homogeneous_image ℚ t).normalized_at 0 (symmetric_index_map t) := by
  refine ⟨(normalized_point_iff_equations (k := ℚ)).2 ⟨rfl, retraction_zero _, aeval_equations_eq_zero _⟩, ?_, ?_⟩
  · rw [eq_top_iff]
    intro z _
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin t) ℚ) z
    exact div_mem (algebra_map_mem_adjoin_of_generators p) (algebra_map_mem_adjoin_of_generators q)
  · intro L _ _ P q m hq h
    obtain ⟨u, _, hu⟩ := (point_retraction_base_change P).exists_nonzero_smul_of_common_image (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep P)
    rw [hu, aeval_smul_of_is_homogeneous hq, aeval_embedding_eq_zero hq h, mul_zero]

variable (t) in
def parameter_variable_1 (a : Fin t) : MvPolynomial (Fin (t + t + 1)) ℚ := X (block_index_2 a) + X (double_index_embedding a) - X 0 - X 0

theorem is_homogeneous_linear_form (a : Fin t) : (parameter_variable_1 t a).IsHomogeneous 1 :=
  (((isHomogeneous_X ℚ _).add (isHomogeneous_X ℚ _)).sub (isHomogeneous_X ℚ _)).sub (isHomogeneous_X ℚ _)

theorem unit_eq_one_of_forms_vanish {L : Type} [Field L] [Algebra ℚ L] {w : Fin t → Lˣ}
    (h : ∀ a, aeval (exists_embedding_tensor_retraction w) (parameter_variable_1 t a) = 0) (a : Fin t) : (w a : L) = 1 := by
  have key : ((w a : L) - 1) ^ 2 = (w a : L) * aeval (exists_embedding_tensor_retraction w) (parameter_variable_1 t a) := by
    simp only [parameter_variable_1, map_add, map_sub, aeval_X, retraction_block_index, retraction_double_index, retraction_zero]
    rw [mul_sub, mul_sub, mul_add, mul_inv_cancel₀ (w a).ne_zero]
    ring
  rw [h a, mul_zero] at key
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 key)

theorem binary_homogeneous_image_condition : (filtered_piece_le_homogeneous_image ℚ 2).faltings_coset_condition (rational_function_field_over_rat 2) (parameter_variable_1 2) := by
  intro L _ _ b x hx hσ
  obtain ⟨rfl, h0, he⟩ := (normalized_point_iff_equations (k := ℚ)).1 hx
  obtain ⟨w, rfl⟩ := exists_unit_coordinates he h0
  have hw := unit_eq_one_of_forms_vanish hσ
  have hbot : IntermediateField.adjoin ℚ (Set.range (exists_embedding_tensor_retraction w)) = ⊥ := by
    refine le_bot_iff.1 (IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨l, rfl⟩
    have hl : exists_embedding_tensor_retraction w l = 1 := by
      rcases double_block_index_cases l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [hw]
    rw [hl]
    exact one_mem _
  letI : Algebra ℚ (IntermediateField.adjoin ℚ (Set.range (exists_embedding_tensor_retraction w))) :=
    (IntermediateField.adjoin ℚ (Set.range (exists_embedding_tensor_retraction w))).algebra'
  have halg : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ (Set.range (exists_embedding_tensor_retraction w))) := by
    refine ⟨fun y => ?_⟩
    have hy : (y : L) ∈ (⊥ : IntermediateField ℚ L) := hbot ▸ y.2
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hy
    have polynomial_descent_of_dehomogenization : y = algebraMap ℚ _ q := Subtype.ext (by rw [← hq]; rfl)
    rw [polynomial_descent_of_dehomogenization]
    exact isAlgebraic_algebraMap q
  rw [trdeg_eq_zero_iff.2 halg, zero_add]
  have hind : AlgebraicIndependent ℚ (fun i : Fin 2 => (period_variable 2 i : rational_function_field_over_rat 2)) :=
    (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map'
      (f := IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) (rational_function_field_over_rat 2)) (IsFractionRing.injective _ _)
  simpa using hind.cardinalMk_le_trdeg

variable (t) in
def parameter_derivation (a : Fin t) : Derivation ℚ (rational_function_field_over_rat t) (rational_function_field_over_rat t) :=
  (period_variable t a : rational_function_field_over_rat t) • coordinate_derivation_basis t a

theorem period_variable_fixed (a : Fin t) : parameter_derivation t a (period_variable t a) = period_variable t a := by
  rw [parameter_derivation, Derivation.smul_apply, parameter_map_variable, coordinate_derivation_x, if_pos rfl, smul_eq_mul, mul_one]

theorem period_variable_inv_neg (a : Fin t) :
    parameter_derivation t a (period_variable t a : rational_function_field_over_rat t)⁻¹ = -(period_variable t a : rational_function_field_over_rat t)⁻¹ := by
  have h0 := (period_variable t a).ne_zero
  rw [Derivation.leibniz_inv, period_variable_fixed, smul_eq_mul]
  field_simp

theorem symmetric_coefficient_mem_rational_range (a a' : Fin t) :
    (filtered_piece_le_homogeneous_image ℚ t).value_1 a' 0 (symmetric_index_map t) (parameter_derivation t a) ∈ (algebraMap ℚ (rational_function_field_over_rat t)).range := by
  rw [symmetric_index_map, point_derivation_restrict, parameter_derivation, Derivation.smul_apply]
  simp only [parameter_map_variable, coordinate_derivation_x, smul_eq_mul]
  split_ifs with h
  · subst h
    exact ⟨1, by rw [map_one, mul_one, ← parameter_map_variable, inv_mul_cancel₀ (period_variable t a').ne_zero]⟩
  · exact ⟨0, by simp⟩

private theorem rational_differential_relation {K : Type} [Field K] [Algebra ℚ K] (O : ValuationSubring K)
    (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) (D : Derivation ℚ K K) (f : K) (c₀ c₁ c₂ : ℚ)
    (h : algebraMap ℚ K c₀ * f + algebraMap ℚ K c₁ * D f + algebraMap ℚ K c₂ * D (D f) = 1) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n D).foldr (fun D g => D g) f) := by
  by_contra eva_108
  push_neg at eva_108
  have h_loc_5629 : ∀ (c : ℚ) (g : K), O.valuation g < 1 → O.valuation (algebraMap ℚ K c * g) < 1 := fun c g hg => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO c))) hg
  have h0 := h_loc_5629 c₀ f (eva_108 0)
  have h1 := h_loc_5629 c₁ (D f) (eva_108 1)
  have h2 := h_loc_5629 c₂ (D (D f)) (eva_108 2)
  have hlt := O.valuation.map_add_lt (O.valuation.map_add_lt h0 h1) h2
  rw [h, map_one] at hlt
  exact lt_irrefl _ hlt

theorem projective_chain_estimate (O : ValuationSubring (rational_function_field_over_rat t)) (hO : ∀ c : ℚ, algebraMap ℚ (rational_function_field_over_rat t) c ∈ O)
    (a : Fin t) {b : Fin (t + t + 1)} (hb : b = 0 ∨ b = block_index_2 a ∨ b = double_index_embedding a) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n (parameter_derivation t a)).foldr (fun D g => D g)
      (aeval (fun l => symmetric_index_map t l / symmetric_index_map t b) (parameter_variable_1 t a))) := by
  set P := (period_variable t a : rational_function_field_over_rat t)
  have hP0 : P ≠ 0 := (period_variable t a).ne_zero
  have hP : parameter_derivation t a P = P := period_variable_fixed a
  have hQ : parameter_derivation t a P⁻¹ = -P⁻¹ := period_variable_inv_neg a
  have hf : aeval (fun l => symmetric_index_map t l / symmetric_index_map t b) (parameter_variable_1 t a) =
      P / symmetric_index_map t b + P⁻¹ / symmetric_index_map t b - 1 / symmetric_index_map t b - 1 / symmetric_index_map t b := by
    simp only [parameter_variable_1, map_add, map_sub, aeval_X, symmetric_index_map, retraction_block_index, retraction_double_index, retraction_zero]
    rfl
  rcases hb with rfl | rfl | rfl
  · have hf' : aeval (fun l => symmetric_index_map t l / symmetric_index_map t 0) (parameter_variable_1 t a) = P + P⁻¹ - 1 - 1 := by
      rw [hf, symmetric_index_map, retraction_zero, div_one, div_one, div_one]
    rw [hf']
    refine rational_differential_relation O hO _ _ (-1 / 2) 0 (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, hP, hQ, Derivation.map_one_eq_zero, map_div₀, map_one, map_zero,
      map_ofNat]
    ring
  · have hf' : aeval (fun l => symmetric_index_map t l / symmetric_index_map t (block_index_2 a)) (parameter_variable_1 t a) =
        1 + P⁻¹ * P⁻¹ - P⁻¹ - P⁻¹ := by
      rw [hf, symmetric_index_map, retraction_block_index, div_self hP0]
      simp only [div_eq_mul_inv, one_mul]
      rfl
    rw [hf']
    refine rational_differential_relation O hO _ _ 1 (3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hQ, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring
  · have hf' : aeval (fun l => symmetric_index_map t l / symmetric_index_map t (double_index_embedding a)) (parameter_variable_1 t a) =
        P * P + 1 - P - P := by
      rw [hf, symmetric_index_map, retraction_double_index, div_self (inv_ne_zero hP0)]
      simp only [div_inv_eq_mul, one_mul]
      rfl
    rw [hf']
    refine rational_differential_relation O hO _ _ 1 (-3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hP, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring

theorem symmetric_index_compatibility [NeZero t] : (filtered_piece_le_homogeneous_image ℚ t).pointed_polynomial_condition 0 (symmetric_index_map t) (parameter_variable_1 t) := by
  intro O b hO _ _
  obtain ⟨a, hb⟩ : ∃ a, b = 0 ∨ b = block_index_2 a ∨ b = double_index_embedding a := by
    rcases double_block_index_cases b with h | ⟨a, h⟩ | ⟨a, h⟩
    exacts [⟨0, Or.inl h⟩, ⟨a, Or.inr (Or.inl h)⟩, ⟨a, Or.inr (Or.inr h)⟩]
  obtain ⟨n, hn⟩ := projective_chain_estimate O hO a hb
  exact ⟨a, List.replicate n (parameter_derivation t a), fun D hD a' => (List.eq_of_mem_replicate hD) ▸ symmetric_coefficient_mem_rational_range a a', hn⟩

end ValuationRestriction_14

open ValuationRestriction_14 in
theorem binary_form_valuation_conditions : ∃ ξ : Fin (2 + 2 + 1) → rational_function_field_over_rat 2, (filtered_piece_le_homogeneous_image ℚ 2).normalized_at 0 ξ ∧
    (∀ a, (parameter_variable_1 2 a).IsHomogeneous 1) ∧ (filtered_piece_le_homogeneous_image ℚ 2).faltings_coset_condition (rational_function_field_over_rat 2) (parameter_variable_1 2) ∧
    (filtered_piece_le_homogeneous_image ℚ 2).pointed_polynomial_condition 0 ξ (parameter_variable_1 2) :=
  ⟨symmetric_index_map 2, cyclotomic_coordinate_criterion 2, is_homogeneous_linear_form, binary_homogeneous_image_condition, symmetric_index_compatibility⟩

end Corollaries_1.LogCotangent_1
