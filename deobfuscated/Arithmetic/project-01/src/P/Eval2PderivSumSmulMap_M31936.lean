module
public import P.ResidueEvaluationCondition_M28601
public import P.ExistsSeparatingVectorOverBase_M97410
public import P.PolynomialSizeSumLe_M40799
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1
open w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.rational_shadow_condition (extended_substitution_expand extended_substitution_sum substitution_coordinate_polynomial eval_nested_substitution_1 sized_of_injective_embedding
  eval_rename_matrix sized_lift)
open w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.PolynomialSpecialization_14 (Sized_1 sized_derivative)
open Fintype (card)
open scoped Matrix

namespace PolynomialLift_1

section Subst
variable {π : Type} {s : ℕ}

def subst (pt : Fin s → π) (θ : π) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) →+* MvPolynomial π ℤ :=
  Polynomial.eval₂RingHom (rename (Sum.elim id pt)).toRingHom (X θ)

theorem aeval_substitution {S : Type} [CommRing S] (pt : Fin s → π) (θ : π) (q : π → S)
    (f : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ)) :
    aeval q (subst pt θ f) = eval_polynomial_mv_polynomial q (q ∘ pt) (q θ) f := by
  rw [subst, Polynomial.coe_eval₂RingHom, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, eval_polynomial_mv_polynomial]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun m => by simp [eval_nested_mv_polynomial]) fun i => ?_
    rcases i with k | j <;> simp [eval_nested_mv_polynomial]
  · simp

theorem bounded_subst_of_sized (pt : Fin s → π) (θ : π) {d b : ℕ} {f : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ)}
    (hf : Sized_1 d b f) : Bounded_1 (b + 2 * d + 1) (subst pt θ f) := by
  rw [subst, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hf.1)]
  have := bounded_sum_of_card_le_pow_two (Finset.range (d + 1))
    (fun k => (rename (Sum.elim id pt)).toRingHom (f.coeff k) * X θ ^ k) fun k hk =>
      effective_form_bound_mono (g' := b + d) (by have := Finset.mem_range.mp hk; omega)
        (mv_polynomial_mul_bounded_add (bounded_rename_of_le (hf.2 k) _) (bounded_pow_1 (degree_coeff_bound_variable θ) k))
  rw [Finset.card_range] at this
  exact effective_form_bound_mono (by omega) this

end Subst

section Field
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [Field S] {s r : ℕ}
  (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)

omit [Fintype γ] in
theorem map_quadratic_form : 𝒮.Regular_1 c t ϑ ↔ eval_polynomial_mv_polynomial c t ϑ 𝒮.W = 0 ∧
    eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative 𝒮.W) * ∏ l, (eval_polynomial_mv_polynomial c t ϑ (𝒮.A l) * eval_polynomial_mv_polynomial c t ϑ 𝒮.B) ≠ 0 := by
  simp only [MonicPolynomialSystem.Regular_1, MonicPolynomialSystem.exists_geometric_bound_of_generators, ne_eq, div_eq_zero_iff, not_or, mul_eq_zero, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, not_exists]

def extended_coordinate_entry (z : Fin (card σ) → γ → S) (p : Fin (card σ) ⊕ Fin s) (l : σ ⊕ Fin r) : S :=
  p.elim (fun b => 𝒮.extended_substitution c t ϑ (Sum.elim (z b) 0) l) fun j => 𝒮.extended_substitution c t ϑ (Sum.elim 0 (Pi.single j 1)) l

theorem evaluation_eq_sum_single (z : Fin (card σ) → γ → S) (y : Fin s → S) (y' : Fin (card σ) → S) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution c t ϑ (Sum.elim (∑ b, y' b • z b) y) l = ∑ p, extended_coordinate_entry 𝒮 c t ϑ z p l * Sum.elim y' y p := by
  rw [extended_substitution_expand, extended_substitution_sum, Fintype.sum_sum_type]
  simp only [extended_coordinate_entry, Sum.elim_inl, Sum.elim_inr, mul_comm]

theorem extended_substitution_span (z : Fin (card σ) → γ → S) : 𝒮.IntegralSubsetMonomials c t ϑ z ↔
    ∀ v : σ → S, ∃ x, (Matrix.of fun i p => extended_coordinate_entry 𝒮 c t ϑ z p (.inl i)) *ᵥ x = v := by
  constructor
  · intro h v
    obtain ⟨y, y', hy⟩ := h v
    refine ⟨Sum.elim y' y, funext fun i => ?_⟩
    rw [hy i, evaluation_eq_sum_single]
    simp [Matrix.mulVec, dotProduct]
  · intro h v
    obtain ⟨x, hx⟩ := h v
    refine ⟨x ∘ Sum.inr, x ∘ Sum.inl, fun i => ?_⟩
    rw [evaluation_eq_sum_single, ← hx, Sum.elim_comp_inl_inr]
    simp [Matrix.mulVec, dotProduct]

omit [Fintype γ] [Fintype σ] in
theorem surjective_mul_vec_iff_row_scale {κ : Type} [Fintype κ] (M : Matrix σ κ S) (δ : σ → S) (hδ : ∀ i, δ i ≠ 0) :
    (∀ v : σ → S, ∃ x, M *ᵥ x = v) ↔ ∀ v : σ → S, ∃ x, (Matrix.of fun i p => δ i * M i p) *ᵥ x = v := by
  have key : ∀ x, (Matrix.of fun i p => δ i * M i p) *ᵥ x = fun i => δ i * (M *ᵥ x) i := by
    intro x; funext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  constructor
  · intro h v
    obtain ⟨x, hx⟩ := h fun i => v i / δ i
    refine ⟨x, ?_⟩
    rw [key, hx]
    funext i
    field_simp [hδ i]
  · intro h v
    obtain ⟨x, hx⟩ := h fun i => δ i * v i
    refine ⟨x, funext fun i => ?_⟩
    have := congrFun hx i
    rw [key] at this
    exact mul_left_cancel₀ (hδ i) this

end Field

section Poly
variable {γ σ : Type} [Fintype σ] {s r n : ℕ}

abbrev finite_polynomial_index (σ : Type) [Fintype σ] (s : ℕ) : Type := Unit ⊕ ((Fin (card σ) ⊕ Fin s) × σ)

abbrev finite_parameter_space (γ σ : Type) [Fintype σ] (s r n : ℕ) : Type := γ ⊕ (polynomial_family_index γ σ s r n ⊕ finite_polynomial_index σ s)

def family_index_inclusion : Fin s → finite_parameter_space γ σ s r n := fun j => .inr (.inl (.inr (.inr (.inl j))))

def ternary_coordinate_polynomial_1 : finite_parameter_space γ σ s r n := .inr (.inl (.inr (.inr (.inr ()))))

def universal_coordinate_matrix : Fin (card σ) ⊕ Fin s → γ ⊕ Fin s → MvPolynomial (finite_parameter_space γ σ s r n ⊕ Fin s) ℤ :=
  Sum.elim (fun b => Sum.elim (fun k => X (.inl (.inr (.inl (.inl (b, k)))))) 0) fun j => Sum.elim 0 (Pi.single j 1)

def eval2_pderiv_sum_smul_map [Fintype γ] (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (i : σ) (p : Fin (card σ) ⊕ Fin s) :
    MvPolynomial (finite_parameter_space γ σ s r n) ℤ :=
  subst family_index_inclusion ternary_coordinate_polynomial_1 (substitution_coordinate_polynomial 𝒮 Sum.inl (universal_coordinate_matrix p) (.inl i))

def exists_common_polynomial_denominator (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) : MvPolynomial (finite_parameter_space γ σ s r n) ℤ :=
  subst family_index_inclusion ternary_coordinate_polynomial_1 (rational_shadow_condition.lift Sum.inl (Polynomial.derivative 𝒮.W) *
    ∏ l, (rational_shadow_condition.lift Sum.inl (𝒮.A l) * rational_shadow_condition.lift Sum.inl 𝒮.B))

def eqns [Fintype γ] [DecidableEq σ] (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) :
    Unit ⊕ Unit ⊕ (σ × σ) → MvPolynomial (finite_parameter_space γ σ s r n) ℤ
  | .inl _ => subst family_index_inclusion ternary_coordinate_polynomial_1 (rational_shadow_condition.lift Sum.inl 𝒮.W)
  | .inr (.inl _) => X (.inr (.inr (.inl ()))) * exists_common_polynomial_denominator 𝒮 - 1
  | .inr (.inr (i, i')) => (∑ p, eval2_pderiv_sum_smul_map 𝒮 i p * X (.inr (.inr (.inr (p, i'))))) - if i = i' then 1 else 0

variable {S : Type} [Field S] (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → S) (u : polynomial_family_index γ σ s r n → S)
  (w : finite_polynomial_index σ s → S)

omit [Field S] in
theorem coordinate_elim_comp_eq : Sum.elim c (Sum.elim u w) ∘ family_index_inclusion = filtered_witt_construction u := rfl

omit [Field S] in
theorem ternary_coordinate_elim_eq : Sum.elim c (Sum.elim u w) ternary_coordinate_polynomial_1 = polynomial_ring_condition_1 u := rfl

theorem eval_nested_polynomial_rename (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    aeval (Sum.elim c (Sum.elim u w)) (subst family_index_inclusion ternary_coordinate_polynomial_1 (rational_shadow_condition.lift Sum.inl f)) =
      eval_polynomial_mv_polynomial c (filtered_witt_construction u) (polynomial_ring_condition_1 u) f := by
  rw [aeval_substitution, eval_rename_matrix]
  rfl

theorem nested_evaluation_product_formula : aeval (Sum.elim c (Sum.elim u w)) (exists_common_polynomial_denominator 𝒮) =
    eval_polynomial_mv_polynomial c (filtered_witt_construction u) (polynomial_ring_condition_1 u) (Polynomial.derivative 𝒮.W) *
      ∏ l, (eval_polynomial_mv_polynomial c (filtered_witt_construction u) (polynomial_ring_condition_1 u) (𝒮.A l) * eval_polynomial_mv_polynomial c (filtered_witt_construction u) (polynomial_ring_condition_1 u) 𝒮.B) := by
  simp only [exists_common_polynomial_denominator, map_mul, map_prod, eval_nested_polynomial_rename]

theorem nested_eval_entry [Fintype γ] (i : σ) (p : Fin (card σ) ⊕ Fin s)
    (hW : eval_polynomial_mv_polynomial c (filtered_witt_construction u) (polynomial_ring_condition_1 u) (Polynomial.derivative 𝒮.W) ≠ 0)
    (hA : eval_polynomial_mv_polynomial c (filtered_witt_construction u) (polynomial_ring_condition_1 u) (𝒮.A (.inl i)) ≠ 0) (hB : eval_polynomial_mv_polynomial c (filtered_witt_construction u) (polynomial_ring_condition_1 u) 𝒮.B ≠ 0) :
    aeval (Sum.elim c (Sum.elim u w)) (eval2_pderiv_sum_smul_map 𝒮 i p) =
      eval_polynomial_mv_polynomial c (filtered_witt_construction u) (polynomial_ring_condition_1 u) (Polynomial.derivative 𝒮.W) *
        eval_polynomial_mv_polynomial c (filtered_witt_construction u) (polynomial_ring_condition_1 u) (𝒮.A (.inl i)) * eval_polynomial_mv_polynomial c (filtered_witt_construction u) (polynomial_ring_condition_1 u) 𝒮.B *
          extended_coordinate_entry 𝒮 c (filtered_witt_construction u) (polynomial_ring_condition_1 u) (indexed_coordinate_family u) p (.inl i) := by
  have h := eval_nested_substitution_1 𝒮 Sum.inl (Sum.elim c (Sum.elim u w)) (filtered_witt_construction u) (polynomial_ring_condition_1 u) (universal_coordinate_matrix p) (.inl i) hW hA hB
  rw [eval2_pderiv_sum_smul_map, aeval_substitution, coordinate_elim_comp_eq, ternary_coordinate_elim_eq, h, mul_comm]
  congr 1
  rcases p with b | j
  · simp only [extended_coordinate_entry, Sum.elim_inl]
    congr 1
    funext k
    rcases k with k | j <;> simp [universal_coordinate_matrix, eval_nested_mv_polynomial, indexed_coordinate_family]
  · simp only [extended_coordinate_entry, Sum.elim_inr]
    congr 1
    funext k
    rcases k with k | j' <;> simp [universal_coordinate_matrix, eval_nested_mv_polynomial, Pi.single_apply, apply_ite]

end Poly

section Equivalence
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r n : ℕ} {S : Type} [Field S]
  (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → S) (u : polynomial_family_index γ σ s r n → S)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem exists_nonvanishing_specialization_1 {t : Fin s → S} {ϑ : S} (h : 𝒮.Regular_1 c t ϑ) :
    eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 ∧ ∀ l, eval_polynomial_mv_polynomial c t ϑ (𝒮.A l) ≠ 0 ∧ eval_polynomial_mv_polynomial c t ϑ 𝒮.B ≠ 0 :=
  ⟨h.2.1, fun l => div_ne_zero_iff.mp (h.2.2 l)⟩

theorem formal_point_lift_extension : (𝒮.Regular_1 c (filtered_witt_construction u) (polynomial_ring_condition_1 u) ∧ 𝒮.IntegralSubsetMonomials c (filtered_witt_construction u) (polynomial_ring_condition_1 u) (indexed_coordinate_family u)) ↔
    ∃ w : finite_polynomial_index σ s → S, ∀ j, aeval (Sum.elim c (Sum.elim u w)) (eqns 𝒮 j) = 0 := by
  constructor
  · rintro ⟨hreg, hlo_136⟩
    have h_loc_13664 := (map_quadratic_form 𝒮 c _ _).mp hreg
    obtain ⟨hW, hAB⟩ := exists_nonvanishing_specialization_1 𝒮 c hreg
    rw [extended_substitution_span, surjective_mul_vec_iff_row_scale _ _ fun i => mul_ne_zero (mul_ne_zero hW (hAB (.inl i)).1)
      (hAB (.inl i)).2, DeterminantExpansion.mul_vec_surjective_iff_right_inverse] at hlo_136
    obtain ⟨R, hR⟩ := hlo_136
    refine ⟨Sum.elim (fun _ => (eval_polynomial_mv_polynomial c (filtered_witt_construction u) (polynomial_ring_condition_1 u) (Polynomial.derivative 𝒮.W) *
      ∏ l, (eval_polynomial_mv_polynomial c (filtered_witt_construction u) (polynomial_ring_condition_1 u) (𝒮.A l) * eval_polynomial_mv_polynomial c (filtered_witt_construction u) (polynomial_ring_condition_1 u) 𝒮.B))⁻¹)
        fun q => R q.1 q.2, ?_⟩
    rintro (_ | _ | ⟨i, i'⟩)
    · simp only [eqns, eval_nested_polynomial_rename]
      exact h_loc_13664.1
    · simp only [eqns, map_sub, map_mul, aeval_X, map_one, nested_evaluation_product_formula, Sum.elim_inr, Sum.elim_inl]
      rw [inv_mul_cancel₀ h_loc_13664.2, sub_self]
    · have e := fun p => nested_eval_entry 𝒮 c u (Sum.elim (fun _ => (eval_polynomial_mv_polynomial c (filtered_witt_construction u) (polynomial_ring_condition_1 u)
        (Polynomial.derivative 𝒮.W) * ∏ l, (eval_polynomial_mv_polynomial c (filtered_witt_construction u) (polynomial_ring_condition_1 u) (𝒮.A l) *
          eval_polynomial_mv_polynomial c (filtered_witt_construction u) (polynomial_ring_condition_1 u) 𝒮.B))⁻¹) fun q => R q.1 q.2) i p hW (hAB (.inl i)).1 (hAB (.inl i)).2
      have h_integrable_31 := congrFun (congrFun hR i) i'
      rw [Matrix.mul_apply, Matrix.one_apply] at h_integrable_31
      simp only [Matrix.of_apply] at h_integrable_31
      simp only [eqns, map_sub, map_sum, map_mul, aeval_X, e, Sum.elim_inr, h_integrable_31]
      split_ifs <;> simp
  · rintro ⟨w, hw⟩
    have h1 := hw (.inl ())
    have h2 := hw (.inr (.inl ()))
    simp only [eqns, eval_nested_polynomial_rename] at h1
    simp only [eqns, map_sub, map_mul, aeval_X, map_one, nested_evaluation_product_formula, Sum.elim_inr, sub_eq_zero] at h2
    have hreg := (map_quadratic_form 𝒮 c _ _).mpr ⟨h1, right_ne_zero_of_mul_eq_one h2⟩
    refine ⟨hreg, ?_⟩
    obtain ⟨hW, hAB⟩ := exists_nonvanishing_specialization_1 𝒮 c hreg
    rw [extended_substitution_span, surjective_mul_vec_iff_row_scale _ _ fun i => mul_ne_zero (mul_ne_zero hW (hAB (.inl i)).1)
      (hAB (.inl i)).2, DeterminantExpansion.mul_vec_surjective_iff_right_inverse]
    refine ⟨Matrix.of fun p i' => w (.inr (p, i')), ?_⟩
    ext i i'
    have h3 := hw (.inr (.inr (i, i')))
    have e := fun p => nested_eval_entry 𝒮 c u w i p hW (hAB (.inl i)).1 (hAB (.inl i)).2
    simp only [eqns, map_sub, map_sum, map_mul, aeval_X, e, Sum.elim_inr, sub_eq_zero] at h3
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [h3]
    split_ifs <;> simp

end Equivalence

section CommonModulusApproximation_1
variable {γ σ : Type} [Fintype γ] [Fintype σ] {s r n g : ℕ} (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))

omit [Fintype γ] [Fintype σ] in
theorem bounded_sub_succ_1 {τ : Type} {b : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded_1 b P) (hQ : Bounded_1 b Q) :
    Bounded_1 (b + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact bounded_add_2 hP (bounded_neg hQ)

omit [Fintype γ] [Fintype σ] in
theorem bounded_of_variable_or_constant {τ : Type} (b : ℕ) : Bounded_1 b (1 : MvPolynomial τ ℤ) := by
  simpa using bounded_int_const (σ := τ) (g := b) (m := 1) (by simpa using Nat.one_le_two_pow)

omit [Fintype γ] in
theorem bounded_coordinate_polynomial_3 (p : Fin (card σ) ⊕ Fin s) (k : γ ⊕ Fin s) :
    Bounded_1 (g + 1) (universal_coordinate_matrix (r := r) (n := n) p k) := by
  rcases p with b | j <;> rcases k with k | j'
  · exact effective_form_bound_mono (by omega) (degree_coeff_bound_variable _)
  · exact bounded_zero_1 _
  · exact bounded_zero_1 _
  · simp only [universal_coordinate_matrix, Sum.elim_inr, Pi.single_apply]
    split_ifs
    · exact bounded_of_variable_or_constant _
    · exact bounded_zero_1 _

omit [Fintype γ] in
theorem bounded_coordinate_subst {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : Sized_1 g g f) :
    Bounded_1 (4 * g + 1) (subst (family_index_inclusion (σ := σ) (r := r) (n := n)) ternary_coordinate_polynomial_1 (rational_shadow_condition.lift Sum.inl f)) :=
  effective_form_bound_mono (by omega) (bounded_subst_of_sized _ _ (sized_lift Sum.inl_injective hf))

omit [Fintype γ] in
theorem bounded_subst_of_sized_1 {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : Sized_1 g g f) :
    Bounded_1 (4 * g + 1)
      (subst (family_index_inclusion (σ := σ) (r := r) (n := n)) ternary_coordinate_polynomial_1 (rational_shadow_condition.lift Sum.inl (Polynomial.derivative f))) :=
  effective_form_bound_mono (by omega) (bounded_subst_of_sized _ _ (sized_lift Sum.inl_injective (sized_derivative hf)))

omit [Fintype γ] in
theorem bounded_common_polynomial_denominator (hW : Sized_1 g g 𝒮.W) (hB : Sized_1 g g 𝒮.B) (hA : ∀ l, Sized_1 g g (𝒮.A l)) :
    Bounded_1 ((4 * g + 1) + (card σ + r) * ((4 * g + 1) + (4 * g + 1))) (exists_common_polynomial_denominator (n := n) 𝒮) := by
  rw [exists_common_polynomial_denominator, map_mul, map_prod]
  simp_rw [map_mul]
  have := bounded_finset_prod Finset.univ _ fun l _ =>
    mv_polynomial_mul_bounded_add (bounded_coordinate_subst (σ := σ) (r := r) (n := n) (hA l)) (bounded_coordinate_subst hB)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
  exact mv_polynomial_mul_bounded_add (bounded_subst_of_sized_1 hW) this

theorem bounded_finite_coordinate_polynomial (hγ : card γ ≤ g) (hW : Sized_1 g g 𝒮.W) (hB : Sized_1 g g 𝒮.B) (hA : ∀ l, Sized_1 g g (𝒮.A l))
    (i : σ) (p : Fin (card σ) ⊕ Fin s) : Bounded_1 (16 * g + s + 21) (eval2_pderiv_sum_smul_map (n := n) 𝒮 i p) := by
  have mono : ∀ {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}, Sized_1 g g f → Sized_1 (g + 1) (g + 1) f :=
    fun hf => ⟨hf.1.trans (by omega), fun k => effective_form_bound_mono (by omega) (hf.2 k)⟩
  have h := bounded_subst_of_sized (family_index_inclusion (σ := σ) (r := r) (n := n)) ternary_coordinate_polynomial_1
    (sized_of_injective_embedding 𝒮 Sum.inl_injective (bounded_coordinate_polynomial_3 p) (mono hW) (mono hB) (.inl i) (mono (hA _)))
  exact effective_form_bound_mono (by omega) h

variable [DecidableEq σ]

theorem standard_monomial_coordinate_bound (hγ : card γ ≤ g) (hW : Sized_1 g g 𝒮.W) (hB : Sized_1 g g 𝒮.B) (hA : ∀ l, Sized_1 g g (𝒮.A l))
    (j : Unit ⊕ Unit ⊕ (σ × σ)) : Bounded_1 (16 * (card σ + r + s + g + 2) ^ 2) (eqns (n := n) 𝒮 j) := by
  have hN : 2 ≤ card σ + r + s + g + 2 := by omega
  have hsq : 2 * (card σ + r + s + g + 2) ≤ (card σ + r + s + g + 2) ^ 2 := by nlinarith
  rcases j with _ | _ | ⟨i, i'⟩
  · refine effective_form_bound_mono ?_ (bounded_coordinate_subst (σ := σ) (r := r) (n := n) hW)
    nlinarith
  · have h := bounded_sub_succ_1
      (mv_polynomial_mul_bounded_add (degree_coeff_bound_variable (.inr (.inr (.inl ())) : finite_parameter_space γ σ s r n)) (bounded_common_polynomial_denominator 𝒮 hW hB hA))
      (bounded_of_variable_or_constant _)
    refine effective_form_bound_mono ?_ h
    have hm := Nat.mul_le_mul (show card σ + r ≤ card σ + r + s + g + 2 by omega)
      (show 4 * g + 1 + (4 * g + 1) ≤ 8 * (card σ + r + s + g + 2) by omega)
    nlinarith
  · have hs := bounded_sum_of_card_le_pow_two Finset.univ _ fun p _ =>
      mv_polynomial_mul_bounded_add (bounded_finite_coordinate_polynomial 𝒮 hγ hW hB hA i p) (degree_coeff_bound_variable (.inr (.inr (.inr (p, i'))) : finite_parameter_space γ σ s r n))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hs
    have hc : Bounded_1 (16 * g + s + 21 + 1 + (card σ + s))
        (if i = i' then 1 else 0 : MvPolynomial (finite_parameter_space γ σ s r n) ℤ) := by
      split_ifs
      · exact bounded_of_variable_or_constant _
      · exact bounded_zero_1 _
    refine effective_form_bound_mono ?_ (bounded_sub_succ_1 hs hc)
    nlinarith

end CommonModulusApproximation_1

end PolynomialLift_1

open PolynomialLift_1 in
theorem polynomial_substitution_estimate_1 : polynomial_extension_condition_18 := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS
  obtain ⟨hγ, hW, hB, hA, -⟩ := hS
  have ha' : card σ + r + 1 ≤ a := (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans ha
  have hX : 64 * (a + g + 2) ^ 2 ≤ G g := by
    have h1 : 2 ^ 6 * (a + g + 2) ^ 2 ≤ (a + g + 2) ^ 6 * (a + g + 2) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 6)
    have h2 : (a + g + 2) ^ 6 * (a + g + 2) ^ 2 ≤ (a + g + 2) ^ (a + 10) ^ 2 := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    exact (h1.trans h2).trans (hG.2 g)
  have hN : 16 * (card σ + r + s + g + 2) ^ 2 ≤ 64 * (a + g + 2) ^ 2 := by
    have : card σ + r + s + g + 2 ≤ 2 * (a + g + 2) := by omega
    calc 16 * (card σ + r + s + g + 2) ^ 2 ≤ 16 * (2 * (a + g + 2)) ^ 2 := by gcongr
      _ = 64 * (a + g + 2) ^ 2 := by ring
  refine ⟨finite_polynomial_index σ s, Unit ⊕ Unit ⊕ (σ × σ), inferInstance, inferInstance, eqns 𝒮, ?_,
    fun j => effective_form_bound_mono (hN.trans hX) (standard_monomial_coordinate_bound 𝒮 hγ hW hB hA j), fun S _ _ c u => formal_point_lift_extension 𝒮 c u⟩
  simp only [finite_polynomial_index, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion
