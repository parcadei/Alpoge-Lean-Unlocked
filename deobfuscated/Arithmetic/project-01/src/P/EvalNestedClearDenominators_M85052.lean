import P.ValuativeMatrix_M72626
import P.EffectiveFormBoundMono_M06258

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.RelativeForm_1
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open Fintype (card)

namespace multivariate_elimination_condition_3

variable {F : Type} [Field F]

theorem eval_nested_clear_denominators {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_nested_mv_polynomial c x P = aeval (Sum.elim c x) P := by
  rw [eval_nested_mv_polynomial, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem aeval_substitution {γ ι : Type} (c : γ → F) (x : ι → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem pderiv_aeval_sum_inr {γ ι : Type} (c : γ → F) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem aeval_pderiv_subst {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (subst c q)) = eval_nested_mv_polynomial c x (pderiv (Sum.inr l) q) := by
  rw [pderiv_aeval_sum_inr, aeval_substitution, eval_nested_clear_denominators]

theorem map_det_mul_eq_update_col_det {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    [CommRing S] (f : R →+* S) (M : Matrix ι ι R) (b : ι → R) (v : ι → S)
    (h : (f.mapMatrix M).mulVec v = f ∘ b) (l : ι) :
    f M.det * v l = f (M.updateCol l b).det := by
  have key : (f.mapMatrix M).cramer (f ∘ b) = (f.mapMatrix M).det • v := by
    rw [← h, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hl := congrFun key l
  rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at hl
  rw [RingHom.map_det, RingHom.map_det, ← hl, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    Matrix.map_updateCol]

theorem bounded_ite_one_zero {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    Bounded_1 g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using bombieri_lang_height_conjecture_1.bounded_int_const (σ := τ) (g := g) (m := 1) (by simp [Nat.one_le_two_pow])
  · simpa using bombieri_lang_height_conjecture_1.bounded_int_const (σ := τ) (g := g) (m := 0) (by simp)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : PointedFieldExtension σ r)

def presentation_relation : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l =>
    Sum.elim (fun j => if l = .inl j then 1 else 0) (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def sum_indexed_mv_polynomial_substitution (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

omit [Fintype σ] in
theorem presentation_relation_bounded {g : ℕ} (hS : 𝓛.Pol_100 g) (a l : σ ⊕ Fin r) :
    Bounded_1 (2 * g) (presentation_relation 𝓛 a l) := by
  rcases a with j | i
  · exact bounded_ite_one_zero _ _
  · exact bombieri_lang_height_conjecture_1.bounded_pderiv_3 (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem presentation_rhs_bounded (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    Bounded_1 (2 * g) (sum_indexed_mv_polynomial_substitution 𝓛 i a) := by
  rcases a with j | i'
  · exact bounded_ite_one_zero _ _
  · simpa [sum_indexed_mv_polynomial_substitution] using bounded_ite_one_zero (τ := 𝓛.γ ⊕ (σ ⊕ Fin r)) (2 * g) False

variable {𝓛} {c : 𝓛.γ → F} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
  {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}

theorem presentation_kernel_trivial (h_loc_14065 : EtaleSolution 𝓛 c x V A) (u : σ ⊕ Fin r → F)
    (hu : ((eval_nested_mv_polynomial c x).mapMatrix (presentation_relation 𝓛)).mulVec u = 0) : u = 0 := by
  have hσ : ∀ j, u (.inl j) = 0 := fun j => by
    have h := congrFun hu (.inl j)
    simpa [presentation_relation, Matrix.mulVec, dotProduct, apply_ite] using h
  set J : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun i m => eval_nested_mv_polynomial c x (pderiv (.inr (.inr m)) (𝓛.ρ i)) with blo_104
  have dif_105 : J.det ≠ 0 := by
    have h := h_loc_14065.jacobian_ne_zero
    rw [complement_jacobian, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [blo_104, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      AlgHom.coe_toRingHom]
    rw [aeval_pderiv_subst]
  have wed_100 : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := congrFun hu (.inr i)
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, presentation_relation,
      Matrix.of_apply, Sum.elim_inr, Pi.zero_apply, Fintype.sum_sum_type, hσ, mul_zero,
      Finset.sum_const_zero, zero_add] at h
    simpa [blo_104, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero dif_105 wed_100
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

theorem presentation_det_ne_zero (h_loc_14065 : EtaleSolution 𝓛 c x V A) : eval_nested_mv_polynomial c x (presentation_relation 𝓛).det ≠ 0 := by
  intro h0
  rw [RingHom.map_det] at h0
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hu0 (presentation_kernel_trivial h_loc_14065 u hu)

theorem presentation_mul_solution_eq_rhs (h_loc_14065 : EtaleSolution 𝓛 c x V A) (i : σ) :
    ((eval_nested_mv_polynomial c x).mapMatrix (presentation_relation 𝓛)).mulVec (V i) = eval_nested_mv_polynomial c x ∘ sum_indexed_mv_polynomial_substitution 𝓛 i := by
  funext a
  rcases a with j | i'
  · simp [Matrix.mulVec, dotProduct, presentation_relation, sum_indexed_mv_polynomial_substitution, apply_ite, h_loc_14065.dual i j]
  · simpa [Matrix.mulVec, dotProduct, presentation_relation, sum_indexed_mv_polynomial_substitution] using h_loc_14065.tangent i i'

end multivariate_elimination_condition_3

open multivariate_elimination_condition_3 in
theorem polynomial_elimination_condition_holds_9 : multivariate_elimination_condition_3 := by
  intro F _ _ s r g 𝓛 c x V A hS hg h_loc_14065 a l
  have hsize : card (Fin s ⊕ Fin r) * (2 * g + card (Fin s ⊕ Fin r)) ≤ (g + 1) ^ 3 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have h1 : (s + r) * (2 * g + (s + r)) ≤ g * (3 * g) :=
      Nat.mul_le_mul hg (by omega)
    have h2 : (g + 1) ^ 3 = g * (3 * g) + (g ^ 3 + 3 * g + 1) := by ring
    exact h1.trans (h2 ▸ Nat.le_add_right _ _)
  refine ⟨((presentation_relation 𝓛).updateCol l (sum_indexed_mv_polynomial_substitution 𝓛 a)).det, (presentation_relation 𝓛).det, ?_, ?_, ?_, ?_⟩
  · refine bombieri_lang_height_conjecture_1.effective_form_bound_mono hsize (bombieri_lang_height_conjecture_1.bounded_det_2 _ fun i j => ?_)
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact presentation_rhs_bounded 𝓛 g a i
    · exact presentation_relation_bounded 𝓛 hS i j
  · exact bombieri_lang_height_conjecture_1.effective_form_bound_mono hsize
      (bombieri_lang_height_conjecture_1.bounded_det_2 _ fun i j => presentation_relation_bounded 𝓛 hS i j)
  · rw [← eval_nested_clear_denominators]
    exact presentation_det_ne_zero h_loc_14065
  · rw [← eval_nested_clear_denominators, ← eval_nested_clear_denominators]
    exact map_det_mul_eq_update_col_det _ _ _ _ (presentation_mul_solution_eq_rhs h_loc_14065 a) l

end w_arith.FixedDegree_1
