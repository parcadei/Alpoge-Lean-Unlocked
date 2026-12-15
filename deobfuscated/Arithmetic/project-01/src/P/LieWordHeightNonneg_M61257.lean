import P.UniformArithmeticBounds_M71333
import P.EffectiveFormBoundMono_M06258

noncomputable section
namespace w_arith.FieldPointFunctor
open w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1 AbcStatement_1 Height
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open Fintype (card)
open w_arith.RelativeForm_1 (EtaleSolution augmented_coordinate_pair_condition height_1)
variable {F : Type} [Field F]

namespace siegel_generator_lifting
variable {γ ι : Type}

theorem aeval_substitution (c : γ → F) (y : ι → F) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (subst c f) = aeval (Sum.elim c y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with k | l <;> simp

theorem subst_rename_inl_1 {σ ν : Type} (c : γ → F) (f : MvPolynomial (γ ⊕ σ) ℤ) :
    subst c (rename (Sum.map id (Sum.inl : σ → σ ⊕ ν)) f) = rename Sum.inl (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with k | l <;> simp

theorem pderiv_inr_rename_inl {σ ν : Type} (j : ν) (q : MvPolynomial σ F) :
    pderiv (Sum.inr j) (rename (Sum.inl : σ → σ ⊕ ν) q) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hj => ?_
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (vars_rename Sum.inl q hj)
  exact Sum.inl_ne_inr hi

def presentation_relation {σ : Type} {r : ℕ} (𝓛 : PointedFieldExtension σ r) (i : σ ⊕ Fin r) : MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => rename (Sum.map id Sum.inl) (𝓛.R i)) 𝓛.ρ i

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ}

omit [Fintype σ] [DecidableEq σ] in
theorem presentation_relation_bounded {𝓛 : PointedFieldExtension σ r} {g : ℕ} (h : 𝓛.Pol_100 g) (i : σ ⊕ Fin r) : Bounded_1 g (presentation_relation 𝓛 i) := by
  rcases i with i | j
  · exact bounded_rename_of_le (h.2.1 i) _
  · exact h.2.2 j

theorem polynomial_system_of_nonzero_partials {𝓛 : PointedFieldExtension σ r} {c₀ : 𝓛.γ → F}
    {x : σ ⊕ Fin r → F} {V A} (h : EtaleSolution 𝓛 c₀ x V A) (hs : 𝓛.s = 0) :
    polynomial_coordinate_family_condition (∅ : Finset (σ ⊕ Fin r)) (fun i => subst c₀ (presentation_relation 𝓛 i)) x := by
  have hT : ∀ i, i ∉ Finset.univ.map 𝓛.e := fun i hi => by
    obtain ⟨j, -, -⟩ := Finset.mem_map.1 hi
    exact absurd j.2 (by omega)
  refine ⟨fun i _ => ?_, fun v _ wed_100 => ?_⟩
  · rcases i with i | j
    · simp only [presentation_relation, Sum.elim_inl, subst_rename_inl_1, aeval_rename]
      exact h.etale.1 i (hT i)
    · have := h.zero j
      simp only [presentation_relation, Sum.elim_inr, aeval_substitution]
      simpa [eval_nested_mv_polynomial, aeval_def] using this
  · have hme_109 : (fun i => v (.inl i)) = 0 := by
      refine h.etale.2 _ (fun l hl => absurd hl (hT l)) fun i _ => ?_
      have := wed_100 (.inl i) (Finset.notMem_empty _)
      simpa [Fintype.sum_sum_type, presentation_relation, subst_rename_inl_1, pderiv_rename Sum.inl_injective,
        pderiv_inr_rename_inl, aeval_rename, eval_rename] using this
    have h_linIndep_45 : (fun j => v (.inr j)) = 0 := by
      by_contra eva_108
      apply h.jacobian_ne_zero
      rw [complement_jacobian, AlgHom.map_det]
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, eva_108, funext fun j => ?_⟩
      have := wed_100 (.inr j) (Finset.notMem_empty _)
      rw [Fintype.sum_sum_type] at this
      simp only [presentation_relation, Sum.elim_inr, fun i => congrFun hme_109 i, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this
    funext l
    rcases l with l | l
    · exact congrFun hme_109 l
    · exact congrFun h_linIndep_45 l

theorem eval_two_option_equiv_left_eq_aeval_1 (c : γ → F) (y : F) (Q : MvPolynomial (Option γ) ℤ) :
    (optionEquivLeft ℤ γ Q).eval₂ (aeval c).toRingHom y = aeval (fun o => o.elim y c) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | k <;> simp

theorem majorant_bounds_mul_and_self {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : a * b ≤ G b ∧ b ≤ G b := by
  have key : a * b ≤ (a + b + 2) ^ 2 ∧ b ≤ (a + b + 2) ^ 2 :=
    ⟨by nlinarith, (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow two_ne_zero _)⟩
  have ten_101 : (a + b + 2) ^ 2 ≤ power_growth_bound a b :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  exact ⟨key.1.trans (ten_101.trans (hG.2 b)), key.2.trans (ten_101.trans (hG.2 b))⟩

theorem le_iterate_of_growth {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (majorant_bounds_mul_and_self hG _).2

theorem pointed_extension_bound [NumberField F] {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (scaled_root_bound : Lang_1.specialized_root_height_bound G)
    (to_homogeneous_elimination_data : valuation_extension_polynomial_estimate a G) {g : ℕ} {𝓛 : PointedFieldExtension σ r} {c₀ : 𝓛.γ → F}
    {x : σ ⊕ Fin r → F} {V A} (hcard : card σ + r ≤ a)
    (hsize : 𝓛.Pol_100 g) (h : EtaleSolution 𝓛 c₀ x V A) (hs : 𝓛.s = 0) (l : σ ⊕ Fin r) :
    ht (x l) ≤ G (G (G g)) * height_1 c₀ := by
  have hg : 1 ≤ G g := by
    have hpos : 0 < power_growth_bound a g := by unfold power_growth_bound; positivity
    exact hpos.trans_le (hG.2 g)
  obtain ⟨P, hPb, hP0, hPx⟩ := to_homogeneous_elimination_data (G g) F F 𝓛.γ (σ ⊕ Fin r) c₀ ∅ (presentation_relation 𝓛) (X (.inr l)) x
    (by simp [Fintype.card_sum]; omega)
    (fun i => effective_form_bound_mono ((majorant_bounds_mul_and_self hG g).2) (presentation_relation_bounded hsize i))
    (effective_form_bound_mono hg (degree_coeff_bound_variable _)) (polynomial_system_of_nonzero_partials h hs)
  set e : 𝓛.γ ⊕ Option ↥(∅ : Finset (σ ⊕ Fin r)) → Option 𝓛.γ := Sum.elim some fun _ => none
  have hunique : ∀ (f : Option ↥(∅ : Finset (σ ⊕ Fin r)) → F), f = fun _ => f none := by
    intro f; funext o; rcases o with _ | ⟨t, ht⟩
    · rfl
    · exact absurd ht (Finset.notMem_empty t)
  have heval : ∀ y, (optionEquivLeft ℤ 𝓛.γ (rename e P)).eval₂ (aeval c₀).toRingHom y =
      aeval (Sum.elim c₀ fun _ => y) P := by
    intro y
    have hcomp : (fun o => o.elim y c₀) ∘ e = Sum.elim c₀ fun _ => y := by
      funext o; rcases o with k | o <;> rfl
    rw [eval_two_option_equiv_left_eq_aeval_1, aeval_rename, hcomp]
  have hsub : ∀ f : Option ↥(∅ : Finset (σ ⊕ Fin r)) → F, aeval f (subst c₀ P) =
      aeval (Sum.elim c₀ fun _ => f none) P := by
    intro f; rw [aeval_substitution]; conv_lhs => rw [hunique f]
  have hbound := scaled_root_bound (G (G g)) F 𝓛.γ c₀ (x l) _ (height_bound_option_equiv_left_1 (bounded_rename_of_le hPb e))
    (by
      by_contra szp_100
      push Not at szp_100
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c₀ P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [szp_100])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  exact hbound

omit [Fintype σ] [DecidableEq σ] in
theorem lie_word_height_nonneg [NumberField F] {𝓛 : PointedFieldExtension σ r} {c₀ : 𝓛.γ → F}
    : 0 ≤ height_1 c₀ := by
  unfold height_1
  have : ∀ k, 0 ≤ ht (c₀ k) := fun k => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => this k
  linarith

end siegel_generator_lifting

open siegel_generator_lifting in
theorem siegel_generator_lift : siegel_generator_lifting := by
  intro a G G' exists_square_parameter_configuration scaled_root_bound to_homogeneous_elimination_data F _ _ σ _ _ r g 𝓛 c₀ x V A hcard hsize h hs
  have h_loc_18213 := pointed_extension_bound exists_square_parameter_configuration.1 scaled_root_bound to_homogeneous_elimination_data hcard hsize h hs
  have hconst : ((a * G (G (G g)) : ℕ) : ℝ) ≤ G' g := by
    have h1 : a * G (G (G g)) ≤ G^[4] g := (majorant_bounds_mul_and_self exists_square_parameter_configuration.1 _).1
    have h2 : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact le_iterate_of_growth exists_square_parameter_configuration.1 5 _
    exact_mod_cast (h1.trans h2).trans (exists_square_parameter_configuration.2 g)
  calc ∑ l, ht (x l) ≤ ∑ _l : σ ⊕ Fin r, (G (G (G g)) : ℝ) * height_1 c₀ :=
        Finset.sum_le_sum fun l _ => h_loc_18213 l
    _ = ((card σ + r : ℕ) : ℝ) * (G (G (G g)) * height_1 c₀) := by
        simp [Finset.sum_const, Fintype.card_sum]
    _ ≤ ((a * G (G (G g)) : ℕ) : ℝ) * height_1 c₀ := by
        rw [Nat.cast_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (mul_nonneg (Nat.cast_nonneg _) lie_word_height_nonneg)
    _ ≤ G' g * height_1 c₀ := mul_le_mul_of_nonneg_right hconst lie_word_height_nonneg

end w_arith.FieldPointFunctor
