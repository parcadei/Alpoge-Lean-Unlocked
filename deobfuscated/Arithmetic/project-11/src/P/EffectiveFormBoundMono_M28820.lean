import P.SublatticeShiftAndTailConditions_M88220
import P.Jump_M41329

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1
namespace PolynomialNorms
open w_arith.V.AlgebraicSpecialization_1.PolynomialNorms
open MvPolynomial w_arith.V.EffectiveForm_1
open Fintype (card)

namespace absolute_value_bound_lift

theorem effective_form_bound_mono (exists_bihomogeneous_coordinates : bombieri_lang_height_conjecture_1) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (exists_bihomogeneous_coordinates σ σ g g' P P).1 h hP

def auxiliary_graph_polynomial {σ : Type} [Fintype σ] {d : ℕ} (x : σ → MvPolynomial (Fin d) ℤ) :
    MvPolynomial (Fin d ⊕ (σ ⊕ Fin d)) ℤ :=
  ∑ p, rename Sum.inl (x p) * X (Sum.inr (Sum.inl p))

theorem auxiliary_graph_polynomial_bounded (exists_bihomogeneous_coordinates : bombieri_lang_height_conjecture_1) {σ : Type} [Fintype σ] {d g : ℕ}
    (x : σ → MvPolynomial (Fin d) ℤ) (hx : ∀ p, Bounded_1 g (x p)) :
    Bounded_1 (g + 1 + card σ) (auxiliary_graph_polynomial x) := by
  have term : ∀ p ∈ (Finset.univ : Finset σ),
      Bounded_1 (g + 1) (rename Sum.inl (x p) * X (Sum.inr (Sum.inl p)) :
        MvPolynomial (Fin d ⊕ (σ ⊕ Fin d)) ℤ) := by
    intro p _
    obtain ⟨-, -, -, -, -, -, -, -, -, h_loc_25116, -⟩ :=
        exists_bihomogeneous_coordinates (Fin d) (Fin d ⊕ (σ ⊕ Fin d)) g g (x p) (x p)
    obtain ⟨-, -, hX, -, -, -, hmul, -⟩ := exists_bihomogeneous_coordinates (Fin d ⊕ (σ ⊕ Fin d)) (Fin d ⊕ (σ ⊕ Fin d)) g 1
      (rename Sum.inl (x p)) (X (Sum.inr (Sum.inl p)))
    exact hmul (h_loc_25116 (hx p) Sum.inl) (hX _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ :=
    exists_bihomogeneous_coordinates (Fin d ⊕ (σ ⊕ Fin d)) σ (g + 1) (g + 1) 0 0
  have := (hsum Finset.univ _ term).1
  rwa [Finset.card_univ] at this

theorem aeval_comp_alg_hom {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ B] (f : A →+* B) (v : ι → A)
    (P : MvPolynomial ι ℤ) :
    aeval (f ∘ v) P = f (aeval v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem generator_coordinates_comp_hom {d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (z : Fin d → A) :
    PolynomialNorms.exists_sum_mul_of_mem_gen (f ∘ z) = f ∘ PolynomialNorms.exists_sum_mul_of_mem_gen z := by
  funext i
  simp only [PolynomialNorms.exists_sum_mul_of_mem_gen, Function.comp_apply, ← Polynomial.coeff_map, Polynomial.map_prod,
      Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C]

theorem aeval_sum_elim_eq_map_sum_alg_equiv {σ ι A : Type} [CommRing A] {inst : Algebra ℤ (MvPolynomial σ A)}
    (e : ι → A) (R : MvPolynomial (σ ⊕ ι) ℤ) :
    aeval (Sum.elim X (C ∘ e) : σ ⊕ ι → MvPolynomial σ A) R =
      map (aeval e).toRingHom (sumAlgEquiv ℤ σ ι R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i <;> simp [hp, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem aeval_reindexed_sum_variables {σ : Type} [Fintype σ] {d : ℕ} {A : Type} [CommRing A]
    {inst : Algebra ℤ (MvPolynomial σ A)}
    (x : σ → MvPolynomial (Fin d) ℤ) (z : Fin d → A) (s : Fin d → Fin d) :
    aeval (Sum.elim ((C ∘ z) ∘ s) (Sum.elim X (C ∘ PolynomialNorms.exists_sum_mul_of_mem_gen z)) :
        Fin d ⊕ (σ ⊕ Fin d) → MvPolynomial σ A) (auxiliary_graph_polynomial x) =
      ∑ p, C (aeval (z ∘ s) (x p)) * X p := by
  simp only [auxiliary_graph_polynomial, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr,
    Sum.elim_inl]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (C ∘ z) ∘ s = (C : A →+* MvPolynomial σ A) ∘ (z ∘ s) from rfl, aeval_comp_alg_hom]

theorem kernel_generator_bound {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : G (2 * g + 1) ≤ G' g := by
  have h₀ : 2 * g + 1 ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine le_trans ?_ (hG.1.2 g)
    have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  exact hG.le (hG.1.apply_le_iterate_succ h₀) (by norm_num)

end absolute_value_bound_lift

open absolute_value_bound_lift in
theorem absolute_value_lift_estimate : PolynomialNorms.absolute_value_bound_lift := by
  intro exists_bihomogeneous_coordinates G G' hG maps g d σ _ x hd hx
  have hH : Bounded_1 (2 * g + 1) (auxiliary_graph_polynomial x) :=
    effective_form_bound_mono exists_bihomogeneous_coordinates (by omega) (auxiliary_graph_polynomial_bounded exists_bihomogeneous_coordinates x hx)
  obtain ⟨R, hR, com_102⟩ := maps (2 * g + 1) d d (σ ⊕ Fin d) Sum.inr (auxiliary_graph_polynomial x) (by omega) hH
  refine ⟨fun α => (sumAlgEquiv ℤ σ (Fin d) R).coeff α, fun α => ?_, fun A _ z α => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, co_mul_vec_eq_map_of_real_mul_vec, -⟩ :=
      exists_bihomogeneous_coordinates σ (Fin d) (G (2 * g + 1)) 0 0 0
    exact effective_form_bound_mono exists_bihomogeneous_coordinates (kernel_generator_bound hG g) (co_mul_vec_eq_map_of_real_mul_vec R hR α)
  · have hy : (Sum.elim X (C ∘ PolynomialNorms.exists_sum_mul_of_mem_gen z) : σ ⊕ Fin d → MvPolynomial σ A) ∘ Sum.inr =
      PolynomialNorms.exists_sum_mul_of_mem_gen (C ∘ z) := by
      rw [generator_coordinates_comp_hom]; rfl
    have h := com_102 (MvPolynomial σ A) (C ∘ z) (Sum.elim X (C ∘ PolynomialNorms.exists_sum_mul_of_mem_gen z)) hy
    rw [aeval_sum_elim_eq_map_sum_alg_equiv] at h
    simp only [aeval_reindexed_sum_variables] at h
    rw [← h, coeff_map]
    rfl

end ExplicitBounds_1.CountingFieldsBounds_1.PolynomialNorms
