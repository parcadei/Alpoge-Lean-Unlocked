module

public import P.BoundedPolynomialPresentation_M34677

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)

private theorem map_coordinate_eval {p : ℕ} [Fact p.Prime] {K L S S' : Type} [Field K] [CommRing S]
    [CommRing S'] [Algebra K S] [Algebra K S'] (g : S →ₐ[K] S') (z : WittCoordinateLift p L S)
    (A : Pol_101 K fun _ : L => 2) :
    g (ev K _ z A) = ev K _ (fun l => WittVector.map (g : S →+* S') (z l)) A := by
  rw [ev, ← AlgHom.comp_apply, comp_aeval]
  simp [ev, WittVector.map_coeff]

private theorem ev_eq_of_truncate_eq {p : ℕ} [Fact p.Prime] {K L S : Type} [Field K] [CommRing S]
    [Algebra K S] {z w : WittCoordinateLift p L S} (h : ∀ l, ∀ j < 2, (z l).coeff j = (w l).coeff j)
    (A : Pol_101 K fun _ : L => 2) : ev K _ z A = ev K _ w A := by
  unfold ev
  congr 2
  funext v
  exact h _ _ v.2

private theorem ev_variable {p : ℕ} [Fact p.Prime] {K L S : Type} [Field K] [CommRing S] [Algebra K S]
    (z : WittCoordinateLift p L S) (v : RelationTerm fun _ : L => 2) : ev K _ z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

private theorem witt_eval_of_positive_support_degree {p : ℕ} [Fact p.Prime] {ι κ S : Type} [Fintype κ]
    [CommRing S] (z : WittCoordinateLift p (ι ⊕ Option κ) S) (hz : ∀ i, (z (.inr (some i))).coeff 0 = 0)
    (f : MvPolynomial (ι ⊕ Option κ) ℤ)
    (hf : ∀ m ∈ f.support, 1 ≤ ∑ i, m (.inr (some i))) : (aeval z f).coeff 0 = 0 := by
  have h : (aeval z f).coeff 0 = aeval (fun l => (z l).coeff 0) f := by
    change (WittVector.constantCoeff (p := p) (R := S)).toIntAlgHom (aeval z f) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  rw [h, aeval_def, eval₂_eq]
  refine Finset.sum_eq_zero fun m hm => ?_
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 (hf m hm))
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi)
    (by rw [hz, zero_pow hi]))

theorem multivariate_polynomial_condition_19 : polynomial_conversion_condition_5 := by
  intro hC _ ι κ _ _ c p _ S K _ _ x hx A
  have com_102 : ∀ (F : MvPolynomial ι ℤ) (j : ℕ), j < 2 →
      ev K _ x ((aeval_witt_coordinates p K F).coeff j) = (aeval x F).coeff j :=
    fun F j hj => (hC p K ι F).2.2 K x j hj
  let χ : Polynomial (Polynomial (AnalyticCoordinateData K 2 ι)) →ₐ[K] Polynomial (Polynomial K) :=
    Polynomial.mapAlgHom (Polynomial.mapAlgHom (ev K _ x))
  let Q : WittCoordinateLift p (ι ⊕ Option κ) (Polynomial (Polynomial K)) :=
    fun l => WittVector.map (χ : _ →+* _) (S.iterated_polynomial_witt_lift K l)
  have hy : ∀ i, (Q (.inr (some i))).coeff 0 = 0 := by
    intro i
    dsimp only [Q, BoundedPolynomialPresentation.iterated_polynomial_witt_lift]
    rw [WittVector.map_teichmuller, WittVector.teichmuller_coeff_zero]
    have h0 : ev K _ x ((aeval_witt_coordinates p K (S.ρ i)).coeff 0) = 0 := by
      rw [com_102 _ 0 (by norm_num), hx.1 _ ⟨i, rfl⟩]
      simp
    simp [χ, h0]
  have hη : ∀ l, ev K _ Q ((aeval_witt_coordinates p K (S.η l)).coeff 0) = 0 := fun l => by
    rw [(hC p K (ι ⊕ Option κ) (S.η l)).2.2 _ Q 0 (by norm_num)]
    exact witt_eval_of_positive_support_degree Q hy _ fun m hm => (S.support l m hm).1
  have hF : χ (ev K _ (S.iterated_polynomial_witt_lift K) (S.shift K A)) =
      Polynomial.C (Polynomial.C (ev K _ x A)) := by
    have finite_group_eq : Polynomial.C (Polynomial.C (ev K _ x A)) =
        Algebra.ofId K (Polynomial (Polynomial K)) (ev K _ x A) := by
      simp [Polynomial.algebraMap_apply]
    rw [map_coordinate_eval χ, BoundedPolynomialPresentation.shift, map_coordinate_eval (ev K _ Q), finite_group_eq, map_coordinate_eval]
    refine ev_eq_of_truncate_eq (fun l j hj => ?_) A
    rw [map_add, WittVector.map_teichmuller, RingHom.coe_coe, hη, WittVector.teichmuller_zero,
      add_zero]
    simp only [WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk, hj, ↓reduceDIte, RingHom.coe_coe]
    refine (ev_variable (K := K) _ _).trans ?_
    dsimp only [Q, BoundedPolynomialPresentation.iterated_polynomial_witt_lift]
    simp only [WittVector.map_coeff, χ, Polynomial.coe_mapAlgHom, Polynomial.map_C, exists_universal_support_polynomial,
      WittVector.coeff_mk, hj, ↓reduceDIte, RingHom.coe_coe, RingHom.comp_apply]
    simp only [Algebra.ofId_apply, Polynomial.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact congrArg (fun a => Polynomial.C (Polynomial.C a)) (ev_variable (K := K) x _)
  have hdx : ev K _ x ((aeval_witt_coordinates p K S.Δ).coeff 0) = (aeval x S.Δ).coeff 0 :=
    com_102 _ 0 (by norm_num)
  have h_loc_5629 : ∀ j, ev K _ x (Polynomial.eval ((aeval_witt_coordinates p K S.Δ).coeff 0)
      (Polynomial.reflect (2 * p) ((ev K _ (S.iterated_polynomial_witt_lift K) (S.shift K A)).coeff j))) =
      Polynomial.eval ((aeval x S.Δ).coeff 0) (Polynomial.reflect (2 * p)
        ((Polynomial.C (Polynomial.C (ev K _ x A))).coeff j)) := by
    intro j
    rw [← hF, ← hdx]
    have h := Polynomial.eval₂_at_apply (p := Polynomial.reflect (2 * p)
      ((ev K _ (S.iterated_polynomial_witt_lift K) (S.shift K A)).coeff j))
      (ev K (fun _ : ι => 2) x : _ →+* K) ((aeval_witt_coordinates p K S.Δ).coeff 0)
    rw [RingHom.coe_coe] at h
    rw [← h, ← Polynomial.eval_map, ← Polynomial.reflect_map]
    simp [χ, Polynomial.coeff_map]
  rw [BoundedPolynomialPresentation.exists_uniform_growth_exponent, map_sum, Finset.sum_congr rfl fun j _ => h_loc_5629 j,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (Fact.out : p.Prime).pos)
      fun j _ hj => by simp [Polynomial.coeff_C, hj]]
  rw [Polynomial.coeff_C_zero, Polynomial.reflect_C, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, mul_comm]

end w_arith.scalar_extension_condition_1.EffectiveForm_1
