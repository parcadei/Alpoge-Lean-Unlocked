module
public import P.PartialPolynomialTransform_M48761

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

namespace intermediate_polynomial_reduction_1

theorem eval_after_partial_specialization {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A) (y : ι → S)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    eval₂ ψ y (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (ψ ∘ c) y) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact map_intCast (eval₂Hom ψ y) a
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem map_partial_specialization {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    map ψ (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (fun k => C (ψ (c k))) X) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem partial_transform_map {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S] (ψ : R →+* S)
    (T : Finset ι) (ρ : ι → MvPolynomial ι R) :
    partial_polynomial_transform T (fun i => map ψ (ρ i)) = map ψ (partial_polynomial_transform T ρ) := by
  unfold partial_polynomial_transform
  refine Eq.trans ?_ (RingHom.map_det (map ψ) _).symm
  congr 1
  funext i j
  exact pderiv_map

end intermediate_polynomial_reduction_1

open intermediate_polynomial_reduction_1 in
theorem intermediate_polynomial_reduction_holds : intermediate_polynomial_reduction_1 := by
  intro dif_105 h_loc_3218 hlift K F π ι _ _ _ _ _ z p T ρ x hp h_mem_1736 het
  classical
  let c : π → z.A := fun k => ⟨p k, hp k⟩
  let h_loc_17941 : ι → MvPolynomial ι z.A := fun i => aeval (Sum.elim (fun k => C (c k)) X) (ρ i)
  have com_102 : (fun k => C (z.φ (c k))) = fun k => (C ((z.val ∘ p) k) : MvPolynomial ι F) := by
    funext k
    simp [c, FieldValuedPoint.val, hp k]
  have is_unit_of_matrix_base_change : (fun i => map z.φ (h_loc_17941 i)) = fun i => exponential_integrability_inequality.subst (z.val ∘ p) (ρ i) := by
    funext i
    simp only [h_loc_17941, map_partial_specialization, com_102, exponential_integrability_inequality.subst]
  have h_loc_21108 : ∀ f : MvPolynomial ι z.A, aeval x (map z.φ f) = eval₂ z.φ x f := by
    intro f
    simp [aeval_def, eval₂_map]
  have heval : ∀ i, eval₂ z.φ x (h_loc_17941 i) = aeval x (exponential_integrability_inequality.subst (z.val ∘ p) (ρ i)) := by
    intro i
    rw [← congrFun is_unit_of_matrix_base_change i, h_loc_21108]
  set P := RingHom.ker (eval₂Hom z.φ x) with hP
  have hPprime : P.IsPrime := RingHom.ker_isPrime _
  have hmem : ∀ i ∉ T, h_loc_17941 i ∈ P := by
    intro i hi
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, heval i]
    exact het.1 i hi
  have h_loc_2086 : partial_polynomial_transform T h_loc_17941 ∉ P := by
    intro h
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, ← h_loc_21108, ← partial_transform_map, is_unit_of_matrix_base_change] at h
    exact dif_105 ι F F T _ x het h
  obtain ⟨q, hq, h_loc_17231, h_lt_1147, h_loc_17165⟩ := h_loc_3218 ι z.A T h_loc_17941 P hPprime hmem h_loc_2086
  obtain ⟨K', _, _, x', z', hloc, hA, hx, house_zero_2, hind, hadj⟩ := hlift K F ι z T x q hq h_mem_1736 h_loc_17231 h_loc_17165
  refine ⟨K', inferInstance, inferInstance, x', z', hloc, hA, hx, fun i hi => ?_, hind, hadj⟩
  have h := house_zero_2 (h_loc_17941 i) (h_lt_1147 i hi)
  rwa [eval_after_partial_specialization] at h

end w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
