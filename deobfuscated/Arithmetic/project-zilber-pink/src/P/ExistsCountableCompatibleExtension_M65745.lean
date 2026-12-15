import Mathlib
import P.ExistsSymplecticActionWithShift_M65277

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

private lemma analytic_coordinates_of_surjection {E κ κ' : Type} {D : Set E} {b : E → κ → ℂ} {b' : E → κ' → ℂ}
    (τ : κ' → κ) (hτ : Function.Surjective τ) (hb : ∀ w o, b' w o = b w (τ o))
    (h : analytic_coordinates_on D b') : analytic_coordinates_on D b := by
  intro P hP
  have hσ : Function.Injective (Function.surjInv hτ) := Function.injective_surjInv hτ
  apply MvPolynomial.rename_injective _ hσ
  rw [map_zero]
  apply h
  intro w hw
  rw [MvPolynomial.eval_rename]
  have hc : b' w ∘ Function.surjInv hτ = b w := by
    funext x
    simp [hb, Function.surjInv_eq hτ]
  rw [hc]
  exact hP w hw

private lemma analytic_coordinate_condition_reindex {E κ κ' : Type} {D : Set E} {b : E → κ → ℂ} {b' : E → κ' → ℂ}
    {φ : E → ℂ} (σ : κ → κ') (hσ : Function.Injective σ) (hb : ∀ w i, b w i = b' w (σ i))
    (h : has_polynomial_relation_on D b φ) : has_polynomial_relation_on D b' φ := by
  obtain ⟨P, hP0, hP⟩ := h
  refine ⟨P.map (MvPolynomial.rename σ).toRingHom, ?_, fun w hw => ?_⟩
  · exact (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective σ hσ)).2 hP0
  · have hc : (MvPolynomial.eval (b' w)).comp (MvPolynomial.rename σ).toRingHom =
        MvPolynomial.eval (b w) := by
      ext p <;> simp [hb]
    have := hP w hw
    simp only [residue_weighted_subobject, Polynomial.map_map] at this ⊢
    rwa [← hc] at this

private lemma analytic_coordinates_option {E κ : Type} {D : Set E} {b : E → κ → ℂ} {φ : E → ℂ}
    (hφ : ¬ has_polynomial_relation_on D b φ) :
    analytic_coordinates_on D (fun w (o : Option κ) => Option.elim o (φ w) (b w)) := by
  intro P hP
  by_contra eva_108
  apply hφ
  refine ⟨MvPolynomial.optionEquivLeft ℂ κ P, ?_, fun w hw => ?_⟩
  · exact fun h0 => eva_108 ((MvPolynomial.optionEquivLeft ℂ κ).injective (by rw [h0, map_zero]))
  · rw [residue_weighted_subobject, ← MvPolynomial.optionEquivLeft_elim_eval]
    exact hP w hw

private lemma analytic_coordinate_projection_1 {E κ : Type} (D : Set E) (b : E → κ → ℂ) (i : κ) :
    has_polynomial_relation_on D b fun w => b w i :=
  ⟨Polynomial.X - Polynomial.C (MvPolynomial.X i), Polynomial.X_sub_C_ne_zero _,
    fun w _ => by simp [residue_weighted_subobject]⟩

private lemma exists_countable_compatible_extension {E ι d : Type} [Fintype ι] (D : Set E) (f : E → ι → ℂ) (a : E → d → ℂ)
    (ha : analytic_coordinates_on D a) : ∃ s : Finset ι,
      analytic_coordinates_on D (fun w => Sum.elim (a w) fun i : s => f w i.1) ∧
        ∀ j, has_polynomial_relation_on D (fun w => Sum.elim (a w) fun i : s => f w i.1) fun w => f w j := by
  classical
  let S := Finset.univ.powerset.filter
    fun s : Finset ι => analytic_coordinates_on D (fun w => Sum.elim (a w) fun i : s => f w i.1)
  have h0 : (∅ : Finset ι) ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.empty_subset _), ?_⟩
    refine analytic_coordinates_of_surjection (b' := a) (fun x => Sum.inl x) (fun o => ?_) (fun _ _ => rfl) ha
    rcases o with x | ⟨i, hi⟩
    · exact ⟨x, rfl⟩
    · exact absurd hi (Finset.notMem_empty i)
  obtain ⟨s, hsS, hmax⟩ := Finset.exists_max_image S Finset.card ⟨∅, h0⟩
  have hs := (Finset.mem_filter.1 hsS).2
  refine ⟨s, hs, fun j => ?_⟩
  by_cases hj : j ∈ s
  · exact analytic_coordinate_projection_1 D (fun w => Sum.elim (a w) fun i : s => f w i.1) (Sum.inr ⟨j, hj⟩)
  by_contra hφ
  let τ : Option (d ⊕ s) → d ⊕ (insert j s : Finset ι) := fun o =>
    Option.elim o (Sum.inr ⟨j, Finset.mem_insert_self j s⟩)
      (Sum.elim Sum.inl fun i => Sum.inr ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
  have hτ : Function.Surjective τ := by
    rintro (x | ⟨i, hi⟩)
    · exact ⟨some (Sum.inl x), rfl⟩
    · by_cases hij : i = j
      · subst hij
        exact ⟨none, rfl⟩
      · exact ⟨some (Sum.inr ⟨i, (Finset.mem_insert.1 hi).resolve_left hij⟩), rfl⟩
  have h_mem_1598 : insert j s ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩
    refine analytic_coordinates_of_surjection τ hτ (fun w o => ?_) (analytic_coordinates_option hφ)
    rcases o with _ | x | i <;> rfl
  have := hmax _ h_mem_1598
  rw [Finset.card_insert_of_notMem hj] at this
  omega

theorem analytic_comparison_property_holds : analytic_comparison_property := by
  intro E ι _ D f
  refine ⟨fun hD => ?_, fun d a ha => exists_countable_compatible_extension D f a ha⟩
  obtain ⟨wei_121, hw0⟩ := hD
  have ha : analytic_coordinates_on D (fun (_ : E) (x : Empty) => x.elim) := by
    intro P hP
    apply (MvPolynomial.aeval_injective_iff_of_isEmpty (R := ℂ)
      (f := fun x : Empty => x.elim)).2 (algebraMap ℂ ℂ).injective
    rw [map_zero]
    exact hP wei_121 hw0
  obtain ⟨s, hind, halg⟩ := exists_countable_compatible_extension D f _ ha
  refine ⟨s, analytic_coordinates_of_surjection (Sum.elim (fun x : Empty => x.elim) id)
    (fun i => ⟨Sum.inr i, rfl⟩) (fun w o => ?_) hind,
    fun j => analytic_coordinate_condition_reindex (b := fun w => Sum.elim (fun x : Empty => x.elim) _) (Sum.elim
      (fun x : Empty => x.elim) id) ?_ (fun w o => ?_) (halg j)⟩
  · rcases o with x | i
    · exact x.elim
    · rfl
  · rintro (x | x) (y | y) h
    · exact x.elim
    · exact x.elim
    · exact y.elim
    · exact congrArg Sum.inr h
  · rcases o with x | i
    · exact x.elim
    · rfl

end SiegelGeometry.holds_for_admissible_forms
