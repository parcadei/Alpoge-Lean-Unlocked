module
public import P.LangSilvermanConstantNeBotOfRegular_M95310
public import P.IntegralIntegerConditionHolds_M28082

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open Module NumberField Neron_1

namespace number_field_descent_condition_1

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem exists_proper_flat_specialization (a : K →+* base_field) (hs : Function.Surjective (algebraMap K E)) {g : ℕ} (hg : g = 0)
    (φ : E) (x : Fin g → E) (hφ : φ ≠ 0) :
    ∃ ψ : E →+* base_field, ProperFlatModel a ψ ∧ lattice_matrix_condition (ψ φ) (ψ ∘ x) := by
  subst hg
  let e : K ≃+* E := RingEquiv.ofBijective (algebraMap K E) ⟨(algebraMap K E).injective, hs⟩
  let ψ : E →+* base_field := a.comp e.symm.toRingHom
  have h_loc_7902 : ∀ k, ψ (algebraMap K E k) = a k := fun k => by
    simp only [ψ, RingHom.comp_apply]
    congr 1
    exact e.symm_apply_apply k
  have h_ne_zero_999 : ψ φ ≠ 0 := (map_ne_zero ψ).mpr hφ
  refine ⟨ψ, ⟨RingHom.ext fun k => h_loc_7902 k, ?_, ?_⟩, ?_⟩
  · have h₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
    have heq : (letI := (algebraMap K E).toAlgebra; letI := (algebraMap base_field base_field).toAlgebra
        ∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent base_field (ψ ∘ y)) =
        (∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent base_field (ψ ∘ y)) := by
      rw [h₁]
    refine heq.mpr fun n y hy => ?_
    have hfin : finrank K E = 1 :=
      (LinearEquiv.finrank_eq (AlgEquiv.ofBijective (Algebra.ofId K E)
        ⟨(algebraMap K E).injective, hs⟩).toLinearEquiv).symm.trans (Module.finrank_self K)
    haveI : Module.Finite K E := Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
    have hn : n ≤ 1 := by simpa [hfin] using hy.fintype_card_le_finrank
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact linearIndependent_empty_type
    · rw [linearIndependent_unique_iff] at hy ⊢
      exact (map_ne_zero ψ).mpr hy
  · exact eq_top_iff.mpr fun z _ => Subfield.subset_closure (Or.inl ⟨z, rfl⟩)
  · refine ⟨(ψ φ)⁻¹, {{1}}, inv_ne_zero h_ne_zero_999, fun O => ⟨{1}, Finset.mem_singleton_self _, by simp⟩,
      fun S hS => ?_⟩
    rw [Finset.mem_singleton] at hS
    subst hS
    refine ⟨1, fun _ => 1, fun _ => ψ ∘ x, fun _ => ⟨by simp, fun i => i.elim0⟩, ?_⟩
    simp [gram_form_eq_quadratic_of_sum, inv_mul_cancel₀ h_ne_zero_999]

section h_arg_9921

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra base_field F]
  {a : L →+* base_field} {ψ : K →+* F} {g : ℕ}

theorem flat_model_function_field_bound (hL : additive_lattice_condition) (hB : integral_subgroup_condition) (hψ : ProperFlatModel a ψ) (m : AffineFunctionFieldModel L K g)
    (σ : base_field →+* ℂ) : m.archimedean_contribution (σ.comp a) = archimedean_height σ (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  obtain ⟨hbasis, hnorm⟩ := (hL L K g).1 m
  have eva_108 : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  rw [← hnorm (σ.comp a)]
  exact ((hB L K F a ψ hψ g _ _).2 hbasis eva_108 σ).symm

theorem affine_model_of_proper_flat (hL : additive_lattice_condition) (hB : integral_subgroup_condition) (hψ : ProperFlatModel a ψ) (m : AffineFunctionFieldModel L K g)
    (hm : m.Regular_1) : plane_parametrization_condition (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  have eva_108 : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  refine ⟨(hB L K F a ψ hψ g (m.coeff : K) _).1.mp ((hL L K g).1 m).1, (map_ne_zero ψ).mpr eva_108, fun σ => ?_⟩
  rw [← flat_model_function_field_bound hL hB hψ m σ]
  exact hm _

end h_arg_9921

end number_field_descent_condition_1

public theorem auxiliary_bound_condition_holds_1 : auxiliary_bound_condition_5 := by
  intro h_loc_18930 hAB intermediate_field_matrix_2 hN h_loc_22687 h_mem_2328 h_loc_12512 R C C' int_109 hLog K _ A m hm
  obtain ⟨S, hS⟩ := (h_loc_22687 K A).2
  have height_linear_forms_le := hLog 0 K A S hS m hm
  have hcov : ∃ (F : Type) (_ : Field F) (_ : Algebra base_field F) (ψ : A.coordinate_field_of_two_families →+* F),
      ProperFlatModel (algebraMap K base_field) ψ ∧ lattice_matrix_condition (ψ m.coeff) (fun j => ψ (m.coord j)) := by
    rcases Nat.eq_zero_or_pos A.dim with h0 | hg
    · have hs := ((h_loc_22687 K A).1 h0).2
      have eva_108 : (m.coeff : A.coordinate_field_of_two_families) ≠ 0 := by simpa using m.coeff_ne_zero
      obtain ⟨ψ, hψ, hc⟩ := number_field_descent_condition_1.exists_proper_flat_specialization (algebraMap K base_field) hs h0 _
        (fun j => (m.coord j : A.coordinate_field_of_two_families)) eva_108
      exact ⟨base_field, inferInstance, inferInstance, ψ, hψ, hc⟩
    · obtain ⟨_, τ, μ, u, W, T, hμ, hτ, hW, hu, hzar, -⟩ := int_109 0 K A
      obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, h_arg_14555, h_arg_480, h_arg_4438, _c, hψ, commuting_matrix_polynomial_relation, -⟩ :=
        hN A.dim μ 2 two_pos K A (algebraMap K base_field) τ u W T hg hμ even_two hτ hW hu hzar
      have hreg := number_field_descent_condition_1.affine_model_of_proper_flat h_loc_18930 hAB hψ m hm
      obtain ⟨c₁, hc₁⟩ := (commuting_matrix_polynomial_relation.2.2 _ _).1 hreg
      exact ⟨F, inferInstance, inferInstance, ψ, hψ,
        intermediate_field_matrix_2.1 F F (AlgHom.id base_field F) A.dim φ₀ x₀ _ _ c₁ commuting_matrix_polynomial_relation.2.1 hc₁⟩
  obtain ⟨F, _, _, ψ, hψ, hc⟩ := hcov
  have hbot := h_mem_2328 K A.coordinate_field_of_two_families F (algebraMap K base_field) ψ hψ A.dim m hm hc
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have htop : m.lang_silverman_constant ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) height_linear_forms_le
  refine ⟨m.lang_silverman_constant.toReal / finrank ℚ K, ?_, fun H hH => ?_⟩
  · have h : (finrank ℚ K : ℝ) * (m.lang_silverman_constant.toReal / finrank ℚ K) = m.lang_silverman_constant.toReal := by
      field_simp
    rw [h, EReal.coe_toReal htop hbot]
  · have hlb := h_loc_12512 A.dim K A.coordinate_field_of_two_families m H
      (fun y hy => integral_integer_condition_holds K A y hy.isIntegral) hm hH
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hlb
    rw [div_le_iff₀ hd]
    linarith

end w_arith.AbelianHeights_1.Dual
