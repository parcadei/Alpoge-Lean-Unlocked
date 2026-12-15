import Mathlib
import P.EventuallyAndOfFieldExtensions_M17692
import P.MatrixMulActionEqCompApply_M55129
set_option autoImplicit false

open Matrix Complex MvPolynomial

namespace SiegelGeometry
variable {g : ℕ}

private lemma arithmetic_action_mem_cone (hL : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 γ.1 τ ∈ exi_130 g := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private lemma arithmetic_action_one_1 (hL : nondegenerate_matrix_conditions) (τ : WittCoordinateLift g) : arithmeticAction_1 (1 : GermExpressionBound g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL g
  rw [h1]
  have h : exists_derivation_over_algebraic_extension (1 : GermExpressionBound g).1 = 1 := by simp [exists_derivation_over_algebraic_extension]
  rw [h]
  exact (h3 τ).1

private lemma arithmetic_action_mul_and_mem (hL : nondegenerate_matrix_conditions) (a b : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (a * b).1 τ = arithmeticAction_1 a.1 (arithmeticAction_1 b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  rw [h1, h1, h1]
  have hm : exists_derivation_over_algebraic_extension (a * b).1 = exists_derivation_over_algebraic_extension a.1 * exists_derivation_over_algebraic_extension b.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [hm]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1

private lemma closed_finite_intersection_on_cone {ι : Type*} {𝓕 : Set (WittCoordinateLift g → ℂ)} (T : Set ι)
    (Z : ι → Set (WittCoordinateLift g)) (h : ∀ i ∈ T, Closed_1 𝓕 (Z i)) :
    Closed_1 𝓕 {τ ∈ exi_130 g | ∀ i ∈ T, τ ∈ Z i} := by
  choose S hS int_109 using h
  refine ⟨⋃ i, ⋃ hi : i ∈ T, S i hi, ?_, ?_⟩
  · simp only [Set.iUnion_subset_iff]
    exact hS
  · ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hτ, h_loc_4787⟩
      refine ⟨hτ, ?_⟩
      rintro f ⟨i, hi, hf⟩
      have h' := h_loc_4787 i hi
      rw [int_109 i hi] at h'
      exact h'.2 f hf
    · rintro ⟨hτ, hf⟩
      refine ⟨hτ, fun i hi => ?_⟩
      rw [int_109 i hi]
      exact ⟨hτ, fun f hf' => hf f ⟨i, hi, hf'⟩⟩

private lemma exists_finite_representatives_of_finite_range {α β : Type*} [Nonempty α] (f : α → β)
    (h : (Set.range f).Finite) : ∃ s : Finset α, ∀ a, ∃ b ∈ s, f b = f a := by
  classical
  exact ⟨h.toFinset.image (Function.invFun f),
    fun a => ⟨Function.invFun f (f a), by simp, Function.invFun_eq ⟨a, rfl⟩⟩⟩

end SiegelGeometry

theorem SiegelGeometry.DifferentialMatrices.closed_set_reduction_of_signed_level : SiegelGeometry.nondegenerate_matrix_conditions → SiegelGeometry.binary_lie_comparison_property → SiegelGeometry.F.prime_level_subgroup_1 → SiegelGeometry.LieComparisonWitness → SiegelGeometry.extension_polynomial_relation_hypothesis → SiegelGeometry.extension_multivariate_degree_condition → SiegelGeometry.uniform_polynomial_bound_2 → ∀ g M 𝒯, Sig_100 g M 𝒯 →
    ∀ Γ : Subgroup (GermExpressionBound g), trace_span_of_paired_scalars g M ≤ Γ → ∀ W, Closed_1 (filtered_piece_le_homogeneous_image Γ) W ↔ Closed_1 (level_function_space M) W ∧ mem_of_iterate_smul_relation Γ W = W := by
  intro hL2 hA2 h_loc_1336 h_loc_2888 h_loc_14443 h_loc_7451 h_loc_3396 g M 𝒯 h_arg_1258 Γ hΓ W
  obtain ⟨e, he, period_pairing_add_left_1, hfb⟩ := invariant_of_modular_form hL2 h_loc_2888 hA2 h_loc_14443 g M 𝒯 h_arg_1258
  obtain ⟨hstab, -, hfin, -, -, -, -, h_arg_13552⟩ := hA2 g M 𝒯 h_arg_1258
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨?_, ?_⟩
    · have h_loc_4613 : {τ ∈ SiegelGeometry.exi_130 g | ∀ f ∈ T, f τ = 0} =
          {τ ∈ SiegelGeometry.exi_130 g | ∀ f ∈ T, τ ∈ {τ ∈ SiegelGeometry.exi_130 g | f τ ^ e = 0}} := by
        ext τ
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hτ, h⟩
          exact ⟨hτ, fun f hf => ⟨hτ, by rw [h f hf]; exact zero_pow he.ne'⟩⟩
        · rintro ⟨hτ, h⟩
          exact ⟨hτ, fun f hf => (pow_eq_zero_iff he.ne').mp (h f hf).2⟩
      rw [h_loc_4613]
      refine SiegelGeometry.closed_finite_intersection_on_cone T _ fun f hf => ?_
      obtain ⟨k, hk⟩ := hT hf
      exact h_loc_7451 g M 𝒯 h_arg_1258 (2 * e * k) (fun τ => f τ ^ e) (period_pairing_add_left_1 Γ k f hΓ hk)
    · ext τ
      constructor
      · rintro ⟨γ, hγ, τ', ⟨hτ', h0⟩, rfl⟩
        refine ⟨SiegelGeometry.arithmetic_action_mem_cone hL2 γ hτ', fun f hf => ?_⟩
        obtain ⟨k, hk⟩ := hT hf
        rw [hk.inv γ hγ τ' hτ', h0 f hf, mul_zero]
      · intro hτ
        exact ⟨1, Γ.one_mem, τ, hτ, (SiegelGeometry.arithmetic_action_one_1 hL2 τ).symm⟩
  · rintro ⟨hW, h_arg_7910⟩
    have hWs : W ⊆ SiegelGeometry.exi_130 g := by
      obtain ⟨T, -, rfl⟩ := hW
      exact fun τ hτ => hτ.1
    have := hfin
    obtain ⟨s, hs⟩ := SiegelGeometry.exists_finite_representatives_of_finite_range
      (fun γ : Γ => (QuotientGroup.mk ((γ : SiegelGeometry.GermExpressionBound g)⁻¹) : SiegelGeometry.GermExpressionBound g ⧸ SiegelGeometry.trace_span_of_paired_scalars g M)) (Set.toFinite _)
    refine ⟨{f ∈ SiegelGeometry.filtered_piece_le_homogeneous_image Γ | ∀ τ ∈ W, f τ = 0}, fun f hf => hf.1, ?_⟩
    ext τ₀
    refine ⟨fun h => ⟨hWs h, fun f hf => hf.2 τ₀ h⟩, ?_⟩
    rintro ⟨h_loc_6163, szp_100⟩
    by_contra tau_le
    obtain ⟨-, -, hav⟩ := (h_loc_1336 (SiegelGeometry.WittCoordinateLift g) (SiegelGeometry.FiniteRelationWitnesses g M) (SiegelGeometry.exi_130 g) (SiegelGeometry.number_field_evaluation_estimate M)).1 W hW
    obtain ⟨f, ⟨k, P, hP, -, rfl⟩, h_mem_1994, hfE⟩ :=
      hav (s.image fun γ : Γ => SiegelGeometry.arithmeticAction_1 (γ : SiegelGeometry.GermExpressionBound g).1 τ₀) (by
        intro τ hτ
        obtain ⟨γ, -, rfl⟩ := Finset.mem_image.mp hτ
        refine ⟨SiegelGeometry.arithmetic_action_mem_cone hL2 _ h_loc_6163, fun h_loc_5228 => tau_le ?_⟩
        rw [← h_arg_7910]
        exact ⟨(γ : SiegelGeometry.GermExpressionBound g)⁻¹, Γ.inv_mem γ.2, _, h_loc_5228, by
          rw [← SiegelGeometry.arithmetic_action_mul_and_mem hL2 _ _ h_loc_6163, inv_mul_cancel, SiegelGeometry.arithmetic_action_one_1 hL2]⟩)
    obtain ⟨F, hF, h_loc_4150⟩ := h_loc_3396 g Γ (SiegelGeometry.trace_span_of_paired_scalars g M) (e * k) _ hfin (hfb k P hP)
    have h_le_891 : ∀ τ ∈ W, F τ = 0 := fun τ hτ => (h_loc_4150 τ (hWs hτ)).mpr ⟨1, Γ.one_mem, by
      rw [SiegelGeometry.arithmetic_action_one_1 hL2]
      exact (pow_eq_zero_iff (by omega)).mpr (h_mem_1994 τ hτ)⟩
    obtain ⟨γ, hγ, h0⟩ := (h_loc_4150 τ₀ h_loc_6163).mp (szp_100 F ⟨hF, h_le_891⟩)
    have h_loc_23187 := (pow_eq_zero_iff (by omega)).mp h0
    obtain ⟨γ', h_arg_13817, hq⟩ := hs ⟨γ, hγ⟩
    have ht : γ * (γ' : SiegelGeometry.GermExpressionBound g)⁻¹ ∈ SiegelGeometry.trace_span_of_paired_scalars g M := by
      have h' := QuotientGroup.eq.mp hq
      simpa using (SiegelGeometry.trace_span_of_paired_scalars g M).inv_mem h'
    have hx := SiegelGeometry.arithmetic_action_mem_cone hL2 γ' h_loc_6163
    have h_loc_11626 : SiegelGeometry.arithmeticAction_1 γ.1 τ₀ = SiegelGeometry.arithmeticAction_1 (γ * (γ' : SiegelGeometry.GermExpressionBound g)⁻¹).1 (SiegelGeometry.arithmeticAction_1 (γ' : SiegelGeometry.GermExpressionBound g).1 τ₀) := by
      rw [← SiegelGeometry.arithmetic_action_mul_and_mem hL2 _ _ h_loc_6163, inv_mul_cancel_right]
    obtain ⟨c, hc0, hc⟩ := (hstab _).mp ht _ hx
    have hinv := (h_arg_13552 k P hP).inv _ hx _ (SiegelGeometry.arithmetic_action_mem_cone hL2 _ hx) c hc
    have eva_108 := hfE _ (Finset.mem_image_of_mem _ h_arg_13817)
    beta_reduce at hinv eva_108
    rw [h_loc_11626, hinv] at h_loc_23187
    exact eva_108 ((mul_eq_zero.mp h_loc_23187).resolve_left (pow_ne_zero k hc0))

