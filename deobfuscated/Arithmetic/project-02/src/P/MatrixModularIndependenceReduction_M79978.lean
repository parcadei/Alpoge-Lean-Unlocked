import P.AdmissibleSubobjectAction_M14858
import P.ResidueCongrMul_M50120

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

theorem matrix_modular_independence_reduction : modular_independence_reduction_3 := by
  intro hC hP hK L Ω F _ _ _ _ _ _ t hb hg C r d₀ d a₀ a hS
  obtain ⟨-, θ, hθ, -, -, h_le_8483⟩ := hP Ω F C.X
  have hlift : ∀ i, CompatibleReductionLift (Matrix.vecCons d₀ d i) (Matrix.vecCons a₀ a i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hS.lift.1
    · simpa using hS.lift.2 i
  have galois_compatibility_of_surjective_hom : ∀ i (q : C.X.R 2 0), translated_coordinate_estimate C.X (Matrix.vecCons a₀ a i) q = θ (Matrix.vecCons d₀ d i) q :=
    fun i q => hθ _ _ (hlift i) q
  have : FiniteDimensional Ω (C.X.R 2 0) := hC.field_algebra_condition_18 Ω F _
  have exists_weighted_homogeneous_monic_relation : ((2 : ℤ) • C.X.K + 0 : CartierDivisor Ω F).finrank_adjoin_le_card_of_galois_labels = 4 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) - 4 := by
    rw [add_zero, CartierDivisor.integral_relation_over_fraction_field, hC.algebraic_extension_condition_2 Ω F C.X]; ring
  have hdim : finrank Ω (C.X.R 2 0) = r + 1 := by
    have h1 := hC.field_algebra_condition_16 Ω F ((2 : ℤ) • C.X.K + 0) (by rw [exists_weighted_homogeneous_monic_relation]; omega)
    rw [exists_weighted_homogeneous_monic_relation] at h1
    have h2 := hS.card
    show finrank Ω (galois_double_theta_translate Ω ((2 : ℤ) • C.X.K + 0)) = r + 1
    omega
  let Φ : C.X.R 2 0 →ₗ[Ω] (Fin (r + 1) → Ω) := LinearMap.pi fun i => θ (Matrix.vecCons d₀ d i)
  have hinj : Function.Injective Φ := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun q hq => ?_)
    have h0 : ∀ i, translated_coordinate_estimate C.X (Matrix.vecCons a₀ a i) q = 0 := fun i => by rw [galois_compatibility_of_surjective_hom]; exact congrFun hq i
    exact Subtype.ext (hS.inj q q.2 (by simpa using h0 0) fun i => by simpa using h0 i.succ)
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hdim, Module.finrank_fin_fun])).1 hinj
  have hN : ∀ (δ : Derivation ℤ Ω Ω) (α : Derivation ℤ F F), CompatibleReductionLift δ α → (δ t = 0 ∨ δ t = 1) →
      (∀ c, ∃ c', δ (algebraMap L Ω c) = algebraMap L Ω c') → ∀ q ∈ C.X.R 2 0, (∀ γ, C.ρ γ q = q) →
      translated_coordinate_estimate C.X α q ∈ C.N.1 := by
    intro δ α hl ht hL q hq hinv
    have hcomm := ((hK L Ω t hb C.N).2 δ ht hL).2
    rw [hθ δ α hl ⟨q, hq⟩]
    refine (hK L Ω t hb C.N).1 _ fun γ => ?_
    have := h_le_8483 (C.ρ γ) γ.toRingEquiv (C.map_aeval_eq_aeval_map_of_compatible γ) δ δ (fun c => hcomm γ c) ⟨q, hq⟩ ⟨q, hq⟩ (by
      show q = C.ρ γ q * C.X.D (C.ρ γ C.X.x) ^ 2
      rw [C.fix γ, C.X.hD, one_pow, mul_one, hinv γ])
    exact this.symm
  obtain ⟨bracket_quadratic_form_le, tangent_size_one_of_height_axioms⟩ := hsurj fun _ => 1
  have h_le_5931 : θ d₀ bracket_quadratic_form_le = 1 := congrFun tangent_size_one_of_height_axioms 0
  obtain ⟨f, hf⟩ := LinearMap.exists_extend (θ d₀)
  refine ⟨fun q hq h => hS.inj q hq (h d₀ a₀ hS.lift.1) fun i => h (d i) (a i) (hS.lift.2 i),
    fun q hq hinv => ⟨hN d₀ a₀ hS.lift.1 (Or.inr hS.map_of_equiv_add_smul.1) (fun c => ⟨0, by rw [hS.map_of_equiv_add_smul.2 c, map_zero]⟩)
      q hq hinv, fun i => hN (d i) (a i) (hS.lift.2 i) (Or.inl (hS.exi_116 i).1) (hS.exi_116 i).2 q hq hinv⟩,
    ⟨f, fun q hq => ?_, ?_⟩, ?_, ?_⟩
  · have := LinearMap.congr_fun hf ⟨q, hq⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply] at this
    rw [this]; exact (hθ d₀ a₀ hS.lift.1 ⟨q, hq⟩).symm
  · rw [eq_top_iff]; intro y _
    refine ⟨y • (bracket_quadratic_form_le : F), (C.X.R 2 0).smul_mem y bracket_quadratic_form_le.2, ?_⟩
    have := LinearMap.congr_fun hf (y • bracket_quadratic_form_le)
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply, Submodule.coe_smul] at this
    rw [this, map_smul, h_le_5931, smul_eq_mul, mul_one]
  · let B := Module.finBasisOfFinrankEq Ω (C.X.R 2 0) hdim
    refine ⟨fun j => (B j : F), ?_⟩
    rw [show (fun j => (B j : F)) = (C.X.R 2 0).subtype ∘ B from rfl, Set.range_comp, Submodule.span_image,
      B.span_eq, Submodule.map_top, Submodule.range_subtype]
  · intro e he
    have hmem : ∀ j, e j ∈ C.X.R 2 0 := fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩
    have hli : LinearIndependent Ω e := by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, he, hdim, Fintype.card_fin]
    refine ⟨hli, fun h0 => ?_, fun g => ?_⟩
    · unfold exists_section_derivative_matrix at h0
      obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have hq : Φ (∑ j, v j • ⟨e j, hmem j⟩) = 0 := by
        funext i
        have := congrFun wed_100 i
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
        simp only [Φ, LinearMap.pi_apply, map_sum, map_smul, smul_eq_mul, Pi.zero_apply]
        rw [← this]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [galois_compatibility_of_surjective_hom i ⟨e j, hmem j⟩, mul_comm]
      have tan_101 := hinj (hq.trans (map_zero Φ).symm)
      apply height_cons_one_le_sum
      have h3 : ∑ j, v j • e j = 0 := by
        have := congrArg Subtype.val tan_101
        simpa using this
      ext j
      exact Fintype.linearIndependent_iff.1 hli v h3 j
    · unfold exists_section_derivative_matrix
      have hm : (Matrix.of fun i j => translated_coordinate_estimate C.X (Matrix.vecCons a₀ a i) (∑ k, g j k • e k)) =
          (Matrix.of fun i j => translated_coordinate_estimate C.X (Matrix.vecCons a₀ a i) (e j)) * g.transpose := by
        ext i j
        have hs : ∑ k, g j k • e k ∈ C.X.R 2 0 :=
          Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hmem k)
        have lie_bracket_eq_zero_of_ne : (⟨∑ k, g j k • e k, hs⟩ : C.X.R 2 0) = ∑ k, g j k • ⟨e k, hmem k⟩ :=
          Subtype.ext (by simp)
        rw [Matrix.of_apply, show ∑ k, g j k • e k = ((⟨∑ k, g j k • e k, hs⟩ : C.X.R 2 0) : F) from rfl,
          galois_compatibility_of_surjective_hom i, lie_bracket_eq_zero_of_ne, map_sum, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul, Matrix.of_apply, galois_compatibility_of_surjective_hom i ⟨e k, hmem k⟩, Matrix.transpose_apply, mul_comm]
      rw [hm, Matrix.det_mul, Matrix.det_transpose, mul_comm]

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
