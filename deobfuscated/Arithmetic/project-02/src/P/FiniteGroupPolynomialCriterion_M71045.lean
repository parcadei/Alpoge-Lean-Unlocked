import P.ResidueBasisLifts_M35447
import P.ResidueCongrMul_M50120

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

open Module

namespace FiniteGroup

theorem independent_iff_common_kernel_trivial {k V ι : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Fintype ι] (φ : ι → Module.Dual k V)
    (h : finrank k V = Fintype.card ι) :
    (∀ c : ι → k, ∑ i, c i • φ i = 0 → c = 0) ↔ ∀ q : V, (∀ i, φ i q = 0) → q = 0 := by
  classical
  constructor
  · intro hc q hq
    let T : (ι → k) →ₗ[k] Module.Dual k V :=
      ∑ i, (LinearMap.proj i : (ι → k) →ₗ[k] k).smulRight (φ i)
    have hT : ∀ c, T c = ∑ i, c i • φ i := by
      intro c
      simp [T, LinearMap.sum_apply]
    have hinj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c h0
      exact hc c (by rw [← hT]; exact h0)
    have hdim : finrank k (ι → k) = finrank k (Module.Dual k V) := by
      rw [Module.finrank_fintype_fun_eq_card, Subspace.dual_finrank_eq, h]
    have hsurj : Function.Surjective T :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    rw [← Module.forall_dual_apply_eq_zero_iff k q]
    intro f
    obtain ⟨c, rfl⟩ := hsurj f
    rw [hT, LinearMap.sum_apply]
    simp [hq]
  · intro hq c hc
    let L : V →ₗ[k] (ι → k) := LinearMap.pi φ
    have hinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro q h0
      exact hq q fun i => congrFun h0 i
    have hdim : finrank k V = finrank k (ι → k) := by
      rw [Module.finrank_fintype_fun_eq_card, h]
    have hsurj : Function.Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    funext j
    obtain ⟨q, hq'⟩ := hsurj (Pi.single j 1)
    have wed_100 : ∀ i, φ i q = (Pi.single j (1 : k) : ι → k) i := fun i => congrFun hq' i
    have h1 := LinearMap.congr_fun hc q
    rw [LinearMap.sum_apply] at h1
    simp only [LinearMap.smul_apply, wed_100, smul_eq_mul, LinearMap.zero_apply] at h1
    simpa [Pi.single_apply] using h1

end FiniteGroup

open FiniteGroup in
theorem finite_group_polynomial_criterion : intermediate_field_polynomial_specialization := by
  intro hL hP k F _ _ _ _ X ι _ d a hg hcard hlift
  obtain ⟨_, θ, galois_compatibility_of_surjective_hom, exists_chain_preimage, -, -⟩ := hP k F X
  have : FiniteDimensional k (X.R 2 0) := hL.field_algebra_condition_18 k F _
  have exists_weighted_homogeneous_monic_relation : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 2 < ((2 : ℤ) • X.K + 0).finrank_adjoin_le_card_of_galois_labels := by
    rw [add_zero, CartierDivisor.integral_relation_over_fraction_field, hL.algebraic_extension_condition_2 k F X]
    omega
  have hdim : finrank k (X.R 2 0) = Fintype.card ι := by
    have h1 : (finrank k (X.R 2 0) : ℤ) = ((2 : ℤ) • X.K + 0).finrank_adjoin_le_card_of_galois_labels + 1 - prime_matrix_condition_of_siegel_geometry k F :=
      hL.field_algebra_condition_16 k F _ exists_weighted_homogeneous_monic_relation
    rw [add_zero, CartierDivisor.integral_relation_over_fraction_field, hL.algebraic_extension_condition_2 k F X] at h1
    omega
  have key := independent_iff_common_kernel_trivial (fun i => θ (d i)) hdim
  have hθ : ∀ c : ι → k, θ (∑ i, c i • d i) = ∑ i, c i • θ (d i) := by
    intro c
    simp
  constructor
  · intro h q hq hz
    have hc : ∀ c : ι → k, ∑ i, c i • θ (d i) = 0 → c = 0 := fun c hc =>
      h c ((exists_chain_preimage _).mp (by rw [hθ]; exact hc))
    have h0 := key.mp hc ⟨q, hq⟩ fun i => (galois_compatibility_of_surjective_hom (d i) (a i) (hlift i) ⟨q, hq⟩).symm.trans (hz i)
    exact congrArg Subtype.val h0
  · intro h c hc
    refine key.mpr (fun q hz => Subtype.ext (h q.1 q.2 fun i => ?_)) c ?_
    · exact (galois_compatibility_of_surjective_hom (d i) (a i) (hlift i) q).trans (hz i)
    · rw [← hθ]
      exact (exists_chain_preimage _).mpr hc

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
