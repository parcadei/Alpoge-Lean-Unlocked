module
public import P.DerivationEqSumBasisCoordinates_M98144

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open Module

theorem coordinate_basis_reconstruction {K : Type} [Field K] {n m : ℕ} (N : Submodule K (Fin n → K))
    (e : Fin m → Fin n → K) (σ : Fin m → Fin n) (he : ∀ s, e s ∈ N)
    (h_loc_19121 : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (hlo_136 : ∀ v ∈ N, v = ∑ s, v (σ s) • e s) : finrank K N = m := by
  let f : N →ₗ[K] (Fin m → K) := (LinearMap.funLeft K K σ).comp N.subtype
  have hinj : Function.Injective f := by
    intro v w h
    have h' : ∀ s, (v : Fin n → K) (σ s) = (w : Fin n → K) (σ s) := fun s => congrFun h s
    apply Subtype.ext
    rw [hlo_136 v v.2, hlo_136 w w.2]
    simp only [h']
  have hsurj : Function.Surjective f := by
    intro c
    refine ⟨⟨∑ s, c s • e s, N.sum_mem fun s _ => N.smul_mem _ (he s)⟩, ?_⟩
    funext s'
    simp [f, LinearMap.funLeft_apply, Finset.sum_apply, h_loc_19121]
  rw [(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fin_fun]

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {h_arg_4678 : Type}
  {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousMatrixFamily ρ} {Z : PointedFieldExtension k r}

namespace PointedFieldExtension

theorem tangent_minor_identity {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (log_height_rat_cast_le_1 : ∀ I, Z.tangent_minor_cross_identity ω I₀ I = (Matrix.of fun i p => Z.gram_form_eq_quadratic_of_sum ω (I i) (δ p)).det)
    (com_102 : ∀ a p, Z.gram_form_eq_quadratic_of_sum ω a (δ p) = Z.tangent_minor_cross_identity ω I₀ (Function.update I₀ p a)) {m : ℕ}
    (e : Fin m → Fin Z.n → Z.K) (σ : Fin m → Fin Z.n)
    (he : ∀ s a q, ∑ p, e s p * δ p (Z.gram_form_eq_quadratic_of_sum ω a (δ q)) = 0)
    (h_loc_19121 : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (hlo_136 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.gram_form_eq_quadratic_of_sum ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s) :
    finrank Z.K ↥(⨅ I, LinearMap.ker (derivation_eval_linear_map (Z.tangent_minor_cross_identity ω I₀ I))) = m := by
  set M := ⨅ I, LinearMap.ker (derivation_eval_linear_map (Z.tangent_minor_cross_identity ω I₀ I)) with hM
  set N := derivation_coordinate_span (fun p => δ p) fun matrix_relation_of_mem : Fin ω.g × Fin Z.n =>
    Z.gram_form_eq_quadratic_of_sum ω matrix_relation_of_mem.1 (δ matrix_relation_of_mem.2) with hN
  have exi_115 : ∀ (X : Derivation ℚ Z.K Z.K) y, X y = ∑ p, δ.equivFun X p * δ p y := by
    intro X y
    rw [← derivation_pairing_apply y X]
    conv_lhs => rw [← δ.sum_equivFun X]
    simp only [map_sum, map_smul, derivation_pairing_apply, smul_eq_mul]
  have hmem : ∀ X, X ∈ M ↔ δ.equivFun X ∈ N := by
    intro X
    rw [hM, Submodule.mem_iInf]
    simp only [LinearMap.mem_ker, derivation_pairing_apply]
    rw [tangent_minor_update (δ := ⇑δ) log_height_rat_cast_le_1 com_102 X, hN, mem_kernel_iff_sum_eq_zero, Prod.forall]
    simp only [exi_115 X]
  have is_unit_of_matrix_base_change : M.map (δ.equivFun : Derivation ℚ Z.K Z.K →ₗ[Z.K] (Fin Z.n → Z.K)) = N := by
    ext u
    rw [Submodule.mem_map_equiv, hmem, LinearEquiv.apply_symm_apply]
  rw [← LinearEquiv.finrank_map_eq δ.equivFun M, is_unit_of_matrix_base_change]
  exact coordinate_basis_reconstruction N e σ (fun s => mem_kernel_iff_sum_eq_zero.2 fun matrix_relation_of_mem => he s matrix_relation_of_mem.1 matrix_relation_of_mem.2)
    h_loc_19121 fun u hu => hlo_136 u fun a q => mem_kernel_iff_sum_eq_zero.1 hu (a, q)

end PointedFieldExtension

end Corollaries_1.GeneratedCotangent_1
