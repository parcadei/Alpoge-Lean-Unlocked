module
public import P.HomogeneousReductionMaps_M34499

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {σ A : Type} [CommRing A] [Algebra k A]

private theorem aeval_constant_coeff_witt (y : σ → WittVector p A) (G : MvPolynomial σ ℤ) :
    aeval (fun l => (y l).coeff 0) (map (Int.castRingHom k) G) =
      WittVector.constantCoeff (aeval y G) := by
  have : ((aeval fun l => (y l).coeff 0 : MvPolynomial σ k →ₐ[k] A) : _ →+* A).comp
      (map (Int.castRingHom k)) = WittVector.constantCoeff.comp (aeval y).toRingHom :=
    ringHom_ext (fun r => by simp) fun i => by simp [WittVector.constantCoeff_apply]
  exact RingHom.congr_fun this G

theorem polynomial_elimination_criterion : polynomial_system_hypothesis_2 := by
  intro hW p _ k _ _ 𝒞 J 𝒮 𝒜 ρ A _ _ y hy blo_104
  let ξ : 𝒮.Base →+* WittVector p A := ρ.toBase.liftOfSurjective ρ.algebra_map_surjective
    ⟨(aeval y).toRingHom, fun G hG => by
      rw [ρ.quotient_ker_eq] at hG
      exact hy G hG⟩
  have hξ (G) : ξ (ρ.toBase G) = aeval y G := RingHom.liftOfSurjective_comp_apply _ _ _ G
  have exists_det_difference_representation : RingHom.ker ρ.projection_map ≤
      RingHom.ker (aeval fun l => (y l).coeff 0 : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] A) := by
    rw [ρ.nonzero_condition]
    refine sup_le (Ideal.map_le_iff_le_comap.2 fun F hF => ?_) fun G hG => blo_104 G hG
    simp [RingHom.mem_ker, aeval_constant_coeff_witt, hy F hF]
  let x : 𝒮.Red →ₐ[k] A := ρ.projection_map.liftOfSurjective ρ.surjectivity_eq
    (aeval fun l => (y l).coeff 0) fun G hG => exists_det_difference_representation hG
  have hx (G) : x (ρ.projection_map G) = aeval (fun l => (y l).coeff 0) G :=
    AlgHom.liftOfSurjective_apply _ _ _ _ G
  have h_loc_10644 (G) : x (𝒮.red (ρ.toBase G)) = (aeval y G).coeff 0 := by
    rw [ρ.polynomial_witness, hx, aeval_constant_coeff_witt, WittVector.constantCoeff_apply]
  have hcomp : WittVector.constantCoeff.comp ξ = (x : 𝒮.Red →+* A).comp 𝒮.red := by
    ext a
    obtain ⟨G, rfl⟩ := ρ.algebra_map_surjective a
    rw [RingHom.comp_apply, RingHom.comp_apply, hξ, WittVector.constantCoeff_apply]
    exact (h_loc_10644 G).symm
  refine ⟨x, fun a => (ξ a).coeff 1, ?_, fun l => by simp [hx], h_loc_10644, fun G => by simp only [hξ]⟩
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  have : CharP A p := charP_of_injective_algebraMap' k p
  rw [← hcomp]
  exact (hW p A).comp ξ

end w_arith.AbelianHeights_1.valuation_level_condition
