module

public import P.ExistsBoundedRationalWitness_M52918

@[expose] public section

open scoped ENNReal
noncomputable section
namespace Ari_102
universe u

namespace int_102
variable {R : Type} [CommRing R]

theorem Sub.matrix_image_bot_eq_inf {M : int_102.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (p : Matrix ι μ R)
    (k : Matrix κ μ R) : Sub.exi_108 (Matrix.fromRows p k) (⊥ : M.Sub _) = Sub.exi_108 k ⊥ ⊓ Sub.exi_108 p ⊥ :=
  Sub.ext fun x => by
    simp only [Sub.inf_val, Submodule.mem_inf, Sub.mem_matrix_preimage_iff, Sub.bot_val, Submodule.mem_bot, arithmetic_action_from_rows,
      funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, and_comm]

theorem geodesic_functional_estimate (M N : int_102.{u} R) : ∃ (P : int_102.{u} R) (φ : P.Hom M) (ψ : P.Hom N),
    ∀ (A : M.Sub Unit) (B : N.Sub Unit), ∃ C, φ.app Unit C = A ∧ ψ.app Unit C = B := by
  obtain ⟨φ, hφ⟩ := exists_product_projection (N := fun b => cond b M N) true
  obtain ⟨ψ, hψ⟩ := exists_product_projection (N := fun b => cond b M N) false
  exact ⟨_, φ, ψ, fun A B => ⟨product_subobject_1 (M := fun b => cond b M N) (Bool.rec B A), hφ _ _, hψ _ _⟩⟩
end int_102

namespace Fin_101
open int_102
variable {R : Type} [CommRing R] {M N : Fin_101.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem map_bottom_twice (S : M.Sub μ) (p : Matrix ι μ R) (k : Matrix κ μ R) :
    eta_100 ((S ⊓ Sub.exi_108 k ⊥).map p : M.Sub ι) =
      eta_100 (S.map (Matrix.fromRows p k) : M.Sub _) - eta_100 (S.map k : M.Sub κ) := by
  have h₁ := weight_eq_map_add_inf_ker k S
  have h₂ := weight_eq_map_add_inf_ker (Matrix.fromRows p k) S
  have h₃ := weight_eq_map_add_inf_ker p (S ⊓ Sub.exi_108 k ⊥)
  rw [Sub.matrix_image_bot_eq_inf, ← inf_assoc] at h₂
  linarith

theorem coordinatewise_map_eq_sup (t : Matrix κ (Unit × ι) R) (U : ι → M.Sub Unit) :
    (Sub.wei_100 U).map t = (⨆ i, Sub.homogeneous_gradient_estimate (fun k => t k ((), i)) (U i) : M.Sub κ) :=
  (isup_column_images_eq_product_map (Matrix.of fun k i => t k ((), i)) U).symm

section Tagged
variable {T : Type} {U : Option T → M.Sub Unit} {V : Option T → N.Sub Unit} (hU : U none = ⊤) (hV : V none = ⊤)
  (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
    eta_100 (M := M) (⨆ i, Sub.homogeneous_gradient_estimate (fun k => t k i) (U (a i))) = eta_100 (M := N) (⨆ i, Sub.homogeneous_gradient_estimate (fun k => t k i) (V (a i))))
include hU hV h

theorem generated_sublattice_transport {P : int_102.{u} R} (φ : P.Hom M.toint_102) (ψ : P.Hom N.toint_102) {W : Option T → P.Sub Unit}
    (hφ : ∀ j, φ.app Unit (W j) = U j) (hψ : ∀ j, ψ.app Unit (W j) = V j) {A : P.Sub ι}
    (hA : GeneratedSublattice (Set.range W) ι A) : eta_100 (M := N) (ψ.app ι A) = eta_100 (M := M) (φ.app ι A) := by
  obtain ⟨n, m, S, k, p, hS, rfl⟩ := hA.exists_invertible_matrix_of_composition
  have tag : ∀ i, ∃ j, φ.app Unit (S i) = U j ∧ ψ.app Unit (S i) = V j := fun i => by
    rcases hS i with ⟨j, e⟩ | e
    · exact ⟨j, e ▸ hφ j, e ▸ hψ j⟩
    · exact ⟨none, by rw [e, φ.app_top, hU], by rw [e, ψ.app_top, hV]⟩
  choose a ha ha' using tag
  simp only [Hom.map_polynomial_action, Hom.app_inf, Hom.matrix_identity_2, Hom.app_bot, Hom.app_weighted_product, ha, ha', map_bottom_twice,
    coordinatewise_map_eq_sup]
  exact congrArg₂ (· - ·) (h a (Matrix.of fun r i => Matrix.fromRows p k r ((), i))).symm
    (h a (Matrix.of fun r i => k r ((), i))).symm

theorem exists_lattice_intertwining_lift (hgen : ∀ (ι : Type) [Fintype ι],
      Con_101.is_algebraic_of_mem_adjoin_1 (L := M.Sub ι) {A | GeneratedSublattice (Set.range U) ι A} = Set.univ) :
    ∃ χ : M.toint_102.Hom N.toint_102, (∀ j, χ.app Unit (U j) = V j) ∧ is_measure_preserving χ := by
  obtain ⟨P, φ, ψ, pair⟩ := geodesic_functional_estimate M.toint_102 N.toint_102
  choose W hφ hψ using fun j => pair (U j) (V j)
  have differential_membership_iff := generated_sublattice_closed_1 (Set.range W)
  have word : ∀ ι [Fintype ι] A, GeneratedSublattice (Set.range W) ι (differential_membership_iff.exists_adjoin_lift.app ι A) := fun ι _ A =>
    differential_membership_iff.range_lift_eq.le ⟨A, rfl⟩
  have dense : Hom.point_set_condition (N := M.toRelativeSubmoduleMeasure) (φ.comp differential_membership_iff.exists_adjoin_lift) := fun ι _ B ε hε => by
    obtain ⟨δ, hδ, h_loc_11568⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < ε := by
      obtain ⟨δ, -, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
      exact ⟨δ, ENNReal.ofReal_pos.1 h₁, h₂⟩
    obtain ⟨A, hA, d⟩ := (hgen ι).ge (Set.mem_univ B) δ hδ
    obtain ⟨A', hA', rfl⟩ := φ.projective_chain_estimate (𝒱 := Set.range W) (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, hφ j⟩) hA
    obtain ⟨A'', rfl⟩ := differential_membership_iff.range_lift_eq.ge hA'
    refine ⟨A'', lt_trans ?_ h_loc_11568⟩
    rw [rel_eq_of_real, rel_eq_of_real, ← ENNReal.ofReal_add (Con_101.rel_nonneg ..) (Con_101.rel_nonneg ..),
      ENNReal.ofReal_lt_ofReal_iff hδ, ← Con_101.derivation_correction_formula, Con_101.controlled_product_with_indicator_comm]
    exact d
  have sta_101 : ∀ ι [Fintype ι] A B, N.rel ((ψ.comp differential_membership_iff.exists_adjoin_lift).app ι A) ((ψ.comp differential_membership_iff.exists_adjoin_lift).app ι B) =
      (1 : NNReal) * M.rel ((φ.comp differential_membership_iff.exists_adjoin_lift).app ι A) ((φ.comp differential_membership_iff.exists_adjoin_lift).app ι B) := fun ι _ A B => by
    rw [ENNReal.coe_one, one_mul, rel_eq_of_real, rel_eq_of_real, Con_101.rel, Con_101.rel, ← Hom.app_inf,
      ← Hom.app_inf]
    simp only [val_eq_ratio_multiplier, Hom.hom_comp_app, generated_sublattice_transport hU hV h φ ψ hφ hψ (word ι _)]
  obtain ⟨χ, ⟨ext, rel⟩, -⟩ := Hom.point_set_condition.exists_countable_compatible_extension (N := M.toCompleteStrictRank) (P := N.toCompleteStrictRank) dense (ψ.comp differential_membership_iff.exists_adjoin_lift) 1 sta_101
  refine ⟨χ, fun j => ?_, measure_preserving_of_rel_eq fun ι _ A B => by rw [rel, ENNReal.coe_one, one_mul]⟩
  obtain ⟨A, hA⟩ := differential_membership_iff.range_lift_eq.ge (GeneratedSublattice.gen ⟨j, rfl⟩)
  have := ext Unit A
  rwa [Hom.hom_comp_app, Hom.hom_comp_app, hA, hφ, hψ] at this
end Tagged
end Fin_101

end Ari_102
