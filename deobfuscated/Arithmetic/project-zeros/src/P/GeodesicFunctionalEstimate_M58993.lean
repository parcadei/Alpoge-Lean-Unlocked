module

public import P.ExistsBoundedRationalWitness_M52918

@[expose] public section

open scoped ENNReal
noncomputable section
namespace Ari_102
universe u

namespace int_102
variable {R : Type} [CommRing R]

theorem Sub.matrix_image_bot_eq_inf {M : int_102.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (p : Matrix ι μ R) (k : Matrix κ μ R) :
    Sub.exi_108 (Matrix.fromRows p k) (⊥ : M.Sub _) = Sub.exi_108 k ⊥ ⊓ Sub.exi_108 p ⊥ :=
  Sub.ext fun x => by
    simp [arithmetic_action_from_rows, funext_iff, Sum.forall, and_comm]

theorem geodesic_functional_estimate (M N : int_102.{u} R) : ∃ (P : int_102.{u} R) (φ : P.Hom M) (ψ : P.Hom N),
    ∀ (A : M.Sub Unit) (B : N.Sub Unit), ∃ C, φ.app Unit C = A ∧ ψ.app Unit C = B := by
  let F : Bool → int_102.{u} R := fun b => cond b M N
  obtain ⟨φ, hφ⟩ := exists_product_projection (N := F) true
  obtain ⟨ψ, hψ⟩ := exists_product_projection (N := F) false
  exact ⟨int_102.wei_100 F, φ, ψ, fun A B =>
    ⟨product_subobject_1 fun b => Bool.rec (motive := fun b => (F b).Sub Unit) B A b, hφ Unit _, hψ Unit _⟩⟩
end int_102

namespace Fin_101
open int_102
variable {R : Type} [CommRing R] {M N : Fin_101.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

theorem map_bottom_twice (S : M.Sub μ) (p : Matrix ι μ R) (k : Matrix κ μ R) :
    eta_100 ((S ⊓ Sub.exi_108 k ⊥).map p : M.Sub ι) =
      eta_100 (S.map (Matrix.fromRows p k) : M.Sub _) - eta_100 (S.map k : M.Sub κ) := by
  have h1 := weight_eq_map_add_inf_ker (Matrix.fromRows p k) S
  rw [Sub.matrix_image_bot_eq_inf, ← inf_assoc] at h1
  linarith [weight_eq_map_add_inf_ker k S, weight_eq_map_add_inf_ker p (S ⊓ Sub.exi_108 k ⊥)]

theorem coordinatewise_map_eq_sup (t : Matrix κ (Unit × ι) R) (U : ι → M.Sub Unit) :
    (Sub.wei_100 U).map t = (⨆ i, Sub.homogeneous_gradient_estimate (fun k => t k ((), i)) (U i) : M.Sub κ) := by
  rw [isup_column_images_eq_product_map (fun k i => t k ((), i)) U]
  congr 1

section Tagged
variable {T : Type} {U : Option T → M.Sub Unit} {V : Option T → N.Sub Unit} (hU : U none = ⊤)
  (hV : V none = ⊤)
  (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
    eta_100 (M := M) (⨆ i, Sub.homogeneous_gradient_estimate (fun k => t k i) (U (a i))) =
      eta_100 (M := N) (⨆ i, Sub.homogeneous_gradient_estimate (fun k => t k i) (V (a i))))
include hU hV h

theorem generated_sublattice_transport {P : int_102.{u} R} (φ : P.Hom M.toint_102) (ψ : P.Hom N.toint_102) {W : Option T → P.Sub Unit}
    (hφ : ∀ j, φ.app Unit (W j) = U j) (hψ : ∀ j, ψ.app Unit (W j) = V j) {A : P.Sub ι}
    (hA : GeneratedSublattice (Set.range W) ι A) : eta_100 (M := N) (ψ.app ι A) = eta_100 (M := M) (φ.app ι A) := by
  obtain ⟨n, m, W', k, p, hW', rfl⟩ := hA.exists_invertible_matrix_of_composition
  have ex : ∀ j, ∃ o, φ.app Unit (W' j) = U o ∧ ψ.app Unit (W' j) = V o := fun j => by
    rcases hW' j with ⟨o, ho⟩ | ho
    · exact ⟨o, ho ▸ hφ o, ho ▸ hψ o⟩
    · exact ⟨none, by rw [ho, Hom.app_top, hU], by rw [ho, Hom.app_top, hV]⟩
  choose a ha using ex
  have key : ∀ {κ' : Type} [Fintype κ'] (t : Matrix κ' (Unit × Fin n) R),
      eta_100 (M := N) ((Sub.wei_100 fun j => V (a j)).map t) =
        eta_100 (M := M) ((Sub.wei_100 fun j => U (a j)).map t) := fun t => by
    rw [coordinatewise_map_eq_sup, coordinatewise_map_eq_sup, h a fun k i => t k ((), i)]
  simp only [Hom.map_polynomial_action, Hom.app_inf, Hom.matrix_identity_2, Hom.app_bot, Hom.app_weighted_product, ha]
  rw [map_bottom_twice, map_bottom_twice, key, key]

theorem exists_lattice_intertwining_lift (hgen : ∀ (ι : Type) [Fintype ι],
      Con_101.is_algebraic_of_mem_adjoin_1 (L := M.Sub ι) {A | GeneratedSublattice (Set.range U) ι A} = Set.univ) :
    ∃ χ : M.toint_102.Hom N.toint_102, (∀ j, χ.app Unit (U j) = V j) ∧ is_measure_preserving χ := by
  obtain ⟨P, φ, ψ, hP⟩ := int_102.geodesic_functional_estimate M.toint_102 N.toint_102
  choose W hW using fun j => hP (U j) (V j)
  have hC := generated_sublattice_closed_1 (M := P) (Set.range W)
  have hlg := fun (ι : Type) [Fintype ι] (A : hC.exists_bounded_rational_witness.Sub ι) => generated_sublattice_transport hU hV h φ ψ
    (fun j => (hW j).1) (fun j => (hW j).2) (hC.range_lift_eq.subset ⟨A, rfl⟩)
  have hd : int_102.Hom.point_set_condition (N := M.toCompleteStrictRank.toRelativeSubmoduleMeasure) (φ.comp hC.exists_adjoin_lift) := by
    intro ι _ B ε hε
    obtain ⟨r, -, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    rw [ENNReal.ofReal_pos] at hr
    obtain ⟨b, hb, hdb⟩ := (hgen ι).symm.subset (Set.mem_univ B) r hr
    obtain ⟨A₀, hA₀, rfl⟩ :=
      Hom.projective_chain_estimate φ (𝒱 := Set.range W) (𝒰 := Set.range U)
        (fun _ ⟨j, hj⟩ => ⟨W j, ⟨j, rfl⟩, (hW j).1.trans hj⟩) hb
    obtain ⟨A, hA⟩ : A₀ ∈ Set.range (hC.exists_adjoin_lift.app ι) := hC.range_lift_eq.symm.subset hA₀
    refine ⟨A, ?_⟩
    rw [Hom.hom_comp_app, hA, rel_eq_of_real, rel_eq_of_real,
      ← ENNReal.ofReal_add (Con_101.rel_nonneg _ _) (Con_101.rel_nonneg _ _), ← Con_101.derivation_correction_formula,
      Con_101.controlled_product_with_indicator_comm]
    exact ((ENNReal.ofReal_lt_ofReal_iff hr).2 hdb).trans hrε
  obtain ⟨χ, ⟨h_loc_9316, h_loc_20861⟩, -⟩ := hd.exists_countable_compatible_extension (P := N.toCompleteStrictRank) (ψ.comp hC.exists_adjoin_lift) 1
    fun ι _ A B => by
      simp only [ENNReal.coe_one, one_mul, rel_eq_of_real, Con_101.rel, Hom.hom_comp_app, ← Hom.app_inf,
        val_eq_ratio_multiplier, hlg]
  refine ⟨χ, fun j => ?_, measure_preserving_of_rel_eq fun ι _ A B => by rw [h_loc_20861, ENNReal.coe_one, one_mul]⟩
  obtain ⟨A, hA⟩ : W j ∈ Set.range (hC.exists_adjoin_lift.app Unit) :=
    hC.range_lift_eq.symm.subset (GeneratedSublattice.gen ⟨j, rfl⟩)
  simpa only [Hom.hom_comp_app, hA, hW] using h_loc_9316 Unit A
end Tagged
end Fin_101

end Ari_102
