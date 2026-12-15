import P.RelativeDifferentialAnnulusBound_M46112
import P.ExistsNatKrullDim_M82279
import P.ValidSearchOfCoefficientBounds_M26923
import P.Value_M43720
import P.FinsetConditionIffCompatiblePresentati_M78158
import P.IntegralElementEstimate_M86301
import P.AlgebraicIntegralConditionHolds_M28552

namespace AbelianSetting_1

open CategoryTheory NumberField Module NumberFieldEmbeddings_1 regular_derivation_fiberwise_tower_principle
open ArithmeticLattices (exponent_threshold)

def integer_ring_condition : Prop := CMFieldProperties_1 ∧ ∀ e C, (NumberFieldPolynomials_2.degree_coefficient_bounds e C → polynomial_jet_compatibility (triple_growth_bound e C) ∧
  Torsion_1 (torsionBound_1 e C) ∧ Count_1 (exponent_threshold e C) ∧ is_valid_search_procedure (fun T => explicit_constant_candidates T e C) Exists ∧
    is_valid_search_procedure (fun T δ => bounded_integral_forms T δ e C) ExistsUnique) ∧ (is_valid_search_procedure (fun T => explicit_constant_candidates T e C) fun _ => True) ∧
    (Computable e → Computable₂ C →
      Computable (triple_growth_bound e C) ∧ Computable₂ (torsionBound_1 e C) ∧ Computable₂ (exponent_threshold e C))

variable {K : Ground_1} {A : AbelianVariety_1 K} {b m : ℕ}

abbrev AbelianVariety_1.underlying_abelian_variety {F : Type} [Field F] (A : AbelianVariety_1 F) : ArithmeticLattices.AbelianVariety_1 F :=
  ⟨A.toGrp, A.proper, A.integral⟩

abbrev arithmetic_action_orbit_bound (A : ArithmeticLattices.AbelianVariety_1 K) : AbelianVariety_1 K := ⟨A.toGrp, A.proper, A.integral⟩

theorem box_cone_iff_affine_ratio_cover {o : Fin m → _} {Z} : A.BoxCone o Z ↔ A.underlying_abelian_variety.BoxCone o Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

variable [NumberField K]

theorem period_cover_representation {w} : A.iterated_derivative_bound w ↔ A.underlying_abelian_variety.iterated_derivative_bound w :=
  (ArithmeticLattices.period_cover_representation.trans (algebraic_integral_condition_holds K A.underlying_abelian_variety.to_abelian_variety_2 w)).symm

theorem double_mem_iff_local_condition {δ} : A.ThetaValueCompatibility b δ ↔ A.underlying_abelian_variety.ThetaValueCompatibility b δ :=
  and_congr_right' (forall₂_congr fun _ _ => period_cover_representation)

theorem differential_membership_iff : CMFieldProperties_1 := by
  obtain ⟨h₁, h₂⟩ := ArithmeticLattices.differential_membership_iff
  refine ⟨fun K _ => ⟨⟨(h₁ K).1.1, (h₁ K).1.2.2⟩, fun A => ?_⟩, fun F _ A => ArithmeticLattices.exists_nat_krull_dim A.underlying_abelian_variety,
    fun g => ⟨(h₂ g).1, ?_, ?_, fun n n₀ => ?_⟩⟩
  · obtain ⟨-, a, b, c⟩ := (h₁ K).2 A.underlying_abelian_variety
    exact ⟨ArithmeticLattices.krull_dim_eq_relative_dimension A.underlying_abelian_variety, fun _ => period_cover_representation, a.subset fun w => mt period_cover_representation.2, b, fun B => ⟨fun m o Z h =>
      ⟨fun k => (c B.underlying_abelian_variety).1 m o Z (box_cone_iff_affine_ratio_cover.1 h) (box_cone_iff_affine_ratio_cover.1 k), fun ⟨f⟩ =>
        box_cone_iff_affine_ratio_cover.2 (ArithmeticLattices.box_cone_of_group_iso (A := B.underlying_abelian_variety) (B := A.underlying_abelian_variety) f.symm (box_cone_iff_affine_ratio_cover.1 h))⟩,
      fun b δ f k => double_mem_iff_local_condition.2 ((c B.underlying_abelian_variety).2 b δ f (double_mem_iff_local_condition.1 k))⟩⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.1
    exact ⟨K, ‹_›, arithmetic_action_orbit_bound A, h⟩
  · obtain ⟨K, _, A, d, w, h⟩ := (h₂ g).2.2.1
    exact ⟨K, ‹_›, arithmetic_action_orbit_bound A, d, w, mt period_cover_representation.1 h⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.2.2 n n₀
    exact ⟨K, ‹_›, arithmetic_action_orbit_bound A, h⟩

theorem sound (e C) : is_valid_search_procedure (fun T => explicit_constant_candidates T e C) fun _ => True := fun K _ n β T δ b table δ₀ => by
  have e₁ : (fun v => (β.equivFun.symm v : Algebraic_1)) = basis_coordinates_to_algebraic β := funext fun v => by
    rw [basis_coordinates_to_algebraic, Basis.equivFun_symm_apply]
  have e₂ : basis_coordinates_to_algebraic β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  have h := integral_element_estimate_1 e C K n β T table _ b (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  rw [e₂] at h
  rw [e₁]
  exact ⟨fun x hx => (h x hx).elim fun A k => ⟨arithmetic_action_orbit_bound (ArithmeticLattices.to_abelian_variety_1 A), double_mem_iff_local_condition.2
    (ArithmeticLattices.double_mem_iff_local_condition.2 k.1), box_cone_iff_affine_ratio_cover.2 (ArithmeticLattices.CompatiblePolynomialPresentation.compatible_presentation_of_map k.2)⟩, fun _ _ => trivial⟩

theorem integer_ring_of_bounds : integer_ring_condition := by
  refine ⟨differential_membership_iff, fun e C => ⟨fun h => ?_, sound e C, (ArithmeticLattices.integer_ring_of_bounds.2 e C).2⟩⟩
  obtain ⟨h₁, h₂, h₃, -⟩ := (ArithmeticLattices.integer_ring_of_bounds.2 e C).1 h
  refine ⟨fun K _ A S σ Λ k good => h₁ K A.underlying_abelian_variety S σ Λ k fun w hw => period_cover_representation.1 (good w hw),
    fun g d F _ _ A => h₂ g d F A.underlying_abelian_variety, fun b n K _ d D => ?_, fun K _ n β T δ b t o => ?_,
    fun K _ n β T δ b t o => ?_⟩
  · obtain ⟨l, hl, k⟩ := h₃ b n K d D
    exact ⟨l.map arithmetic_action_orbit_bound, (l.length_map _).trans_le hl, fun A good =>
      (k A.underlying_abelian_variety (double_mem_iff_local_condition.1 good)).elim fun B k => ⟨arithmetic_action_orbit_bound B, List.mem_map_of_mem k.1, k.2⟩⟩
  · obtain ⟨_, mem, -, q⟩ := ArithmeticLattices.valid_search_of_coefficient_bounds h K n β T δ b t o
    obtain rfl := Part.mem_some_iff.1 mem
    exact ⟨(sound e C K n β T δ b t o).1,
      fun A good => ((q A.underlying_abelian_variety).1 (double_mem_iff_local_condition.1 good)).imp fun _ => And.imp_right box_cone_iff_affine_ratio_cover.2⟩
  · obtain ⟨p, q⟩ := ArithmeticLattices.finite_search_of_coefficient_bounds integral_basis_estimate h K n β T δ b t o
    exact ⟨fun x hx => (p x hx).1.elim fun A k => ⟨arithmetic_action_orbit_bound A, double_mem_iff_local_condition.2 ((p x hx).2 A k).1, box_cone_iff_affine_ratio_cover.2 k⟩,
      fun A good => (existsUnique_congr fun _ => and_congr_right' box_cone_iff_affine_ratio_cover).2 (q A.underlying_abelian_variety (double_mem_iff_local_condition.1 good))⟩

end AbelianSetting_1
