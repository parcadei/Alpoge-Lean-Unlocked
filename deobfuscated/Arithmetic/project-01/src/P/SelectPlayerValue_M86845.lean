import P.ExistsUniformBoundOfSmallSqIntegral_M83250
import P.AlgGeom_Scheme_M71253
import P.UniformHeightConjecture_M60722
import P.FieldBoundOfComputable_M76701
import P.SubIsRelativeDerivationIff_M83381
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Additive in
open w_arith.AbelianHeights_1.AbelianVariety_1 (sectionValue_1) in
theorem CanonicalHeights_1.P.select_player_value (top : w_arith.AbelianHeights_1.number_field_arithmetic_condition_5) (mem : w_arith.AbelianHeights_1.Dual.height_bound_conjecture) : CanonicalHeights_1.number_field_polynomial_condition_80 := by
  intro K _ A
  refine ⟨?_, (mem K A).2.imp fun _ h => h.1⟩
  let X : Eff_100.Abe_100 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  obtain ⟨n, hn⟩ := (NumberFieldEmbeddings_1.number_field_ideal_finset K X).1
  obtain ⟨H, R, -, -, h⟩ := NumberFieldEmbeddings_1.field_bound_const (.inr top) (Module.finrank ℚ K + Eff_100.dim X)
  obtain ⟨m, -, d, -, c, -⟩ := h (n + (Module.finrank ℚ K + (NumberField.discr K).natAbs)) K X (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    ⟨(Nat.le_add_right _ _).trans (Nat.le_add_left _ _), (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)⟩ fun w E o => hn w E ((Nat.le_add_right _ _).trans_lt o)
  refine ⟨m, ⟨⟨c.domain, c.ratio, c.cover, c.tangent_minor_self_eq_one, c.inf_eq, fun R _ e P i j k a b => c.ratio_mul R (toMul P).left i j k a b, fun R _ e P Q j a b o => ?_⟩⟩⟩
  refine Additive.toMul.injective (Over.OverMorphism.ext (h_arg_11693.ext (c.affine j) a b fun s => ?_))
  obtain ⟨p, hp⟩ := c.generate j s
  have e1 : sectionValue_1 (toMul P).left _ s = sectionValue_1 (toMul Q).left _ s :=
    (hp R e (toMul P) a).trans ((congrArg (p.eval₂ e ·) (_root_.funext o)).trans (hp R e (toMul Q) b).symm)
  unfold sectionValue_1 at e1
  exact (dite_eq_left a).symm.trans (e1.trans (dite_eq_left b))
