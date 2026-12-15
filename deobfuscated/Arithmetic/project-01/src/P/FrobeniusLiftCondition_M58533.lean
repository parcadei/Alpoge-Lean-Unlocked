import P.MemFinitePlaceSubringIff_M46779

namespace NumberFieldEmbeddings_1

open Eff_100 NumberField CategoryTheory AlgebraicGeometry

def frobenius_lift_condition {K : Equ_100} [NumberField K] (A : Abe_100 K) (w : Pad_200 K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (localRing_1 w)))), IsProper G.X.hom ∧ Smooth G.X.hom ∧ GeometricallyConnected G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (specMap_1 (localRing_1 w).subtype)).mapGrp.obj G)

def algebraic_integral_condition : Prop := ∀ (K : Equ_100) [NumberField K] (A : Abe_100 K) (w : Pad_200 K), iterated_derivative_bound A w ↔ frobenius_lift_condition A w

end NumberFieldEmbeddings_1
