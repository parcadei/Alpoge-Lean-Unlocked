import P.Value_M00464
import P.MapNormAdjoinRoot_M33800

noncomputable section
namespace w_arith.polynomial_jet_compatibility.absolute_value_condition_12
open D Polynomial

variable {F : Type} [Field F]

theorem map_residue_specialization_1 (L : Type) [Field L] [Algebra F L] {G : (OrthogonalTripotentDecomposition F)[X]} (hG : G.Monic) (H : (OrthogonalTripotentDecomposition F)[X]) :
    MvPolynomial.map (algebraMap F L) (exists_residue_specialization G H) = exists_residue_specialization (lift L G) (lift L H) :=
  map_norm_adjoin_root_1 (MvPolynomial.map (algebraMap F L)) hG H

end w_arith.polynomial_jet_compatibility.absolute_value_condition_12
