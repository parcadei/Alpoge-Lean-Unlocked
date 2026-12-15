module
public import P.SemilinearDegreeTransfer_M91279
public import P.GaloisActionOnPointsInjective_M52275

@[expose] public section

namespace Corollaries_1

theorem weierstrass_arithmetic_of_serre_uniformity (h_arg_6990 : serre_uniformity_question_1) (h_arg_1597 : torsion_basis_product_formula) :
    galois_root_action_eq_torsion_det_pow :=
  exists_galois_torsion_basis (exists_torsion_basis_and_root h_arg_6990 h_arg_1597)

end Corollaries_1
