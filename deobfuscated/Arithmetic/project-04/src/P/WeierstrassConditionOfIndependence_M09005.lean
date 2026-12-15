module
public import P.ResiduePair_M46644

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ResidueLinearAlgebra_1

theorem weierstrass_condition_of_independence (hS : relative_degree_bound_3) (hT : prime_linear_independence)
    (hI : prime_span_condition_2) (hF : prime_basis_condition) (hB : equivariant_disjoint_family) (hC : prime_linear_independence_condition_2)
    (hBD : prime_rank_bound) (hCD : prime_independence_condition_3) (hBC : prime_dependence_condition) (h_loc_12429 : prime_dimension_bound) :
    elliptic_uniformity_of_root_translation := by
  intro h_arg_14714 h_loc_3728 p _ Λ A hp h_loc_10644 h_loc_18716 h_loc_24452
  have h_mem_2065 := hF (hI h_arg_14714) (hT h_loc_3728 hS)
  rcases h_loc_18716 with ⟨ν, hν, rfl⟩ | ⟨J, blo_104, rfl⟩
  · exact hBC h_mem_2065 hB (hBD h_loc_3728 hS) p Λ ν hp h_loc_10644 hν fun μ hμ h => h_loc_24452 μ hμ h
  · exact h_loc_12429 h_mem_2065 hC (hCD h_loc_3728 hS) p Λ J hp h_loc_10644 blo_104

end Corollaries_1.zilber_pink_conjecture_1.ResidueLinearAlgebra_1
