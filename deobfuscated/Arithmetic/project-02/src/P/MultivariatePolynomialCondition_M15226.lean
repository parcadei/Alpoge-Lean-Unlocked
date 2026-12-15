module
public import P.PolynomialDegreeBound_M39842
public import P.ResidueCongrMul_M48751

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2

theorem multivariate_polynomial_condition_46 : polynomial_degree_condition_123 := by
  intro hS F _ 𝒢 a X L ι _ y P hs ha hX hι hy hP
  exact ⟨(place_aeval 𝒢.z y (fun l => (hy l).1) P).1,
    (hS a X L 𝒢.s 𝒢.K ι 𝒢.T y 𝒢.basis hs ha hX hι fun l => (hy l).2).1 P hP⟩

end w_arith.V.number_field_polynomial_2
