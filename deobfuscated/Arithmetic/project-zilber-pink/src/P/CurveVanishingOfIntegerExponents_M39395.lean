import P.ExistsUniformAdjointResidualBound_M70619

set_option autoImplicit false
namespace finite_scale_index.fib_100
theorem curve_vanishing_of_integer_exponents (k : K) (m0 : integer_exponent_data) : F.vanishing_of_many_curve_points_2 := fun D C σ y y' u U U' m c => by
  obtain ⟨u', w, -⟩ := (m0 D (graded_matrix_ring C) σ y y' u m).1
  have a := k D u u' w U U' c
  exact ⟨a.1, fun V c' => by simpa using (a.2.1 U V c').1, a.2.2.1, fun r => (k D u' u w.symm U' U (a.2.2.2.2 r).1).2.2.2.1⟩
end finite_scale_index.fib_100
