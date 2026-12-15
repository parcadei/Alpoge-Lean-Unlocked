import P.ExistsExponentialCountingParameters_M45190
import P.QuadraticGaloisOfCubicSplitting_M90265
import P.CubicSplittingHeightData_M85766

theorem DedekindArithmetic.finite_scale_of_cubic_splitting (H : Deduction_1.CubicSplittingHeightData) : ArithmeticDifferentials.FiniteScaleHypotheses := ⟨⟨1 / 2, one_half_pos, fun K _ _ =>
  let ⟨Z, a, b, c⟩ := H.is_dedekind_domain K
  ⟨Z, a.differentiableOn, b, fun s h z => by have := c s (by linarith) z; linarith⟩⟩, DedekindArithmetic.affine_coordinate_relation_1 (Deduction_1.quadratic_galois_of_cubic_splitting H)⟩
theorem DedekindArithmetic.both : ArithmeticDifferentials.FiniteScaleHypotheses := DedekindArithmetic.finite_scale_of_cubic_splitting Deduction_1.Moc_101.cubic_splitting_height_data_1
