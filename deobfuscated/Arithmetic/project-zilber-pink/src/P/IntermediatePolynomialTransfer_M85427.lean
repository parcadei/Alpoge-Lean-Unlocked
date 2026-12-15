import P.RatCastMatrixPow_M40567
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ThetaFieldPolynomialCondition_M18965
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.has_prescribed_valuation_exponents
open Matrix Polynomial IsHypersurfacePresentation
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le Eqv Ari_100 exists_monic_division_degree_bound)
theorem intermediate_polynomial_transfer : polynomial_descent_condition_7 := by
  intro h_arg_4930 h_arg_3602 exists_intertwining_endomorphism D r₀ tendsto_inv_pow_at_top_zero
  obtain ⟨isa_101, h_arg_5536, hA⟩ := h_arg_3602 D.n
  choose eq_zero_of_forall_lie_eq_zero derivation_pairing h_arg_936 h_loc_6340 using fun q : Nat.Primes => (exists_intertwining_endomorphism D.n q.1).ex
  have h_loc_23463 : ∀ q : ℕ, PolynomialMethods.Y.EtaleSolution ((PolynomialMethods.Y.WeightedIrreducibilityBounds D.n).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds q)) (PolynomialMethods.Y.WeightedIrreducibilityBounds (if h : q.Prime then eq_zero_of_forall_lie_eq_zero ⟨q, h⟩ else 1)) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2) := fun q => by
    split_ifs with h
    exacts [derivation_pairing ⟨q, h⟩, inferInstance]
  let T := ∏ q ∈ Finset.range (r₀ + 1), (if h : q.Prime then eq_zero_of_forall_lie_eq_zero ⟨q, h⟩ else 1)
  have adjoint_relation_of_local_coordinates : 0 < T := Finset.prod_pos fun q _ => by
    by_cases h : q.Prime
    · rw [dif_pos h]; exact h_arg_936 _
    · rw [dif_neg h]; exact one_pos
  have converges_adically : ∀ q : Nat.Primes, q.1 ∣ r₀ → eq_zero_of_forall_lie_eq_zero q ∣ T := fun q hq => by
    have := Finset.dvd_prod_of_mem (fun q => if h : q.Prime then eq_zero_of_forall_lie_eq_zero ⟨q, h⟩ else 1)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd tendsto_inv_pow_at_top_zero hq)))
    rwa [dif_pos q.2] at this
  refine ⟨isa_101 * T, mul_pos h_arg_5536 adjoint_relation_of_local_coordinates, fun p _ x 𝔱 δ' g f pair_eq_code_of_equality homogeneous_relation_matrix it _ _ hg => ?_⟩
  have e : ∀ a, exists_positive_trace_ratio δ' *ᵥ cartier_operator_of_perfect_field a = cartier_operator_of_perfect_field (δ' *ᵥ a) := fun a =>
    funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ' a i).symm
  have fx : exists_positive_trace_ratio δ' *ᵥ x = x := by
    have : Submodule.span ℝ (cartier_operator_of_perfect_field '' (𝔱 : Set (complex_coordinate_condition D.n ℚ))) ≤ LinearMap.eqLocus (exists_positive_trace_ratio δ').mulVecLin LinearMap.id :=
      Submodule.span_le.2 (by
        rintro _ ⟨a, ha, rfl⟩
        exact LinearMap.mem_eqLocus.2 ((e a).trans (congrArg cartier_operator_of_perfect_field (it.2.2 a ha))))
    exact LinearMap.mem_eqLocus.1 (this homogeneous_relation_matrix.1.2.2)
  obtain ⟨-, sep, -, hP⟩ := h_arg_4930 D x homogeneous_relation_matrix.1.1 δ' it.1.1 it.2.1 fx
  have hp : p.Prime := Fact.out
  have ev : ∀ q : {q : Nat.Primes // q.1 ≠ p},
      ((Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g) ^ f =
        δ'.map (Rat.cast : ℚ → ℚ_[q.1.1]) := fun q =>
    (map_pow (Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g f).symm.trans
      (congrArg (fun m => m.map (· q)) hg)
  obtain ⟨P, hPe, h_loc_542⟩ := hA δ' f p pair_eq_code_of_equality hp.pos sep it.2.1 fun l _ hl =>
    ⟨_, ev ⟨⟨l, Fact.out⟩, fun h => hl ⟨1, ((mul_one l).trans h).symm⟩⟩⟩
  have d1 : (aeval δ' P).det ≠ 0 := fun h => it.2.1 ((pow_eq_zero_iff h_arg_5536.ne').1
    (by rw [← det_pow, ← hPe, det_pow, h, zero_pow pair_eq_code_of_equality.ne']))
  obtain ⟨iso, fix⟩ := hP (P ^ T) (integral_polynomial_pow h_loc_542 T)
  rw [map_pow] at iso fix
  refine ⟨aeval δ' P ^ T, ⟨iso.2.2, ?_, fun a ha => fix a (it.2.2 a ha)⟩, ?_, fun q hq => ?_⟩
  · rw [det_pow]; exact pow_ne_zero _ d1
  · rw [← pow_mul, mul_comm T f, pow_mul, hPe, ← pow_mul]
  obtain ⟨G, hG, hco_100⟩ : ∃ G : transform_compatible D.n ℚ_[q.1.1], G ^ f = δ'.map (Rat.cast : ℚ → ℚ_[q.1.1]) ∧
      ∀ k, (g ^ k).map (· q) = G ^ k :=
    ⟨_, ev q, fun k => map_pow (Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g k⟩
  have hB : (aeval δ' P).map (Rat.cast : ℚ → ℚ_[q.1.1]) = aeval (G ^ f) P := by
    rw [map_rat_cast_aeval, ← hG]
  have hBf : aeval (G ^ f) P ^ f = (G ^ f) ^ isa_101 := by
    rw [← hB, hG]
    exact (rat_cast_matrix_pow _ _).symm.trans ((congrArg (fun M => M.map (Rat.cast : ℚ → ℚ_[q.1.1])) hPe).trans (rat_cast_matrix_pow _ _))
  have hd : IsUnit (aeval (G ^ f) P).det := isUnit_iff_ne_zero.2 fun h => d1 (by
    rw [← hB] at h
    exact (map_eq_zero (Rat.castHom ℚ_[q.1.1])).1 (((Rat.castHom ℚ_[q.1.1]).map_det _).trans h))
  show (aeval δ' P ^ T).map (Rat.cast : ℚ → ℚ_[q.1.1]) = (g ^ (isa_101 * T)).map (· q)
  rw [hco_100, rat_cast_matrix_pow, hB]
  exact det_aeval_pow_of_torsion G P f isa_101 T hBf hd fun ζ h => by
    obtain ⟨s, hs⟩ := converges_adically q.1 hq
    rw [hs, pow_mul, h_loc_6340 q.1 ζ f pair_eq_code_of_equality h, one_pow]
end finite_scale_index.has_prescribed_valuation_exponents
