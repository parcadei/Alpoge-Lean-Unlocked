import P.ExistsAnalyticInverseAdd_M87768
import P.ExistsResidueSpecialization_M30391
import P.MemHomogeneousSystem_M78420
import P.ExpMulExpNeg_M62028

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra
open Matrix finite_scale_index.integral_matrix_polynomial_bound Complex
open L (ad_mul_vec_eq_neg_swap ad_mul_vec_eq_commutator ad_zero_2 ad_smul_of_comm_ring ad_complexification complexify_mul_vec_1 complex_filtration_equals_real_image scaled_pairing_comm ad_skew_adjoint constant_coeff_pos_of_quadratic exp_ad_mem)
namespace exists_minor_with_bounded_coordinates_1
open scoped ComplexOrder in
theorem exi_112 (D : IsHypersurfacePresentation) : ∃ ε : transform_compatible D.n ℂ, (∀ x, (∀ y ∈ D.X, D.complex_structure_intertwine y *ᵥ x = 0) ↔ ε *ᵥ x = x) ∧ ∀ a, ε * ad D.L ℂ a = ad D.L ℂ a * ε := by
  have m : ∀ x, x ∈ ⨅ y ∈ D.X, LinearMap.ker (D.complex_structure_intertwine y).mulVecLin ↔ ∀ y ∈ D.X, D.complex_structure_intertwine y *ᵥ x = 0 := fun x => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
  obtain ⟨ε, e1, e2, spe_100⟩ := proj_comp_smul_add (scaled_pairing_comm (L := D.L)) (⨅ y ∈ D.X, LinearMap.ker (D.complex_structure_intertwine y).mulVecLin) fun x a b => by_contra fun z => by
    have p := ((constant_coeff_pos_of_quadratic D.mem.2).dotProduct_mulVec_pos z).ne'
    rw [show Matrix.map (-(scaled_mul_mem_filtration D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ D.y₀ ^ 2)) : transform_compatible D.n ℝ) ofReal = -(scaled_mul_mem_filtration D.L ℂ * (1 + (2 : ℂ) • D.complex_structure_intertwine D.y₀ ^ 2)) by
      rw [IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification, complex_filtration_equals_real_image]
      ext i j
      simp [sq, Matrix.mul_apply, Matrix.one_apply, apply_ite ofReal], neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq,
      ← mulVec_mulVec, (m x).1 a _ (mem_connectedComponentIn D.mem), mulVec_zero, smul_zero, add_zero, dotProduct_neg,
      b _ ((m _).2 fun y t => funext fun i => ?_), neg_zero] at p
    · exact p rfl
    · simpa [IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification, mulVec, dotProduct] using congrArg star (congrFun ((m x).1 a y t) i)
  refine ⟨ε, fun x => ⟨fun h => e2 x ((m x).2 h), fun h => (m x).1 (h ▸ e1 x)⟩, fun a => spe_100 _ (fun x h => (m _).2 fun y t => ?_)
    (ad_skew_adjoint a)⟩
  have k := ad_mul_vec_eq_commutator (L := D.L) (block_mem_lie_algebra_iff y) x
  rw [show ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ x = 0 from (m x).1 h y t, ad_zero_2, eq_comm, sub_eq_zero] at k
  rw [ad_mul_vec_eq_neg_swap a, mulVec_neg, mulVec_mulVec, IsHypersurfacePresentation.complex_structure_intertwine, k, show ad D.L ℂ x * ad D.L ℂ (block_mem_lie_algebra_iff y) = 0 from ext_of_mulVec_single fun i => ?_,
    zero_mulVec, neg_zero]
  rw [zero_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap (block_mem_lie_algebra_iff y), show (Pi.single i 1 : complex_coordinate_condition D.n ℂ) = block_mem_lie_algebra_iff (Pi.single i 1) from funext fun j => by
    simp [block_mem_lie_algebra_iff, Pi.single_apply, apply_ite ofReal], ad_complexification, ← complexify_mul_vec_1, mulVec_neg, neg_eq_zero]
  exact mul_vec_zero_of_exp_orbit _ _ y fun s => by
    rw [← ad_smul_of_comm_ring, ad_mul_vec_eq_neg_swap, neg_eq_zero]
    exact (m x).1 h _ (exp_ad_mem _ t)
end exists_minor_with_bounded_coordinates_1
open exists_minor_with_bounded_coordinates_1
theorem exists_common_exceptional_integer (tendsto_padic_of_pow_dvd_sub : fib_100.polynomial_approximation_condition) : valued_field_generation_condition := fun D C p hp v σ d α β y y' x x' u u' c h m m' l o => by
  have q := hp.out.pos
  let f : transform_compatible D.n v.V →+* transform_compatible D.n ℂ := v.V.subtype.mapMatrix
  have finite_of_separating_valuations : ∀ A : transform_compatible D.n ℤ, f ((Int.castRingHom v.V).mapMatrix A) = intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le A) := fun A => Matrix.ext fun i j =>
    (map_intCast v.V.subtype _).trans (Rat.cast_intCast _).symm
  have qs : ∀ (e : ℕ) (A : transform_compatible D.n ℚ), intermediate_field_of_polynomial_hypotheses ((e : ℚ) • A) = (e : ℂ) • intermediate_field_of_polynomial_hypotheses A := fun e A => Matrix.ext fun i j =>
    (Rat.cast_mul _ _).trans (congrArg (· * _) (Rat.cast_natCast e))
  have subspace_discrepancy : ∀ (g : transform_compatible D.n v.V) (z : complex_coordinate_condition D.n ℂ), (∀ i, z i ∈ v.V) → ∀ i, (f g *ᵥ z) i ∈ v.V := fun g z a i =>
    show ∑ j, (g i j).1 * z j ∈ v.V from sum_mem fun j _ => mul_mem (g i j).2 (a j)
  have lim : ∀ {y y' u}, C.GaloisLevelCompatibility σ y y' u → ∃ g g' : transform_compatible D.n v.V, fin_100 p g u ∧ f g * f g' = 1 ∧
      ∀ z : complex_coordinate_condition D.n ℂ, (∀ i, (f g *ᵥ z) i ∈ v.V) ↔ ∀ i, z i ∈ v.V := fun m => by
    obtain ⟨w, monodromy_sup, i⟩ := C.inv _ _ _ _ m
    obtain ⟨g, a⟩ := exists_compatible_matrix_1 c q (C.wf _ _ _ _ m).2.2.2.1
    obtain ⟨g', a'⟩ := exists_compatible_matrix_1 c q (C.wf _ _ _ _ monodromy_sup).2.2.2.1
    have e : f g' * f g = 1 := by rw [← map_mul, (a'.mul a).eq c q (integer_matrix_coefficient_compatibility 1) i, map_one, map_one]
    refine ⟨g, g', a, mul_eq_one_comm.1 e, fun z => ⟨fun b => ?_, subspace_discrepancy g z⟩⟩
    have := subspace_discrepancy g' _ b
    rwa [mulVec_mulVec, e, one_mulVec] at this
  obtain ⟨g, g', a, i, b⟩ := lim m
  obtain ⟨g₁, -, a₁, -, b₁⟩ := lim m'
  obtain ⟨e, A, B, e0, hA, hB, l⟩ := l
  have k : f g₁ * intermediate_field_of_polynomial_hypotheses α = intermediate_field_of_polynomial_hypotheses β * f g := analytic_growth_of_local_bounds (K := ℂ) e0 (by
    rw [← mul_smul_comm, ← smul_mul_assoc, ← qs, ← qs, ← hA, ← hB, ← finite_of_separating_valuations, ← finite_of_separating_valuations, ← map_mul, ← map_mul,
      (a₁.mul (integer_matrix_coefficient_compatibility A)).eq c q ((integer_matrix_coefficient_compatibility B).mul a) l])
  obtain ⟨ε, e1, e2⟩ := exi_112 D
  have cm : f g * ε = ε * f g := mem_of_all_rational_projections ((LinearMap.mulLeft ℂ (f g)).eqLocus (LinearMap.mulRight ℂ (f g))) ε fun φ => by
    obtain ⟨t, t0, Z, int_109⟩ := den (ε.map φ)
    have int_109 : pairing_condition_of_abs_det_le Z = (t : ℚ) • ε.map φ := Matrix.ext int_109
    refine analytic_growth_of_local_bounds (K := ℂ) t0 (show (t : ℂ) • (f g * intermediate_field_of_polynomial_hypotheses (ε.map φ)) = (t : ℂ) • (intermediate_field_of_polynomial_hypotheses (ε.map φ) * f g) from ?_)
    rw [← mul_smul_comm, ← smul_mul_assoc, ← qs, ← int_109, ← finite_of_separating_valuations, ← map_mul, ← map_mul, (a.mul (integer_matrix_coefficient_compatibility Z)).eq c q ((integer_matrix_coefficient_compatibility Z).mul a)
      (tendsto_padic_of_pow_dvd_sub D C σ y y' u m Z fun s => representation_ext ?_)]
    rw [coordinate_map_mul_vec, coordinate_map_mul_vec, int_109, smul_mul_assoc, mul_smul_comm, map_commutes_int_matrix φ]
    rw [show (ad D.L ℤ s).map (Int.cast : ℤ → ℂ) = ad D.L ℂ fun i => s i from Matrix.ext fun i j => by
      simp [ad, Matrix.sum_apply, -zsmul_eq_mul], e2]
  intro z hz
  obtain ⟨w, rfl⟩ : ∃ w, z = f g *ᵥ w := ⟨f g' *ᵥ z, by rw [mulVec_mulVec, i, one_mulVec]⟩
  rw [b, mulVec_mulVec, ← k, ← mulVec_mulVec, b₁]
  refine o w ((e1 w).2 ?_)
  have := congrArg (f g' *ᵥ ·) ((e1 _).1 hz)
  simpa only [mulVec_mulVec, ← cm, ← mul_assoc, mul_eq_one_comm.1 i, one_mul, one_mulVec] using this
end finite_scale_index.extended_lie_algebra
