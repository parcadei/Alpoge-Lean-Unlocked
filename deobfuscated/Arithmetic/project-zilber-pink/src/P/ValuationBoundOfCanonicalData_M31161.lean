import P.PolynomialExpressionBoundMapOfMonomial_M12834
import P.ExistsRightInverseMinorBound_M03641
import P.WedgeDerivativePullbackSmul_M76441

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.Y
open Matrix K A
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p n : ℕ} {𝔱 : RootCorootAxioms D.n} {X θ : transform_compatible D.n ℚ}
theorem inv_mem_and_lie_automorphism {l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {Λ : growth_subalgebra.IntegralLieBracketBasis l} (σ : growth_subalgebra.Std H) {F : Type} [Field F] [CharZero F] {S : Subring F} {g : transform_compatible n F}
    (h : g ∈ growth_subalgebra.G H Λ S) : g⁻¹ ∈ growth_subalgebra.G H Λ S ∧ Lie.ProductFieldAutomorphism H.L g := by
  have γ : growth_subalgebra.PairedRepresentationBounds H F := σ.g_of_lefschetz_and_symmetric_operators le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  obtain ⟨g', a, b, -⟩ := γ.exists_right_inverse_mem h
  exact ⟨(inv_eq_right_inv b).symm ▸ a, γ.product_automorphism_of_fixed_vectors h⟩
theorem valuation_bound_of_canonical_data {R S : Type} [CommRing R] [CommRing S] (L : IntegralLieBracket n) (φ : R →+* S) (x : complex_coordinate_condition n R) : (ad L R x).map φ = ad L S (φ ∘ x) :=
  Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
theorem fixes_residue_of_fixes_generators {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ derivation_residue_set 𝔱) (h : ∀ a ∈ 𝔱, θ *ᵥ a = a) : trdeg_of_independent_coordinate_polynomials θ y = y := by
  refine LinearMap.eqOn_span (f := (θ.map (Rat.cast : ℚ → ℝ)).mulVecLin) (g := LinearMap.id) ?_ hy
  rintro _ ⟨a, ha, rfl⟩
  exact funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) θ a i).symm.trans (by rw [h a ha]; rfl)
theorem chart_bound_le_of_column_choice {W : Submodule ℂ (complex_coordinate_condition D.n ℂ)} (h : ∀ a ∈ 𝔱, Rat.castHom ℂ ∘ a ∈ W) :
    Submodule.span ℂ (block_mem_lie_algebra_iff '' (derivation_residue_set 𝔱 : Set (complex_coordinate_condition D.n ℝ))) ≤ W := Submodule.span_le.2 (by
  rintro _ ⟨y, hy, rfl⟩
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact (show Rat.castHom ℂ ∘ a = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a) from funext fun i => (Complex.ofReal_ratCast _).symm) ▸ h a ha
  | zero => exact (show 0 = block_mem_lie_algebra_iff 0 from funext fun i => Complex.ofReal_zero.symm) ▸ W.zero_mem
  | add x y _ _ a b => exact (show block_mem_lie_algebra_iff x + block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff (x + y) from funext fun i => (Complex.ofReal_add _ _).symm) ▸ W.add_mem a b
  | smul c x _ a => exact (show (c : ℂ) • block_mem_lie_algebra_iff x = block_mem_lie_algebra_iff (c • x) from funext fun i => (Complex.ofReal_mul _ _).symm) ▸ W.smul_mem _ a)
theorem commute_of_ad_commute (g : LocalSubgroupData D 𝒞) (hX : ∀ a ∈ g.𝔱, X * ad D.L ℚ a = ad D.L ℚ a * X) (f : root_datum_compatible D g.𝔱 θ) : X * θ = θ * X := by
  obtain ⟨s, u, -, l, t⟩ := g.exists_generators_and_derivations
  obtain ⟨c, -, -, γ⟩ := s.exists_uniform_factorial_threshold
  obtain ⟨h, d, e, h0, -, sep⟩ := (γ c le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).derivation_frame_base_change
  replace u := (isUnit_iff_isUnit_det _).1 u
  have key : ∀ {X : transform_compatible D.n ℚ}, (∀ a ∈ g.𝔱, X * ad D.L ℚ a = ad D.L ℚ a * X) → ∀ i j, (g.P₀⁻¹ * (intermediate_field_of_polynomial_hypotheses X * g.P₀)) i j ≠ 0 →
      g.H₀.wt i = g.H₀.wt j := fun {X} hX i j z => by_contra fun w => z (by
    have a : intermediate_field_of_polynomial_hypotheses X * ad D.L ℂ (g.P₀ *ᵥ h) = ad D.L ℂ (g.P₀ *ᵥ h) * intermediate_field_of_polynomial_hypotheses X :=
      chart_bound_le_of_column_choice (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ (intermediate_field_of_polynomial_hypotheses X) ∘ₗ L.matrix_to_derivation_polynomial D.L ℂ) (LinearMap.mulRight ℂ (intermediate_field_of_polynomial_hypotheses X) ∘ₗ L.matrix_to_derivation_polynomial D.L ℂ))
        (fun a m => show intermediate_field_of_polynomial_hypotheses X * ad D.L ℂ _ = ad D.L ℂ _ * intermediate_field_of_polynomial_hypotheses X by
          rw [← valuation_bound_of_canonical_data]; exact (matrix_lift_mul_2 _ _).symm.trans ((congrArg intermediate_field_of_polynomial_hypotheses (hX a m)).trans (matrix_lift_mul_2 _ _))) (t h h0)
    have b : g.P₀⁻¹ * (intermediate_field_of_polynomial_hypotheses X * g.P₀) * diagonal d = diagonal d * (g.P₀⁻¹ * (intermediate_field_of_polynomial_hypotheses X * g.P₀)) := by
      rw [← e, ← nonsing_inv_mul_cancel_left _ (ad g.H₀.L ℂ h * _) u, ← Matrix.mul_assoc g.P₀, Matrix.mul_assoc, Matrix.mul_assoc, l,
        Matrix.mul_assoc _ g.P₀, mul_nonsing_inv_cancel_left _ _ u, ← Matrix.mul_assoc (intermediate_field_of_polynomial_hypotheses X), a, Matrix.mul_assoc]
    have := congrFun₂ b i j
    rw [mul_diagonal, diagonal_mul] at this
    exact (sep i j w).mul_right_eq_zero.1 (by linear_combination -this))
  have k := key fun a m => by rw [f.1.1, f.2.2 a m]
  have col : ∀ i j, g.H₀.wt j = 0 → (g.P₀⁻¹ * (intermediate_field_of_polynomial_hypotheses θ * g.P₀)) i j = (Pi.single j 1 : complex_coordinate_condition D.n ℂ) i := fun i j z => by
    have : intermediate_field_of_polynomial_hypotheses θ *ᵥ (g.P₀ *ᵥ Pi.single j 1) = g.P₀ *ᵥ Pi.single j 1 :=
      chart_bound_le_of_column_choice (W := LinearMap.eqLocus (intermediate_field_of_polynomial_hypotheses θ).mulVecLin LinearMap.id) (fun a m => funext fun i =>
        (RingHom.map_mulVec (Rat.castHom ℂ) θ a i).symm.trans (by rw [f.2.2 a m]; rfl))
        (t _ fun i w => Pi.single_eq_of_ne (fun e : i = j => w (e ▸ z)) _)
    have := congrFun (congrArg (g.P₀⁻¹ *ᵥ ·) this) i
    simp only [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec] at this
    rw [← this, mulVec_single_one]; rfl
  generalize hT : g.P₀⁻¹ * (intermediate_field_of_polynomial_hypotheses θ * g.P₀) = T at k col
  have dg : T = diagonal fun i => T i i := Matrix.ext fun i j => by
    by_cases c : i = j
    · rw [c, diagonal_apply_eq]
    rw [diagonal_apply_ne _ c]
    exact by_contra fun z => c (g.H₀.one i j (k i j z) fun w => z (by rw [col i j (k i j z ▸ w), Pi.single_eq_of_ne c]))
  have : g.P₀⁻¹ * (intermediate_field_of_polynomial_hypotheses X * g.P₀) * T = T * (g.P₀⁻¹ * (intermediate_field_of_polynomial_hypotheses X * g.P₀)) := Matrix.ext fun i j => by
    rw [dg, mul_diagonal, diagonal_mul]
    by_cases z : (g.P₀⁻¹ * (intermediate_field_of_polynomial_hypotheses X * g.P₀)) i j = 0
    · rw [z, mul_zero, zero_mul]
    by_cases w : g.H₀.wt i = 0
    · rw [col i i w, col j j (key hX i j z ▸ w), Pi.single_eq_same, Pi.single_eq_same, mul_comm]
    · rw [g.H₀.one i j (key hX i j z) w, mul_comm]
  have := congrArg (g.P₀ * · * g.P₀⁻¹) this
  simp only [← hT, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, Matrix.mul_one, ← matrix_lift_mul_2] at this
  exact Matrix.map_injective Rat.cast_injective this
theorem exists_scaled_comparison_maps (φ : EventuallyRingHom p →ₗ[ℚ] ℚ) (α : transform_compatible n ℚ) (u : transform_compatible n (EventuallyRingHom p)) : (skew_adjoint_of_hermitian_contraction p α * u).map φ = α * u.map φ ∧ (u * skew_adjoint_of_hermitian_contraction p α).map φ = u.map φ * α := by
  have : ∀ i j w, φ (skew_adjoint_of_hermitian_contraction p α i j * w) = α i j * φ w := fun i j w => by
    rw [← smul_eq_mul (α i j), ← map_smul]; exact congrArg φ (funext fun q => (Rat.smul_def _ _).symm)
  exact ⟨Matrix.ext fun i j => by simp only [map_apply, mul_apply, map_sum, this],
    Matrix.ext fun i j => by
      simp only [map_apply, mul_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, this, mul_comm]⟩
theorem integral_of_prime_tests {v : integral_matrix_polynomial_bound.PadicComplexValuation p} {m h} (t : integral_matrix_polynomial_bound.Gal_100 v 𝔱 m h θ) : root_datum_compatible D 𝔱 θ := let ⟨⟨_, k⟩, f, _⟩ := t
  ⟨k.2.1, (isUnit_det_of_right_inverse (mul_inv_eq_one_of_weighted_pullback k)).ne_zero, f⟩
theorem commute_skew_adjoint [Fact p.Prime] (h3 : 3 < p) (first_factor_relation_of_product : polynomial_family_property_1) (g : LocalSubgroupData D 𝒞) {u : transform_compatible D.n (EventuallyRingHom p)} {τ} (h : fraction_generator_prime_residue_condition 𝒞 D.y₀ D.y₀ u τ) (f : root_datum_compatible D g.𝔱 θ) :
    u * skew_adjoint_of_hermitian_contraction p θ = skew_adjoint_of_hermitian_contraction p θ * u := by
  obtain ⟨-, w, m, l⟩ := h
  refine sub_eq_zero.1 (Matrix.ext fun i j => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
  have := commute_of_ad_commute g (X := u.map φ) (fun a ha => ?_) f
  · rw [← (exists_scaled_comparison_maps φ θ u).1, ← (exists_scaled_comparison_maps φ θ u).2] at this
    rw [Matrix.sub_apply, map_sub]
    exact sub_eq_zero.2 (congrFun₂ this i j)
  obtain ⟨d, A, -, d0, e, -⟩ := fib_100.exists_common_denominator_pair a a
  have z : (ad D.L ℤ A).map (Int.cast : ℤ → ℚ) = (d : ℚ) • ad D.L ℚ a := (valuation_bound_of_canonical_data D.L (Int.castRingHom ℚ) A).trans (by
    rw [← L.ad_smul_of_comm_ring, ← e]; rfl)
  have y : ad D.L ℝ D.y₀ *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A) = 0 := by
    rw [L.ad_mul_vec_eq_neg_swap, neg_eq_zero]
    refine (Submodule.span_le (p := LinearMap.ker (ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A))).mulVecLin)).2 ?_ g.exi_138.1.2.2
    rintro _ ⟨b, hb, rfl⟩
    refine funext fun i => ?_
    have := RingHom.map_mulVec (Rat.castHom ℝ) (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A)) b i
    rw [(g.exi_138.2.1 _).1 (e ▸ g.𝔱.smul_mem _ ha) b hb, valuation_bound_of_canonical_data] at this
    exact this.symm.trans (map_zero _)
  rw [← (exists_scaled_comparison_maps φ _ u).1, ← (exists_scaled_comparison_maps φ _ u).2, exists_residue_intertwining h3 ⟨d, _, _, d0, z, z, fun N n0 => level_congruence_iff_reduction_eq.2 ?_⟩ l l]
  rw [level_congruence_iff_reduction_eq.1 (((𝒞.wf _ _ _ _ m).2.2.2.2 N n0 A).1), map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply _ (ad _ _ _),
    valuation_bound_of_canonical_data, valuation_bound_of_canonical_data]
  exact congrArg (ad D.L _ · * _) (funext fun i => ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).2 (first_factor_relation_of_product D 𝒞 τ _ w m A y N i n0)).symm)

end finite_scale_index.RankedValueSpace.Y
