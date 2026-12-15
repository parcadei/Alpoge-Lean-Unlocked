import P.NormSqMulPowLeSumOfSquares_M94371
import P.ExistsIntermediateFieldWithIndepGenera_M64599

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.MatrixModules
open Matrix finite_scale_index.L finite_scale_index.growth_subalgebra finite_scale_index.LT.A RankedValueSpace RankedValueSpace.K RankedValueSpace.A Complex IsLocalRing
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open binary_lie_comparison_property (exi_103 exists_uniform_fixed_space_bounds)
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials WeightedPullbackData)
variable {D : IsHypersurfacePresentation} {l p : ℕ} {𝔱 T : RootCorootAxioms D.n} {H : WeightedLieBasis D.n l} {P : transform_compatible D.n ℂ} {k : Fin D.n} {θ : transform_compatible D.n ℚ}

theorem coordinates_action (x) : block_mem_lie_algebra_iff (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials θ x) = intermediate_field_of_polynomial_hypotheses θ *ᵥ block_mem_lie_algebra_iff x := funext fun i => by simp [intermediate_field_of_polynomial_hypotheses, integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials, block_mem_lie_algebra_iff, mulVec, dotProduct]
theorem fixed_space_matrix_mul_vec {u x} (h : x ∈ hypersurface_complexity_bound_1 H) : exists_uniform_fixed_space_bounds H u *ᵥ x = x := funext fun i => by
  by_cases e : H.wt i = 0
  · simp [exists_uniform_fixed_space_bounds, mulVec_diagonal, e, binary_lie_comparison_property.unit_product_zero]
  · simp [exists_uniform_fixed_space_bounds, mulVec_diagonal, h i e]
theorem rat_matrix_map_injective {n} : Function.Injective (intermediate_field_of_polynomial_hypotheses (n := n)) := Matrix.map_injective Rat.cast_injective
theorem monomial_product_eq_dot_product {R ι : Type} [CommRing R] (s : Finset ι) (ζ : ι → Rˣ) (ν : ι → Fin l → ℤ) (w) :
    exi_103 (fun k => ∏ o ∈ s, ζ o ^ ν o k) w = ∏ o ∈ s, ζ o ^ (w ⬝ᵥ ν o) := by
  simp only [exi_103, ← Finset.prod_zpow]
  exact Finset.prod_comm.trans (Finset.prod_congr rfl fun o _ => binary_lie_comparison_property.prod_powers_eq_pow_dot_product (ν o) w (ζ o))
theorem PadicComplexRealization.exists_rational_intertwiner_of_weight_vanishing {s op m ν h u finset_spec} (d : PadicComplexRealization D 𝔱 H P) (r : WeightedAutomorphyData H s op m ν h) (permuted_coordinate_valuation_gap : ∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ, CanonicalAnticommutationRelations P σ a k)
    (f : H.wt k ≠ 0) (hT : exists_uniform_bound_of_small_sq_integral T = Submodule.span ℂ {v | ∃ o ∈ s, v = P *ᵥ h o ∨ v = P *ᵥ antilinear_part_eq o ∨ v = P *ᵥ antilinear_part_eq (op o)})
    (a : intermediate_field_of_polynomial_hypotheses θ * P = P * exists_uniform_fixed_space_bounds H u) (z : ∀ a σ, CanonicalAnticommutationRelations P σ a k → H.wt a ⬝ᵥ finset_spec = 0)
    (b : ∀ w, (∀ (σ : InvariantTensorStabilizer) V, matrix_pair_compatible_1 H H (P⁻¹ * P.map σ) V → (w ᵥ* V) ⬝ᵥ finset_spec = 0) → exi_103 u w = 1) :
    exi_103 u (H.wt k) = 1 ∧ (∀ g ∈ U H ⊤ {v | ∃ a σ, CanonicalAnticommutationRelations P σ a k ∧ H.wt a = v}, Commute (exists_uniform_fixed_space_bounds H u) g) ∧ (∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses T D.y₀, integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials θ x = x) ∧
      ∀ r M α, integral_matrix_polynomial_bound.ThetaRelationEmbedding D r M T α → Commute α θ := by
  have map_zeta_ratio_inv_action : ∀ (σ : InvariantTensorStabilizer) V, matrix_pair_compatible_1 H H (P⁻¹ * P.map σ) V → ∀ a τ, CanonicalAnticommutationRelations P τ a k → H.wt a ⬝ᵥ V *ᵥ finset_spec = 0 := fun σ V w a τ e => by
    obtain ⟨j, c⟩ := (d.sj σ).row a
    rw [← w.dot_singleton_coordinate c, z j _ (d.anticommutation_trans (d.anticommutation_symm c ((d.sj σ).exists_definable_point c ((d.sj τ).weight_ne_zero_of_entry_ne_zero e f))) e f)]
  have determinant_product_equations_of_fintype : ∀ a, (∃ τ, CanonicalAnticommutationRelations P τ a k) → exi_103 u (H.wt a) = 1 := fun a ⟨τ, e⟩ => b _ fun σ V w => by rw [← dotProduct_mulVec, map_zeta_ratio_inv_action σ V w a τ e]
  have sp : ∀ W : Submodule ℂ (complex_coordinate_condition D.n ℂ), (∀ x ∈ hypersurface_complexity_bound_1 H, P *ᵥ x ∈ W) → (∀ a, (∃ τ, CanonicalAnticommutationRelations P τ a k) → P *ᵥ antilinear_part_eq a ∈ W) → exists_uniform_bound_of_small_sq_integral T ≤ W := fun W c e =>
    hT ▸ Submodule.span_le.2 (by
      rintro _ ⟨o, u, rfl | rfl | rfl⟩
      exacts [c _ (r.co o).1, e _ ((permuted_coordinate_valuation_gap _).1 ⟨o, u, .inl rfl⟩), e _ ((permuted_coordinate_valuation_gap _).1 ⟨o, u, .inr rfl⟩)])
  have fx : ∀ x ∈ hypersurface_complexity_bound_1 H, intermediate_field_of_polynomial_hypotheses θ *ᵥ P *ᵥ x = P *ᵥ x := fun x c => by rw [mulVec_mulVec, a, ← mulVec_mulVec, fixed_space_matrix_mul_vec c]
  refine ⟨determinant_product_equations_of_fintype k ⟨_, d.anticommutation_refl (σ := .refl ℂ) rfl⟩, fun g => binary_lie_comparison_property.unipotent_induction (Commute.one_right _) (fun i _ ⟨c, τ, e, v⟩ x _ => ?_) fun _ _ => Commute.mul_right,
    fun x c => block_map_injective ?_, fun _ _ α ⟨⟨j, hk⟩, _, _, c⟩ => rat_matrix_map_injective ?_⟩
  · exact (binary_lie_comparison_property.torus_mul_root_element u i x).trans (by rw [← v, determinant_product_equations_of_fintype c ⟨τ, e⟩, Units.val_one, one_mul])
  · have := sp (LinearMap.eqLocus (intermediate_field_of_polynomial_hypotheses θ).mulVecLin LinearMap.id) fx (fun a' e => show intermediate_field_of_polynomial_hypotheses θ *ᵥ _ = P *ᵥ _ by
      rw [mulVec_mulVec, a, ← mulVec_mulVec, exists_uniform_fixed_space_bounds, binary_lie_comparison_property.diagonal_mul_vec_single, determinant_product_equations_of_fintype a' e, Units.val_one, one_smul]) (M.block_mem_of_residue c.2)
    have t := fx _ (d.coeff_add_2 (M.block_mem_of_residue d.exi_138.1.2.2))
    rw [d.is_analytic_over_of_involution_preserving] at t
    rw [show block_mem_lie_algebra_iff (x - D.y₀) = block_mem_lie_algebra_iff x - block_mem_lie_algebra_iff D.y₀ from funext fun i => ofReal_sub _ _] at this
    rw [coordinates_action, ← sub_left_inj (a := block_mem_lie_algebra_iff D.y₀)]
    exact (by rw [mulVec_sub, t] : _ = intermediate_field_of_polynomial_hypotheses θ *ᵥ (block_mem_lie_algebra_iff x - block_mem_lie_algebra_iff D.y₀)).trans this
  · have k : P⁻¹ * (intermediate_field_of_polynomial_hypotheses α * P) * exists_uniform_fixed_space_bounds H u = exists_uniform_fixed_space_bounds H u * (P⁻¹ * (intermediate_field_of_polynomial_hypotheses α * P)) := kernel_bracket_entry.2 fun i j e => by
      rw [← sub_add_cancel (H.wt i) (H.wt j), binary_lie_comparison_property.evaluation_add, b (H.wt i - H.wt j) fun σ V w => ?_, one_mul]
      obtain ⟨y, co⟩ := exists_weighted_automorphy_factor d.σ (V *ᵥ finset_spec)
      have t := sp (LinearMap.ker (B D.L (P *ᵥ y))) (fun x c => show B D.L _ _ = 0 by rw [← d.period_embedding_of_projective_criterion, pairing_eq_zero_of_mem d.σ co.1 c, mulVec_zero])
        fun a ⟨τ, e⟩ => show B D.L _ _ = 0 by rw [← d.period_embedding_of_projective_criterion, hypersurface_scaling_eq co.1, co.2, map_zeta_ratio_inv_action σ V w a τ e, Int.cast_zero, zero_smul, mulVec_zero]
      have t2 : intermediate_field_of_polynomial_hypotheses α *ᵥ P *ᵥ y = P *ᵥ y := M.linear_map_mem_of_span (𝔱 := LinearMap.eqLocus α.mulVecLin LinearMap.id)
        (W := LinearMap.eqLocus (intermediate_field_of_polynomial_hypotheses α).mulVecLin LinearMap.id) (fun t b =>
          funext fun i => ((Rat.castHom ℂ).map_mulVec α t i).symm.trans (congrArg _ (congrFun b i))) (mem_cell_iff_scaled_bounds.2 fun φ => c _ fun x v => by
            rw [ad_mul_vec_eq_neg_swap, ← M.linear_map_comp_mul_vec, ← LT.ad_complexification_1, ← bracket_eq_ad_mul_vec_1, prod_linear_combinations_eq_det_smul, show B D.L _ _ = 0 from t (M.ex_mem_closed_unit_ball v), neg_zero]
            exact funext fun _ => neg_eq_zero.2 (map_zero φ))
      have matrix_submodule_bound_combined := local_bounds_iff_integral_multiple.1 ((d.period_embedding_of_projective_criterion.exi_104 d.r).mul ((pullback_separates_levels hk).mul d.period_embedding_of_projective_criterion)) y
      rw [← mulVec_mulVec, ← mulVec_mulVec, t2, d.arithmetic_function_family_of_intertwining, adjoint_eq_diagonal co.1] at matrix_submodule_bound_combined
      have := kernel_bracket_entry.1 matrix_submodule_bound_combined i j e
      rw [← dotProduct_mulVec, sub_dotProduct, sub_eq_zero]
      exact Int.cast_injective (((co.2 i).symm.trans this.symm).trans (co.2 j))
    have e : intermediate_field_of_polynomial_hypotheses θ = P * exists_uniform_fixed_space_bounds H u * P⁻¹ := by rw [← a, mul_assoc, d.r, mul_one]
    rw [matrix_lift_mul_2, matrix_lift_mul_2, e]
    linear_combination (norm := noncomm_ring) P * k * P⁻¹ - d.r * intermediate_field_of_polynomial_hypotheses α * P * exists_uniform_fixed_space_bounds H u * P⁻¹ + P * exists_uniform_fixed_space_bounds H u * P⁻¹ * intermediate_field_of_polynomial_hypotheses α * d.r

theorem int_cast_ne_zero_of_nat_abs_lt {F : Type} [Field F] (h : p.Prime) (z : (p : F) = 0) {m : ℤ} (a : m ≠ 0) (b : m.natAbs < p) : (m : F) ≠ 0 := fun e => by
  obtain ⟨x, y, t⟩ := (Int.isCoprime_iff_gcd_eq_one.2 (Nat.coprime_of_lt_prime (Int.natAbs_ne_zero.2 a) b h) : IsCoprime (p : ℤ) m).map
    (Int.castRingHom F)
  simp [z, e] at t
theorem exists_field_endomorphism_of_stable_prime {ι : Type} [Fintype ι] (v : ι → Fin l → ℤ) : ∃ ν c, ∀ i, v i ≠ 0 → ∀ (F : Type) [Field F] (p : ℕ), p.Prime → c < p → (p : F) = 0 →
    (2 : F) ^ (v i ⬝ᵥ ν) ≠ 1 := by
  obtain ⟨ν, h⟩ := growth_subalgebra.gen (fun i : {i // v i ≠ 0} => v i.1) fun i => i.2
  obtain ⟨c, g⟩ := Finite.exists_le fun i => ((2 : ℤ) ^ (v i ⬝ᵥ ν).natAbs - 1).natAbs
  refine ⟨ν, c, fun i a F _ p b d z e => int_cast_ne_zero_of_nat_abs_lt b z (sub_ne_zero.2 (one_lt_pow₀ one_lt_two (Int.natAbs_ne_zero.2 (h ⟨i, a⟩))).ne') ((g i).trans_lt d) ?_⟩
  rcases (v i ⬝ᵥ ν).natAbs_eq with t | t <;> rw [t] at e <;> simpa [sub_eq_zero, -Nat.cast_natAbs] using e
variable (w : automorphic_norm_condition_1) (e : Loc p)
include w
theorem submodule_bound_of_compatible_valuations {a : e.W} : residue e.W a = 0 ↔ (p : e.W) ∣ a := by
  rw [residue_eq_zero_iff, ← eq_maximalIdeal (exists_nonarchimedean_approximation w e).2.2.1]; exact Ideal.mem_span_singleton
theorem residue_eq_iff_dvd_sub {a b : e.W} : residue e.W a = residue e.W b ↔ (p : e.W) ∣ a - b := by rw [← submodule_bound_of_compatible_valuations w, map_sub, sub_eq_zero]
theorem residue_endomorphism_congruence {a b : e.W} (h : residue e.W a = residue e.W b) : residue e.W (e.valuation_ring_endomorphism a) = residue e.W (e.valuation_ring_endomorphism b) :=
  (residue_eq_iff_dvd_sub w e).2 (map_sub e.valuation_ring_endomorphism a b ▸ prime_dvd_map e.valuation_ring_endomorphism ((residue_eq_iff_dvd_sub w e).1 h))
theorem prime_cast_residue_eq_zero : (p : ResidueField e.W) = 0 := (map_natCast (residue e.W) p).symm.trans ((submodule_bound_of_compatible_valuations w e).2 dvd_rfl)
theorem exists_witt_lift (k : local_lifts_and_unit_condition) (l : 2 < p) (t : e.Wˣ) (η : ℤˣ) (a : e.valuation_ring_endomorphism t = (t ^ (η : ℤ)).1) (b : residue e.W t ^ 4 ≠ 1) : ∃ d, e.valuation_ring_endomorphism d = d ∧
    ∀ d' s, e.valuation_ring_endomorphism d' = d' → residue e.W d' = residue e.W d → s ^ 2 = witt_linear_map e d' → ∃ (z ζ : e.Wˣ) (ε : ℤˣ), witt_linear_map e z = s ∧
      witt_linear_map e ζ = (1 + s) / (1 - s) ∧ residue e.W ζ = residue e.W t ^ (ε : ℤ) ∧ e.valuation_ring_endomorphism ζ = (ζ ^ (η : ℤ)).1 := by
  have two : (2 : ResidueField e.W) ≠ 0 := by simpa using int_cast_ne_zero_of_nat_abs_lt e.v.hp.1 (prime_cast_residue_eq_zero w e) two_ne_zero l
  have t0 := (t.isUnit.map (residue e.W)).ne_zero
  have t1 : residue e.W t - 1 ≠ 0 := fun z => b (by rw [sub_eq_zero.1 z, one_pow])
  have t2 : residue e.W t + 1 ≠ 0 := fun z => b (by rw [eq_neg_of_add_eq_zero_left z]; norm_num)
  obtain ⟨c, hc⟩ := (residue_ne_zero_iff_isUnit (t.1 + 1)).1 (by simpa using t2)
  have s1 : ∀ {F : Type} [Field F] (φ : e.W →+* F), φ ((t - 1) * c⁻¹.1) = (φ t - 1) / (φ t + 1) := fun φ => by simp [hc, div_eq_mul_inv]
  have s2 : e.valuation_ring_endomorphism ((t - 1) * c⁻¹.1) = (η : ℤ) * ((t - 1) * c⁻¹.1) := eq_zero_of_witt_linear_map_eq_zero e ((s1 ((witt_linear_map e).comp e.valuation_ring_endomorphism)).trans (by
    have u0 := (t.isUnit.map (witt_linear_map e)).ne_zero
    have u1 : witt_linear_map e t + 1 ≠ 0 := by simpa [hc] using (c.isUnit.map (witt_linear_map e)).ne_zero
    have mem_subfield_of_algebraic_sequence : 1 + witt_linear_map e t ≠ 0 := add_comm _ (1 : ℂ) ▸ u1
    rw [map_mul, s1, RingHom.comp_apply, a]
    rcases Int.units_eq_one_or η with rfl | rfl <;> simp
    field_simp; ring))
  have mul_vec_eq_zero_of_det_ne_zero := s1 (residue e.W)
  generalize (t - 1) * c⁻¹.1 = s₀ at *
  have h_le_1167 : ((η : ℤ) : e.W) ^ 2 = 1 := by rcases Int.units_eq_one_or η with rfl | rfl <;> simp
  refine ⟨s₀ ^ 2, by rw [map_pow, s2, mul_pow, h_le_1167, one_mul], fun d' s f g h => ?_⟩
  obtain ⟨z, rfl, o⟩ := (k.2 p e l).2.1 s₀ d' s ((residue_ne_zero_iff_isUnit _).1 (mul_vec_eq_zero_of_det_ne_zero ▸ div_ne_zero t1 t2)) ((residue_eq_iff_dvd_sub w e).1 g) h
  obtain ⟨ε, o⟩ : ∃ ε : ℤˣ, residue e.W z = residue e.W ((ε : ℤ) * s₀) := o.elim (fun o => ⟨1, (residue_eq_iff_dvd_sub w e).2 (by simpa using o)⟩)
    fun o => ⟨-1, (residue_eq_iff_dvd_sub w e).2 (by simpa using o)⟩
  have ist_100 := residue_endomorphism_congruence w e o
  rw [map_mul e.valuation_ring_endomorphism, s2, map_intCast, mul_left_comm, map_mul, ← o, map_intCast] at ist_100
  rw [map_mul, mul_vec_eq_zero_of_det_ne_zero, map_intCast] at o
  have n : residue e.W z ≠ 0 ∧ 1 + residue e.W z ≠ 0 ∧ 1 - residue e.W z ≠ 0 ∧
      (1 + residue e.W z) / (1 - residue e.W z) = residue e.W t ^ (ε : ℤ) := by
    have bracket_quadratic_form_le : 1 + (residue e.W t - 1) / (residue e.W t + 1) = 2 * residue e.W t / (residue e.W t + 1) := by field_simp; ring
    have definable_formula_exists_arrays : 1 - (residue e.W t - 1) / (residue e.W t + 1) = 2 / (residue e.W t + 1) := by field_simp; ring
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [o, bracket_quadratic_form_le, definable_formula_exists_arrays, ← sub_eq_add_neg, two, t0, t1, t2] <;> field_simp
  obtain ⟨z, rfl⟩ := (residue_ne_zero_iff_isUnit z).1 n.1
  obtain ⟨x, hx⟩ := (residue_ne_zero_iff_isUnit (1 + z.1)).1 (by simpa using n.2.1)
  obtain ⟨y, hy⟩ := (residue_ne_zero_iff_isUnit (1 - z.1)).1 (by simpa using n.2.2.1)
  have determinant_product_equations_of_pos : ∀ {F : Type} [Field F] (φ : e.W →+* F), φ (x * y⁻¹).1 = (1 + φ z) / (1 - φ z) := fun φ => by simp [hx, hy, div_eq_mul_inv]
  have det_102 : e.valuation_ring_endomorphism z = (η : ℤ) * z := (sq_eq_sq_iff_eq_or_eq_neg.1 (by
    rw [mul_pow, h_le_1167, one_mul, ← map_pow, eq_zero_of_witt_linear_map_eq_zero e ((map_pow _ _ _).trans h), f])).resolve_right fun q => by
      rw [q, map_neg, map_mul, map_intCast, neg_eq_iff_add_eq_zero, ← two_mul] at ist_100
      rcases Int.units_eq_one_or η with rfl | rfl <;> simp [two, n.1] at ist_100
  refine ⟨z, x * y⁻¹, ε, rfl, determinant_product_equations_of_pos _, (determinant_product_equations_of_pos _).trans n.2.2.2, eq_zero_of_witt_linear_map_eq_zero e ((determinant_product_equations_of_pos ((witt_linear_map e).comp e.valuation_ring_endomorphism)).trans ?_)⟩
  rw [RingHom.comp_apply, det_102]
  rcases Int.units_eq_one_or η with rfl | rfl
  · simpa using (determinant_product_equations_of_pos (witt_linear_map e)).symm
  · simp [hx, hy, div_eq_mul_inv, sub_eq_add_neg]

end finite_scale_index.period_coordinate_list.MatrixModules
