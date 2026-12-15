import Mathlib
import P.CompatibleLevelOperators_M07053
import P.DifferentialIntegrality_M03930

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis
open Matrix Complex
open W hiding affine_embedding_principle has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open polynomial_differentiation_condition_1 hiding differential_integrality_property cocharacter_analytic_continuation differential_integrality_condition_2 even_theta_independence polynomial_filtration_condition_2 weighted_pullback_formula

abbrev hypersurface_at_point (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) (hy : y ∈ D.X) : IsHypersurfacePresentation := ⟨D.n, D.L, y, connectedComponentIn_subset _ _ hy⟩

theorem change_point_carrier (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) (hy : y ∈ D.X) : (hypersurface_at_point D y hy).X = D.X := by
  show connectedComponentIn (homogeneous_system_of_integral_extension D.L) y = connectedComponentIn (homogeneous_system_of_integral_extension D.L) D.y₀
  exact (connectedComponentIn_eq hy).symm

theorem differentiable_germ_mul_1 (D : IsHypersurfacePresentation) (f g : complex_coordinate_condition D.n ℝ → ℂ) (hf : D.DifferentiablePointGerm f) (hg : D.DifferentiablePointGerm g) :
    D.DifferentiablePointGerm (fun x => f x * g x) := by
  obtain ⟨φ, hφ, hfφ⟩ := hf
  obtain ⟨ψ, hψ, h_loc_5931⟩ := hg
  exact ⟨fun z => φ z * ψ z, hφ.mul hψ, fun y hy => by simp only [hfφ y hy, h_loc_5931 y hy]⟩

theorem differentiable_germ_pow (D : IsHypersurfacePresentation) (f : complex_coordinate_condition D.n ℝ → ℂ) (hf : D.DifferentiablePointGerm f) (k : ℕ) : D.DifferentiablePointGerm (fun x => f x ^ k) := by
  obtain ⟨φ, hφ, hfφ⟩ := hf
  exact ⟨fun z => φ z ^ k, hφ.pow k, fun y hy => by simp only [hfφ y hy]⟩

theorem rational_matrix_extension_mul {n : ℕ} (A B : transform_compatible n ℚ) : bifiltration_and_deriv_compatibility_of_over (A * B) = bifiltration_and_deriv_compatibility_of_over A * bifiltration_and_deriv_compatibility_of_over B := by
  have h := Matrix.map_mul (L := A) (M := B) (f := Rat.castHom ℝ)
  simpa [bifiltration_and_deriv_compatibility_of_over] using h

theorem map_rat_cast_mul {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) (B : Matrix (Fin b) (Fin c) ℚ) :
    (A * B).map (Rat.cast : ℚ → ℝ) = A.map (Rat.cast : ℚ → ℝ) * B.map (Rat.cast : ℚ → ℝ) := by
  have h := Matrix.map_mul (L := A) (M := B) (f := Rat.castHom ℝ)
  simpa using h

theorem rat_cast_mul_vec {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) (x : complex_coordinate_condition b ℚ) :
    cartier_operator_of_perfect_field (A *ᵥ x) = A.map (Rat.cast : ℚ → ℝ) *ᵥ cartier_operator_of_perfect_field x := by
  ext i
  simp [cartier_operator_of_perfect_field, Matrix.mulVec, dotProduct]

theorem lifted_matrix_commutes_with_ad (D : IsHypersurfacePresentation) (ω : transform_compatible D.n ℚ) (hω : ω ∈ matrix_sequence_congruence D) (x : complex_coordinate_condition D.n ℝ) :
    bifiltration_and_deriv_compatibility_of_over ω * ad D.L ℝ x = ad D.L ℝ x * bifiltration_and_deriv_compatibility_of_over ω := by
  have key : ∀ i, bifiltration_and_deriv_compatibility_of_over ω * (D.L.c i).map (Int.cast : ℤ → ℝ) = (D.L.c i).map (Int.cast : ℤ → ℝ) * bifiltration_and_deriv_compatibility_of_over ω := by
    intro i
    have h := hω (Pi.single i 1)
    have hs : ad D.L ℚ (Pi.single i 1) = (D.L.c i).map (Int.cast : ℤ → ℚ) := by
      simp [ad, Pi.single_apply]
    rw [hs] at h
    have h2 := congrArg (fun M : transform_compatible D.n ℚ => M.map (Rat.cast : ℚ → ℝ)) h
    simp only [map_rat_cast_mul, Matrix.map_map] at h2
    have hc : ((Rat.cast : ℚ → ℝ) ∘ (Int.cast : ℤ → ℚ)) = (Int.cast : ℤ → ℝ) := by
      funext z; simp
    rw [hc] at h2
    exact h2
  simp only [ad, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, key]

theorem commute_with_real_ad (D : IsHypersurfacePresentation) (P : transform_compatible D.n ℝ) (hP : P ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D)) (x : complex_coordinate_condition D.n ℝ) :
    P * ad D.L ℝ x = ad D.L ℝ x * P := by
  induction hP using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ω, hω, rfl⟩ := hy
    exact lifted_matrix_commutes_with_ad D ω hω x
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | smul r a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]

theorem span_commutes_with_matrix (D : IsHypersurfacePresentation) (T : transform_compatible D.n ℝ) (hT : ∀ ω ∈ matrix_sequence_congruence D, bifiltration_and_deriv_compatibility_of_over ω * T = T * bifiltration_and_deriv_compatibility_of_over ω) (Q : transform_compatible D.n ℝ)
    (hQ : Q ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D)) : Q * T = T * Q := by
  induction hQ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ω, hω, rfl⟩ := hy
    exact hT ω hω
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | smul r a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]

theorem intertwines_span_of_intertwines_generators (D D' : IsHypersurfacePresentation) (g : Matrix (Fin D.n) (Fin D'.n) ℝ)
    (hg : ∀ ω ∈ matrix_sequence_congruence D', ∃ ω' ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D), g * bifiltration_and_deriv_compatibility_of_over ω = ω' * g) (P : transform_compatible D'.n ℝ)
    (hP : P ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D')) : ∃ Q ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D), g * P = Q * g := by
  induction hP using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ω, hω, rfl⟩ := hy
    exact hg ω hω
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨h_arg_7977, hQa, complex_linear_part_basis⟩ := ha
    obtain ⟨Alg_100, hQb, antilinear_part_eq⟩ := hb
    exact ⟨h_arg_7977 + Alg_100, Submodule.add_mem _ hQa hQb, by rw [Matrix.mul_add, complex_linear_part_basis, antilinear_part_eq, Matrix.add_mul]⟩
  | smul r a _ ha =>
    obtain ⟨h_arg_7977, hQa, complex_linear_part_basis⟩ := ha
    exact ⟨r • h_arg_7977, Submodule.smul_mem _ r hQa, by rw [Matrix.mul_smul, complex_linear_part_basis, Matrix.smul_mul]⟩

theorem mul_right_cancel_of_full_row_rank {m p q : ℕ} (g : Matrix (Fin m) (Fin p) ℝ) (hg : g.rank = m) (A B : Matrix (Fin q) (Fin m) ℝ)
    (h : A * g = B * g) : A = B := by
  have htop : LinearMap.range g.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hg
  have wed_100 : ∀ y, A *ᵥ y = B *ᵥ y := by
    intro y
    have hy : y ∈ LinearMap.range g.mulVecLin := by rw [htop]; exact Submodule.mem_top
    obtain ⟨x, rfl⟩ := hy
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h]
  ext i k
  have := congrFun (wed_100 (Pi.single k 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem exists_rational_matrix_bound {a b : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) : ∃ B, rational_matrix_bound_2 B α := by
  refine ⟨∏ i, ∏ j, (α i j).den, ∏ i, ∏ j, (α i j).den, ?_, le_refl _, ?_⟩
  · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Rat.den_pos _
  · intro i j
    exact (Finset.dvd_prod_of_mem (fun j => (α i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (α i j).den) (Finset.mem_univ i))

theorem intertwining_of_compatible_embeddings (D₀ D D' : IsHypersurfacePresentation) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ)
    (t₀ : transform_compatible D₀.n ℚ) (t : transform_compatible D.n ℚ) (t' : transform_compatible D'.n ℚ) (g : Matrix (Fin D.n) (Fin D'.n) ℝ)
    (ht : t * ι = ι * t₀) (htc : ∀ ω ∈ matrix_sequence_congruence D, ω * t = t * ω)
    (ht' : t' * ι' = ι' * t₀) (h_loc_23190 : ∀ ω ∈ matrix_sequence_congruence D', ω * t' = t' * ω)
    (h_loc_16896 : g * ι'.map (Rat.cast : ℚ → ℝ) = ι.map (Rat.cast : ℚ → ℝ))
    (hg : ∀ ω ∈ matrix_sequence_congruence D', ∃ ω' ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D), g * bifiltration_and_deriv_compatibility_of_over ω = ω' * g)
    (commuting_matrix_polynomial_relation : ⊤ ≤ Submodule.span ℚ {v | ∃ (ω : transform_compatible D'.n ℚ) (x : complex_coordinate_condition D₀.n ℚ), (∀ z, ω * ad D'.L ℚ z = ad D'.L ℚ z * ω) ∧
      v = ω *ᵥ ι' *ᵥ x}) : g * bifiltration_and_deriv_compatibility_of_over t' = bifiltration_and_deriv_compatibility_of_over t * g := by
  have hme_102 : ∀ Q ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D), Q * bifiltration_and_deriv_compatibility_of_over t = bifiltration_and_deriv_compatibility_of_over t * Q := by
    intro Q hQ
    exact span_commutes_with_matrix D (bifiltration_and_deriv_compatibility_of_over t) (fun ω hω => by rw [← rational_matrix_extension_mul, ← rational_matrix_extension_mul, htc ω hω]) Q hQ
  have hι : bifiltration_and_deriv_compatibility_of_over t * ι.map (Rat.cast : ℚ → ℝ) = ι.map (Rat.cast : ℚ → ℝ) * bifiltration_and_deriv_compatibility_of_over t₀ := by
    simp only [bifiltration_and_deriv_compatibility_of_over]; rw [← map_rat_cast_mul, ← map_rat_cast_mul, ht]
  have hι' : bifiltration_and_deriv_compatibility_of_over t' * ι'.map (Rat.cast : ℚ → ℝ) = ι'.map (Rat.cast : ℚ → ℝ) * bifiltration_and_deriv_compatibility_of_over t₀ := by
    simp only [bifiltration_and_deriv_compatibility_of_over]; rw [← map_rat_cast_mul, ← map_rat_cast_mul, ht']
  have hgen : ∀ v : complex_coordinate_condition D'.n ℚ, g *ᵥ (bifiltration_and_deriv_compatibility_of_over t' *ᵥ cartier_operator_of_perfect_field v) = bifiltration_and_deriv_compatibility_of_over t *ᵥ (g *ᵥ cartier_operator_of_perfect_field v) := by
    intro v
    have wed_100 : v ∈ Submodule.span ℚ {v | ∃ (ω : transform_compatible D'.n ℚ) (x : complex_coordinate_condition D₀.n ℚ), (∀ z, ω * ad D'.L ℚ z = ad D'.L ℚ z * ω) ∧
      v = ω *ᵥ ι' *ᵥ x} := commuting_matrix_polynomial_relation Submodule.mem_top
    induction wed_100 using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨ω, x, hω, rfl⟩ := hy
      obtain ⟨ω', h_loc_10146, e⟩ := hg ω hω
      have h1 : cartier_operator_of_perfect_field (ω *ᵥ ι' *ᵥ x) = bifiltration_and_deriv_compatibility_of_over ω *ᵥ (ι'.map (Rat.cast : ℚ → ℝ) *ᵥ cartier_operator_of_perfect_field x) := by
        rw [rat_cast_mul_vec, rat_cast_mul_vec] <;> rfl
      have hc : bifiltration_and_deriv_compatibility_of_over t' * bifiltration_and_deriv_compatibility_of_over ω = bifiltration_and_deriv_compatibility_of_over ω * bifiltration_and_deriv_compatibility_of_over t' := by rw [← rational_matrix_extension_mul, ← rational_matrix_extension_mul, h_loc_23190 ω hω]
      have key : g * (bifiltration_and_deriv_compatibility_of_over t' * (bifiltration_and_deriv_compatibility_of_over ω * ι'.map (Rat.cast : ℚ → ℝ))) =
          bifiltration_and_deriv_compatibility_of_over t * (g * (bifiltration_and_deriv_compatibility_of_over ω * ι'.map (Rat.cast : ℚ → ℝ))) := by
        calc g * (bifiltration_and_deriv_compatibility_of_over t' * (bifiltration_and_deriv_compatibility_of_over ω * ι'.map (Rat.cast : ℚ → ℝ)))
            = g * (bifiltration_and_deriv_compatibility_of_over ω * (bifiltration_and_deriv_compatibility_of_over t' * ι'.map (Rat.cast : ℚ → ℝ))) := by
              rw [← Matrix.mul_assoc (bifiltration_and_deriv_compatibility_of_over t'), hc, Matrix.mul_assoc]
          _ = ω' * (g * ι'.map (Rat.cast : ℚ → ℝ) * bifiltration_and_deriv_compatibility_of_over t₀) := by
              rw [hι', ← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = ω' * (bifiltration_and_deriv_compatibility_of_over t * ι.map (Rat.cast : ℚ → ℝ)) := by rw [h_loc_16896, ← hι]
          _ = bifiltration_and_deriv_compatibility_of_over t * (ω' * ι.map (Rat.cast : ℚ → ℝ)) := by
              rw [← Matrix.mul_assoc, hme_102 ω' h_loc_10146, Matrix.mul_assoc]
          _ = bifiltration_and_deriv_compatibility_of_over t * (g * (bifiltration_and_deriv_compatibility_of_over ω * ι'.map (Rat.cast : ℚ → ℝ))) := by
              rw [← h_loc_16896, ← Matrix.mul_assoc ω', ← e, Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.mulVec_mulVec]
      rw [key]
    | zero =>
      have h_loc_4405 : cartier_operator_of_perfect_field (0 : complex_coordinate_condition D'.n ℚ) = 0 := by ext i; simp [cartier_operator_of_perfect_field]
      simp [h_loc_4405]
    | add a b _ _ ha hb =>
      have h_loc_4405 : cartier_operator_of_perfect_field (a + b) = cartier_operator_of_perfect_field a + cartier_operator_of_perfect_field b := by ext i; simp [cartier_operator_of_perfect_field]
      simp only [h_loc_4405, Matrix.mulVec_add, ha, hb]
    | smul r a _ ha =>
      have h_loc_4405 : cartier_operator_of_perfect_field (r • a) = (r : ℝ) • cartier_operator_of_perfect_field a := by ext i; simp [cartier_operator_of_perfect_field]
      simp only [h_loc_4405, Matrix.mulVec_smul, ha]
  ext a b
  have h := congrFun (hgen (Pi.single b 1)) a
  have hs : cartier_operator_of_perfect_field (Pi.single b (1 : ℚ)) = Pi.single b (1 : ℝ) := by
    ext i; by_cases h : i = b <;> simp [cartier_operator_of_perfect_field, Pi.single_apply, h]
  rw [hs, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single_one] using h


theorem exists_intertwiner_in_span (D : IsHypersurfacePresentation) (α : transform_compatible D.n ℚ) (hα : D.OrderedFamilyIso D α) (dif_105 : IsUnit α.det) (Q : transform_compatible D.n ℝ)
    (hQ : Q ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D)) : ∃ Q' ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D), Q' * bifiltration_and_deriv_compatibility_of_over α = bifiltration_and_deriv_compatibility_of_over α * Q := by
  have hinv : α * α⁻¹ = 1 := Matrix.mul_nonsing_inv α dif_105
  have hinv' : α⁻¹ * α = 1 := Matrix.nonsing_inv_mul α dif_105
  have h_loc_3314 : ∀ x, α * ad D.L ℚ x = ad D.L ℚ (α *ᵥ x) * α := hα.2.2.1
  have h1 : ∀ z, α * ad D.L ℚ (α⁻¹ *ᵥ z) = ad D.L ℚ z * α := by
    intro z
    have := h_loc_3314 (α⁻¹ *ᵥ z)
    rwa [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at this
  have hk : ∀ z, α⁻¹ * ad D.L ℚ z = ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹ := by
    intro z
    calc α⁻¹ * ad D.L ℚ z = α⁻¹ * ad D.L ℚ z * (α * α⁻¹) := by rw [hinv, mul_one]
      _ = α⁻¹ * (ad D.L ℚ z * α) * α⁻¹ := by simp only [mul_assoc]
      _ = α⁻¹ * (α * ad D.L ℚ (α⁻¹ *ᵥ z)) * α⁻¹ := by rw [h1]
      _ = (α⁻¹ * α) * ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹ := by simp only [mul_assoc]
      _ = ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹ := by rw [hinv', one_mul]
  induction hQ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨q, hq, rfl⟩ := hy
    refine ⟨bifiltration_and_deriv_compatibility_of_over (α * q * α⁻¹), ⟨α * q * α⁻¹, ?_, rfl⟩ |> Submodule.subset_span, ?_⟩
    · intro z
      calc α * q * α⁻¹ * ad D.L ℚ z = α * (q * (α⁻¹ * ad D.L ℚ z)) := by simp only [mul_assoc]
        _ = α * (q * (ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹)) := by rw [hk z]
        _ = α * (ad D.L ℚ (α⁻¹ *ᵥ z) * q * α⁻¹) := by rw [← mul_assoc q, hq]
        _ = (α * ad D.L ℚ (α⁻¹ *ᵥ z)) * (q * α⁻¹) := by simp only [mul_assoc]
        _ = (ad D.L ℚ z * α) * (q * α⁻¹) := by rw [h1]
        _ = ad D.L ℚ z * (α * q * α⁻¹) := by simp only [mul_assoc]
    · rw [← rational_matrix_extension_mul, ← rational_matrix_extension_mul]
      congr 1
      simp only [mul_assoc, hinv', mul_one]
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨h_arg_7977, hQa, complex_linear_part_basis⟩ := ha
    obtain ⟨Alg_100, hQb, antilinear_part_eq⟩ := hb
    exact ⟨h_arg_7977 + Alg_100, Submodule.add_mem _ hQa hQb, by rw [add_mul, mul_add, complex_linear_part_basis, antilinear_part_eq]⟩
  | smul r a _ ha =>
    obtain ⟨h_arg_7977, hQa, complex_linear_part_basis⟩ := ha
    exact ⟨r • h_arg_7977, Submodule.smul_mem _ r hQa, by rw [smul_mul_assoc, mul_smul_comm, complex_linear_part_basis]⟩

theorem is_unit_det_of_is_unit_lift_det (D : IsHypersurfacePresentation) (α : transform_compatible D.n ℚ) (hu : IsUnit (bifiltration_and_deriv_compatibility_of_over α).det) : IsUnit α.det := by
  have h : (bifiltration_and_deriv_compatibility_of_over α).det = ((α.det : ℚ) : ℝ) := by
    have h := RingHom.map_det (Rat.castHom ℝ) α
    simpa [bifiltration_and_deriv_compatibility_of_over, RingHom.mapMatrix_apply] using h.symm
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [h, h0, Rat.cast_zero] at hu
  exact not_isUnit_zero hu

theorem wronskian_bounds_mono (D : IsHypersurfacePresentation) (Z Z' : ℕ) (y : complex_coordinate_condition D.n ℝ) (h : WronskianValuationBounds D Z y) (int_109 : Z ≤ Z') : WronskianValuationBounds D Z' y := by
  refine ⟨h.1, fun a ha => ?_⟩
  have h1 := h.2 a ha
  have hq : 0 ≤ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) ⬝ᵥ D.exists_exponential_summability y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) := by
    by_contra hneg
    push_neg at hneg
    have : (Z : ℝ) * (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) ⬝ᵥ D.exists_exponential_summability y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg.le
    linarith
  calc (1 : ℝ) ≤ Z * (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) ⬝ᵥ D.exists_exponential_summability y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) := h1
    _ ≤ Z' * (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) ⬝ᵥ D.exists_exponential_summability y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) := mul_le_mul_of_nonneg_right (by exact_mod_cast int_109) hq

def matrix_pair_bound (c : ℕ) (D : IsHypersurfacePresentation) (X : ℕ) (t : Fin 2 → transform_compatible D.n ℚ) (i : Fin 2) : Prop :=
  ∀ B (Z k : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ), 0 < k → D.DifferentiablePointGerm f → ∀ l, AffineLieMorphism D B (t i) l → ∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l),
    (∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), isi_100 D k f y ≤ 1) → WronskianValuationBounds D Z x →
      ∃ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), WronskianValuationBounds D ((X + 2) ^ c) y ∧ isi_100 D k f x ≤ (X + Z + 2) ^ (c * k) * isi_100 D k f y

theorem finite_transform_bound_mono (c c' : ℕ) (hc : c ≤ c') (D : IsHypersurfacePresentation) (X : ℕ) (t : Fin 2 → transform_compatible D.n ℚ) (i : Fin 2)
    (h : matrix_pair_bound c D X t i) : matrix_pair_bound c' D X t i := by
  intro B Z k f hk hf l hl x hx noe_100 h_loc_3150
  obtain ⟨y, hy, h_arg_5022, combine_arithmetic_bounds⟩ := h B Z k f hk hf l hl x hx noe_100 h_loc_3150
  refine ⟨y, hy, wronskian_bounds_mono D _ _ y h_arg_5022 (Nat.pow_le_pow_right (by omega) hc), combine_arithmetic_bounds.trans ?_⟩
  have h0 : 0 ≤ isi_100 D k f y := by unfold isi_100; positivity
  apply mul_le_mul_of_nonneg_right _ h0
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have int_109 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right k hc)

theorem transform_bound_of_embedding (hTR : monomial_parameter_count_condition) (h_loc_5254 : zilber_pink_height_conjecture) (hFI : polynomial_extension_criterion) (h_loc_9999 : polynomial_witness_bound)
    (D₀ : IsHypersurfacePresentation) (t₀ : Fin 2 → transform_compatible D₀.n ℚ) (h_loc_5334 : valuative_differential_condition D₀)
    (D' : IsHypersurfacePresentation) (ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ) (X' : ℕ) (t' : Fin 2 → transform_compatible D'.n ℚ) (hS' : valuative_differential_condition D')
    (hbc' : bounded_presentation_embedding D₀ D' ι' X' X') (hex' : determinant_product_equations D' ι' t₀ t') (i : Fin 2) (y' : complex_coordinate_condition D'.n ℝ) (hy' : y' ∈ D'.X)
    (hRA : differential_height_family_condition D' (bifiltration_and_deriv_compatibility_of_over (t' i))) (h_loc_16547 : t' i * t' i = 1) (h_loc_18247 : aeval_eq_zero_iff_of_prime_relation (t' i) y' = y')
    (P : transform_compatible D'.n ℝ) (hPs : P ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D')) (hP0 : P ≠ 0) (h_loc_18133 : P * P = P)
    (hW : ∀ W : Submodule ℝ (complex_coordinate_condition D'.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ scaled_mul_mem_filtration D'.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D'.pp y', aeval_eq_zero_iff_of_prime_relation (t' i) v = v → ad D'.L ℝ v *ᵥ x ∈ W) → W = ⊥) :
    ∃ c, ∀ D ι X t, valuative_differential_condition D → D'.n = D.n → bounded_presentation_embedding D₀ D ι X X → determinant_product_equations D ι t₀ t → matrix_pair_bound c D X t i := by
  have hX₁ : (hypersurface_at_point D' y' hy').X = D'.X := change_point_carrier D' y' hy'
  have h_loc_10419 : differential_height_family_condition (hypersurface_at_point D' y' hy') (bifiltration_and_deriv_compatibility_of_over (t' i)) := ⟨hRA.1, by rw [hX₁]; exact hRA.2⟩
  have h_loc_21126 : bifiltration_and_deriv_compatibility_of_over (t' i) * bifiltration_and_deriv_compatibility_of_over (t' i) = 1 := by
    rw [← rational_matrix_extension_mul, h_loc_16547]
    ext a b
    by_cases h : a = b <;> simp [bifiltration_and_deriv_compatibility_of_over, Matrix.one_apply, h]
  obtain ⟨c, hc⟩ := h_loc_9999 (hypersurface_at_point D' y' hy') (bifiltration_and_deriv_compatibility_of_over (t' i)) P h_loc_10419 h_loc_21126 h_loc_18247 hW hP0 h_loc_18133
    (fun x => commute_with_real_ad D' P hPs x)
  refine ⟨c, fun D ι X t hS hdim hbc hex => ?_⟩
  intro B Z k f hk hf l hl x hx noe_100 h_loc_3150
  obtain ⟨g, h_arg_14439, h_loc_16896, h_arg_8975⟩ := hFI D₀ D' ι' D ι X' X' X X h_loc_5334 hS' hS hbc' hbc hdim
  obtain ⟨h_arg_13239, -⟩ := hTR D' D g h_arg_14439
  obtain ⟨hgr, hgn, h_arg_2581, -⟩ := h_arg_14439
  obtain ⟨α, ⟨h_loc_18816, h_arg_5301, -⟩, h_le_2610⟩ := hl
  have h_loc_15989 : differential_height_family_condition D (bifiltration_and_deriv_compatibility_of_over α) := connectedComponentIn_subset {g : transform_compatible D.n ℝ | differential_height_family_condition D g} 1 h_arg_5301
  have h_loc_11026 : IsUnit (bifiltration_and_deriv_compatibility_of_over α) := (Matrix.isUnit_iff_isUnit_det _).2 h_loc_15989.1.1
  have hconj : g * bifiltration_and_deriv_compatibility_of_over (t' i) = bifiltration_and_deriv_compatibility_of_over (t i) * g :=
    intertwining_of_compatible_embeddings D₀ D D' ι ι' (t₀ i) (t i) (t' i) g (hex i).1 (hex i).2 (hex' i).1 (hex' i).2 h_loc_16896 h_arg_8975
      hbc'.2.2.2.2.2
  have h_loc_24346 : bifiltration_and_deriv_compatibility_of_over l * bifiltration_and_deriv_compatibility_of_over α = bifiltration_and_deriv_compatibility_of_over α * bifiltration_and_deriv_compatibility_of_over (t i) := by rw [← rational_matrix_extension_mul, ← rational_matrix_extension_mul, h_le_2610]
  have h_loc_17243 : (bifiltration_and_deriv_compatibility_of_over α * g) * bifiltration_and_deriv_compatibility_of_over (t' i) = bifiltration_and_deriv_compatibility_of_over l * (bifiltration_and_deriv_compatibility_of_over α * g) := by
    rw [Matrix.mul_assoc, hconj, ← Matrix.mul_assoc, ← h_loc_24346, Matrix.mul_assoc]
  have hRI' : theta_relation_ideal_1 (hypersurface_at_point D' y' hy') D (bifiltration_and_deriv_compatibility_of_over α * g) := by
    refine ⟨?_, hgn, ?_, ?_⟩
    · rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ h_loc_15989.1.1]
      exact hgr
    · intro z
      show bifiltration_and_deriv_compatibility_of_over α * g * ad D'.L ℝ z = ad D.L ℝ ((bifiltration_and_deriv_compatibility_of_over α * g) *ᵥ z) * (bifiltration_and_deriv_compatibility_of_over α * g)
      rw [Matrix.mul_assoc, h_arg_2581 z, ← Matrix.mul_assoc, h_loc_15989.1.2, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
    · show (bifiltration_and_deriv_compatibility_of_over α * g) *ᵥ y' ∈ D.X
      rw [← Matrix.mulVec_mulVec]
      exact h_loc_15989.2 _ (h_arg_13239.1 hy')
  obtain ⟨hbij, -, -, h_loc_22819, j, hjm, h_arg_9969, h_le_8357, -⟩ := hTR (hypersurface_at_point D' y' hy') D (bifiltration_and_deriv_compatibility_of_over α * g) hRI'
  have h_loc_3952 : ∀ z ∈ (hypersurface_at_point D' y' hy').X, sum_100 (hypersurface_at_point D' y' hy') z ≠ 0 := by
    intro z hz
    have h := ((h_loc_5254 (hypersurface_at_point D' y' hy') z hz).2.2.1 z hz).2.1
    exact norm_ne_zero_iff.2 h
  set f₁ : complex_coordinate_condition D'.n ℝ → ℂ := fun z => f ((bifiltration_and_deriv_compatibility_of_over α * g) *ᵥ z) * (j z)⁻¹ ^ k with hf₁
  have h_loc_6445 : ∀ z ∈ (hypersurface_at_point D' y' hy').X, isi_100 (hypersurface_at_point D' y' hy') k f₁ z = isi_100 D k f ((bifiltration_and_deriv_compatibility_of_over α * g) *ᵥ z) := by
    intro z hz
    have h_loc_6635 := (h_le_8357 z hz).1
    have hj0 : j z ≠ 0 := by
      intro h0
      apply h_loc_3952 z hz
      rw [← h_loc_6635, h0]
      simp
    have ha : 0 < ‖j z‖ := norm_pos_iff.2 hj0
    have hG : 0 ≤ sum_100 D ((bifiltration_and_deriv_compatibility_of_over α * g) *ᵥ z) := norm_nonneg _
    simp only [isi_100, hf₁]
    rw [← h_loc_6635, show (‖j z‖ ^ 2 * sum_100 D ((bifiltration_and_deriv_compatibility_of_over α * g) *ᵥ z)) ^ k = (‖j z‖ ^ k) ^ 2 * sum_100 D ((bifiltration_and_deriv_compatibility_of_over α * g) *ᵥ z) ^ k by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), norm_mul, norm_pow, norm_inv, inv_pow]
    field_simp
  have h_loc_18795 : (hypersurface_at_point D' y' hy').DifferentiablePointGerm f₁ :=
    differentiable_germ_mul_1 _ _ _ ((h_loc_22819 f).1 hf) (differentiable_germ_pow _ _ h_arg_9969.1 k)
  have is_unit_of_matrix_base_change : ∀ z ∈ ThetaLevelHypotheses (hypersurface_at_point D' y' hy') (bifiltration_and_deriv_compatibility_of_over (t' i)), (bifiltration_and_deriv_compatibility_of_over α * g) *ᵥ z ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) := by
    intro z hz
    refine ⟨hbij.1 hz.1, ?_⟩
    rw [Matrix.mulVec_mulVec, ← h_loc_17243, ← Matrix.mulVec_mulVec, hz.2]
  have h_le_8563 : ∀ z ∈ ThetaLevelHypotheses (hypersurface_at_point D' y' hy') (bifiltration_and_deriv_compatibility_of_over (t' i)), isi_100 (hypersurface_at_point D' y' hy') k f₁ z ≤ 1 := by
    intro z hz
    rw [h_loc_6445 z hz.1]
    exact noe_100 _ (is_unit_of_matrix_base_change z hz)
  have center_eq_comap_1 : ∀ ω : transform_compatible D.n ℝ, ω * (bifiltration_and_deriv_compatibility_of_over α * g) = (bifiltration_and_deriv_compatibility_of_over α * g) * P → ω ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D) := by
    intro ω hω
    obtain ⟨Q, hQ, h_loc_5630⟩ := intertwines_span_of_intertwines_generators D D' g h_arg_8975 P hPs
    obtain ⟨Q', hQ', h_loc_6183⟩ := exists_intertwiner_in_span D α h_loc_18816 (is_unit_det_of_is_unit_lift_det D α h_loc_15989.1.1) Q hQ
    have e1 : (ω * bifiltration_and_deriv_compatibility_of_over α) * g = (Q' * bifiltration_and_deriv_compatibility_of_over α) * g := by
      calc (ω * bifiltration_and_deriv_compatibility_of_over α) * g = ω * (bifiltration_and_deriv_compatibility_of_over α * g) := Matrix.mul_assoc _ _ _
        _ = bifiltration_and_deriv_compatibility_of_over α * g * P := hω
        _ = bifiltration_and_deriv_compatibility_of_over α * (g * P) := Matrix.mul_assoc _ _ _
        _ = bifiltration_and_deriv_compatibility_of_over α * (Q * g) := by rw [h_loc_5630]
        _ = (bifiltration_and_deriv_compatibility_of_over α * Q) * g := (Matrix.mul_assoc _ _ _).symm
        _ = (Q' * bifiltration_and_deriv_compatibility_of_over α) * g := by rw [h_loc_6183]
    have e2 := mul_right_cancel_of_full_row_rank g (hgr.trans hgn) _ _ e1
    have h_loc_25239 : (bifiltration_and_deriv_compatibility_of_over α).rank = D.n := by
      rw [Matrix.rank_of_isUnit _ h_loc_11026, Fintype.card_fin]
    have spe_100 := mul_right_cancel_of_full_row_rank (bifiltration_and_deriv_compatibility_of_over α) h_loc_25239 _ _ e2
    rw [spe_100]
    exact hQ'
  obtain ⟨x₁, hx₁, hgx⟩ := hbij.2.2 hx.1
  have hgx' : (bifiltration_and_deriv_compatibility_of_over α * g) *ᵥ x₁ = x := hgx
  have h_mem_1139 : x₁ ∈ ThetaLevelHypotheses (hypersurface_at_point D' y' hy') (bifiltration_and_deriv_compatibility_of_over (t' i)) := by
    refine ⟨hx₁, ?_⟩
    apply hbij.2.1 (h_loc_10419.2 x₁ hx₁) hx₁
    show (bifiltration_and_deriv_compatibility_of_over α * g) *ᵥ (bifiltration_and_deriv_compatibility_of_over (t' i) *ᵥ x₁) = (bifiltration_and_deriv_compatibility_of_over α * g) *ᵥ x₁
    rw [Matrix.mulVec_mulVec, h_loc_17243, ← Matrix.mulVec_mulVec, hgx', hx.2]
  obtain ⟨y₁, hy₁, h_arg_5022, combine_arithmetic_bounds⟩ := hc D (bifiltration_and_deriv_compatibility_of_over α * g) X Z k f₁ hS hRI' center_eq_comap_1 hbc.2.2.2.2.1 hk h_loc_18795 h_le_8563 x₁ h_mem_1139
    ((congrArg (WronskianValuationBounds D Z) hgx').mpr h_loc_3150)
  refine ⟨(bifiltration_and_deriv_compatibility_of_over α * g) *ᵥ y₁, is_unit_of_matrix_base_change y₁ hy₁, h_arg_5022, ?_⟩
  have e1 := h_loc_6445 x₁ hx₁
  have e2 := h_loc_6445 y₁ hy₁.1
  rw [hgx'] at e1
  rw [← e1]
  exact le_of_le_of_eq combine_arithmetic_bounds (congrArg _ e2)

theorem differential_integral_comparison (hTR : monomial_parameter_count_condition) (h_loc_5254 : zilber_pink_height_conjecture) (hFI : polynomial_extension_criterion) (h_loc_9999 : polynomial_witness_bound) (hBC : integral_differentiability_condition) (hHK : differential_integrality_condition_3) : integral_derivative_condition_2 := by
  intro D₀ y₀ t₀ h_loc_11894 n
  obtain ⟨coordinate_transform, τB, -, hB⟩ := hBC D₀ y₀ t₀ h_loc_11894 n
  obtain ⟨cH, hH⟩ := hHK n
  have h_loc_5334 : valuative_differential_condition D₀ := h_loc_11894.exists_limit_polynomial_system.1
  have hy₀ : y₀ ∈ D₀.X := h_loc_11894.exists_limit_polynomial_system.2.2.2
  have szp_100 : ∀ (m : ℕ) (i : Fin 2), ∃ c, ∀ D ι X t, valuative_differential_condition D → D.n ≤ n → D.n = m → bounded_presentation_embedding D₀ D ι X X →
      determinant_product_equations D ι t₀ t → matrix_pair_bound c D X t i := by
    intro m i
    by_cases hm : ∃ (D' : IsHypersurfacePresentation) (ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ) (X' : ℕ) (t' : Fin 2 → transform_compatible D'.n ℚ),
        valuative_differential_condition D' ∧ D'.n ≤ n ∧ D'.n = m ∧ bounded_presentation_embedding D₀ D' ι' X' X' ∧ determinant_product_equations D' ι' t₀ t'
    · obtain ⟨D', ι', X', t', hS', hn', hm', hbc', hex'⟩ := hm
      obtain ⟨-, -, -, hBi⟩ := hB D' ι' X' t' hS' hn' hbc' hex'
      obtain ⟨h_loc_16911, h_loc_16547, h_loc_18247, ⟨P, hPs, hP0, h_loc_18133, hW⟩, -⟩ := hBi i
      have hy' : aeval_eq_zero_iff_of_prime_relation ι' y₀ ∈ D'.X := hbc'.2.2.2.1 y₀ hy₀
      obtain ⟨B₀, hB₀⟩ := exists_rational_matrix_bound (t' i)
      have hRA : differential_height_family_condition D' (bifiltration_and_deriv_compatibility_of_over (t' i)) :=
        (hH D' X' hn' hS' hbc'.2.2.2.2.1 B₀ (t' i) (aeval_eq_zero_iff_of_prime_relation ι' y₀) 0 h_loc_16911 hB₀).1
      obtain ⟨c, hc⟩ := transform_bound_of_embedding hTR h_loc_5254 hFI h_loc_9999 D₀ t₀ h_loc_5334 D' ι' X' t' hS' hbc' hex' i (aeval_eq_zero_iff_of_prime_relation ι' y₀) hy' hRA h_loc_16547 h_loc_18247
        P hPs hP0 h_loc_18133 hW
      exact ⟨c, fun D ι X t hS _ hD hbc hex => hc D ι X t hS (hm'.trans hD.symm) hbc hex⟩
    · exact ⟨0, fun D ι X t hS hn hD hbc hex => absurd ⟨D, ι, X, t, hS, hn, hD, hbc, hex⟩ hm⟩
  choose cf hcf using szp_100
  refine ⟨∑ m ∈ Finset.range (n + 1), ∑ j, cf m j, (), trivial, fun D ι X t hS hn hbc hex => ?_⟩
  intro B Z k f hk hf i l hl x hx noe_100 h_loc_3150
  have hle : cf D.n i ≤ ∑ m ∈ Finset.range (n + 1), ∑ j, cf m j := by
    calc cf D.n i ≤ ∑ j, cf D.n j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ ∑ m ∈ Finset.range (n + 1), ∑ j, cf m j :=
        Finset.single_le_sum (f := fun m => ∑ j, cf m j) (fun m _ => Nat.zero_le _)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  exact finite_transform_bound_mono _ _ hle D X t i (hcf D.n i D ι X t hS hn rfl hbc hex) B Z k f hk hf l hl x hx noe_100 h_loc_3150

end finite_scale_index.is_adjoint_weight_basis
