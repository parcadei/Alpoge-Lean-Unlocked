import P.ExistsCombinedThetaData_M85176
import P.LeExpandedBoundOfLevelLe_M87340
import P.MemOfCoordinateExtension_M79308
import P.ContDiffAndPolynomialOfLinearGenerator_M90223
import P.IsDependentOverSetMono_M79974
import P.PrimeSpecializationOfUniformizer_M47300
import P.ProjectionEqOfBracketEqZero_M79434

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.LocalAnalyticFunctions
open finite_scale_index finite_scale_index.H finite_scale_index.L finite_scale_index.H.AlgebraicFunctions Matrix
open Complex hiding exp
open NormedSpace (exp)

variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} {a : ℂ} {M M' N : transform_compatible D.n ℂ}

theorem map_polynomial_smul (σ : ℂ ≃+* ℂ) (a : ℂ) (M : transform_compatible D.n ℂ) : σ.mapMatrix (a • M) = σ a • σ.mapMatrix M := Matrix.ext fun _ _ => map_mul σ _ _
variable (D y) in
def J (σ : ℂ ≃+* ℂ) : transform_compatible D.n ℂ := ad D.L ℂ (σ ∘ block_mem_lie_algebra_iff y)
theorem map_corrected_block (σ : ℂ ≃+* ℂ) : σ.mapMatrix (corrected_block_apply D.L (block_mem_lie_algebra_iff y)) = σ I • J D y σ :=
  (map_polynomial_smul σ _ _).trans (congrArg (σ I • ·) (map_matrix_ad σ.toRingHom (block_mem_lie_algebra_iff y)))
theorem map_matrix_projector_formulas (σ : ℂ ≃+* ℂ) : σ.mapMatrix (D.exi_101 y) = (2 : ℂ)⁻¹ • (σ I • J D y σ * σ I • J D y σ - σ I • J D y σ) ∧
    σ.mapMatrix (D.pm y) = (2 : ℂ)⁻¹ • (σ I • J D y σ + σ I • J D y σ * σ I • J D y σ) := by
  simp only [hypersurface_evaluation_eq, pm_eq_coordinate_eval, algebra_transform_2, algebra_transform_1, map_polynomial_smul, map_sub, map_add, map_mul, map_corrected_block, map_inv₀, map_ofNat, and_self]
theorem map_conjugate_cocharacter (σ : ℂ ≃+* ℂ) : (exists_bounded_conjugate_cocharacter D y a).map σ = σ a • σ.mapMatrix (D.exi_101 y) + (σ a)⁻¹ • σ.mapMatrix (D.pm y) +
    (1 - σ.mapMatrix (D.exi_101 y) - σ.mapMatrix (D.pm y)) := by
  show σ.mapMatrix _ = _
  simp only [exists_bounded_conjugate_cocharacter, map_polynomial_smul, map_sub, map_add, map_one, map_inv₀]
theorem commutes_with_mapped_projectors {σ : ℂ ≃+* ℂ} (h : Commute (J D y σ) M) : Commute (σ.mapMatrix (D.exi_101 y)) M ∧ Commute (σ.mapMatrix (D.pm y)) M := by
  have := h.smul_left (σ I)
  rw [(map_matrix_projector_formulas σ).1, (map_matrix_projector_formulas σ).2]
  exact ⟨((this.mul_left this).sub_left this).smul_left _, (this.add_left (this.mul_left this)).smul_left _⟩
theorem exists_base_coordinates_of_galois_stable_line {x : complex_coordinate_condition D.n ℂ} (h : ∀ σ, J D y σ *ᵥ x = 0) (l : List (ℂ ≃+* ℂ)) :
    (l.map fun σ : ℂ ≃+* ℂ => (exists_bounded_conjugate_cocharacter D y a).map σ).prod *ᵥ x = x :=
  List.prod_induction (· *ᵥ x = x) (fun _ _ p q => by rw [← mulVec_mulVec, q, p]) (one_mulVec x) (List.forall_mem_map.2 fun σ _ => by
    simp only [map_conjugate_cocharacter, (map_matrix_projector_formulas σ).1, (map_matrix_projector_formulas σ).2, add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, h, mulVec_zero, smul_zero, sub_zero,
      add_zero, zero_add, one_mulVec])
variable (D y) in
def determinant_product_equations (M : transform_compatible D.n ℂ) : Prop := ∃ Z, (∀ N, (∀ σ, Commute N (J D y σ)) → Commute N (ad D.L ℂ Z)) ∧ M = exp (ad D.L ℂ Z)
theorem determinant_product_equations.smooth_mollifier_commutator_deriv_bound (h : determinant_product_equations D y M) (k : ∀ σ, Commute N (J D y σ)) : Commute N M := let ⟨_, p, e⟩ := h; e ▸ commute_exp_right (p N k)
variable (c : D.complex_matrix_function_condition y)
include c
theorem jacobians_commute (σ τ : ℂ ≃+* ℂ) : Commute (J D y σ) (J D y τ) := by
  have := ad_mul_vec_eq_commutator (L := D.L) (block_mem_lie_algebra_iff y) (σ.trans τ.symm ∘ block_mem_lie_algebra_iff y)
  rw [show ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ _ = 0 from complex_structure_mul_conjugate c _, ad_zero_2] at this
  have := Commute.map (sub_eq_zero.1 this.symm).symm τ.toRingHom.mapMatrix
  rwa [map_matrix_ad, map_matrix_ad, show τ.toRingHom ∘ σ.trans τ.symm ∘ block_mem_lie_algebra_iff y = σ ∘ block_mem_lie_algebra_iff y from funext fun _ => τ.apply_symm_apply _] at this
theorem gram_form_eq_quadratic_of_sum (a0 : a ≠ 0) (σ : ℂ ≃+* ℂ) : determinant_product_equations D y ((exists_bounded_conjugate_cocharacter D y a).map σ) ∧
    (exists_bounded_conjugate_cocharacter D y a).map σ * σ.mapMatrix (D.exi_101 y) = σ a • σ.mapMatrix (D.exi_101 y) ∧
    (exists_bounded_conjugate_cocharacter D y a).map σ * σ.mapMatrix (D.pm y) = (σ a)⁻¹ • σ.mapMatrix (D.pm y) ∧ (exists_bounded_conjugate_cocharacter D y a).map σ *
      (1 - σ.mapMatrix (D.exi_101 y) - σ.mapMatrix (D.pm y)) = (1 : ℂ) • (1 - σ.mapMatrix (D.exi_101 y) - σ.mapMatrix (D.pm y)) := by
  have h := congrArg σ.mapMatrix (coordinate_condition_of_mem (connectedComponentIn_subset _ _ c.1) : valuation_two_family_condition D.L (block_mem_lie_algebra_iff y))
  rw [map_mul, map_mul, map_corrected_block] at h
  obtain ⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := mem_of_coordinate_extension h (map_matrix_projector_formulas σ).1 (map_matrix_projector_formulas σ).2 ((map_ne_zero σ).2 a0)
  rw [map_conjugate_cocharacter, ← finite_prime_condition_of_max_valuation_diff]
  exact ⟨⟨-log (σ a) • σ I • σ ∘ block_mem_lie_algebra_iff y, fun N k => by rw [ad_smul_of_comm_ring, ad_smul_of_comm_ring]; exact ((k σ).smul_right _).smul_right _,
    by rw [ad_smul_of_comm_ring, ad_smul_of_comm_ring]; rfl⟩, e1, e2, spe_100⟩
theorem determinant_product_equations.exists_root_system_lift (h : determinant_product_equations D y M) (h' : determinant_product_equations D y M') : Commute M M' := h'.smooth_mollifier_commutator_deriv_bound fun σ => (h.smooth_mollifier_commutator_deriv_bound (jacobians_commute c σ)).symm
theorem conjugate_product_equations (a0 : a ≠ 0) (l : List (ℂ ≃+* ℂ)) : determinant_product_equations D y (l.map fun σ : ℂ ≃+* ℂ => (exists_bounded_conjugate_cocharacter D y a).map σ).prod :=
  List.prod_induction (determinant_product_equations D y) (fun _ _ ⟨Z, p, e⟩ ⟨Z', p', e'⟩ => ⟨Z + Z', fun N k => ad_add_3 Z Z' ▸ (p N k).add_right (p' N k), by
    rw [e, e', ad_add_3, exp_add_of_commute _ _ (p' _ fun σ => (p _ (jacobians_commute c σ)).symm)]⟩)
    ⟨0, fun N _ => by rw [ad_zero_2]; exact .zero_right _, by rw [ad_zero_2, NormedSpace.exp_zero]⟩
    (List.forall_mem_map.2 fun σ _ => (gram_form_eq_quadratic_of_sum c a0 σ).1)
theorem determinant_product_equations.sq_le_sum_norm_pow_sq (h : determinant_product_equations D y M) (r : M.map (starRingEnd ℂ) = M) : ∃ x, M * M = (exp (ad D.L ℝ x)).map ofReal := by
  obtain ⟨Z, p, e⟩ := h
  have k : (ad D.L ℂ Z).map (starRingEnd ℂ) = ad D.L ℂ (starRingEnd ℂ ∘ Z) := map_matrix_ad (starRingEnd ℂ) Z
  refine ⟨fun i => 2 * (Z i).re, ?_⟩
  rw [N.AnalyticContinuity_9.map_of_real_matrix_exp, ← ad_complexification, show block_mem_lie_algebra_iff (fun i => 2 * (Z i).re) = Z + starRingEnd ℂ ∘ Z from funext fun i => (add_conj (Z i)).symm,
    ad_add_3, exp_add_of_commute _ _ (p _ fun σ => ?_).symm, ← k, ← conj_matrix_exp, ← e, r]
  have := (p _ (jacobians_commute c (σ.trans starRingAut))).symm.map (starRingEnd ℂ).mapMatrix
  rwa [J, map_matrix_ad, map_matrix_ad, show starRingEnd ℂ ∘ σ.trans starRingAut ∘ block_mem_lie_algebra_iff y = σ ∘ block_mem_lie_algebra_iff y from funext fun _ => star_star _] at this
theorem top (a0 : a ≠ 0) {O : ValuationSubring ℂ} (l : List (ℂ ≃+* ℂ)) (h : ∀ σ ∈ l, O.valuation (σ a) = 1) :
    ∀ x, x ∈ S O (l.map fun σ : ℂ ≃+* ℂ => (exists_bounded_conjugate_cocharacter D y a).map σ).prod 1 := by
  induction l with
  | nil => exact fun x => series_sum_mem rfl ((one_mulVec x).trans (one_smul _ _).symm)
  | cons σ l ih =>
    intro x
    replace ih := ih fun τ m => h τ (List.mem_cons_of_mem _ m)
    obtain ⟨p, q⟩ := commutes_with_mapped_projectors ((conjugate_product_equations c a0 l).smooth_mollifier_commutator_deriv_bound (jacobians_commute c σ))
    obtain ⟨-, e1, e2, spe_100⟩ := gram_form_eq_quadratic_of_sum c a0 σ
    have v := h σ List.mem_cons_self
    have := add_mem (add_mem (mul_vec_mem_scaled_lattice (π := 1) p e1 (by rw [v, map_one]) ih x) (mul_vec_mem_scaled_lattice q e2 (by rw [map_inv₀, v, inv_one, map_one]) ih x))
      (mul_vec_mem_scaled_lattice (((Commute.one_left _).sub_left p).sub_left q) spe_100 rfl ih x)
    rwa [← add_mulVec, ← add_mulVec, sub_sub, add_sub_cancel, one_mulVec] at this
theorem exists_intermediate_field_with_indep_generators {K : Equ_100} [FiniteDimensional ℚ K] [IsGalois ℚ K] (gram_pairing_constraint : I ∈ K) (eventually_residue_span_bound : ∀ i, block_mem_lie_algebra_iff y i ∈ K) {s : (K ≃ₐ[ℚ] K) → ℂ ≃+* ℂ}
    (hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a) {l : List (K ≃ₐ[ℚ] K)} (l1 : l.Nodup) (exists_square_decomposition_of_quartic : ∀ τ, τ ∈ l) (mem_level_three_of_related : a ∈ K) (a0 : a ≠ 0) :
    ∃ g : transform_compatible D.n ℚ, g.map Rat.cast = ((l.map s).map fun σ : ℂ ≃+* ℂ => (exists_bounded_conjugate_cocharacter D y a).map σ).prod := by
  let ι : transform_compatible D.n K →+* transform_compatible D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have cont_diff_at_smul_fderiv_apply : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have tendsto_inv_pow_at_top_zero : D.complex_structure_intertwine y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, eventually_residue_span_bound i⟩, map_matrix_ad _ _⟩
  have mul_106 : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.exi_101 y ∈ ι.range := neg_mem (cont_diff_at_smul_fderiv_apply _ mul_106 _ (add_mem (cont_diff_at_smul_fderiv_apply _ gram_pairing_constraint _ tendsto_inv_pow_at_top_zero) (pow_mem tendsto_inv_pow_at_top_zero 2)))
  have r2 : D.pm y ∈ ι.range := cont_diff_at_smul_fderiv_apply _ mul_106 _ (sub_mem (cont_diff_at_smul_fderiv_apply _ gram_pairing_constraint _ tendsto_inv_pow_at_top_zero) (pow_mem tendsto_inv_pow_at_top_zero 2))
  obtain ⟨m, hm⟩ : exists_bounded_conjugate_cocharacter D y a ∈ ι.range := add_mem (add_mem (cont_diff_at_smul_fderiv_apply _ mem_level_three_of_related _ r1) (cont_diff_at_smul_fderiv_apply _ (inv_mem mem_level_three_of_related) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (exists_bounded_conjugate_cocharacter D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ =>
    Commute.of_map inj (by rw [← e, ← e]; exact (gram_form_eq_quadratic_of_sum c a0 _).1.exists_root_system_lift c (gram_form_eq_quadratic_of_sum c a0 _).1)
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (exists_square_decomposition_of_quartic τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, exists_square_decomposition_of_quartic _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  refine ⟨of g, ?_⟩
  rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (exists_bounded_conjugate_cocharacter D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
    ← List.map_map, ← map_list_prod]
  exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
theorem galois_valuation_estimate (weighted_projectors_mul_inverse : SiegelGeometry.F.zilber_pink_height_bound_13) (gp : polynomial_differentiation_condition_1.prime_power_residue_ring) {K : Equ_100} [FiniteDimensional ℚ K] [IsGalois ℚ K] (gram_pairing_constraint : I ∈ K) (eventually_residue_span_bound : ∀ i, block_mem_lie_algebra_iff y i ∈ K)
    {O : ValuationSubring ℂ} (mem_level_three_of_related : a ∈ K) (a0 : a ≠ 0) (v1 : O.valuation a < 1)
    (v2 : ∀ σ : ℂ ≃+* ℂ, (∃ τ : K ≃ₐ[ℚ] K, τ ≠ 1 ∧ ∀ z : K, σ z = τ z) → O.valuation (σ a) = 1) :
    ∃ (g g' : transform_compatible D.n ℚ) (l : List (ℂ ≃+* ℂ)), l.length ≤ Module.finrank ℚ K ∧
      g.map Rat.cast = (l.map fun σ : ℂ ≃+* ℂ => (exists_bounded_conjugate_cocharacter D y a⁻¹).map σ).prod ∧
      g'.map Rat.cast = (l.map fun σ : ℂ ≃+* ℂ => (exists_bounded_conjugate_cocharacter D y a).map σ).prod ∧ (g * g)⁻¹ = g' * g' ∧ rational_matrix_point_condition D y (g * g) := by
  classical
  obtain ⟨s, s1, hs⟩ : ∃ s : (K ≃ₐ[ℚ] K) → ℂ ≃+* ℂ, s 1 = .refl ℂ ∧ ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := by
    choose s hs using fun τ : K ≃ₐ[ℚ] K => (weighted_projectors_mul_inverse K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
      ((algebraMap K ℂ).comp (τ : K →+* K))
    refine ⟨fun τ => if τ = 1 then .refl ℂ else s τ, if_pos rfl, fun τ a => ?_⟩
    beta_reduce
    split_ifs with h
    exacts [by rw [h]; rfl, hs τ a]
  obtain ⟨l, l1, exists_square_decomposition_of_quartic⟩ : ∃ l : List (K ≃ₐ[ℚ] K), (1 :: l).Nodup ∧ ∀ τ, τ ∈ 1 :: l := ⟨(Finset.univ.erase 1).toList,
    List.nodup_cons.2 ⟨by simp, Finset.nodup_toList _⟩, fun τ => by simp [em]⟩
  have i0 := inv_ne_zero a0
  obtain ⟨g, e⟩ := exists_intermediate_field_with_indep_generators c gram_pairing_constraint eventually_residue_span_bound hs l1 exists_square_decomposition_of_quartic (inv_mem mem_level_three_of_related) i0
  obtain ⟨g', e'⟩ := exists_intermediate_field_with_indep_generators c gram_pairing_constraint eventually_residue_span_bound hs l1 exists_square_decomposition_of_quartic mem_level_three_of_related a0
  have mm : ∀ u w : transform_compatible D.n ℚ, (u * w).map (Rat.cast : ℚ → ℂ) = u.map Rat.cast * w.map Rat.cast := fun _ _ =>
    Matrix.map_mul (f := Rat.castHom ℂ)
  have u : g' * g = 1 := map_injective (Rat.cast_injective (α := ℂ)) ((mm _ _).trans (by
    rw [e, e', weight_submonoid.ValuationIntegrality_5.smooth_exterior_expression (fun σ τ => (gram_form_eq_quadratic_of_sum c a0 σ).1.exists_root_system_lift c (gram_form_eq_quadratic_of_sum c i0 τ).1) fun σ =>
      (map_mul σ.mapMatrix _ _).symm.trans ((congrArg _ (cocharacter_mul_inv c.1 a0).2).trans (map_one _))]
    exact (Matrix.map_one _ Rat.cast_zero Rat.cast_one).symm))
  have mem_subfield_of_algebraic_sequence : g' * g' * (g * g) = 1 := by rw [mul_assoc, ← mul_assoc g' g, u, one_mul, u]
  have q : analytic_matrix_data.intermediate_field_of_polynomial_hypotheses D (g * g) = g.map Rat.cast * g.map Rat.cast := (Matrix.ext fun _ _ => ofReal_ratCast _).trans (mm g g)
  have fx : ∀ x : complex_coordinate_condition D.n ℝ, (∀ σ, J D y σ *ᵥ block_mem_lie_algebra_iff x = 0) → W.aeval_eq_zero_iff_of_prime_relation (g * g) x = x := fun x h => funext fun i => ofReal_injective
    (congrFun (show block_mem_lie_algebra_iff (W.aeval_eq_zero_iff_of_prime_relation (g * g) x) = block_mem_lie_algebra_iff x from (complexify_mul_vec_1 _ x).trans ((congrArg (· *ᵥ block_mem_lie_algebra_iff x) q).trans
      (by rw [← mulVec_mulVec, e, exists_base_coordinates_of_galois_stable_line h, exists_base_coordinates_of_galois_stable_line h]))) i)
  obtain ⟨x, hx⟩ := ((congrArg (determinant_product_equations D y) e).mpr (conjugate_product_equations c i0 _)).sq_le_sum_norm_pow_sq c (Matrix.ext fun i j => map_ratCast (starRingEnd ℂ) (g i j))
  have m : W.bifiltration_and_deriv_compatibility_of_over (g * g) ∈ W.BoundedCentralizerWitness D := by
    rw [show W.bifiltration_and_deriv_compatibility_of_over (g * g) = exp (ad D.L ℝ x) from map_injective ofReal_injective (q.trans hx)]; exact (gp D).2.1 x
  have bounded_relation_complexity_of_section_coordinate := ((gp D).2.2.1 _ m).1
  refine ⟨g, g', _, ((List.length_map _).trans_le l1.length_le_card).trans AlgEquiv.card_le, e, e', inv_eq_left_inv mem_subfield_of_algebraic_sequence,
    ⟨⟨(rank_of_isUnit _ (IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 mem_subfield_of_algebraic_sequence))).trans (Fintype.card_fin _), rfl, fib_100.ProjectivePolynomials.map_ad_intertwining (Rat.castHom ℝ) bounded_relation_complexity_of_section_coordinate.1.2,
      bounded_relation_complexity_of_section_coordinate.2⟩, fun z h => funext fun i => Rat.cast_injective (α := ℝ) (((Rat.castHom ℝ).map_mulVec _ z i).trans
        (congrFun (fx (cartier_operator_of_perfect_field z) fun σ => funext fun j => ?_) i))⟩, m, fx y fun σ => ?_, O, a * a, mul_ne_zero a0 a0,
    (map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' v1.le).trans_lt v1), ?_⟩
  · have := σ.toRingHom.map_mulVec (ad D.L ℂ (block_mem_lie_algebra_iff y)) (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field z)) j
    rw [show (ad D.L ℂ (block_mem_lie_algebra_iff y)).map σ.toRingHom = J D y σ from map_matrix_ad σ.toRingHom _, show σ.toRingHom ∘ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field z) = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field z) from
      funext fun k => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field], ad_complexification, ← complexify_mul_vec_1, h y c.1] at this
    exact this.symm.trans (map_zero σ)
  · exact (ad_mul_vec_eq_neg_swap _ _).trans (neg_eq_zero.2 (complex_structure_mul_conjugate c σ))
  rintro _ ⟨z, rfl⟩
  rw [q]
  refine square_eq_galois_weight ?_
  rw [e, List.map_cons, List.map_cons, List.prod_cons, s1]
  exact mul_vec_mem_scaled_lattice (commutes_with_mapped_projectors (σ := .refl ℂ) ((conjugate_product_equations c i0 _).smooth_mollifier_commutator_deriv_bound (jacobians_commute c _))).2 (gram_form_eq_quadratic_of_sum c i0 (.refl ℂ)).2.2.1 (congrArg _ (inv_inv a))
    (top c i0 _ (List.forall_mem_map.2 fun τ k => by
      rw [map_inv₀, map_inv₀, v2 _ ⟨τ, fun o => (List.nodup_cons.1 l1).1 (o ▸ k), hs τ⟩, inv_one])) z
omit c

section
open AckermannBounds_1 K.box_parametrization_principle
variable {R m : ℕ} {z w : ℂ}
theorem square_add_three_le_auxiliary_bound (R : ℕ) : (R + 3) ^ 2 ≤ A 1 R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (specializes_of_normalized_monomials R)
theorem factorial_le_auxiliary_bound (R : ℕ) : R.factorial ≤ A 1 R := R.factorial_le_pow.trans (((Nat.pow_le_pow_left (by omega) _).trans
  (Nat.pow_le_pow_right (by omega) (by omega))).trans (specializes_of_normalized_monomials R))
theorem pow_le_uniform_bound {d : ℕ} (h : m ≤ R) (h' : d ≤ R) : m ^ d ≤ A 1 R := ((Nat.pow_le_pow_left (by omega) _).trans
  (Nat.pow_le_pow_right (by omega) (by omega))).trans (specializes_of_normalized_monomials R)
theorem polynomial_expression_bound_map_of_monomials (b : ContainsSpecialLinear_1 R) (e : A 1 R = m) {t : ℤ} (h : is_dependent_over_set R z) (h' : is_dependent_over_set R w) (l : |t| ≤ R) : is_dependent_over_set m (z + t * w) :=
  have o : 2 ≤ R := le_trans (by norm_num) b
  is_dependent_over_set_mono_1 (dependent_add_1 (is_dependent_over_set_mono_1 h (le_iterate_bounded_step 4 R)) (dependent_mul (exists_int_eq_coordinate l (one_le_two.trans o)) h' o) (o.trans (le_iterate_bounded_step 4 R)))
    ((special_linear_small_rank (k := 8) b).trans_eq e)
theorem power_series_lift_of_generators (b : ContainsSpecialLinear_1 R) (h : is_dependent_over_set R z) : finite_place_sum R.factorial 1 z := ⟨(pow_one (R.factorial : ℂ)).symm ▸ (arithmetic_valuation_condition_holds R z h).2.2.2.2.1, fun σ =>
  (arithmetic_valuation_condition_holds R _ ((arithmetic_valuation_condition_holds R z h).2.2.2.1 σ)).1.trans (by
    rw [pow_one]; exact_mod_cast Nat.lt_factorial_self (le_trans (by norm_num) b))⟩
theorem dependent_of_special_linear (b : ContainsSpecialLinear_1 R) : is_dependent_over_set R I := ⟨.X ^ 2 + .C 1, Polynomial.X_pow_add_C_ne_zero two_pos 1, Polynomial.natDegree_X_pow_add_C.trans_le
  (le_trans (by norm_num) b), fun i => by
    have : 65536 ≤ R := b
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, abs_le]; split_ifs <;> omega, by simp⟩
theorem block_coordinate_dependent (h : dependent_automorphy_entries ℝ R y) (i) : is_dependent_over_set R (block_mem_lie_algebra_iff y i) := (h (i, ())).imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply ofRealHom.toIntAlgHom _ P).trans ((congrArg _ p.2.2.2).trans (map_zero _))⟩
theorem size (s : HeightGrowthBounds D R) (h : dependent_automorphy_entries ℝ R y) (k : is_dependent_over_set R a) {g : transform_compatible D.n ℚ} {l : List (ℂ ≃+* ℂ)} (n : l.length ≤ R)
    (e : g.map Rat.cast = (l.map fun σ : ℂ ≃+* ℂ => (exists_bounded_conjugate_cocharacter D y a).map σ).prod) : IteratedIdealBounds (A 2 R) (g * g) := fun i j => by
  have b : 65536 ≤ R := s.1
  have f := Nat.self_le_factorial R
  have o : 2 ≤ R.factorial := by omega
  have n' := s.2.1.1.trans f
  have h0 : entrywise_finite_place_sum R.factorial (1 + 1 + 1) (ad D.L ℂ (block_mem_lie_algebra_iff y)) := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_apply]
    exact .pol_100 ((Fintype.card_fin _).trans_le n') fun k => (power_series_lift_of_generators b (block_coordinate_dependent h k)).mul (power_series_lift_of_generators b (exists_int_eq_coordinate (s.2.1.2 k i j) (by omega)))
  have h1 : entrywise_finite_place_sum R.factorial 4 (corrected_block_apply D.L (block_mem_lie_algebra_iff y)) := (entrywise_finite_place_sum.smul (power_series_lift_of_generators b (dependent_of_special_linear b)) h0 :)
  have h2 := power_series_lift_of_generators b (arithmetic_valuation_condition_holds R _ (exists_int_eq_coordinate (c := 2) (by rw [abs_two]; omega) (by omega))).2.2.1
  rw [Int.cast_ofNat] at h2
  have p : entrywise_finite_place_sum R.factorial 15 (D.exi_101 y) := by rw [hypersurface_evaluation_eq]; exact (entrywise_finite_place_sum.smul h2 ((h1.mul n' h1).fg_adjoin_and_is_transcendence_basis o h1) :)
  have q : entrywise_finite_place_sum R.factorial 15 (D.pm y) := by rw [pm_eq_coordinate_eval]; exact (entrywise_finite_place_sum.smul h2 (h1.add o (h1.mul n' h1)) :)
  have u : entrywise_finite_place_sum R.factorial 66 (exists_bounded_conjugate_cocharacter D y a) := (((entrywise_finite_place_sum.smul (power_series_lift_of_generators b k) p).add o (entrywise_finite_place_sum.smul (power_series_lift_of_generators b (arithmetic_valuation_condition_holds R a k).2.2.1) q)).add o
    ((entrywise_finite_place_sum.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis o p).fg_adjoin_and_is_transcendence_basis o q) :)
  have v := entrywise_finite_place_sum.witt_filtration_finset_prod n' (f := fun σ : ℂ ≃+* ℂ => (exists_bounded_conjugate_cocharacter D y a).map σ) (fun σ i j => (u i j).map σ) l
  rw [← e] at v
  replace v := v.mul n' v
  rw [show g.map (Rat.cast : ℚ → ℂ) * g.map Rat.cast = (g * g).map Rat.cast from (Matrix.map_mul (f := Rat.castHom ℂ)).symm] at v
  obtain ⟨t, t1, t2⟩ := finite_place_sum.exists_intermediate_field_with_indep_generators (q := (g * g) i j) (v i j)
  generalize hk : l.length * (66 + 1) + l.length * (66 + 1) + 1 = d at t1 t2
  have r : d + d ≤ (R + 3) ^ 2 := by nlinarith [Nat.mul_le_mul_right R b]
  have w : R.factorial ^ d * R.factorial ^ d ≤ A 2 R :=
    (pow_add _ _ _).ge.trans ((pow_le_uniform_bound (factorial_le_auxiliary_bound R) (r.trans (square_add_three_le_auxiliary_bound R))).trans_eq (scale_add 1 1 R))
  generalize A 2 R = B at w
  have wei_121 : 0 < R.factorial ^ d := by positivity
  refine PolynomialMethods.K.IntermediateFieldArithmetic_1.dependent_of_bounded_fraction (a := (R.factorial ^ d : ℕ)) (b := t) ((Nat.mul_pos wei_121 wei_121).trans_le w) (Int.natCast_ne_zero.2 wei_121.ne')
    ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 ((Nat.le_mul_self _).trans w))) (t2.trans (by exact_mod_cast w)) (by rw [t1]; push_cast; rfl)

theorem intermediate_valuation_at_scale : multivariate_polynomial_condition_91 := fun weighted_projectors_mul_inverse gp D R y s ⟨c, h⟩ => by
  have b : ∀ j, ContainsSpecialLinear_1 (A j R) := fun j => le_trans s.1 (le_expanded_bound_of_level_le j R)
  obtain ⟨f, -, ζ, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, -, four_tuple_coordinates⟩ := exists_bounded_conjugate_fields R {z | is_dependent_over_set R z} s.1 fun _ m => m
  obtain ⟨_, _⟩ := exists_independent_descent f (fun z ⟨P, p0, _, _, p⟩ => (IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective ⟨P, p0, p⟩).isIntegral)
    fun z ⟨P, p0, p1, p2, p⟩ w e => ⟨P, p0, p1, p2, (Polynomial.aeval_map_algebraMap ℚ w P).symm.trans
      (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ z ((Polynomial.aeval_map_algebraMap ℚ z P).trans p)) e)⟩
  have gram_pairing_constraint := IntermediateField.subset_adjoin ℚ {z : ℂ | is_dependent_over_set R z} (dependent_of_special_linear s.1)
  have eventually_residue_span_bound := fun i => IntermediateField.subset_adjoin ℚ {z : ℂ | is_dependent_over_set R z} (block_coordinate_dependent h i)
  generalize IntermediateField.adjoin ℚ {z : ℂ | is_dependent_over_set R z} = K at *
  have : NumberField K := {}
  have exists_unimodular_congr_lower_bound_of_diag : ζ ∈ K := unit_equation_ratio_height_le.le (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  have z0 : ζ ≠ 0 := by
    rintro rfl
    rw [← unit_equation_ratio_height_le, IntermediateField.adjoin_zero] at gram_pairing_constraint
    exact (IntermediateField.mem_bot.1 gram_pairing_constraint).elim fun q e => by simpa using congrArg im e
  have m1 : 3 * (A 1 R + 1) ≤ (A 2 R).factorial :=
    (le_trans (by nlinarith) ((square_add_three_le_auxiliary_bound _).trans_eq (scale_add 1 1 R))).trans (Nat.self_le_factorial _)
  have dot_product_singleton_words : (A 2 R).factorial ≤ A 3 R := (factorial_le_auxiliary_bound _).trans_eq (scale_add 1 2 R)
  have li := fun z (a : is_dependent_over_set (A 2 R) z) => (arithmetic_valuation_condition_holds _ z a).2.2.2.2.1
  generalize (A 2 R).factorial = m at m1 dot_product_singleton_words li
  have nonproportional_of_distinct_unit_residues : ∀ φ : K →+* ℂ, 1 < ‖φ (1 - m * ⟨ζ, exists_unimodular_congr_lower_bound_of_diag⟩)‖ := fun φ => by
    obtain ⟨σ, e⟩ := (weighted_projectors_mul_inverse K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1 φ
    have := (arithmetic_valuation_condition_holds _ _ ((arithmetic_valuation_condition_holds _ ζ map_zeta_ratio_inv_action).2.2.2.1 σ)).2.1 ((map_ne_zero σ).2 z0)
    have l := norm_sub_norm_le (m * σ ζ) 1
    rw [norm_mul, norm_natCast, norm_one, norm_sub_rev] at l
    rw [map_sub, map_mul, map_one, map_natCast, show φ ⟨ζ, exists_unimodular_congr_lower_bound_of_diag⟩ = σ ζ from (e ⟨ζ, exists_unimodular_congr_lower_bound_of_diag⟩).symm]
    nlinarith [mul_le_mul_of_nonneg_right (show (3 * ((A 1 R : ℕ) + 1) : ℝ) ≤ m by exact_mod_cast m1) (norm_nonneg (σ ζ))]
  obtain ⟨O, def_101, ist_100⟩ := exists_alg_closed_valuation_extension nonproportional_of_distinct_unit_residues
  have k : is_dependent_over_set (A 4 R) (1 - m * ζ) := by
    simpa [sub_eq_add_neg] using polynomial_expression_bound_map_of_monomials (b 3) (scale_add 1 3 R) (t := -m) (exists_int_eq_coordinate (c := 1) (Int.ofNat_le.2 (le_trans (by norm_num) (b 3)))
      (le_trans (by norm_num) (b 3))) (is_dependent_over_set_mono map_zeta_ratio_inv_action (stage_bound_mono_1 (by norm_num) R)) (by simpa using dot_product_singleton_words)
  obtain ⟨g, g', l, l1, e, e', u, n⟩ := galois_valuation_estimate c weighted_projectors_mul_inverse gp gram_pairing_constraint eventually_residue_span_bound (a := 1 - m * ζ) (O := O) (1 - m * ⟨ζ, exists_unimodular_congr_lower_bound_of_diag⟩ : K).2
    (norm_pos_iff.1 (one_pos.trans (nonproportional_of_distinct_unit_residues (algebraMap K ℂ)))) def_101 fun σ ⟨τ, t1, t2⟩ => by
      have a : is_dependent_over_set (A 2 R) (ζ - σ ζ) := by
        simpa [sub_eq_add_neg] using polynomial_expression_bound_map_of_monomials (b 1) (scale_add 1 1 R) (t := -1) map_zeta_ratio_inv_action ((arithmetic_valuation_condition_holds _ ζ map_zeta_ratio_inv_action).2.2.2.1 σ) (Int.ofNat_le.2 (le_trans (by norm_num) (b 1)))
      rw [map_sub, map_mul, map_one, map_natCast]
      exact exists_adjoin_coeffs_of_valuation_cover def_101 (ist_100 _ (isIntegral_natCast m)) (ist_100 _ determinant_product_equations_of_fintype) (fun q => t1 (AlgEquiv.coe_algHom_injective
        (IntermediateField.algHom_ext_of_eq_adjoin ℚ unit_equation_ratio_height_le.symm fun x w => Subtype.ext ((t2 _).symm.trans
          (show σ x = x by rw [show x = ζ from w]; exact (sub_eq_zero.1 q).symm))))) (ist_100 _ (li _ a)) (ist_100 _ (li _ (arithmetic_valuation_condition_holds _ _ a).2.2.1))
  have sz := fun a (k : is_dependent_over_set (A 4 R) a) g e => iterated_ideal_bounds_mono (size (height_growth_bounds_mono s (le_expanded_bound_of_level_le 4 R)) (valuation_parameter_mono h (le_expanded_bound_of_level_le 4 R)) k (g := g) (l := l)
    (l1.trans (four_tuple_coordinates.1.trans (stage_bound_mono_1 (by norm_num) R))) e) ((scale_add 2 4 R).trans_le (stage_bound_mono_1 (k := 20) (by norm_num) R))
  exact ⟨g * g, sz _ (arithmetic_valuation_condition_holds _ _ k).2.2.1 g e, u ▸ sz _ k g' e', n⟩
end

end PolynomialMethods.AdjointGeneratingTriple.LocalAnalyticFunctions
