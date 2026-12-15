import P.EvalWeightedHomogeneousScale_M08255

noncomputable section
namespace w_arith.UniformTestBounds.ValuedExtension_2
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem residue_sum_smul_2 (V : ValuationExtensionWithFrame L W) {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, g i ∈ V.V) :
    V.dist_le_of_rare_residue_error (∑ i ∈ s, g i) = ∑ i ∈ s, V.dist_le_of_rare_residue_error (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [V.ad_mul_vec_eq_zero_map]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, V.residue_reduction_add (hg a (Finset.mem_insert_self a s))
      (sum_mem fun i hi => hg i (Finset.mem_insert_of_mem hi)), ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

variable [IsAlgClosed K] [CharZero K] [Mie_100 K L] (h : UniformClosureHypotheses) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem residue_aeval_mem_adjoin {V : ValuationExtensionWithFrame L W} (hV : V ∈ exists_bounded_irreducible_cover W f) {p : K[X]} (hp : ∀ n, p.coeff n ∈ W) :
    V.dist_le_of_rare_residue_error (aeval f p) ∈ (ResidueField W)⟮V.dist_le_of_rare_residue_error f⟯ := by
  have definable_iterate_growth_bounds := coeff_mem_ring h hW hV
  have hm : ∀ i, algebraMap K L (p.coeff i) * f ^ i ∈ V.V := fun i =>
    V.V.mul_mem _ _ ((algebra_map_mem_of_abs_le_one V _).2 (hp i)) (V.V.pow_mem definable_iterate_growth_bounds i)
  rw [aeval_eq_sum_range, residue_sum_smul_2 _ _ _ (fun i _ => by rw [Algebra.smul_def]; exact hm i)]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, V.reduce_prime_pow_mul ((algebra_map_mem_of_abs_le_one V _).2 (hp i)) (V.V.pow_mem definable_iterate_growth_bounds i), V.reduction_pow definable_iterate_growth_bounds]
  refine mul_mem ?_ (pow_mem (mem_adjoin_simple_self _ _) _)
  rw [show algebraMap K L (p.coeff i) = algebraMap K L ((⟨p.coeff i, hp i⟩ : W) : K) from rfl, V.map_algebra_map_eq_algebra_map_residue]
  exact IntermediateField.algebraMap_mem _ _

theorem residue_mem_adjoin (hf : Transcendental K f) {V : ValuationExtensionWithFrame L W} (hV : V ∈ exists_bounded_irreducible_cover W f) {r : L} (hr : r ∈ K⟮f⟯)
    (h_loc_11005 : r ∈ V.V) : V.dist_le_of_rare_residue_error r ∈ (ResidueField W)⟮V.dist_le_of_rare_residue_error f⟯ := by
  obtain ⟨p, u, hu, hu1, e⟩ := exists_valuation_extension_adjoin h hW hf hr
  have h_loc_9419 := valuation_aeval_eq_one_of_unit_coeff h hW hf hV hu hu1
  have matrix_sequence_hom := (V.V.valuation_le_one_iff _).1 h_loc_9419.le
  have hp : V.dist_le_of_rare_residue_error (aeval f p) = V.dist_le_of_rare_residue_error r * V.dist_le_of_rare_residue_error (aeval f u) := by rw [← e, V.reduce_prime_pow_mul h_loc_11005 matrix_sequence_hom]
  have hu0 : V.dist_le_of_rare_residue_error (aeval f u) ≠ 0 := V.residue_ne_zero_iff_valuation_eq_one.2 h_loc_9419
  have : V.dist_le_of_rare_residue_error r = V.dist_le_of_rare_residue_error (aeval f p) / V.dist_le_of_rare_residue_error (aeval f u) := by rw [hp, mul_div_cancel_right₀ _ hu0]
  rw [this]
  have hpW := (pow_mul_aeval_mem_graded h hW hV p).1 (e ▸ V.V.mul_mem _ _ h_loc_11005 matrix_sequence_hom)
  exact div_mem (residue_aeval_mem_adjoin h hW hV hpW) (residue_aeval_mem_adjoin h hW hV hu)

theorem exists_lift_in_simple_subfield {V : ValuationExtensionWithFrame L W} (hV : V ∈ exists_bounded_irreducible_cover W f) {μ : V.extended_coordinate_values} (hμ : μ ∈ (ResidueField W)⟮V.dist_le_of_rare_residue_error f⟯) :
    ∃ r ∈ K⟮f⟯, r ∈ V.V ∧ V.dist_le_of_rare_residue_error r = μ := by
  induction hμ using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ⟨f, mem_adjoin_simple_self K f, coeff_mem_ring h hW hV, rfl⟩
  | algebraMap a =>
    obtain ⟨w, rfl⟩ := residue_surjective a
    exact ⟨algebraMap K L w, IntermediateField.algebraMap_mem _ _, (algebra_map_mem_of_abs_le_one V _).2 w.2, V.map_algebra_map_eq_algebra_map_residue w⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, hr, h_loc_11005, rfl⟩ := hx
    obtain ⟨s, hs, h_le_1103, rfl⟩ := hy
    exact ⟨r + s, add_mem hr hs, V.V.add_mem _ _ h_loc_11005 h_le_1103, V.residue_reduction_add h_loc_11005 h_le_1103⟩
  | inv x _ hx =>
    obtain ⟨r, hr, h_loc_11005, rfl⟩ := hx
    by_cases h0 : V.dist_le_of_rare_residue_error r = 0
    · exact ⟨0, zero_mem _, V.V.zero_mem, by rw [h0, inv_zero, V.ad_mul_vec_eq_zero_map]⟩
    have u := V.residue_ne_zero_iff_valuation_eq_one.1 h0
    exact ⟨r⁻¹, inv_mem hr, (V.V.valuation_le_one_iff _).1 (by rw [map_inv₀, u, inv_one]), V.red_inv_of_valuation_one u⟩
  | mul x y _ _ hx hy =>
    obtain ⟨r, hr, h_loc_11005, rfl⟩ := hx
    obtain ⟨s, hs, h_le_1103, rfl⟩ := hy
    exact ⟨r * s, mul_mem hr hs, V.V.mul_mem _ _ h_loc_11005 h_le_1103, V.reduce_prime_pow_mul h_loc_11005 h_le_1103⟩

theorem exists_common_valuation_scaling (hf : Transcendental K f) {ι : Type} [_root_.Finite ι] {a : ι → L} (ha : ∀ i, a i ∈ K⟮f⟯)
    (eva_108 : ∃ i, a i ≠ 0) : ∃ t : K, t ≠ 0 ∧ (∀ i, ∀ V ∈ exists_bounded_irreducible_cover W f, a i / algebraMap K L t ∈ V.V) ∧
      ∃ i0, a i0 ≠ 0 ∧ ∀ V ∈ exists_bounded_irreducible_cover W f, V.V.valuation (a i0 / algebraMap K L t) = 1 := by
  obtain ⟨vanish_of_mul_vec_eq_zero, hV0⟩ := (h.closure K L W hW f hf).2.1
  choose c hc using fun i => derivation_bound_of_polynomial_system h hW vanish_of_mul_vec_eq_zero (a i)
  obtain ⟨i0, mul_vec_mem_kernel, hmax⟩ := Set.exists_max_image {i | a i ≠ 0} (fun i => W.valuation (c i)) (Set.toFinite _) eva_108
  have c0 : ∀ i, a i ≠ 0 → c i ≠ 0 := fun i hi z => by
    have := hc i; simp only [z, map_zero, Valuation.zero_iff] at this; exact hi this
  have product_function_ne_zero := (_root_.map_ne_zero (algebraMap K L)).2 (c0 i0 mul_vec_mem_kernel)
  have exists_bounded_polynomial_coefficients : ∀ i, a i / algebraMap K L (c i0) ∈ vanish_of_mul_vec_eq_zero.V := fun i => by
    by_cases hi : a i = 0
    · simp [hi]
    rw [← vanish_of_mul_vec_eq_zero.V.valuation_le_one_iff, map_div₀, hc i, ← map_div₀, ← map_div₀, vanish_of_mul_vec_eq_zero.V.valuation_le_one_iff,
      algebra_map_mem_of_abs_le_one, ← comap_valuation_le_iff W (c0 i0 mul_vec_mem_kernel)]
    exact hmax i hi
  have exists_dense_bounded_degree_sequence : vanish_of_mul_vec_eq_zero.V.valuation (a i0 / algebraMap K L (c i0)) = 1 := by
    rw [map_div₀, hc i0, div_self ((Valuation.ne_zero_iff _).2 product_function_ne_zero)]
  have hF : ∀ i, a i / algebraMap K L (c i0) ∈ K⟮f⟯ := fun i =>
    div_mem (ha i) (IntermediateField.algebraMap_mem _ _)
  refine ⟨c i0, c0 i0 mul_vec_mem_kernel, fun i V hV => mem_cover_of_mem h hW hf (hF i) hV0 hV (exists_bounded_polynomial_coefficients i), i0, mul_vec_mem_kernel, fun V hV => ?_⟩
  refine le_antisymm ((V.V.valuation_le_one_iff _).2 (mem_cover_of_mem h hW hf (hF i0) hV0 hV (exists_bounded_polynomial_coefficients i0)))
    (not_lt.1 fun hl => ?_)
  have := valuation_lt_one_of_cover h hW hf (hF i0) hV hV0 hl
  rw [exists_dense_bounded_degree_sequence] at this; exact lt_irrefl _ this

end w_arith.UniformTestBounds.ValuedExtension_2
