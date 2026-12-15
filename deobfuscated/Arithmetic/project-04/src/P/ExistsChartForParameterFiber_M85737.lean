import P.IterateGrowthBounds_M33989
import P.FgAdjoinAndIsTranscendenceBasis_M10538
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.ValuedPolynomialExtension_1.W
open Set IntermediateField UniformBounds_1 UniformPoints_1.W
open ValuedFieldExtensions_6 (Over)
open scoped Classical
variable {k F K : Type} [Field k] [Field F] [Field K] [Algebra k K]

theorem exists_reindex_transcendence_basis {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {T : Set K} {A : Finset K} {β : K} {h : σ → K} (c : OrthogonalParitySystem k T A β h) (ε : τ ≃ σ) :
    OrthogonalParitySystem k T A β (h ∘ ε) :=
  ⟨⟨c.mem.1, c.mem.2.1, fun i => c.mem.2.2 (ε i)⟩, fun O o m b x p => c.unit O o m b x (p.imp_right fun ⟨i, e⟩ => ⟨ε i, e⟩),
    c.aev_100.elim fun D d => ⟨D ∘ ε, tripotent_decomposition_reindex d.1 ε, fun i => d.2 (ε i)⟩⟩

variable [CharZero k] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
theorem over_comap {O : ValuationSubring K} (o : Over k O) : Over k (O.comap (algebraMap F K)) := fun c => by
  rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact o c

theorem exists_chart_for_parameter_fiber (height_pair_one : valuation_restriction_condition_6) (iterated_ratio_analytic_criterion : stabilizer_index_and_conjugate_bounds) (differential_valuation_family_of_cone : valued_intermediate_field_condition_for_iterates) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) {n : ℕ} {u w : K} {S T : Set F} {A : Finset F} {β : F} {h : Fin n → F} {A' : Finset K}
    (exists_ring_maps_with_nilpotent_images : Transcendental F w) (top : adjoin F {w} = ⊤) (distinguished_exponent_value : u = w ∨ u = w⁻¹) (hS : ∀ b ∈ S, b ≠ 0 → b ∈ T) (matrix_reduction_of_auxiliary_bounds : OrthogonalParitySystem k T A β h)
    (hA : ∀ y, y ∈ A' ↔ y = w ∨ y = algebraMap F K β * w ∨ (∃ c ∈ A, algebraMap F K c = y) ∨ ∃ b ∈ S, u / (u - algebraMap F K b) = y) :
    OrthogonalParitySystem k (algebraMap F K '' T ∪ (fun b => u - algebraMap F K b) '' S) A' (algebraMap F K β * w) (Sum.elim (algebraMap F K ∘ h) fun _ : Fin 1 => w) := by
  have wei_121 : w ≠ 0 := fun e => exists_ring_maps_with_nilpotent_images (e ▸ isAlgebraic_zero)
  have local_condition_of_not_dvd : Transcendental F u := by
    rcases distinguished_exponent_value with rfl | rfl
    exacts [exists_ring_maps_with_nilpotent_images, fun a => exists_ring_maps_with_nilpotent_images (IsAlgebraic.inv_iff.1 a)]
  have ub : ∀ b, u - algebraMap F K b ≠ 0 := fun b e => local_condition_of_not_dvd (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap b)
  have h_ne_zero_720 : algebraMap F K β ≠ 0 := (map_ne_zero _).2 matrix_reduction_of_auxiliary_bounds.mem.2.1
  have m1 : w ∈ A' := (hA _).2 (.inl rfl)
  have ad_cube_apply_eq_ad_apply : ∀ c ∈ A, algebraMap F K c ∈ A' := fun c m => (hA _).2 (.inr (.inr (.inl ⟨c, m, rfl⟩)))
  have number_field_polynomial_data_2 : ∀ b ∈ S, u / (u - algebraMap F K b) ∈ A' := fun b m => (hA _).2 (.inr (.inr (.inr ⟨b, m, rfl⟩)))
  have mul_height_le_exp_of_log_height : ∀ i, Sum.elim (algebraMap F K ∘ h) (fun _ : Fin 1 => w) i ∈ A' := fun i => by
    cases i with
    | inl i => exact ad_cube_apply_eq_ad_apply _ (matrix_reduction_of_auxiliary_bounds.mem.2.2 i)
    | inr i => exact m1
  have up : ∀ c, GeneratedFunctionAlgebra k A c → GeneratedFunctionAlgebra k A' (algebraMap F K c) := fun c p O o m => p (O.comap (algebraMap F K)) (over_comap o) fun b q => m _ (ad_cube_apply_eq_ad_apply b q)
  refine ⟨⟨(hA _).2 (.inr (.inl rfl)), mul_ne_zero h_ne_zero_720 wei_121, mul_height_le_exp_of_log_height⟩, fun O o m b => ?_, ?_⟩
  · have valuation_le_pow_of_mem_pow : O.valuation w = 1 := homogeneous_eval_ne_zero_and_place (m _ m1) (m _ (ad_cube_apply_eq_ad_apply _ matrix_reduction_of_auxiliary_bounds.mem.1)) (by rw [mul_comm]; exact b)
    have h_loc_13373 : ∀ τ ∈ T ∪ range h, O.valuation (algebraMap F K τ) = 1 := fun τ p => (valuation_nat_eq_one_of_comap_eq _).1
      (matrix_reduction_of_auxiliary_bounds.unit (O.comap (algebraMap F K)) (over_comap o) (fun c q => m _ (ad_cube_apply_eq_ad_apply c q)) ((valuation_nat_eq_one_of_comap_eq _).2 (homogeneous_eval_ne_zero_and_place (m _ (ad_cube_apply_eq_ad_apply _ matrix_reduction_of_auxiliary_bounds.mem.1)) (m _ m1) b)) τ p)
    have valuation_eq_one_iff_mem_and_inv : O.valuation u = 1 := by
      rcases distinguished_exponent_value with e | e
      · rw [e, valuation_le_pow_of_mem_pow]
      · rw [e, map_inv₀, valuation_le_pow_of_mem_pow, inv_one]
    rintro _ ((⟨τ, p, rfl⟩ | ⟨c, p, rfl⟩) | ⟨i | i, rfl⟩)
    · exact h_loc_13373 τ (.inl p)
    · have h_mem_1919 : algebraMap F K c ∈ O := by
        by_cases z : c = 0
        · rw [z, map_zero]
          exact zero_mem _
        · exact (valuation_bound_of_derivation_basis.1 (h_loc_13373 c (.inl (hS c p z)))).2.1
      exact homogeneous_eval_ne_zero_and_place (sub_mem (valuation_bound_of_derivation_basis.1 valuation_eq_one_iff_mem_and_inv).2.1 h_mem_1919) (m _ (number_field_polynomial_data_2 c p)) (by rw [mul_div_cancel₀ _ (ub c)]; exact valuation_eq_one_iff_mem_and_inv)
    · exact h_loc_13373 _ (.inr ⟨i, rfl⟩)
    · exact valuation_le_pow_of_mem_pow
  obtain ⟨D, specialize_bivariate_coeffs_2, hD⟩ := matrix_reduction_of_auxiliary_bounds.aev_100
  have fg : extension_valuation_condition k K := extension_valuation_condition.trans specialize_bivariate_coeffs_2.fg ⟨{w}, by rw [Finset.coe_singleton]; exact top⟩
  obtain ⟨D', h_arg_9045, -⟩ := (exists_homogeneous_of_bounded_polynomial k K fg _ _ (is_transcendence_basis_tower specialize_bivariate_coeffs_2.tb (exists_norm_bounds_of_linear_independent exists_ring_maps_with_nilpotent_images top))).1
  obtain ⟨s, hs⟩ : ∃ s : Set K, ∀ y, y ∈ s ↔ y = w ∨ (∃ c, GeneratedFunctionAlgebra k A c ∧ algebraMap F K c = y) ∨ ∃ b ∈ S, u / (u - algebraMap F K b) = y := ⟨_, fun _ => Iff.rfl⟩
  have r1 : w ∈ Algebra.adjoin k s := Algebra.subset_adjoin ((hs _).2 (.inl rfl))
  have r2 : ∀ c, GeneratedFunctionAlgebra k A c → algebraMap F K c ∈ Algebra.adjoin k s := fun c p => Algebra.subset_adjoin ((hs _).2 (.inr (.inl ⟨c, p, rfl⟩)))
  have add_le_mul_add_div : ∀ b ∈ S, u / (u - algebraMap F K b) ∈ Algebra.adjoin k s := fun b p => Algebra.subset_adjoin ((hs _).2 (.inr (.inr ⟨b, p, rfl⟩)))
  have valuation_algebra_map : ∀ y ∈ A', y ∈ Algebra.adjoin k s := fun y p => by
    rcases (hA y).1 p with rfl | rfl | ⟨c, q, rfl⟩ | ⟨b, q, rfl⟩
    exacts [r1, mul_mem (r2 β fun _ _ m => m β matrix_reduction_of_auxiliary_bounds.mem.1) r1, r2 c fun _ _ m => m c q, add_le_mul_add_div b q]
  have h_loc_7470 : adjoin k (Algebra.adjoin k s : Set K) = ⊤ := polynomial_reduction_of_local_bounds top _ (fun c => by
    obtain ⟨d, d0, p⟩ := den specialize_bivariate_coeffs_2.tb.isAlgebraic c
    have q : ∀ O : ValuationSubring F, (∀ b ∈ A, b ∈ O) → ∀ a ∈ range h, a ∈ O := fun O m _ ⟨i, e⟩ => e ▸ m _ (matrix_reduction_of_auxiliary_bounds.mem.2.2 i)
    have := div_mem (subset_adjoin k _ (r2 (d * c) fun O o m => (p O o (q O m)).2)) (subset_adjoin k _ (r2 d fun O o m => (p O o (q O m)).1))
    rwa [← map_div₀, mul_div_cancel_left₀ _ d0] at this) (subset_adjoin k _ r1)
  have key : ∀ δ : Derivation k K K, (δ w = w ∨ δ w = 0) → (∀ c, ∃ c', δ (algebraMap F K c) = algebraMap F K c' ∧ (GeneratedFunctionAlgebra k A c → GeneratedFunctionAlgebra k A c') ∧ (c = β ∨ c ∈ T → GeneratedFunctionAlgebra k A (c' / c))) →
      GeneratedFunctionAlgebra k A' (δ (algebraMap F K β * w) / (algebraMap F K β * w)) ∧ ∀ a, GeneratedFunctionAlgebra k A' a → GeneratedFunctionAlgebra k A' (δ a) := fun δ p1 p2 => by
    refine ⟨fun O o m => ?_, fun a ia => height_pair_one k K fg _ _ D' h_arg_9045 A' (algebraic_adjoin_mono (range_subset_iff.2 mul_height_le_exp_of_log_height) h_arg_9045.tb.isAlgebraic_field) _ fun O pa => ?_⟩
    · obtain ⟨c', e, -, q⟩ := p2 β
      have : δ (algebraMap F K β * w) / (algebraMap F K β * w) = δ w / w + algebraMap F K (c' / β) := by
        rw [δ.leibniz, e, map_div₀, smul_eq_mul, smul_eq_mul]
        field_simp
      rw [this]
      refine add_mem ?_ (up _ (q (.inl rfl)) O o m)
      rcases p1 with p | p
      · rw [p, div_self wei_121]
        exact one_mem _
      · rw [p, zero_div]
        exact zero_mem _
    have o : Over k O := pa.2.elim fun _ q => q.elim fun _ q => exists_level_compatible_map q.1
    obtain ⟨e, he⟩ := iterated_directional_deriv δ wei_121 distinguished_exponent_value p1
    refine (iterated_ratio_analytic_criterion k K fg _ A' O δ pa).1 (Algebra.adjoin k s) valuation_algebra_map h_loc_7470 (fun x m => ⟨fg_adjoin_and_is_transcendence_basis o (fun y distinguished_filtration => ?_) m, trace_span_of_paired_scalars δ (fun y distinguished_filtration => ?_) m⟩) a trivial (ia O o pa.1)
    · rcases (hs y).1 distinguished_filtration with rfl | ⟨c, q, rfl⟩ | ⟨b, q, rfl⟩
      exacts [pa.1 _ m1, up c q O o pa.1, pa.1 _ (number_field_polynomial_data_2 b q)]
    rcases (hs y).1 distinguished_filtration with e' | ⟨c, q, rfl⟩ | ⟨b, q, rfl⟩
    · rw [e']
      rcases p1 with p | p
      · rw [p]
        exact r1
      · rw [p]
        exact zero_mem _
    · obtain ⟨c', e, r, -⟩ := p2 c
      rw [e]
      exact r2 _ (r q)
    obtain ⟨l, l1, exists_square_decomposition_of_quartic⟩ : ∃ l ∈ Algebra.adjoin k s, δ (algebraMap F K b) = l * algebraMap F K b := by
      by_cases z : b = 0
      · exact ⟨0, zero_mem _, by rw [z, map_zero, map_zero, mul_zero]⟩
      · obtain ⟨c', e, -, r⟩ := p2 b
        exact ⟨_, r2 _ (r (.inr (hS b q z))), by rw [e, ← map_mul, div_mul_cancel₀ _ z]⟩
    rw [deriv_div_sub_of_eigenvectors δ (ub b) he exists_square_decomposition_of_quartic]
    exact mul_mem (mul_mem (add_le_mul_add_div b q) (sub_mem (add_le_mul_add_div b q) (one_mem _))) (sub_mem l1 (intCast_mem _ e))
  refine ⟨D', h_arg_9045, fun i => ?_⟩
  have du := h_arg_9045.dual i (.inr 0)
  cases i with
  | inl i =>
    refine key (algebraMap F K (h i) • D' (.inl i)) (.inr ?_) fun c => ⟨h i * D i c, ?_, (hD i).2 c, ?_⟩
    · exact (congrArg (algebraMap F K (h i) * ·) (du.trans (if_neg Sum.inl_ne_inr))).trans (mul_zero _)
    · exact (congrArg (algebraMap F K (h i) * ·) ((specialize_bivariate_coeffs_2.exists_valuation_adapted_coordinates h_arg_9045 c).1 i)).trans (map_mul _ _ _).symm
    · rintro (rfl | m)
      exacts [(hD i).1, (differential_valuation_family_of_cone k F specialize_bivariate_coeffs_2.fg _ h D specialize_bivariate_coeffs_2 T A β matrix_reduction_of_auxiliary_bounds).1 i c m]
  | inr i =>
    refine key (w • D' (.inr i)) (.inl ?_) fun c => ⟨0, ?_, fun _ O _ _ => zero_mem O, fun _ O _ _ => by rw [zero_div]; exact zero_mem O⟩
    · exact (congrArg (w * ·) (du.trans (if_pos (congrArg _ (Subsingleton.elim _ _))))).trans (mul_one _)
    · exact (congrArg (w * ·) ((specialize_bivariate_coeffs_2.exists_valuation_adapted_coordinates h_arg_9045 c).2 i)).trans ((mul_zero _).trans (map_zero _).symm)

theorem intermediate_polynomial_of_extension (height_pair_one : UniformPoints_1.W.valuation_restriction_condition_6) (iterated_ratio_analytic_criterion : UniformPoints_1.W.stabilizer_index_and_conjugate_bounds) (differential_valuation_family_of_cone : UniformPoints_1.W.valued_intermediate_field_condition_for_iterates) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) : UniformPoints_1.W.branched_fibers_and_lang_failure := by
  intro k F K _ _ _ _ _ _ _ _ n t S T Ξ tt top ne hS commuting_span_involution_bound j G O o
  obtain ⟨A, β, h, h_arg_8857, analytic_polynomial_data_condition_1, matrix_reduction_of_auxiliary_bounds⟩ := commuting_span_involution_bound (O.comap (algebraMap F K)) (over_comap o)
  obtain ⟨a₀, m₀, exi_136⟩ := S.exists_min_image (fun a => O.valuation (t - algebraMap F K a)) ne
  obtain ⟨u, hu⟩ : ∃ u, u = t - algebraMap F K a₀ := ⟨_, rfl⟩
  have map_partial_sum : ∀ a, u - algebraMap F K (a - a₀) = t - algebraMap F K a := fun a => by rw [hu, map_sub]; ring
  have local_condition_of_not_dvd : Transcendental F u := fun a => tt (by
    have := a.add (isAlgebraic_algebraMap a₀)
    rwa [hu, sub_add_cancel] at this)
  have h_mem_1032 : u ∈ G := .inr (.inl ⟨a₀, m₀, hu.symm⟩)
  obtain ⟨w, h_mem_248, distinguished_exponent_value, witt_polynomial_component⟩ : ∃ w ∈ O, (u = w ∨ u = w⁻¹) ∧ ∃ p ∈ G, ∃ q ∈ G, w = p / q := by
    rcases O.mem_or_inv_mem u with m | m
    · exact ⟨u, m, .inl rfl, u, h_mem_1032, 1, .inl rfl, (div_one u).symm⟩
    · exact ⟨u⁻¹, m, .inr (inv_inv u).symm, 1, .inl rfl, u, h_mem_1032, (one_div u).symm⟩
  have exists_ring_maps_with_nilpotent_images : Transcendental F w := fun a => local_condition_of_not_dvd (by
    rcases distinguished_exponent_value with e | e
    · exact e ▸ a
    · exact e ▸ a.inv)
  have top' : adjoin F {w} = ⊤ := top_unique (top.ge.trans (adjoin_simple_le_iff.2 (by
    have m : u ∈ adjoin F {w} := by
      rcases distinguished_exponent_value with e | e
      · exact e ▸ mem_adjoin_simple_self F _
      · rw [e]
        exact inv_mem (mem_adjoin_simple_self F w)
    have := add_mem m (IntermediateField.algebraMap_mem _ a₀)
    rwa [hu, sub_add_cancel] at this)))
  obtain ⟨A', hA⟩ : ∃ A' : Finset K, ∀ y, y ∈ A' ↔ y = w ∨ y = algebraMap F K β * w ∨ (∃ c ∈ A, algebraMap F K c = y) ∨
      ∃ b ∈ (· - a₀) '' (S : Set F), u / (u - algebraMap F K b) = y :=
    ⟨insert w (insert (algebraMap F K β * w) (A.image (algebraMap F K) ∪ (S.image (· - a₀)).image fun b => u / (u - algebraMap F K b))), fun y => by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, mem_image, Finset.mem_coe]⟩
  have c := exists_reindex_transcendence_basis (exists_chart_for_parameter_fiber height_pair_one iterated_ratio_analytic_criterion differential_valuation_family_of_cone exists_homogeneous_of_bounded_polynomial exists_ring_maps_with_nilpotent_images top' distinguished_exponent_value (T := T) (by
    rintro _ ⟨a, m, rfl⟩ z
    exact hS a m a₀ m₀ (sub_ne_zero.1 z)) matrix_reduction_of_auxiliary_bounds hA) (finSumFinEquiv (m := n) (n := 1)).symm
  rw [image_image, funext map_partial_sum] at c
  obtain ⟨p, coordinate_field_condition_reindex, q, h_le_557, e⟩ := witt_polynomial_component
  refine ⟨A', _, _, fun y m => ?_, fun y m => ?_, c⟩
  · rcases (hA y).1 m with rfl | rfl | ⟨x, r, rfl⟩ | ⟨_, ⟨a, r, rfl⟩, rfl⟩
    · exact ⟨1, .inl rfl, p, coordinate_field_condition_reindex, q, h_le_557, by rw [map_one, one_mul]; exact e⟩
    · exact ⟨β, .inr (h_arg_8857 matrix_reduction_of_auxiliary_bounds.mem.1), p, coordinate_field_condition_reindex, q, h_le_557, by rw [e, mul_div_assoc]⟩
    · exact ⟨x, .inr (h_arg_8857 r), 1, .inl rfl, 1, .inl rfl, by rw [mul_one, div_one]⟩
    · exact ⟨1, .inl rfl, u, h_mem_1032, _, .inr (.inl ⟨a, r, (map_partial_sum a).symm⟩), by rw [map_one, one_mul]⟩
  · rcases (hA y).1 m with rfl | rfl | ⟨x, r, rfl⟩ | ⟨_, ⟨a, r, rfl⟩, rfl⟩
    · exact h_mem_248
    · exact mul_mem (analytic_polynomial_data_condition_1 β matrix_reduction_of_auxiliary_bounds.mem.1) h_mem_248
    · exact analytic_polynomial_data_condition_1 x r
    · beta_reduce
      rw [map_partial_sum, ← O.valuation_le_one_iff, map_div₀, hu]
      exact div_le_one_of_le₀ (exi_136 a r) zero_le

end UniformPoints_1.ValuedPolynomialExtension_1.W
