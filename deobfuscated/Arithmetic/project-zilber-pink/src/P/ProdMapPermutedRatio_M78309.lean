import P.MulEqOfComplexStructureCommutator_M00708
import P.FactorialMulEntryIntegral_M85756

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.LocalPolynomialHeights
open finite_scale_index Matrix Complex finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1.A finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction Function
open W (valuative_differential_condition bounded_presentation_embedding differential_anticommutes_with_action aeval_eq_zero_iff_of_prime_relation)
open polynomial_differentiation_condition_1 (pairing_condition_of_abs_det_le FilteredRationalSection Sig_100 zilber_pink_height_conjecture)
open analytic_on_complex_ball (local_parameter smooth_continuity_condition_2)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients matrix_action_mem_of_maps_le)
open NumberFieldPolynomials_5 (polynomial_sum_range_bound algebraic_relation_of_cofinite_specializations exists_uniform_valuation_bound_of_is_algebraic exists_bounded_conjugate_cocharacter trace_mul_nilpotent_eq_zero)
variable {F : ℕ → ℕ}

theorem analytic_matrix_reduction (g : GradedFractionGenerators F) (dec : weighted_valuation_extension_condition_2 F) {D : IsHypersurfacePresentation} {R : ℕ} (sd : HeightGrowthBounds D R) : ∃ (m : ℕ) (E : Fin m → IsHypersurfacePresentation) (π : _) (ι : _), DirectSumDecomposition D E π ι ∧
    ∀ j, HeightGrowthBounds (E j) (A 2 (F R)) ∧ IteratedIdealBounds (F R) (π j) ∧ IteratedIdealBounds (F R) (ι j) ∧ (E j).n ≤ F R := by
  obtain ⟨m, E, π, ι, a, b⟩ := dec D R sd
  choose a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 using a
  have s := height_growth_bounds_mono sd (indicator_transform_le_smul g R)
  refine ⟨m, fun j => analytic_on_complex_ball.P.norm_leading_coeff_mul_le (rational_matrix_bound_base (iterate_two_pow_le_ack j) exists_bounded_polynomial_coefficients), π, ι, ⟨fun j => ⟨fun e => (a2 j).1 ?_, (a2 j).2⟩, fun j => ⟨(iterate_two_pow_le_ack j).1, fun y u =>
    (analytic_on_complex_ball.P.rebase_carrier _).ge (rational_matrix_bound_base (iterate_two_pow_le_ack j) u)⟩, iterate_ack_le_higher_ack, fun i j => a7 j i, fun y u => (Finset.sum_congr rfl fun j _ =>
      (is_adjoint_weight_basis.PolynomialRelations_8.rational_action_mul _ _ _).symm).trans (b y u), fun _ => rfl⟩, fun j => ⟨⟨NumberFieldPolynomials_5.exi_138 s.1, (height_growth_bounds_mono (a1 j) (le_expanded_bound_of_level_le 2 _)).2.1,
        valuation_parameter_action_bound s.1 s.2.1.1 (a3 j) s.2.2⟩, a3 j, le_one_sub_inv_mul j, (a1 j).2.1.1⟩⟩
  obtain ⟨v, -, k, -⟩ := ((exists_generic_point_of_prime (E j)).2.2.2.2 _ (rational_matrix_bound_base (iterate_two_pow_le_ack j) exists_bounded_polynomial_coefficients)).2.2.1 _ exists_bounded_polynomial_coefficients
  rw [k, show exists_positive_trace_ratio (π j) *ᵥ D.y₀ = 0 from e, mulVec_zero]

variable {D : IsHypersurfacePresentation} {m : ℕ} {E : Fin m → IsHypersurfacePresentation} {π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ} {ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ}
  {B : ℕ} (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (g : GradedFractionGenerators F) (c : DirectSumDecomposition D E π ι) (sd : HeightGrowthBounds D B)
  (h : ∀ j, FilteredSectionBounds F (E j) (F (F B)) ∧ IteratedIdealBounds (F B) (π j) ∧ IteratedIdealBounds (F B) (ι j) ∧ (E j).n ≤ F B)
theorem bilinear_matrix_parameter_bound {R} {x : ∀ j, complex_coordinate_condition (E j).n ℝ} (b : ContainsSpecialLinear_1 R) (l : m ≤ R) (h : ∀ j, dependent_automorphy_entries ℝ (A 2 R) (exists_positive_trace_ratio (ι j) *ᵥ x j)) :
    dependent_automorphy_entries ℝ (A 3 R) (bilinear_indexed_matrix ι x) := fun i => by
  have := dependent_sum_of_card_le (f := fun j => (exists_positive_trace_ratio (ι j) *ᵥ x j) i.1) (NumberFieldPolynomials_5.exi_138 (j := 2) b) (polynomial_sum_range_bound ((Fintype.card_fin _).trans_le l)) fun j => h j i
  rwa [scale_add, ← Finset.sum_apply] at this
section
include cn exists_bounded_integer_kernel_generators g c sd h
theorem separately_polynomial_bound {Γ} (l : Sig_100 D Γ B) (k j) : ∃ (Γ' : _) (T : Finset _) (s : _ → _ → ℂ), Sig_100 (E j) Γ' (F (F B)) ∧ ↑T ⊆ (E j).X ∧
    T.card ≤ F (F (F B)) * (k + 1) ^ differential_anticommutes_with_action (E j) ∧ (∀ t, s t ∈ automorphic_forms (E j) Γ' k) ∧ ∀ f ∈ automorphic_forms D Γ k, ∀ x, (∀ i, x i ∈ (E i).X) →
      (fun t => f (bilinear_indexed_matrix ι (update x j t))) ∈ automorphic_forms (E j) Γ' k ∧ f (bilinear_indexed_matrix ι x) = ∑ t ∈ T, f (bilinear_indexed_matrix ι (update x j t)) * s t (x j) := by
  have b := (height_growth_bounds_mono sd (indicator_transform_le_smul g B)).1
  obtain ⟨Γ', l', t⟩ := c.height_estimate_of_quartic_duplication (fun j => factorial_mul_entry_integral (h j).2.1) (fun j => factorial_mul_entry_integral (h j).2.2.1) cn exists_bounded_integer_kernel_generators (Nat.factorial_pos _) l j
  have d := trace_mul_nilpotent_eq_zero b (j := 0) le_rfl
  replace l' := signed_level_realization_mono l' (toF g (exists_bounded_conjugate_cocharacter b (polynomial_sum_range_bound (indicator_transform_le_smul g B)) (exists_uniform_valuation_bound_of_is_algebraic b (exists_bounded_conjugate_cocharacter b (algebraic_relation_of_cofinite_specializations b (by omega)) (exists_bounded_conjugate_cocharacter b d d))
    (exists_uniform_valuation_bound_of_is_algebraic b (polynomial_sum_range_bound (h j).2.2.2) (algebraic_relation_of_cofinite_specializations b (by omega))))))
  obtain ⟨T, s, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := exists_universal_support_polynomial (automorphic_forms (E j) Γ' k) (E j).X fun n f p q => (h j).1.dim _ le_rfl Γ' k n f l' (fun i => ope_100.2 (p i)) q
  exact ⟨Γ', T, s, l', t1, t2, matrix_submodule_bound_combined, fun f p x q => ⟨t k f p x q, by simpa only [update_eq_self] using integral_base_of_positive_level _ (t k f p x q) _ (q j)⟩⟩
theorem bounded_iteration_growth {Γ k n} {f : _ → Fin n → ℂ} (l : Sig_100 D Γ B) (p : ∀ i, FilteredRationalSection D Γ 1 k (f · i)) (q : LieStructureConstants D f) :
    n ≤ mem_succ_of_bounded_iteration F B * (k + 1) ^ differential_anticommutes_with_action D := by
  choose Γ' T s _ t1 t2 _ integral_base_of_positive_level using separately_polynomial_bound cn exists_bounded_integer_kernel_generators g c sd h l k
  have b := height_growth_bounds_mono sd ((indicator_transform_le_smul g B).trans ((indicator_transform_le_smul g _).trans (indicator_transform_le_smul g _)))
  have : LinearIndependent ℂ fun i (t : ∀ j, T j) => f (bilinear_indexed_matrix ι fun j => t j) i := Fintype.linearIndependent_iff.2 fun a z =>
    Fintype.linearIndependent_iff.1 q a (funext fun y => by
      have w : (∑ i, a i • (f · i)) ∈ automorphic_forms D Γ k := sum_mem fun i _ => Submodule.smul_mem _ _ (ope_100.1 (p i))
      have := exists_finite_analytic_test t1 (f := fun x => (∑ i, a i • (f · i)) (bilinear_indexed_matrix ι x)) (fun j x u v => (integral_base_of_positive_level j _ w x u).2.trans
        (Finset.sum_eq_zero fun t r => mul_eq_zero_of_left (v t r) _)) (fun x u => by
          simpa using congrFun z fun j => ⟨x j, u j⟩) _ fun j => rational_matrix_bound_base (c.h j) y.2
      simpa [show bilinear_indexed_matrix ι (fun j => exists_positive_trace_ratio (π j) *ᵥ y.1) = y from c.p _ y.2] using this)
  have := this.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_pi] at this
  refine (this.trans (Finset.prod_le_prod' fun j _ => (Fintype.card_coe _).trans_le (t2 j))).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_pow_eq_pow_sum]
  exact Nat.mul_le_mul (graded_generator_bound_1 g (exists_uniform_valuation_bound_of_is_algebraic b.1 (j := 0) le_rfl (c.nat_abs_le_level_bound.trans b.2.1.1))) (Nat.pow_le_pow_right k.succ_pos c.coordinate_field_condition_pderiv)
theorem eq_zero_on_domain_of_vanishing {Γ k f} (a : k ≤ B) (l : Sig_100 D Γ B) (p : FilteredRationalSection D Γ 1 k f) (q : ∀ y, FilteredCoefficientConditions D (mem_succ_of_bounded_iteration F B) y → f y = 0) : ∀ y ∈ D.X, f y = 0 := by
  choose Γ' _ _ t0 _ _ _ integral_base_of_positive_level using separately_polynomial_bound cn exists_bounded_integer_kernel_generators g c sd h l k
  have e := (indicator_transform_le_smul g (F B)).trans (indicator_transform_le_smul g _)
  have b := height_growth_bounds_mono sd ((indicator_transform_le_smul g B).trans e)
  intro y hy
  rw [← c.p y hy]
  refine exists_finite_analytic_test (X := fun j => (E j).X) (T := fun j => {t | FilteredCoefficientConditions (E j) (F (F (F B))) t}) (fun j t u => u.1.1) (f := fun x => f (bilinear_indexed_matrix ι x))
    (fun j x u v => ?_) (fun x u => q _ ⟨c.residue_comparison_of_hypersurface fun j => (u j).1, valuation_parameter_mono (bilinear_matrix_parameter_bound b.1 (c.nat_abs_le_level_bound.trans b.2.1.1) fun j =>
      valuation_parameter_action_bound b.1 ((h j).2.2.2.trans e) (iterated_ideal_bounds_mono (h j).2.2.1 e) (u j).2) (graded_generator_bound_1 g (j := 3) le_rfl)⟩) _ fun j => rational_matrix_bound_base (c.h j) hy
  simpa only [update_eq_self] using (h j).1.torsion_vanishing_of_degree_bound _ le_rfl _ k (a.trans ((indicator_transform_le_smul g B).trans (indicator_transform_le_smul g _))) _ (t0 j)
    (ope_100.2 (integral_base_of_positive_level j f (ope_100.1 p) x u).1) v _ (u j)
theorem exists_bounded_level_presentation (zero_free_polydisc_iff_ring_bifiltration : analytic_on_complex_ball.ClosedProjectiveEmbedding) (fg : is_adjoint_weight_basis.differential_integrality_1) (sr : ∀ j, bounded_field_extension_condition F (E j) (F (F B))) {M} (lv : Ari_100 M B) :
    ∃ Γ ≤ D.norm_kronecker_eq_mul M, ∃ k r u, BoundedLevelPresentation (r := r) (mem_succ_of_bounded_iteration F) D B Γ k u := by
  have b := (height_growth_bounds_mono sd (indicator_transform_le_smul g B)).1
  have hd := fun j => factorial_mul_entry_integral (h j).2.1
  have hd' := fun j => factorial_mul_entry_integral (h j).2.2.1
  have d1 : (F B).factorial ≤ A 1 (F B) := trace_mul_nilpotent_eq_zero b (j := 0) le_rfl
  have d0 := (F B).factorial_pos
  generalize (F B).factorial = d at hd hd' d0 d1
  have is_compatible_lie_extension := mul_pos lv.1 (mul_pos d0 d0)
  have d2 : d * d ≤ A 2 (F B) := exists_bounded_conjugate_cocharacter b d1 d1
  have exists_symplectic_action_with_shift : M * (d * d) ≤ A 3 (F B) := exists_bounded_conjugate_cocharacter b (polynomial_sum_range_bound (lv.2.2.trans (indicator_transform_le_smul g B))) d2
  choose Γ l k r u s using fun j => sr j _ le_rfl (M * (d * d) * (d * d)) ⟨mul_pos is_compatible_lie_extension (mul_pos d0 d0),
    (lv.2.1.mul_right _).mul_right _, toF g (j := 4) (exists_bounded_conjugate_cocharacter b exists_symplectic_action_with_shift (NumberFieldPolynomials_5.up d2))⟩
  choose a ha using fun j => Finset.dvd_prod_of_mem k (Finset.mem_univ j)
  have spe_100 := (indicator_transform_le_smul g B).trans ((indicator_transform_le_smul g _).trans (indicator_transform_le_smul g _))
  have def_100 := height_growth_bounds_mono sd spe_100
  have ad_cube_apply_eq_ad_apply : (Finset.univ : Finset (Fin m)).card ≤ F (F (F B)) := (Finset.card_fin m).trans_le (c.nat_abs_le_level_bound.trans def_100.2.1.1)
  have K0 : 0 < ∏ j, k j := Finset.prod_pos fun j _ => (s j).exists_valuation_comparison_family.2.1
  have number_field_polynomial_data_2 : F (F (F B)) ^ (Finset.univ : Finset (Fin m)).card ≤ A 1 (F (F (F B))) := exists_uniform_valuation_bound_of_is_algebraic def_100.1 (j := 0) le_rfl ad_cube_apply_eq_ad_apply
  have K1 := (Finset.prod_le_pow_card _ k _ fun j _ => le_of_add_le_left (s j).sz.2.1).trans number_field_polynomial_data_2
  generalize ∏ j, k j = K at ha K0 K1
  have a0 : ∀ j, 0 < a j := fun j => Nat.pos_of_mul_pos_left (K0.trans_eq (ha j))
  have a1 := fun j => (Nat.le_mul_of_pos_left (a j) (s j).exists_valuation_comparison_family.2.1).trans ((ha j).ge.trans K1)
  have nz := fun y (hy : y ∈ D.X) j => auxiliary_minor_ne_zero zero_free_polydisc_iff_ring_bifiltration (s j).exists_valuation_comparison_family.2 (rational_matrix_bound_base (c.h j) hy)
  have reindex_sigma_of_admissible := fun j => exists_common_coordinate_indexing (S := CompatibleLevelOperators (π j)) (K := D.norm_kronecker_eq_mul (M * (d * d))) (fun γ t => (c.exi_145 hd hd' lv.2.1 t j).imp fun _ v =>
    ⟨generated_le_of_subset lv.2.1 v.1, v.2⟩) (s j).sz.1.2.1.ne'
  have e := (Fintype.equivFin (∀ j, Fin (a j) → Fin (r j))).symm
  have v1 : Sig_100 D (D.norm_kronecker_eq_mul (M * (d * d)) ⊓ ⨅ j, exists_simple_lie_algebra_realization (CompatibleLevelOperators (π j)) (D.norm_kronecker_eq_mul (M * (d * d))) (Γ j)) (mem_succ_of_bounded_iteration F B) := by
    have t : (M * (d * d)) ^ D.n ^ 2 ≤ F (F B) :=
      toF g (j := 4) (exists_uniform_valuation_bound_of_is_algebraic b exists_symplectic_action_with_shift (exists_uniform_valuation_bound_of_is_algebraic b (j := 2) (polynomial_sum_range_bound (sd.2.1.1.trans (indicator_transform_le_smul g B))) (algebraic_relation_of_cofinite_specializations b (by omega))))
    refine signed_level_realization_mono (signed_level_of_index_bound (Y := A 1 (F (F (F B)))) inf_le_left ?_ is_compatible_lie_extension (lv.2.1.mul_right _))
      (graded_generator_bound_1 g (j := 2) (exists_bounded_conjugate_cocharacter def_100.1 le_rfl (polynomial_sum_range_bound (t.trans (indicator_transform_le_smul g _)))))
    rw [Subgroup.inf_relIndex_left]
    exact ⟨Subgroup.relIndex_iInf_ne_zero fun j => (reindex_sigma_of_admissible j).1, (Subgroup.relIndex_iInf_le _).trans ((Finset.prod_le_pow_card _ _ _
      fun j _ => (reindex_sigma_of_admissible j).2.trans (s j).sz.1.2.2).trans number_field_polynomial_data_2)⟩
  have v2 : Fintype.card (∀ j, Fin (a j) → Fin (r j)) ≤ A 3 (F (F (F B))) := by
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Finset.prod_le_pow_card _ _ (A 2 (F (F (F B)))) fun j _ =>
      exists_uniform_valuation_bound_of_is_algebraic def_100.1 (polynomial_sum_range_bound (le_of_add_le_right (s j).sz.2.1)) (a1 j)).trans (exists_uniform_valuation_bound_of_is_algebraic def_100.1 le_rfl (polynomial_sum_range_bound ad_cube_apply_eq_ad_apply))
  refine ⟨_, inf_le_left.trans (generated_le_of_subset (dvd_mul_right _ _)), K, _, fun y => first_factor_relation_of_product a (fun j => u j (exists_positive_trace_ratio (π j) *ᵥ y)) ∘ e,
    ⟨v1, graded_generator_bound_1 g (j := 4) (NumberFieldPolynomials_5.ad def_100.1 (NumberFieldPolynomials_5.up K1) v2), fun B' t y p => ?_⟩,
    ⟨fun i => ope_100.2 (And.intro ?_ fun γ t y hy => ?_), K0, fun j f p => ?_⟩, fun y hy y' hy' ⟨z, z0, p⟩ => ?_⟩
  · have t1 := g.mono t
    have matrix_submodule_bound_combined := g.mono (g.mono t1)
    choose n z z0 w using fun j => (s j).sz.2.2 _ (g.mono t1) _ ⟨commute_adjoin_of_commute_pow (c.h j) p.1, valuation_parameter_mono (valuation_parameter_action_bound (b.trans t1)
      (sd.2.1.1.trans (t.trans (indicator_transform_le_smul g _))) (iterated_ideal_bounds_mono (h j).2.1 t1) (valuation_parameter_mono p.2 (indicator_transform_le_smul g _))) (toF g (j := 2) le_rfl)⟩
    have b' : ContainsSpecialLinear_1 (F (F (F B'))) := def_100.1.trans matrix_submodule_bound_combined
    refine ⟨fun v => product_vector_ne_zero n (e.surjective.injective_comp_right v), _, Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ Finset.univ) =>
      pow_ne_zero (a j) (z0 j), fun i => ?_⟩
    beta_reduce
    rw [Function.comp_apply, ← first_factor_relation_scale (w := fun j i => z j * u j (exists_positive_trace_ratio (π j) *ᵥ y) i) fun _ _ => rfl]
    exact is_dependent_over_set_mono (product_preserves_dependence (NumberFieldPolynomials_5.exi_138 (j := 1) (NumberFieldPolynomials_5.exi_138 (j := 1) b')) (polynomial_sum_range_bound (polynomial_sum_range_bound (ad_cube_apply_eq_ad_apply.trans matrix_submodule_bound_combined))) fun j => product_preserves_dependence (NumberFieldPolynomials_5.exi_138 (j := 1) b')
      ((Fintype.card_fin _).trans_le ((a1 j).trans (monotone_bound 1 matrix_submodule_bound_combined))) fun _ => is_dependent_over_set_mono (w j _) (le_expanded_bound_of_level_le 1 _)) (graded_generator_bound_1 g (j := 3) (by rw [scale_add, scale_add]))
  · exact analytic_on_complex_ball.P.mem_of_eq_on_domain ((analytic_on_complex_ball.P.intertwining_condition D).prod_mem (t := Finset.univ) fun j _ => (analytic_on_complex_ball.P.intertwining_condition D).prod_mem (t := Finset.univ) fun t _ =>
      affine_pullback_mem_of_matrix (c.h j) (c.b j) (ope_100.1 ((s j).exists_valuation_comparison_family.1 (e i j t))).1) fun y _ => by simp only [Function.comp_apply, first_factor_relation_of_product, Finset.prod_apply]
  · choose _ δ t1 t2 using fun j => mem_restricted_projection_iff.1 (Subgroup.mem_iInf.1 t.2 j)
    rw [c.automorphy_factor_projection t2 hy, ← Finset.prod_pow, Finset.prod_congr rfl fun j _ => (congrArg _ (ha j)).trans (pow_mul _ _ _)]
    exact first_factor_relation_scale (fun j i => (congrArg (u j · i) (arithmetic_action_intertwines_1 (t2 j) y).symm).trans
      ((ope_100.1 ((s j).exists_valuation_comparison_family.1 i)).2 _ (t1 j) _ (rational_matrix_bound_base (c.h j) hy))) _
  · choose Γ' T σ t0 t1 _ matrix_submodule_bound_combined integral_base_of_positive_level using separately_polynomial_bound cn exists_bounded_integer_kernel_generators g c sd h (Γ := D.norm_kronecker_eq_mul 3) ⟨le_rfl, by
      rw [Subgroup.relIndex_self]; exact ⟨one_pos, le_trans (by norm_num) sd.1⟩⟩ (K * j)
    choose C hC using fun i t => entry_le_of_scaled_matrix ((fg (E i) _ _ _ _ _ (c.s i) (s i).sz.1 (s i).exists_valuation_comparison_family.2.1 (s i).exists_valuation_comparison_family.1 (s i).exists_valuation_comparison_family.2.2).2 _ _ (a i * j) _
      (t0 i) (by rw [← mul_assoc, ← ha]; exact ope_100.2 (matrix_submodule_bound_combined i t)))
    refine ⟨(∑ x ∈ Fintype.piFinset T, ‖f (bilinear_indexed_matrix ι x)‖) * ∏ i, ∑ t ∈ T i, |C i t|, fun y hy => ((congrArg (‖f ·‖) (c.p y hy)).ge.trans
      (eq_zero_of_grid_vanishing t1 (ω := fun i x => (∑ t ∈ T i, |C i t|) * (‖u i x‖ ^ a i) ^ j) (f := fun x => ‖f (bilinear_indexed_matrix ι x)‖) (q := (0 ≤ ·))
        (fun i x z v z0 w => ?_) (fun _ _ _ _ => by positivity) (by positivity) (fun x v => Finset.single_le_sum
          (f := fun x => ‖f (bilinear_indexed_matrix ι x)‖) (fun _ _ => norm_nonneg _) (Fintype.mem_piFinset.2 v)) _ fun i => rational_matrix_bound_base (c.h i) hy)).trans ?_⟩
    · rw [(integral_base_of_positive_level i f p x v).2, Finset.sum_mul, Finset.mul_sum, ← pow_mul]
      exact norm_sum_le_of_le _ fun t r => norm_mul_le_of_le (w t r) ((hC i t _ (v i)).trans (by gcongr; exact le_abs_self _))
    rw [Finset.prod_mul_distrib, Finset.prod_pow, ← mul_assoc, e.surjective.pi_norm_comp]
    gcongr
    exact prod_norm_pow_le_tensor_norm (nz y hy)
  choose δ t1 t2 using fun j => (s j).sep _ (rational_matrix_bound_base (c.h j) hy) _ (rational_matrix_bound_base (c.h j) hy')
    (exists_nonzero_factor_scalars a0 (nz y hy) z0 (e.surjective.injective_comp_right p) j)
  obtain ⟨γ, v, w⟩ := c.up hd hd' fun j => l j (t1 j)
  exact ⟨γ, ⟨v, Subgroup.mem_iInf.2 fun j => mem_restricted_projection_iff.2 ⟨v, _, t1 j, w j⟩⟩, ((c.p _ hy').symm.trans
    (congrArg (bilinear_indexed_matrix ι) (funext t2))).trans (c.arithmetic_action_mem_and_mul (la v) w hy).symm⟩
end
include cn exists_bounded_integer_kernel_generators g in
theorem prod_map_permuted_ratio (zero_free_polydisc_iff_ring_bifiltration : analytic_on_complex_ball.ClosedProjectiveEmbedding) (fg : is_adjoint_weight_basis.differential_integrality_1) : intermediate_field_valuation_condition_22 F := fun dec red hs D R sd => by
  obtain ⟨m, E, π, ι, c, h⟩ := analytic_matrix_reduction g dec sd
  have l : ∀ B ≥ R, A 2 (F R) ≤ F (F B) := fun B b => (toF g (j := 2) le_rfl).trans (g.mono (g.mono b))
  have k := fun B (b : B ≥ R) j => And.intro ((hs _ _ (h j).1 (c.s j)).1.mono le_rfl (l B b)) (And.intro (iterated_ideal_bounds_mono (h j).2.1 (g.mono b))
    (And.intro (iterated_ideal_bounds_mono (h j).2.2.1 (g.mono b)) ((h j).2.2.2.trans (g.mono b))))
  exact ⟨⟨sd, fun B b _ _ _ _ => bounded_iteration_growth cn exists_bounded_integer_kernel_generators g c (height_growth_bounds_mono sd b) (k B b), fun B b _ _ a _ => eq_zero_on_domain_of_vanishing cn exists_bounded_integer_kernel_generators g c (height_growth_bounds_mono sd b) (k B b) a,
    fun B b M v => uniform_size_condition_mono ((red D B (height_growth_bounds_mono sd b)).2.2 M v.1 v.2.2) (map_mul_eq_trace_mul g (j := 1) (k := 99) (by omega) B)⟩,
    fun B b _ => exists_bounded_level_presentation cn exists_bounded_integer_kernel_generators g c (height_growth_bounds_mono sd b) (k B b) zero_free_polydisc_iff_ring_bifiltration fg fun j => (hs _ _ (h j).1 (c.s j)).2.mono le_rfl (l B b)⟩

end PolynomialMethods.AdjointGeneratingTriple.LocalPolynomialHeights
