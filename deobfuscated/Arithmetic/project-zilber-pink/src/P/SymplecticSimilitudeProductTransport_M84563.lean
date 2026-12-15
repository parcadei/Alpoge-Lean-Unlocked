import P.DistLeOfRareResidueError_M77888
import P.DifferentialFieldOfDifferentiableMaps_M65872

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.K
open MvPolynomial Finset SiegelGeometry.scalar_extension_condition_1
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E exists_ring_maps_with_nilpotent_images Le)
open residue_matrix_condition_6 (affineHeight_1)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 ht)

theorem automorphic_norm_identity_extension {α β : Type} [Fintype α] [Fintype β] {R : ℕ} (hR : ContainsSpecialLinear_1 R) (hα : Fintype.card α ≤ R)
    (hβ : Fintype.card β ≤ R) {a : α → ℂ} {b : β → ℂ} {j : β} (h : ∀ (L : Type) [Field L] [Algebra ℂ L] (y : β → L),
      EvenAutomorphicFunctionConditions R (Sum.elim a b) (Sum.elim (fun i => algebraMap ℂ L (a i)) y) → y j = algebraMap ℂ L (b j)) :
    ∃ f : MvPolynomial (Option α) ℤ, ClosedProjectiveEmbedding f (E 2 R) (2 ^ E 2 R) ∧ aeval (fun o => o.elim (b j) a) f = 0 ∧
      ∃ k, aeval a ((optionEquivLeft ℤ α f).coeff k) ≠ 0 := by
  by_contra! c
  have tendsto_inv_pow_at_top_zero : 65536 ≤ R := hR
  obtain ⟨L, _, _, x, y, h1, h2⟩ := exists_of_even_theta_bounds hR (a := fun o : Option α => o.elim (b j) a) (by simp; omega) hβ b
    (q' := RingHom.ker (aeval fun o : Option α => o.elim Polynomial.X fun i => Polynomial.C (a i)))
    ⟨RingHom.ker_isPrime _, fun P u => by
      have := comp_aeval_apply (fun o : Option α => o.elim Polynomial.X fun i => Polynomial.C (a i))
        (Polynomial.aeval (b j)) P
      rw [RingHom.mem_ker.1 u, map_zero] at this
      exact (congrArg (aeval · P) (_root_.funext fun o => by cases o <;> simp)).trans this.symm, fun f u v => by
      refine (aeval_map_algebraMap ℂ _ f).trans ?_
      rw [aeval_rename_option_1, Polynomial.eval₂_eq_sum_range]
      exact sum_eq_zero fun k _ => mul_eq_zero_of_left ((comp_aeval_apply a (Polynomial.C : ℂ →+* _).toIntAlgHom _).symm.trans
        (by rw [c f u v k, map_zero])) _⟩
  have x1 : ∀ o v, x o = algebraMap ℂ L v ↔ o.elim Polynomial.X (fun i => Polynomial.C (a i)) = Polynomial.C v :=
    fun o v => by
      have := h2 (X o - C v)
      rwa [RingHom.mem_ker, map_sub, map_sub, aeval_X, aeval_X, aeval_C, aeval_C, sub_eq_zero, sub_eq_zero] at this
  have deformed_anticommutator := h1.2 (X (.inl none) - X (.inr j)) (((ClosedProjectiveEmbedding.X _).fg_adjoin_and_is_transcendence_basis (ClosedProjectiveEmbedding.X _)).mono (by omega) (by
    rw [one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega))) (by simp)
  rw [map_sub, aeval_X, aeval_X, sub_eq_zero] at deformed_anticommutator
  refine Polynomial.X_ne_C _ ((x1 none _).1 (deformed_anticommutator.trans (h L y ?_)))
  convert h1.comp le_rfl (Sum.map some id) using 1
  · exact _root_.funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  · exact _root_.funext (Sum.rec (fun i => ((x1 (some i) _).2 rfl).symm) fun _ => rfl)

open IntermediateField in
theorem finrank_adjoin_le_degree_pow_card {k : Type} [Field k] [Algebra k ℂ] {D : ℕ} (s : Finset ℂ) (h : ∀ x ∈ s, IsIntegral k x ∧
    (minpoly k x).natDegree ≤ D) : Module.finrank k (adjoin k (s : Set ℂ)) ≤ D ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [coe_empty, adjoin_empty, IntermediateField.finrank_bot, card_empty, pow_zero]
  | insert x s hx ih =>
    rw [coe_insert, Set.insert_eq, adjoin_union, card_insert_of_notMem hx, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul ((adjoin.finrank (h x (mem_insert_self _ _)).1).trans_le
      (h x (mem_insert_self _ _)).2) (ih fun y v => h y (mem_insert_of_mem v)))

theorem height_eq_of_complex_coordinates_eq {k : Equ_100} [NumberField k] {ι : Type} [Fintype ι] (y : ι → k) : ht y = ∑ i, affineHeight_1 (y i) := by
  simp only [ht, residue_matrix_condition_6.G.dedekind_height_condition_holds_2 k, ← mul_sum]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')

theorem root_abs_le_of_coeff_bound {k : Equ_100} [NumberField k] {α : Type} [Fintype α] {Y T : ℕ} (y : α → k) {u : ℂ}
    {f : MvPolynomial (Option α) ℤ} (hα : Fintype.card α ≤ Y) (h1 : ClosedProjectiveEmbedding f Y (2 ^ Y))
    (h2 : aeval (fun o : Option α => o.elim u fun i => (y i : ℂ)) f = 0)
    (h3 : ∃ n, aeval (fun i => (y i : ℂ)) ((optionEquivLeft ℤ α f).coeff n) ≠ 0)
    (hT : ((Y + 1) ^ 2 + 1) ^ Y * 2 ^ (Y + 1) ^ 2 ≤ T) :
    (IsIntegral k u ∧ (minpoly k u).natDegree ≤ Y) ∧ affineHeight_1 u ≤ T * (T * (ht y + 1) + 1) := by
  obtain ⟨m1, dot_product_singleton_words⟩ := exists_nonzero_coeff_expansion h1 hα
  rw [aeval_rename_option_1] at h2
  have tez_100 : Y + 1 ≤ (Y + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  generalize optionEquivLeft ℤ α f = m, (Y + 1) ^ 2 = W at *
  have twm_100 : W ≤ T := (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (by positivity))).trans hT
  have e : ∀ c : MvPolynomial α ℤ, algebraMap k ℂ (aeval y c) = aeval (fun i => (y i : ℂ)) c := fun c =>
    comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom c
  obtain ⟨p, p1, p2, projection_eq_of_bracket_eq_zero⟩ : ∃ p : Polynomial k, p.natDegree ≤ Y ∧ (∀ n, p.coeff n = aeval y (m.coeff n)) ∧
      Polynomial.aeval u p = 0 := ⟨m.map (aeval y : _ →ₐ[ℤ] k).toRingHom, Polynomial.natDegree_map_le.trans m1,
    fun n => Polynomial.coeff_map _ n, by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← h2]
      exact congrArg (Polynomial.eval₂ · u m) (RingHom.ext e)⟩
  have p0 : p ≠ 0 := fun v => h3.elim fun n w => w (by rw [← e, ← p2, v, Polynomial.coeff_zero, map_zero])
  refine ⟨⟨IsAlgebraic.isIntegral ⟨p, p0, projection_eq_of_bracket_eq_zero⟩, (Polynomial.natDegree_le_of_dvd (minpoly.dvd k u projection_eq_of_bracket_eq_zero) p0).trans p1⟩, ?_⟩
  obtain ⟨g1, g2, -⟩ := differentiable_map_condition_3.height_condition_finitely_generated_subfield.differential_field_of_differentiable_maps k
  have h0 : 0 ≤ ht y := by rw [height_eq_of_complex_coordinates_eq]; exact sum_nonneg fun _ _ => (g1 _ 0).1
  have f2 : (p.map (algebraMap k ℂ)).natDegree + 1 ≤ T := by rw [Polynomial.natDegree_map]; omega
  have map_ring_bifiltration_exp_mul_exp : ∀ n, affineHeight_1 ((p.map (algebraMap k ℂ)).coeff n) ≤ T * (ht y + 1) := fun n => by
    obtain ⟨c1, c2⟩ := level_subgroup.analytic_composition_bound _ _ _ _ (dot_product_singleton_words n)
    rw [Polynomial.coeff_map, residue_matrix_condition_6.G.number_field_local_condition_holds_1 _ _ (algebraMap k ℂ), p2, mul_add_one]
    refine (g2 _ y _).trans (add_le_add (mul_le_mul (Nat.cast_le.2 (c1.trans twm_100)) (height_eq_of_complex_coordinates_eq y).ge (h0.trans_eq (height_eq_of_complex_coordinates_eq y))
      (Nat.cast_nonneg _)) (Nat.cast_le.2 ((sum_le_card_nsmul _ _ (2 ^ W) fun μ _ => ?_).trans ((Nat.mul_le_mul_right _
        ((ultrametric_theta_torsion_criterion c1).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hα))).trans hT))))
    have := c2 μ
    rw [← Int.cast_abs, Int.abs_eq_natAbs] at this
    exact_mod_cast this
  rw [mul_add_one]
  refine (AnalyticFieldExtensions_1.EllipticFieldExtensions.finite_polynomial_condition_holds _ (Polynomial.map_ne_zero p0) (fun n => by
    rw [Polynomial.coeff_map]; exact (Algebra.IsAlgebraic.isAlgebraic _).algebraMap) u
    ((Polynomial.eval_map_algebraMap _ _).trans projection_eq_of_bracket_eq_zero)).trans (add_le_add ((sum_le_card_nsmul _ _ _ fun n _ => map_ring_bifiltration_exp_mul_exp n).trans ?_)
      ((Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 (by omega))))
  rw [card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 f2) (by positivity)

theorem symplectic_similitude_product_transport : square_corner_polynomial_hypothesis := by
  rintro α β γ _ _ _ R hR hα hβ hγ a b e d H ⟨k, _, y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ h
  classical
  obtain rfl : (fun i => (y i : ℂ)) = a := _root_.funext y2
  have r2 := PolynomialMatrix_4.le_expansion 2 R
  have add_le_mul_add_div := PolynomialMatrix_4.le_expansion 3 R
  have a2 := fun j => Le.measure_singleton_eq_zero (j := j) (le_refl (E 2 R))
  have a3 := fun j => Le.measure_singleton_eq_zero (j := j) (le_refl (E 3 R))
  have w : Le 3 (E 2 R) ((E 2 R + 1) ^ 2) := ((a2 0).add Le.exists_exponential_counting_parameters).pow Le.exists_exponential_counting_parameters
  have n1 := PolynomialMatrix_4.con_101 hR (((w.add (b := 1) Le.exists_exponential_counting_parameters).pow (a2 _)).mul (Le.pow (a := 2) Le.exists_exponential_counting_parameters (w.mono (k := 4)))).mono
  have power_growth_estimate_of_le_pow : E 2 R ^ R ≤ E 4 R := PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 hR ((a2 0).pow (Le.measure_singleton_eq_zero r2)).mono)
  have polynomial_bound_by_sixth_power : 3 * E 3 R ^ 3 ≤ E 4 R := PolynomialMatrix_4.con_101 hR (Le.mul Le.exists_exponential_counting_parameters ((a3 0).pow Le.exists_exponential_counting_parameters)).mono
  have tendsto_inv_pow_at_top_zero : 65536 ≤ R := hR
  have key := fun j => (automorphic_norm_identity_extension hR hα hβ (j := e j) fun L _ _ z v => by
    have := h _ ((invariant_siegel_family_of_exp_action (RingHom.ker_isPrime _) fun _ => Iff.rfl).2 v) (fun i => by simp [RingHom.mem_ker]) j
    rwa [RingHom.mem_ker, map_sub, aeval_X, aeval_C, sub_eq_zero] at this).elim fun f v =>
      root_abs_le_of_coeff_bound y (hα.trans r2) v.1 v.2.1 v.2.2 n1
  clear a2 a3 w n1 h
  change ∀ j, _ ∧ _ ≤ (E 3 R : ℝ) * (E 3 R * _ + 1) at key
  generalize E 2 R = Y, E 3 R = T, E 4 R = Z at *
  have shifted_commutator_sandwich_eq_zero : ∀ x ∈ univ.image fun j => b (e j), IsIntegral k x ∧ (minpoly k x).natDegree ≤ Y := fun x v => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 v
    exact (key j).1
  have mul_106 := finrank_adjoin_le_degree_pow_card _ shifted_commutator_sandwich_eq_zero
  have := IntermediateField.finiteDimensional_adjoin fun x v => (shifted_commutator_sandwich_eq_zero x (mem_coe.1 v)).1
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := fun j => IntermediateField.subset_adjoin k _ (mem_coe.2 (mem_image_of_mem (fun j => b (e j)) (mem_univ j)))
  replace mul_106 := mul_106.trans ((Nat.pow_le_pow_right (by omega) (card_image_le.trans hγ)).trans power_growth_estimate_of_le_pow)
  generalize IntermediateField.adjoin k ((univ.image fun j => b (e j) : Finset ℂ) : Set ℂ) = K at this mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have local_test_mul_left : NumberField K := NumberField.of_module_finite k K
  have exists_extension_matrix_data : NumberField (K.restrictScalars ℚ) := local_test_mul_left
  have scaled_product_le_scaled_sq : Module.finrank ℚ K ≤ Z * d :=
    (Module.finrank_mul_finrank ℚ k K).ge.trans ((Nat.mul_le_mul mixed_anticommutator_eq_scaled_delta mul_106).trans_eq (mul_comm _ _))
  refine ⟨K.restrictScalars ℚ, exists_extension_matrix_data, Sum.elim (fun i => ⟨y i, K.algebraMap_mem (y i)⟩) fun j => ⟨_, ad_mul_vec_eq_inclusion_mul_ad_mul_projection j⟩, scaled_product_le_scaled_sq,
    Sum.rec (fun _ => rfl) fun _ => rfl, ?_⟩
  have hb := residue_matrix_condition_6.G.number_field_local_condition_holds_1 _ _ (algebraMap (K.restrictScalars ℚ) ℂ)
  have h0 : 0 ≤ ht y := by rw [height_eq_of_complex_coordinates_eq]; exact sum_nonneg fun _ _ => ((differentiable_map_condition_3.height_condition_finitely_generated_subfield.differential_field_of_differentiable_maps k).1 _ 0).1
  rw [height_eq_of_complex_coordinates_eq, Fintype.sum_sum_type]
  refine (add_le_add ((sum_congr rfl fun i _ => (hb _).symm.trans (residue_matrix_condition_6.G.number_field_local_condition_holds_1 _ _ (algebraMap k ℂ) (y i))).trans
    (height_eq_of_complex_coordinates_eq y).symm).le (sum_le_card_nsmul _ _ _ fun j _ => (hb _).ge.trans (key j).2)).trans ?_
  have t1 : (1 : ℝ) ≤ T := Nat.one_le_cast.2 (by omega)
  have t2 : ((univ : Finset γ).card : ℝ) ≤ T := Nat.cast_le.2 (hγ.trans add_le_mul_add_div)
  have matrix_submodule_bound_combined : 3 * (T : ℝ) ^ 3 ≤ Z := by exact_mod_cast polynomial_bound_by_sixth_power
  have integral_base_of_positive_level : 1 ≤ (T : ℝ) ^ 3 := one_le_pow₀ t1
  have valuation_of_lie_reduction_1 : 1 ≤ T * (H + 1) := one_le_mul_of_one_le_of_one_le t1 (by linarith)
  rw [nsmul_eq_mul]
  calc _ ≤ T ^ 3 * (H + 1) + T * (T * (T * (H + 1) + T * (H + 1))) := by
        gcongr
        nlinarith
    _ = 3 * T ^ 3 * (H + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right matrix_submodule_bound_combined (by linarith)

end differentiable_function_integral_estimate.K
