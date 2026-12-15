import P.ProjCompSmulAdd_M24072
import P.AffineRelationSystem_M29571
set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.rational_matrix_bound
open SiegelGeometry SiegelGeometry.scalar_extension_condition_1 Filter Topology MvPolynomial
open PolynomialMatrix_4 (ContainsSpecialLinear_1 exists_ring_maps_with_nilpotent_images Le)
open differentiable_function_integral_estimate.H (block_mem_lie_algebra_iff)
variable {ι σ : Type}

theorem valuation_pow_degree_le_of_total_degree_le [Fintype σ] (Q : Set (ℂ → ℂ)) (h : ∀ φ ∈ Q, AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧ ∃ a ψ : σ → ℂ → ℂ,
    (∀ s, AnalyticAt ℂ (a s) 0 ∧ ψ s ∈ Q) ∧ ∀ᶠ t in 𝓝 (0 : ℂ), deriv φ t = ∑ s, a s t * ψ s t) :
    ∀ φ ∈ Q, ∀ᶠ t in 𝓝 (0 : ℂ), φ t = 0 := by
  have key : ∀ n : ℕ, ∀ φ ∈ Q, (n : ℕ∞) ≤ analyticOrderAt φ 0 := by
    intro n
    induction n with
    | zero => exact fun _ _ => bot_le
    | succ n ih =>
      intro φ hφ
      obtain ⟨h1, h2, a, ψ, h3, h4⟩ := h φ hφ
      have a1 := h1.analyticOrderAt_deriv_add_one
      simp only [h2, sub_zero] at a1
      rw [← a1, Nat.cast_succ]
      gcongr
      choose G g1 g2 using fun s => (natCast_le_analyticOrderAt (h _ (h3 s).2).1).1 (ih _ (h3 s).2)
      refine (natCast_le_analyticOrderAt h1.deriv).2 ⟨fun t => ∑ s, a s t * G s t,
        Finset.analyticAt_fun_sum _ fun s _ => (h3 s).1.mul (g1 s), ?_⟩
      filter_upwards [h4, eventually_all.2 g2] with t t1 t2
      simp only [t1, t2, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  exact fun φ hφ => analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun n => key n φ hφ)

theorem has_deriv_at_aeval_curve [Fintype ι] {y : ℂ → ι → ℂ} {w : ι → ℂ} {t : ℂ} (h : HasDerivAt y w t) (f : MvPolynomial ι ℤ) :
    HasDerivAt (fun s => aeval (y s) f) (exists_monic_division_degree_bound (y t) w f) t := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, coefficient_derivative_c]; exact hasDerivAt_const _ _
  | add p q hp hq => simp only [map_add, eventually_transform_add_1]; exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, deriv_mul_eventually, aeval_X, coordinate_vanishes_on_variable]
    exact (hp.fun_mul (hasDerivAt_pi.1 h j)).congr_deriv (by ring)
theorem analytic_at_eval_two_witt_period [Fintype ι] {y : ℂ → ι → ℂ} (h : AnalyticAt ℂ y 0) (f : MvPolynomial ι ℤ) :
    AnalyticAt ℂ (fun s => aeval (y s) f) 0 := Complex.analyticAt_iff_eventually_differentiableAt.2
  ((Complex.analyticAt_iff_eventually_differentiableAt.1 h).mono fun _ a => (has_deriv_at_aeval_curve a.hasDerivAt f).differentiableAt)
theorem differential_valuation_family_mono {F : Type} [Field F] {X X' Z : ℕ} {z : ι → F} {I : σ → ι} {P} (h : ScaledLaurentMonomialData X Z z I P) (l : X ≤ X') : ScaledLaurentMonomialData X' Z z I P :=
  ⟨h.ind, fun j => (h.sz j).mono l, h.root, h.sep, h.free⟩
theorem add_square_le_refinement {X : ℕ} (h : ContainsSpecialLinear_1 X) : X + X * X ≤ exists_ring_maps_with_nilpotent_images 4 X := ((Le.measure_singleton_eq_zero le_rfl).add ((Le.measure_singleton_eq_zero (j := 2) le_rfl).mul (Le.measure_singleton_eq_zero le_rfl))) h
theorem complex_aeval_eq_cast [Fintype ι] {k : is_admissible_matrix.galois_equivariant_correspondence_growth.Equ_100} (z : ι → k) (f : MvPolynomial ι ℤ) : aeval (block_mem_lie_algebra_iff z) f = ((aeval z f : k) : ℂ) :=
  (map_monic_division (v := z) (algebraMap k ℂ) f).1.symm

theorem polynomial_bound_of_projection (projection_eq_of_bracket_eq_zero : finite_place_chordal_distance_properties) (gen : product_locus_dimension_bound_1) : absolute_value_extension_condition_21 := by
  intro ι _ k X Y z 𝒟 c st sz tan y frame_residual hy f hf pair_eq_code_of_equality
  have binary_component : X ≤ Y := (PolynomialMatrix_4.term_le_fibre_bound 4 X).trans st.le
  have index_scale := st.exi_138.mono binary_component
  obtain ⟨ρ, n, J, I, P, -, ch, -⟩ := exists_curve_derivation_bound (γ := Empty) st.trace_span_of_paired_scalars (le_trans (by norm_num) st.exi_138)
    (binary_component.trans (PolynomialMatrix_4.term_le_fibre_bound 40 Y)) Empty.elim
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, -⟩ := gen _ _ k (exists_ring_maps_with_nilpotent_images 5 Y) _ z _ P (differential_valuation_family_mono ch ((add_square_le_refinement st.exi_138).trans (st.le.trans (PolynomialMatrix_4.term_le_fibre_bound 5 Y))))
    (index_scale.exists_ring_maps_with_nilpotent_images 5) (st.card.trans (binary_component.trans (PolynomialMatrix_4.term_le_fibre_bound 5 Y))) (by rw [PolynomialMatrix_4.map_polynomial_map]; exact PolynomialMatrix_4.refinement_mono_left (by norm_num) Y)
  replace eva_104 := eva_104 𝒟 fun j => definable_formula_exists_arrays _ (fun t r r1 r2 => ?_) (by
    rw [aeval_monic_division]; exact tan _ (zero_free_polydisc_rename ((ch.sz j).mono (add_square_le_refinement st.exi_138)) _) (by rw [aeval_rename, ch.root]))
  · have distinguished_group_element : AnalyticAt ℂ y 0 := Complex.analyticAt_iff_eventually_differentiableAt.2 (hy.mono fun _ a => a.differentiableAt)
    refine valuation_pow_degree_le_of_total_degree_le (σ := Unit) ((fun f s => aeval (y s) f) '' q) ?_ _ ⟨f, definable_formula_exists_arrays f (hf.mono (PolynomialMatrix_4.term_le_fibre_bound 5 Y)) pair_eq_code_of_equality, rfl⟩
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨analytic_at_eval_two_witt_period distinguished_group_element f, by simp only [frame_residual, complex_aeval_eq_cast, bracket_quadratic_form_le f hf, ZeroMemClass.coe_zero], fun _ _ => c, _,
      fun _ => ⟨analyticAt_const, _, eva_104 f hf, rfl⟩, hy.mono fun t ht => ?_⟩
    rw [(has_deriv_at_aeval_curve ht f).deriv, Fintype.sum_unique]
    simp only [aeval_monic_division]
    simp only [exists_monic_division_degree_bound, Finset.mul_sum, mul_assoc]
  rw [directional_derivative_eq_sum_3, map_sum]
  refine (norm_sum_le_of_le _ fun l _ => ClosedProjectiveEmbedding.mul (sz l) ((projection_eq_of_bracket_eq_zero _ _ _ _ l).1
    (zero_free_polydisc_rename ((ch.sz j).mono ((add_square_le_refinement st.exi_138).trans st.le)) _)) t r r1 r2).trans ?_
  have a : ∀ j, Le j Y Y := fun _ => Le.measure_singleton_eq_zero le_rfl
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul (le_trans ?_ (pow_le_pow_right₀ one_le_two (((a 4).add ((a 3).add ((a 2).add (a 2)))) index_scale)))
    (pow_le_pow_right₀ r1 (((a 4).add (a 4)) index_scale)) (pow_nonneg (zero_le_one.trans r1) _) (pow_nonneg zero_le_two _)
  rw [pow_add, pow_add, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (st.card.trans binary_component).trans Nat.lt_two_pow_self.le)
    (by clear * -; positivity)

theorem exists_analytic_implicit_root [Fintype σ] (c0 : holds_for_admissible_forms.uniformized_torsion_subgroup) (P : MvPolynomial (Option σ) ℤ) (x : Option σ → ℂ) (h0 : aeval x P = 0)
    (h1 : aeval x (pderiv none P) ≠ 0) : ∃ η : (σ → ℂ) → ℂ, AnalyticAt ℂ η (x ∘ some) ∧ η (x ∘ some) = x none ∧
      (∀ᶠ w in 𝓝 (x ∘ some), aeval (fun o : Option σ => o.elim (η w) w) P = 0) ∧
      ∀ᶠ p in 𝓝 (x ∘ some, x none), aeval (fun o : Option σ => o.elim p.2 p.1) P = 0 → p.2 = η p.1 := by
  have e : ∀ (f : MvPolynomial (Option σ) ℤ) (x : Option σ → ℂ),
      holds_for_admissible_forms.residue_weighted_subobject ((U f).map (MvPolynomial.map (Int.castRingHom ℂ))) (x ∘ some) (x none) = aeval x f := fun f x => by
    rw [aeval_option_eq_eval_extra_variable, holds_for_admissible_forms.residue_weighted_subobject, Polynomial.map_map, Polynomial.eval_map]
    congr 1
    exact ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [eval_int_eq_aeval]
  obtain ⟨η, a1, a2, a3, le_one_sub_inv_mul⟩ := c0 σ ((U P).map (MvPolynomial.map (Int.castRingHom ℂ))) (x ∘ some) (x none) (by rwa [e])
    (by rwa [Polynomial.derivative_map, ← univariate_pderiv_none, e])
  exact ⟨η, a1, a2, a3.mono fun w h => (e P _).symm.trans h, le_one_sub_inv_mul.mono fun p h h' => h ((e P _).trans h')⟩

theorem finite_product_locus_bound (c0 : holds_for_admissible_forms.uniformized_torsion_subgroup) (gen : product_locus_dimension_bound_1) : number_field_absolute_value_condition_58 := by
  intro γ ν _ _ k X Y κ x st v wed_100
  have binary_component : X ≤ Y := (PolynomialMatrix_4.term_le_fibre_bound 4 X).trans st.le
  have auxiliary_polynomial_substitution_1 := (add_square_le_refinement st.exi_138).trans st.le
  obtain ⟨ρ, n, J, I₀, P, Q, ch, cartier_operator_of_perfect_field⟩ := exists_curve_derivation_bound st.trace_span_of_paired_scalars (le_trans (by norm_num) st.exi_138) (binary_component.trans (PolynomialMatrix_4.term_le_fibre_bound 40 Y))
    (Sum.inl : γ → γ ⊕ ν)
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, -, definable_exists_finite_coefficient_data⟩ := gen _ _ k Y _ _ _ P (differential_valuation_family_mono ch auxiliary_polynomial_substitution_1) (st.exi_138.mono binary_component) (st.card.trans binary_component)
    (PolynomialMatrix_4.refinement_mono_left (by norm_num) Y)
  rw [mem_span_iff_zero_extension] at wed_100
  obtain ⟨z, hz⟩ : ∃ z, z = Sum.elim κ x := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = Sum.elim (0 : γ → k) v := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = Sum.elim J (Sum.inl ∘ I₀) := ⟨_, rfl⟩
  rw [← hz] at ch cartier_operator_of_perfect_field bracket_quadratic_form_le definable_formula_exists_arrays wed_100
  rw [← hw] at wed_100
  rw [← hI] at ch definable_exists_finite_coefficient_data
  have eventually_map_ne_zero : ∀ {a : k}, a ≠ 0 → (a : ℂ) ≠ 0 := fun h e => h (ZeroMemClass.coe_eq_zero.1 e)
  choose η e1 e2 spe_100 _ using fun j => exists_analytic_implicit_root c0 (P j) (block_mem_lie_algebra_iff (z ∘ option_elim_comp_1 I j)) (by rw [complex_aeval_eq_cast, ch.root, ZeroMemClass.coe_zero])
    (by rw [complex_aeval_eq_cast]; exact eventually_map_ne_zero (ch.sep j))
  let l : ℂ → Fin ρ ⊕ Fin n → ℂ := fun t s => z (I s) + t * w (I s)
  have analytic_at_of_local_condition : l 0 = fun s => (z (I s) : ℂ) := funext fun s => by simp [l]
  have la : AnalyticAt ℂ l 0 := analyticAt_pi_iff.2 fun s => analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have lt : Tendsto l (𝓝 0) (𝓝 fun s => (z (I s) : ℂ)) := analytic_at_of_local_condition ▸ la.continuousAt.tendsto
  obtain ⟨y, hy⟩ : ∃ y : ℂ → γ ⊕ ν → ℂ, ∀ t j, y t j = η j (l t) := ⟨_, fun _ _ => rfl⟩
  have distinguished_group_element : AnalyticAt ℂ y 0 := analyticAt_pi_iff.2 fun j => by
    simp only [hy]; exact (e1 j).comp_of_eq la analytic_at_of_local_condition
  have frame_residual : y 0 = block_mem_lie_algebra_iff z := funext fun j => by rw [hy, analytic_at_of_local_condition]; exact e2 j
  have r1 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, aeval (fun o : Option (Fin ρ ⊕ Fin n) => o.elim (y t j) (l t)) (P j) = 0 :=
    eventually_all.2 fun j => by
      simp only [hy]; exact lt.eventually (spe_100 j)
  have r2 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ s, y t (I s) = l t s := r1.mono fun t h s => by
    simpa [ch.free, sub_eq_zero] using h (I s)
  have add_le_mul_add_div : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, aeval (y t) (rename (option_elim_comp_1 I j) (P j)) = 0 := (r1.and r2).mono fun t h j => by
    rw [aeval_rename, ← h.1 j]
    congr 2
    funext o
    cases o
    exacts [rfl, h.2 _]
  have pa : ∀ j, AnalyticAt ℂ (fun t => aeval (y t ∘ option_elim_comp_1 I j) (pderiv none (P j))) 0 := fun j => by
    simpa only [aeval_rename] using analytic_at_eval_two_witt_period distinguished_group_element (rename (option_elim_comp_1 I j) (pderiv none (P j)))
  have p0 : ∀ j, aeval (y 0 ∘ option_elim_comp_1 I j) (pderiv none (P j)) ≠ 0 := fun j => by
    rw [frame_residual]; exact (complex_aeval_eq_cast (z ∘ option_elim_comp_1 I j) _).trans_ne (eventually_map_ne_zero (ch.sep j))
  have mul_pow_add_sq_le := eventually_all.2 fun j => (pa j).continuousAt.eventually_ne (p0 j)
  have exists_local_modular_solution : ∀ (a u : γ ⊕ ν → ℂ) j, aeval (a ∘ option_elim_comp_1 I j) (pderiv none (P j)) ≠ 0 → exists_monic_division_degree_bound a u (rename (option_elim_comp_1 I j) (P j)) = 0 →
      u j = ∑ s, u (I s) * siegel_lattice_integrality a I P s j := fun a u j h1 h2 => by
    rw [aeval_option_chain_rule] at h2
    simp only [siegel_lattice_integrality, ← mul_div_assoc, ← Finset.sum_div, mul_neg, Finset.sum_neg_distrib]
    exact eq_div_of_mul_eq h1 (eq_neg_of_add_eq_zero_left h2)
  have polynomial_comparison : ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt y (fun j => ∑ s, w (I s) * siegel_lattice_integrality (y t) I P s j) t := by
    filter_upwards [Complex.analyticAt_iff_eventually_differentiableAt.1 distinguished_group_element, r2.eventually_nhds, add_le_mul_add_div.eventually_nhds, mul_pow_add_sq_le]
      with t t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level
    obtain ⟨u, hu⟩ : ∃ u, HasDerivAt y u t := ⟨_, t1.hasDerivAt⟩
    have a1 : ∀ s, u (I s) = w (I s) := fun s => by
      have a2 : HasDerivAt (fun t => l t s) (w (I s)) t := (hasDerivAt_mul_const (w (I s) : ℂ)).const_add (z (I s) : ℂ)
      have a3 : (fun t => y t (I s)) =ᶠ[𝓝 t] fun t => l t s := t2.mono fun _ h => h s
      exact (hasDerivAt_pi.1 hu (I s)).unique (a2.congr_of_eventuallyEq a3)
    refine hu.congr_deriv (funext fun j => ?_)
    have le_one_sub_inv_mul : (fun t => aeval (y t) (rename (option_elim_comp_1 I j) (P j))) =ᶠ[𝓝 t] fun _ => 0 := matrix_submodule_bound_combined.mono fun _ h => h j
    simpa only [a1] using exists_local_modular_solution _ u j (integral_base_of_positive_level j) ((has_deriv_at_aeval_curve hu _).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq le_one_sub_inv_mul))
  have diff_integral_of_matrix_bounds : ∀ f, WeightedIrreducibilityBounds Y f → aeval z f = 0 → ∀ᶠ t in 𝓝 (0 : ℂ), aeval (y t) f = 0 := fun f s pair_eq_code_of_equality => by
    refine valuation_pow_degree_le_of_total_degree_le (σ := Fin ρ ⊕ Fin n) ((fun f s => aeval (y s) f) '' q) ?_ _ ⟨f, definable_formula_exists_arrays f s pair_eq_code_of_equality, rfl⟩
    rintro _ ⟨f, hf, rfl⟩
    choose f' g1 g2 using fun s => definable_exists_finite_coefficient_data s f hf
    refine ⟨analytic_at_eval_two_witt_period distinguished_group_element f, by simp only [frame_residual, complex_aeval_eq_cast, bracket_quadratic_form_le f hf, ZeroMemClass.coe_zero],
      fun s t => w (I s) * (∏ j, aeval (y t ∘ option_elim_comp_1 I j) (pderiv none (P j)))⁻¹, _, fun s => ⟨analyticAt_const.mul
        ((Finset.analyticAt_fun_prod _ fun j _ => pa j).inv (Finset.prod_ne_zero_iff.2 fun j _ => p0 j)), _, g1 s, rfl⟩,
      (polynomial_comparison.and mul_pow_add_sq_le).mono fun t ht => ?_⟩
    simp only [(has_deriv_at_aeval_curve ht.1 f).deriv, fun s => g2 s ℂ (y t) ht.2, mul_assoc,
      inv_mul_cancel_left₀ (Finset.prod_ne_zero_iff.2 fun j _ => ht.2 j)]
    simp only [exists_monic_division_degree_bound, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have differential_comparison : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ c, y t (.inl c) = κ c := eventually_all.2 fun c => by
    obtain ⟨θ, -, a2, -, le_one_sub_inv_mul⟩ := exists_analytic_implicit_root c0 (Q c) (block_mem_lie_algebra_iff ((z ∘ Sum.inl) ∘ option_elim_comp_1 I₀ c))
      (by rw [complex_aeval_eq_cast, cartier_operator_of_perfect_field.root, ZeroMemClass.coe_zero]) (by rw [complex_aeval_eq_cast]; exact eventually_map_ne_zero (cartier_operator_of_perfect_field.sep c))
    have iterate_two_pow_le_ack : Tendsto (fun t => y t (.inl c)) (𝓝 0) (𝓝 (y 0 (.inl c))) :=
      (analyticAt_pi_iff.1 distinguished_group_element (.inl c)).continuousAt.tendsto
    rw [frame_residual] at iterate_two_pow_le_ack
    filter_upwards [(tendsto_const_nhds.prodMk_nhds iterate_two_pow_le_ack).eventually le_one_sub_inv_mul, r2, diff_integral_of_matrix_bounds (rename (Sum.inl ∘ option_elim_comp_1 I₀ c) (Q c))
      (zero_free_polydisc_rename ((cartier_operator_of_perfect_field.sz c).mono auxiliary_polynomial_substitution_1) _) (by rw [aeval_rename]; exact cartier_operator_of_perfect_field.root c)] with t t1 t2 matrix_submodule_bound_combined
    refine (t1 ?_).trans (a2.trans (by rw [hz]; rfl))
    rw [← matrix_submodule_bound_combined, aeval_rename]
    congr 2
    funext o
    cases o with
    | none => rfl
    | some s =>
      have := t2 (.inr s)
      simp only [l, hI, hw, Sum.elim_inr, Function.comp_apply, Sum.elim_inl, Pi.zero_apply, ZeroMemClass.coe_zero,
        mul_zero, add_zero] at this
      exact this.symm
  refine ⟨fun t i => y t (.inr i), analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 distinguished_group_element _,
    funext fun i => by simp only [frame_residual, hz]; rfl, hasDerivAt_pi.2 fun i => (hasDerivAt_pi.1 polynomial_comparison.self_of_nhds _).congr_deriv ?_,
    fun f s pair_eq_code_of_equality => ?_⟩
  · refine (exists_local_modular_solution (y 0) (block_mem_lie_algebra_iff w) _ (p0 _) ?_).symm.trans (by rw [hw]; rfl)
    rw [frame_residual]
    refine (map_monic_division (algebraMap k ℂ) _).2.symm.trans ?_
    rw [wed_100 _ (zero_free_polydisc_rename ((ch.sz _).mono (add_square_le_refinement st.exi_138)) _) (by rw [aeval_rename, ch.root]), map_zero]
  · rw [show Sum.elim (block_mem_lie_algebra_iff κ) (block_mem_lie_algebra_iff x) = block_mem_lie_algebra_iff z from funext (by rw [hz]; rintro (_ | _) <;> rfl), complex_aeval_eq_cast] at pair_eq_code_of_equality
    filter_upwards [diff_integral_of_matrix_bounds f s (ZeroMemClass.coe_eq_zero.1 pair_eq_code_of_equality), differential_comparison] with t t1 t2
    rw [← t1]
    congr 2
    funext j
    rcases j with c | i
    exacts [(t2 c).symm, rfl]

end differentiable_function_integral_estimate.rational_matrix_bound
