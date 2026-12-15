import P.ExistsConjugatePreservingSubspace_M56126
import P.ExistsColumnChoiceForDetProduct_M05444

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.rational_matrix_bound
open SiegelGeometry.scalar_extension_condition_1 MvPolynomial Height
open PolynomialMatrix_4 (ContainsSpecialLinear_1 exists_ring_maps_with_nilpotent_images Le)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 ht field_height_constant DifferentialHeightData)
open is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
variable {γ ν : Type} [Fintype γ] [Fintype ν] {k : Equ_100} [NumberField k] {X Y : ℕ} {κ : γ → k} {x : ν → k}
  {reduction_of_canonical_height_hypotheses : ValuationSubring ℂ → Prop} {t : ℝ}

theorem coordinate_derivative_eq_aeval_pderiv {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] (z : ι → A) (i : ι) (f : MvPolynomial ι ℤ) :
    exists_monic_division_degree_bound z (Pi.single i 1) f = aeval z (pderiv i f) := by simp [exists_monic_division_degree_bound, Pi.single_apply]

theorem exists_fraction_of_adjoin_eq (finite_type_of_open_fiber_point : H.absolute_value_growth_function_condition (exists_ring_maps_with_nilpotent_images 20)) (h : RationalBoxApproximation X Y (Sum.elim κ x)) (hW : DifferentialHeightData k reduction_of_canonical_height_hypotheses t) : submodule_valuation_approximation_condition (bounded_evaluation_span (exists_ring_maps_with_nilpotent_images 4 X) κ x) x reduction_of_canonical_height_hypotheses
    (2 * ht (Sum.elim κ x) / Y + exists_ring_maps_with_nilpotent_images 20 Y * (field_height_constant k + Module.finrank ℚ k) + t + 2 * ht κ + X) := by
  classical
  intro τ _ ρ' a n d eta_100 s y y' ha hρ hd frame_residual hl
  obtain ⟨ρ, m, J, I, P, Q, c1, c2, ex⟩ := h.exists_curve_derivation_bound .inl
  have index_scale := (h.exi_138.exists_ring_maps_with_nilpotent_images 4).mono h.le
  have one : 1 ≤ exists_ring_maps_with_nilpotent_images 40 Y := le_trans (by norm_num) (index_scale.exists_ring_maps_with_nilpotent_images 40)
  have inj := injective_of_indep_comp c1.ind one
  have cd := (Fintype.card_le_of_injective _ inj).trans h.card
  obtain rfl : ρ' = ρ := by
    let f : bounded_evaluation_span (exists_ring_maps_with_nilpotent_images 4 X) κ x →ₗ[k] Fin ρ → k := ⟨⟨fun v j => Sum.elim (0 : γ → k) v.1 (J j), fun _ _ => funext fun j => by
      cases e : J j <;> simp [e]⟩, fun _ _ => funext fun j => by cases e : J j <;> simp [e]⟩
    rw [hρ, (LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun v e => Subtype.ext (funext fun i =>
      congrFun (c1.lift_unique_of_jacobian v.2 (funext (Sum.rec (congrFun e) fun _ => rfl))) (.inr i)), fun w => ?_⟩).finrank_eq,
      Module.finrank_fin_fun]
    obtain ⟨v, h1, h2⟩ := ex (Sum.elim w 0)
    have e : Sum.elim (0 : γ → k) (v ∘ .inr) = v := funext (Sum.rec (congrFun (c2.lift_unique_of_jacobian (mem_coordinate_space_comp (finite_submodule_antitone h.le h1) .inl)
      (funext fun s => congrFun h2 (.inr s))).symm) fun _ => rfl)
    exact ⟨⟨v ∘ .inr, mem_span_iff_zero_extension.2 (e.symm ▸ finite_submodule_antitone h.le h1)⟩, funext fun j =>
      (congrFun e (J j)).trans (congrFun h2 (.inl j))⟩
  generalize hz : Sum.elim κ x = z at c1 h ⊢
  generalize hI : Sum.elim J (Sum.inl ∘ I) = I' at c1 inj
  let V : Fin ρ' ⊕ Fin m → (Fin ρ' ⊕ Fin m) ⊕ γ ⊕ ν → k := fun s => Sum.elim (fun t => if s = t then 1 else 0) (siegel_lattice_integrality z I' P s)
  have sum_range_double_even_odd : ∀ j, Sum.elim (z ∘ I') z ∘ option_elim_comp_1 .inl (.inr j) = z ∘ option_elim_comp_1 I' j := fun j => funext (Option.rec rfl fun _ => rfl)
  obtain ⟨A, B, A1, vector_submodule_of_matrix, g⟩ := is_admissible_matrix.galois_equivariant_correspondence_growth.K.matrix_specialization_of_nonzero_coord (Sum.elim (z ∘ I') z) V (fun _ _ => rfl) (fun i => Sum.elim (0 : γ → k) (d i))
    (Matrix.of fun i l => Sum.elim (0 : γ → k) (d i) (J l)) (fun i j => by
      have m1 : Sum.elim (0 : γ → k) (d i) ∈ bounded_evaluation_submodule (exists_ring_maps_with_nilpotent_images 4 X) z := hz ▸ mem_span_iff_zero_extension.1 (hd i)
      refine (coordinate_eq_sum_lattice_basis c1.sep (fun j => m1 _ (zero_free_polydisc_rename (c1.sz j) _) (by rw [aeval_rename, c1.root])) j).trans ?_
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m))) fun c _ =>
        mul_eq_zero_of_left (by rw [← hI]; rfl) _, add_zero]
      exact Finset.sum_congr rfl fun l _ => congrArg (· * siegel_lattice_integrality z I' P (.inl l) j) (by rw [← hI]; rfl))
    (κ := fun _ : Option τ => Fin 2) (fun b => b.elim ![y, y'] fun x => ![s x, 1]) (fun b => b.elim 1 fun _ => -n) a n hW
    (by
      rintro (_ | x) e
      · exact frame_residual (congrFun e 1)
      · exact one_ne_zero (congrFun e 1)) fun v u hs wed_100 => by
      subst hz
      obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := hl v
      obtain ⟨I, ist_101, ite_101, ite_102⟩ := valuation_estimate_of_coordinate_relations ha v eta_100 x d s frame_residual hs wed_100 (fun j hj e => (bracket_quadratic_form_le j hj e).1) definable_formula_exists_arrays
      refine ⟨fun j => .inr (I j), fun j => eta_100 (I j), ite_101, fun j => bracket_quadratic_form_le _ (ist_101 j), le_trans (le_of_eq ?_) ite_102⟩
      refine (sum_option_weighted n _).trans (congrArg₂ (fun p q : ℝ => p - n * q) (congrArg Real.log (valuation_comap_specialization _ _))
        (Finset.sum_congr rfl fun x _ => (congrArg Real.log (valuation_comap_specialization _ _)).trans ?_))
      rw [map_one, max_comm, Real.posLog_eq_log_max_one (v.nonneg _)]
  have hc := h.card
  have q := finite_type_of_open_fiber_point _ _ (fun j => rename (option_elim_comp_1 .inl (.inr j)) (P j)) Y index_scale (le_trans (by
      rw [Fintype.card_sum]; exact (show Le 4 X _ from .add (.measure_singleton_eq_zero cd) (.measure_singleton_eq_zero hc)) h.exi_138) h.le)
    (fun j => zero_free_polydisc_rename ((c1.sz j).mono h.le) _) k (Sum.elim (z ∘ I') z) V ⟨fun j => by rw [aeval_rename, sum_range_double_even_odd, c1.root], by
      rw [show (Matrix.of fun i j => aeval (Sum.elim (z ∘ I') z) (pderiv (.inr j) (rename (option_elim_comp_1 .inl (.inr i)) (P i)))) =
        Matrix.diagonal fun j => aeval (z ∘ option_elim_comp_1 I' j) (pderiv none (P j)) from Matrix.ext fun i j => by
          rw [Matrix.of_apply, ← coordinate_derivative_eq_aeval_pderiv, aeval_option_chain_rule, sum_range_double_even_odd]
          by_cases e : i = j <;> simp [e], Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun j _ => c1.sep j, fun _ _ => rfl, fun s j => (aeval_option_chain_rule (V s) _ _ _).trans (by
        simp only [sum_range_double_even_odd, V, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          if_true, siegel_lattice_integrality]
        rw [div_mul_cancel₀ _ (c1.sep j), neg_add_cancel])⟩
    (indep_congr_1 (indep_of_le c1.ind (PolynomialMatrix_4.refinement_mono_left (by norm_num) Y)) fun _ => rfl) A B A1 vector_submodule_of_matrix
  have d0 := number_field_finrank_pos (k := k)
  have hs : ∀ {ι : Type} [Fintype ι] (w : ι → k), ∑ i, logHeight₁ (w i) = ht w * Module.finrank ℚ k := fun w =>
    (div_mul_cancel₀ _ d0.ne').symm
  rw [sum_option_weighted] at g
  simp only [Option.elim, ← logHeight₁_eq_logHeight, ← logHeight₁_div_eq_logHeight, div_one] at g
  rw [hs, hs] at g
  rw [hs, height_sum_elim_1, mul_div_right_comm] at q
  have a1 := div_le_div_of_nonneg_right (add_le_add_left (height_comp_injective_le z inj) (ht z)) (Nat.cast_nonneg (α := ℝ) Y)
  have a2 : ht (fun c => Sum.elim (z ∘ I') z (.inl (.inr c))) ≤ ht κ := by
    subst hz hI; exact height_comp_injective_le κ (injective_of_indep_comp c2.ind one)
  have a3 : (ρ' + m : ℝ) ≤ X := by exact_mod_cast (by simpa using cd : ρ' + m ≤ X)
  rw [← two_mul] at a1
  change _ ≤ _ + _ * (_ * (field_height_constant k + _)) at q
  have a0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) a) d0.le
  rw [padic_series_coeff, div_le_iff₀ d0]
  linarith [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) a), mul_le_mul_of_nonneg_left a1 a0,
    mul_le_mul_of_nonneg_left a2 a0, mul_le_mul_of_nonneg_left a3 a0]

theorem sum_height_le {K X : ℕ} (h : ContainsSpecialLinear_1 X) : 4 * exists_ring_maps_with_nilpotent_images K X * exists_ring_maps_with_nilpotent_images 16 X ≤ exists_ring_maps_with_nilpotent_images (4 + (K + 26)) X := by
  refine (Le.mul (j := 13) (Le.mul (j := 12) .exists_exponential_counting_parameters (.measure_singleton_eq_zero (PolynomialMatrix_4.refinement_mono_left (Nat.le_add_right K 16) X)))
    (.measure_singleton_eq_zero (PolynomialMatrix_4.refinement_mono_left (Nat.le_add_left 16 K) X)) (h.exists_ring_maps_with_nilpotent_images _)).trans_eq ?_
  rw [PolynomialMatrix_4.map_polynomial_map]; congr 1; omega
theorem dyadic_degree_bounds {K X P c n : ℕ} (h : ContainsSpecialLinear_1 X) (h2 : X ≤ exists_ring_maps_with_nilpotent_images ((44 + (K + 26)) * 2 ^ c) P) (m : c ≤ n) :
    1 + 2 * exists_ring_maps_with_nilpotent_images K X * (exists_ring_maps_with_nilpotent_images 20 (exists_ring_maps_with_nilpotent_images (4 + (K + 26)) X) + 2 + X) ≤ exists_ring_maps_with_nilpotent_images ((K + 99) * (2 ^ n + 1)) P := by
  have evr_100 := (PolynomialMatrix_4.refinement_mono_left (show K ≤ 4 + (K + 26) by omega) X).trans (PolynomialMatrix_4.term_le_fibre_bound 20 _)
  have blm_100 := (PolynomialMatrix_4.term_le_fibre_bound K X).trans evr_100
  refine (Le.add (j := 3) .exists_exponential_counting_parameters (Le.mul (j := 2) (Le.mul (j := 1) .exists_exponential_counting_parameters (.measure_singleton_eq_zero evr_100)) (Le.add (j := 1)
    (Le.add (j := 0) (.measure_singleton_eq_zero le_rfl) .exists_exponential_counting_parameters) (.measure_singleton_eq_zero blm_100))) ((h.exists_ring_maps_with_nilpotent_images _).exists_ring_maps_with_nilpotent_images 20)).trans ?_
  rw [PolynomialMatrix_4.map_polynomial_map, PolynomialMatrix_4.map_polynomial_map]
  refine (PolynomialMatrix_4.matrix_diff_mono _ h2).trans ?_
  rw [PolynomialMatrix_4.map_polynomial_map, mul_add (K + 99), mul_one, add_comm]
  exact PolynomialMatrix_4.refinement_mono_left (add_le_add (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right two_pos m)) (by omega)) P
theorem auxiliary_height_estimate {l t d c h z k U T Y X : ℝ} (p1 : 0 ≤ l) (p2 : 0 ≤ t) (projection_eq_of_bracket_eq_zero : 1 ≤ d) (transpose_mul_form_eq_form_mul : 0 ≤ c) (closed_pair_orbit_bound : 0 ≤ h) (mul_vec_mem : 0 ≤ z)
    (com_109 : 0 ≤ k) (x0 : 0 ≤ X) (pol_105 : 0 < Y) (T1 : 1 ≤ T) (r1 : 4 * k * U ≤ Y) (a : z ≤ U * (c + h + 1))
    (b : c + (l + t + d) ≤ 2 * z / Y + T * (l + d) + t + 2 * c + X → h ≤ k * (2 * z / Y + T * (l + d) + t + 2 * c + X)) :
    h ≤ (1 + 2 * k * (T + 2 + X)) * (c + (l + t + d)) := by
  replace b := b (by
    have : 0 ≤ 2 * z / Y := by positivity
    linarith [le_mul_of_one_le_left (show 0 ≤ l + d by linarith) T1])
  have c1 : k * (2 * z / Y) ≤ (c + h + 1) / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ pol_105 two_pos]
    linarith [mul_le_mul_of_nonneg_left a com_109, mul_le_mul_of_nonneg_left r1 (show 0 ≤ c + h + 1 by linarith)]
  have c2 : T * (l + d) + t + 2 * c + X ≤ (T + 2 + X) * (c + (l + t + d)) := by
    linarith [mul_nonneg (zero_le_one.trans T1) (add_nonneg transpose_mul_form_eq_form_mul p2),
      mul_le_mul_of_nonneg_left (show 1 ≤ c + (l + t + d) by linarith) x0]
  linarith [mul_le_mul_of_nonneg_left c2 com_109]

theorem exists_uniform_homogeneous_map_bound (finite_type_of_open_fiber_point : H.absolute_value_growth_function_condition (exists_ring_maps_with_nilpotent_images 20)) (hW : DifferentialHeightData k reduction_of_canonical_height_hypotheses t) {finset_spec : Type} [Fintype finset_spec] (e : finset_spec → ν) {P n K : ℕ} (hP : ContainsSpecialLinear_1 P)
    (m : Fintype.card (γ ⊕ ν) ≤ n) (prime_measure_cutoff : n ≤ P) (inj : ∀ v ∈ bounded_evaluation_submodule P (Sum.elim κ x), v ∘ Sum.map id e = 0 → v = 0)
    (h : ∀ X Y (B : ℝ), P ≤ X → RationalBoxApproximation X Y (Sum.elim κ x) → submodule_valuation_approximation_condition (bounded_evaluation_span (exists_ring_maps_with_nilpotent_images 4 X) κ x) x reduction_of_canonical_height_hypotheses B →
      ht κ + (field_height_constant k + t + Module.finrank ℚ k) ≤ B → ht (x ∘ e) ≤ exists_ring_maps_with_nilpotent_images K X * B) :
    ht (x ∘ e) ≤ exists_ring_maps_with_nilpotent_images ((K + 99) * (2 ^ n + 1)) P * (ht κ + (field_height_constant k + t + Module.finrank ℚ k)) := by
  obtain ⟨X, h1, h2, s⟩ := optional_place_transition (Sum.elim κ x) (K + 26) hP (m.trans prime_measure_cutoff)
  obtain ⟨p1, p2, -⟩ := height_constant_parameter_rank_nonneg k hW
  have projection_eq_of_bracket_eq_zero : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have a := s.ht (Sum.map id e) fun v wed_100 => inj v (finite_submodule_antitone (h1.trans (PolynomialMatrix_4.term_le_fibre_bound _ _)) wed_100)
  rw [Sum.elim_comp_map, height_sum_elim_1 (κ ∘ id), Function.comp_id] at a
  have n1 := (Nat.cast_le (α := ℝ)).2 (sum_height_le (K := K) s.exi_138)
  have power_growth_estimate_of_le_pow := (Nat.cast_le (α := ℝ)).2 (dyadic_degree_bounds s.exi_138 h2 m)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at n1 power_growth_estimate_of_le_pow
  exact (auxiliary_height_estimate p1 p2 projection_eq_of_bracket_eq_zero (exc_101 κ) (exc_101 _) (exc_101 _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (s.exi_138.exists_ring_maps_with_nilpotent_images _))) (Nat.one_le_cast.2 (le_trans (by norm_num)
      ((s.exi_138.exists_ring_maps_with_nilpotent_images _).exists_ring_maps_with_nilpotent_images 20))) n1 a (h X _ _ h1 s (exists_fraction_of_adjoin_eq finite_type_of_open_fiber_point s hW))).trans (mul_le_mul_of_nonneg_right power_growth_estimate_of_le_pow (by linarith [exc_101 κ]))

end differentiable_function_integral_estimate.rational_matrix_bound
