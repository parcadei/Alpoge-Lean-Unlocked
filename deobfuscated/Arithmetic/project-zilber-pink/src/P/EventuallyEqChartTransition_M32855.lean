import P.ScaleEstimateOfBounds_M13877
import P.EventuallyNormSubFderivLeSecondVariabl_M13857

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.U
open Matrix Complex SiegelGeometry.scalar_extension_condition_1 SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open MvPolynomial (aeval eval monomial)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open SiegelGeometry.weighted_degree_sequence_condition (eval_valuation_subring_compatibility preserves_tagged_data exi_101)
open scoped IntermediateField
open NumberField finite_scale_index.H.ValuedFieldIntegration Classical
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {ζ : ℂ} {m m₀ : ℕ}

theorem mat_110 {n d A P : ℕ} {η : ℝ} (eta_pos : 0 ≤ η) (BinaryPolynomial_1 : 2 ≤ P) (h : A = 2 * P * (n * d) + 1) :
    n * ((d : ℝ) * (η + 1) / A) ≤ (η / P + 1) / 2 := by
  have scaled_corrections_mem_valuation_subring : (2 : ℝ) ≤ P := by exact_mod_cast BinaryPolynomial_1
  have e : η / P * P = η := div_mul_cancel₀ _ (by linarith)
  have a := div_nonneg eta_pos P.cast_nonneg
  have b := mul_nonneg (n.cast_nonneg (α := ℝ)) d.cast_nonneg
  rw [← mul_div_assoc, div_le_iff₀ (by rw [h]; positivity), h]
  push_cast
  generalize η / P = q at e a
  subst e
  nlinarith [mul_nonneg b (show (0 : ℝ) ≤ P - 1 by linarith)]
def eventually_eq_chart_transition (n d P : ℕ) : ℕ := 2 * P * (n * d) + 1
section
variable (loc : tagged_matrix_uniform_bound) (hB : SiegelGeometry.weighted_degree_sequence_condition.eventual_linear_change_height_criterion) (hH : SiegelGeometry.weighted_degree_sequence_condition.theta_field_condition) (z : complex_valuation_condition C ζ) (operator_relations_of_anticommutation : graded_family_valuation_condition C) (G : ConvexEquivariantParametrization (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (is_compatible_lie_extension : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ mem_valuation_subring_of_over G.x) (exists_subst_hom_preserving_constant : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ p₀))
  (E : ExtendedLieSubalgebraData (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m)
include loc hB hH z operator_relations_of_anticommutation is_compatible_lie_extension e0 hΨ exists_subst_hom_preserving_constant x0 n₀ hj E
theorem two_le_parameter (tow : ∀ a, ∃ t : Fin G.n → G.K, weighted_tuple_condition Ψ N e a t) : ∃ c : ℕ, ∀ y (k : Equ_100) η U N₀ v (P : ℕ) (s : Finset ℕ) (pt : divisor_section_space_1 G.x →+* ℂ),
    C.GeneratedFunctionAlgebra k y → C.arithmetic_point_condition k y η → root_coordinate_condition D U y → D.HomogeneousMetricData U N₀ v → 2 ≤ P → Module.finrank ℚ k ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ p ∈ s, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (∀ c, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) < 1) →
    LatticeSpanningWitness (SubspaceDivisorData C ζ m₀ m c (P ^ c) η y v) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  choose cl nonvanishing_on_closed_ball_of_frequently using exists_uniform_valuation_constant_1 (m₀ := m₀) loc hB hH z operator_relations_of_anticommutation G is_compatible_lie_extension e0 hΨ exists_subst_hom_preserving_constant x0 n₀ hj E
  obtain ⟨a, a0, ho, -, exists_bounded_conjugate_fields⟩ := zeta z.1
  obtain ⟨F, hF⟩ : ∃ F : Finset G.K, ∀ b, b ∈ F ↔ b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ :=
    ⟨insert 0 Ψ ∪ Finset.univ.image G.ξ, fun b => by rw [Finset.mem_union]; simp⟩
  have definable_of_reindexed_polynomials : ∀ i, G.x i ∈ divisor_section_space_1 G.ξ := fun i => by
    obtain ⟨f, h⟩ := G.cont_diff_and_polynomial_of_linear_generators i
    have := mul_mem (rat_cast_mem G.ξ (G.M : ℚ)⁻¹) (h ▸ aeval_mem_of_integral_coeffs (divisor_section_space_1 G.ξ) (coordinate_mem_generated _) f : (G.M : G.K) * G.x i ∈ divisor_section_space_1 G.ξ)
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 G.pos.ne')] at this
  have section_coordinate_condition : ∀ b : F, b.1 ∈ divisor_section_space_1 G.x ∧ b.1 ∈ divisor_section_space_1 G.ξ := fun b => ((hF _).1 b.2).elim (fun h => ⟨mem_field_of_mem_valuation_set (hΨ _ h), generated_ring_le_section_space definable_of_reindexed_polynomials (hΨ _ h)⟩)
    fun ⟨o, h⟩ => h ▸ ⟨G.matrix_relation_of_mem o, coordinate_mem_generated _ o⟩
  obtain ⟨M, M0, hM⟩ := exists_common_integral_multiplier_1 (ι := F) Finset.univ (mem_valuation_subring_of_over G.ξ) fun b => exists_nat_mul_mem_generated_ring (section_coordinate_condition b).2
  obtain ⟨q, Y, hq, definable_coordinate_bounds⟩ := exists_common_annihilating_polynomial fun b : F => hM b (Finset.mem_univ b)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, ∀ t, (∀ i, t i ∈ Ψ) → cl t ≤ c₁ :=
    ⟨(Fintype.piFinset fun _ => Ψ).sup cl, fun t h => Finset.le_sup (Fintype.mem_piFinset.2 h)⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (Y + 1) * (a + 1) + M := ⟨_, rfl⟩
  have pd := (SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.analytic_at_matrix_of.mul (.const a)).mul (.const (Y ^ Fintype.card F))
  have function_subring_on : ∀ {n d}, SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100 n → SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100 d → SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100 fun P => eventually_eq_chart_transition (n P) (d P) P := fun n d =>
    (((SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.const 2).mul .analytic_at_matrix_of).mul (n.mul d)).add (.const 1)
  have is_term_of_coordinate_selection := function_subring_on (.const Ψ.card) (pd.mul (.const g))
  have pr := SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.const (C.r 3 + 1)
  obtain ⟨c, hc⟩ := (((((SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.const m).mul ((pr.mul (is_term_of_coordinate_selection.add (.const 1))).mul ((pd.mul is_term_of_coordinate_selection).mul (.const g)))).add (pd.mul is_term_of_coordinate_selection)).add
    (pr.mul is_term_of_coordinate_selection)).add (function_subring_on (is_term_of_coordinate_selection.pow Ψ.card) ((pd.mul is_term_of_coordinate_selection).mul (.const g)))).add ((is_term_of_coordinate_selection.pow Ψ.card).add (.const (c₁ + (M * G.M + 1))))
  refine ⟨c + c₁, fun y k η U N₀ v P s pt combine_arithmetic_bounds hs eventually_det_norm_controls_sum hpr BinaryPolynomial_1 hk n0 hp h0 hQ => ?_⟩
  replace hc := (hc P BinaryPolynomial_1).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c₁))
  beta_reduce at hc
  generalize P ^ (c + c₁) = B at hc ⊢
  have := combine_arithmetic_bounds.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  have eta_pos := hs.1
  have valuation_intertwining_error_le : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  replace definable_coordinate_bounds : ∀ b : F, q.eval₂ (eval_int_mv_polynomial fun o : Option _ => o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y)) (M * val pt b) = 0 := fun b => by
    have := PolynomialValuations.eval_residue_eq_zero pt G.matrix_relation_of_mem (mul_mem (natCast_mem _ M) (section_coordinate_condition b).1) (definable_coordinate_bounds b)
    rwa [funext hp, residue_congr_mul pt (natCast_mem _ M) (section_coordinate_condition b).1, val_nat_cast] at this
  obtain ⟨k₀, _, l₀, rational_box_approximation_of_definable_1, r₀⟩ := exists_bounded_conjugate_fields k
  obtain ⟨k₁, _, l₁, mk, r₁⟩ := exists_equivariant_coordinate_extension k₀ hq.1 (Option.forall.2 ⟨rational_box_approximation_of_definable_1, fun c => l₀ (combine_arithmetic_bounds.2.2.2 c c₀)⟩) definable_coordinate_bounds
  replace r₁ := r₁.trans (Nat.mul_le_mul (r₀.trans (Nat.mul_le_mul_right a hk)) (Nat.pow_le_pow_left hq.2.1 _))
  generalize P * a * Y ^ Fintype.card F = d at hc r₁
  obtain ⟨t, integer_matrix_certificate_spec, t0, t1, t2⟩ := submodule_polynomial_base_change hs n0
  have hb : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k₁ ∧ ∀ (k' : Equ_100) [NumberField k'], k₁ ≤ k' → ∀ x : k',
      x = val pt b → Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1)) := fun b h => by
    have i := mul_mem (inv_mem (natCast_mem k₁ M)) (mk ⟨b, (hF b).2 h⟩)
    rw [inv_mul_cancel_left₀ valuation_intertwining_error_le] at i
    have l := le_add_of_nonneg_right (a := η) a.cast_nonneg
    obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := scaled_root_bound hq (eta_pos.trans l) t0 (definable_coordinate_bounds ⟨b, (hF b).2 h⟩) (t1.mono l) (Option.forall.2 ⟨t1.mul ho, fun c => (t2 c).mono l⟩)
    have triple_sub_one_mul_eq_zero : analytic_image_condition M M := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := M), fun σ => by
      rw [map_natCast, Complex.norm_natCast]; linarith [Real.add_one_le_exp M]⟩
    have u4 : ((Y + 1 : ℕ) : ℝ) * (η + a + 1) + M ≤ g * (η + 1) := by
      rw [hg]; push_cast
      nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ Y + 1 by positivity) a.cast_nonneg) eta_pos, mul_nonneg M.cast_nonneg eta_pos]
    exact ⟨i, fun k' _ le x e => log_height_le_finrank_mul_2 x (mul_mem (pow_mem (le (l₁ (l₀ integer_matrix_certificate_spec))) Y) (natCast_mem k' M)) (mul_ne_zero (pow_ne_zero Y t0) valuation_intertwining_error_le)
      ((u1.mul triple_sub_one_mul_eq_zero).mono u4) (by rw [e, mul_assoc]; exact mem_subfield_of_algebraic_sequence.mono ((le_add_of_nonneg_right M.cast_nonneg).trans u4))⟩
  obtain ⟨f, hf⟩ : ∃ f : Ψ → k₁, ∀ ψ, (f ψ : ℂ) = val pt ψ := ⟨fun ψ => ⟨_, (hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).1⟩, fun _ => rfl⟩
  have pair_eq_code_of_equality : ∀ ψ, f ψ ≠ 0 := fun ψ e => h0 ψ ψ.2 ((hf ψ).symm.trans (congrArg Subtype.val e))
  have evr_100 := mat_110 (n := Ψ.card) (d := d * g) eta_pos BinaryPolynomial_1 (A := eventually_eq_chart_transition _ _ P) rfl
  have exists_preimage_of_mem_degree_zero : 0 < eventually_eq_chart_transition Ψ.card (d * g) P := Nat.succ_pos _
  generalize eventually_eq_chart_transition Ψ.card (d * g) P = A at hc evr_100 exists_preimage_of_mem_degree_zero
  have blm_100 := mat_110 (n := A ^ Ψ.card) (d := d * A * g) eta_pos BinaryPolynomial_1 (A := eventually_eq_chart_transition _ _ P) rfl
  have A1 : 0 < eventually_eq_chart_transition (A ^ Ψ.card) (d * A * g) P := Nat.succ_pos _
  generalize eventually_eq_chart_transition (A ^ Ψ.card) (d * A * g) P = A' at hc blm_100 A1
  let ex : (Ψ → Fin A) → G.K → ℕ := fun a ψ => if h : ψ ∈ Ψ then a ⟨ψ, h⟩ else 0
  refine (LatticeSpanningWitness.lattice_spanning_witness_of_partition (· ∣ M * G.M) (M * G.M).cast_nonneg (by positivity)
    (fun s h => sum_log_prime_divisors_le (Nat.mul_pos M0 G.pos) s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s₁ _ h₁ =>
    LatticeSpanningWitness.lattice_spanning_witness_of_partition (fun p => ∃ ψ, has_prime_valuation_power_bound k₁ (f ψ) A p) (b := (η / P + 1) / 2) (b' := (η / P + 1) / 2) (n := B) (by positivity) (by positivity)
      (fun s h => (exists_ring_model_of_galois_rat_func (fun ψ => has_prime_valuation_power_bound k₁ (f ψ) A) (fun _ => (d * g : ℕ) * (η + 1) / A) s (fun p b => (h p b).2) fun ψ => scale_estimate_of_bounds hB exists_preimage_of_mem_degree_zero
        (((hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).2 k₁ le_rfl _ (hf ψ)).trans (by rw [Nat.cast_mul, mul_assoc]; gcongr))
        (pair_eq_code_of_equality ψ)).trans (by simpa using evr_100)) fun s₂ _ h₂ => (LatticeSpanningWitness.lattice_spanning_card_mul (ι := Ψ → Fin A) (n := 1) (b := (d * A * g : ℕ) * (η + 1) / A' + 0)
      (fun a => weighted_value_condition (C.𝒯 3) (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y) G.M Ψ (val pt) (ex a)) (by positivity) (fun p b => ?_) fun a s ne h => ?_).mono
      (fun _ => id) (by simpa using (by omega : A ^ Ψ.card ≤ B)) (by simpa using blm_100)).mono (fun _ => id) le_rfl ?_
  · obtain ⟨b, nb⟩ := h₂ p b
    obtain ⟨b, nd⟩ := h₁ p b
    obtain ⟨pp, O, vp, mem, reduction_of_canonical_height_hypotheses⟩ := hQ p b
    have wp := (valuation_comap_lt_one_iff_map_lt_one (algebraMap k₁ ℂ) O (p : k₁)).2 (by simpa using vp)
    obtain ⟨π, -, h_loc_14093, homogeneous_relation_matrix, sum_109⟩ := eventually_norm_sub_fderiv_le_second_variable _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
    choose j hj using fun ψ => sum_109 (f ψ) (by
      have := (O.valuation_le_one_iff _).2 (mem_valuation_intersection_iff.1 (mem_iff_is_integral.2 ⟨q, hq.1, definable_coordinate_bounds ⟨ψ, (hF _).2 (.inl (Finset.mem_insert_of_mem ψ.2))⟩⟩) O
        (Option.forall.2 ⟨SiegelGeometry.ArithmeticMatrixTheory.is_integral_div_pow_of_chart O z.1, mem⟩))
      rwa [map_mul, valuation_nat_cast_eq_one_of_not_dvd O vp pp fun h => nd (h.mul_right _), one_mul, O.valuation_le_one_iff, ← hf] at this) (pair_eq_code_of_equality ψ)
    refine ⟨fun ψ => ⟨j ψ, not_le.1 fun c => nb ⟨ψ, pair_eq_code_of_equality ψ, pp, _, π, wp, h_loc_14093, (hj ψ).trans_le (pow_le_pow_right_of_le_one' h_loc_14093.le c)⟩⟩,
      pp, O, π, vp, valuation_nat_cast_eq_one_of_not_dvd O vp pp fun h => nd (h.mul_left _), (valuation_comap_lt_one_iff_map_lt_one _ O π).1 h_loc_14093, mem, fun T h => (residue_finrank_bound_of_degree _ O
        ⟨_, prod_mem fun c _ => l₁ (l₀ (combine_arithmetic_bounds.2.2.2 c c₀))⟩ π).1 (homogeneous_relation_matrix _ ((valuation_comap_lt_one_iff_map_lt_one _ O _).2 (reduction_of_canonical_height_hypotheses T h))), fun ψ h => ?_⟩
    have := hj ⟨ψ, h⟩
    rw [← map_pow, SiegelGeometry.ArithmeticMatrixTheory.comap_valuation_eq_iff, map_pow, map_pow] at this
    simp only [ex, dif_pos h]
    exact (congrArg _ (hf ⟨ψ, h⟩).symm).trans this
  · obtain ⟨t, exists_ring_maps_with_nilpotent_images⟩ := tow (ex a)
    have := hc₁ t exists_ring_maps_with_nilpotent_images.2.1
    exact (nonvanishing_on_closed_ball_of_frequently t _ exists_ring_maps_with_nilpotent_images y k₁ η U N₀ v s pt g _ A A' B combine_arithmetic_bounds.1 eta_pos eventually_det_norm_controls_sum hpr n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb (Nat.mul_le_mul_right A r₁) A1 (by omega) ne h).mono (fun _ h => h.mono eta_pos le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end

end finite_scale_index.H.U
