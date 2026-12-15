import P.AdditionFormulaDerivatives_M36306
import P.EventuallyEqChartTransition_M32855

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.U
open Matrix Complex SiegelGeometry.scalar_extension_condition_1 SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open MvPolynomial (aeval eval monomial)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open SiegelGeometry.weighted_degree_sequence_condition (eval_valuation_subring_compatibility preserves_tagged_data exi_101)
open scoped IntermediateField
open NumberField finite_scale_index.H.ValuedFieldIntegration Classical
open PolynomialMethods.analytic_descent_1 (WeightedIrreducibilityBounds PadicComplexValuation level_complexity_condition map_bilinear_expression assemble_block_matrix weighted_irreducibility_at_coordinate weighted_irreducibility_zero exists_bounded_common_annihilator le_expanded_bound_of_level_le iterate_bound_add)
open PolynomialMatrix_4 (le_expansion exp_iterate_add bound_mono_right exp_bound_mono)
attribute [local irreducible] PolynomialMatrix_4.E
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {ζ : ℂ} {m m₀ : ℕ}

section
variable (loc : PolynomialMethods.analytic_descent_1.signed_level_compact_cover_criterion) (hB : SiegelGeometry.weighted_degree_sequence_condition.eventual_linear_change_height_criterion) (hH : SiegelGeometry.weighted_degree_sequence_condition.theta_field_condition) (z : complex_valuation_condition C ζ) (operator_relations_of_anticommutation : graded_family_valuation_condition C) (G : ConvexEquivariantParametrization (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (is_compatible_lie_extension : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ mem_valuation_subring_of_over G.x) (exists_subst_hom_preserving_constant : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ p₀))
  (E : ExtendedLieSubalgebraData (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m) {X : ℕ} (hX : PolynomialMatrix_4.ContainsSpecialLinear_1 X)
  (sz : C.r 3 + m₀ + G.n + N + e + G.M + Ψ.card < X) (fr : level_complexity_condition C ζ m₀ X)
include loc hB hH z operator_relations_of_anticommutation is_compatible_lie_extension e0 hΨ exists_subst_hom_preserving_constant x0 n₀ hj E hX sz fr
theorem divisor_section_valuation_bound {c : ℕ} (aeval_tower_eq_eval_map : c = PolynomialMatrix_4.E 9 X) (t : Fin G.n → G.K) (cont_diff_at_smul_fderiv_apply : ∀ ψ ∈ Ψ, WeightedIrreducibilityBounds t (N * ψ) X) : ∀ a, weighted_tuple_condition Ψ N e a t → ∀ y (k : Equ_100) [NumberField k] (η : ℝ) U N₀ v (s : Finset ℕ)
    (pt : divisor_section_space_1 G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → root_coordinate_condition D U y → D.HomogeneousMetricData U N₀ v → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : Equ_100) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1))) → Module.finrank ℚ k * A ≤ d → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * (d * g)) + d + (C.r 3 + 1) * A + A' + c ≤ B → s.Nonempty →
    (∀ p ∈ s, weighted_value_condition (C.𝒯 3) (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → LatticeSpanningWitness (SubspaceDivisorData C ζ m₀ m c B η y v) 1 ((d * g : ℕ) * (η + 1) / A' + 0) s := by
  intro a tow y k _ η U N₀ v s pt g d A A' B hy eta_pos eventually_det_norm_controls_sum hpr n0 hp h0 hb hd exists_preimage_of_mem_degree_zero hc ⟨p₁, h₁⟩ hQ
  have hL := loc D C ζ z m₀ G.n N e G.M X G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 operator_relations_of_anticommutation is_compatible_lie_extension e0 G.pos n₀
    (tow.1.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) (fun o => ⟨exists_subst_hom_preserving_constant o, by rw [map_mul, map_natCast, hj]⟩)
    hX sz fr cont_diff_at_smul_fderiv_apply
  rw [← aeval_tower_eq_eval_map] at hL
  clear aeval_tower_eq_eval_map sz
  rw [add_mul _ 1 A, one_mul] at hc
  choose! pp O π vp h_loc_22997 h_loc_14093 mem reduction_of_canonical_height_hypotheses ord using hQ
  have vb : ∀ o, val pt (G.M * G.ξ o) = G.M * o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y) := fun o => by
    rw [residue_congr_mul pt (natCast_mem _ _) (G.matrix_relation_of_mem o), val_nat_cast, hp]
  obtain ⟨T, hT, adjoint_relation_of_local_coordinates⟩ := (C.base 3 three_pos dvd_rfl).1.model.exists_bounded_eliminant_of_invariant_family y hy
  replace adjoint_relation_of_local_coordinates : ∀ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c ≠ 0 := fun c h => div_ne_zero (Finset.prod_ne_zero_iff.1 adjoint_relation_of_local_coordinates c h) n0
  have h_mem_1321 : ∀ c ∈ T, G.M * G.ξ (some c) ∈ Ψ := fun c h => (Finset.mem_insert.1 (exists_subst_hom_preserving_constant _)).resolve_left fun q =>
    mul_ne_zero (Nat.cast_ne_zero.2 G.pos.ne') (adjoint_relation_of_local_coordinates c h) ((vb (some c)).symm.trans (by rw [q, place_val_zero]))
  obtain ⟨S, S1, ⟨ψ₁, q₁, a₁⟩, paired_coordinate_locus_1⟩ : ∃ S ≤ C.r 3 * A, (∃ ψ ∈ Ψ, a ψ ≠ 0) ∧
      ∀ p ∈ s, (O p).valuation (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) = (O p).valuation (π p) ^ S := by
    have k : ∀ p ∈ s, (O p).valuation (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) = (O p).valuation (π p) ^ ∑ c ∈ T, a (G.M * G.ξ (some c)) :=
      fun p h => by
      rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun c b => by rw [← ord p h _ (h_mem_1321 c b), vb, map_mul, h_loc_22997 p h, one_mul]; rfl
    obtain ⟨c, b, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun q => ((reduction_of_canonical_height_hypotheses p₁ h₁ T hT).trans_lt (h_loc_14093 p₁ h₁)).ne
      ((k p₁ h₁).trans ((congrArg _ q).trans (pow_zero _)))
    exact ⟨_, (Finset.sum_le_card_nsmul _ _ _ fun c b => (h0 _ (h_mem_1321 c b)).2.le).trans
      (Nat.mul_le_mul_right _ (T.card_le_univ.trans_eq (Fintype.card_fin _))), ⟨_, h_mem_1321 c b, q⟩, k⟩
  have i₁ := fun {ψ} (h : ψ ∈ Ψ) => Finset.mem_insert_of_mem (b := 0) h
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (val pt ψ₁) (Nat.pos_of_ne_zero a₁)
  obtain ⟨k', _, le, exists_nonarchimedean_approximation, rk⟩ := exists_equivariant_coordinate_extension k (Polynomial.monic_X_pow_sub_C (MvPolynomial.X ()) a₁) (u := fun _ => val pt ψ₁)
    (fun _ => (hb _ (.inl (i₁ q₁))).1) (a := fun _ : Unit => w) fun _ => by simp [eval_int_mv_polynomial, hw]
  rw [Polynomial.natDegree_X_pow_sub_C, Fintype.card_unit, pow_one] at rk
  replace rk := (rk.trans (Nat.mul_le_mul_left _ (h0 _ q₁).2.le)).trans hd
  lift w to k' using exists_nonarchimedean_approximation ()
  have wei_121 : w ≠ 0 := by rintro rfl; exact (h0 _ q₁).1 (hw.symm.trans (zero_pow a₁))
  have valuation_le_pow_of_mem_pow : ∀ p ∈ s, (O p).valuation (π p) = (O p).valuation w := fun p h =>
    (pow_left_inj₀ zero_le zero_le a₁).1 (by rw [← ord p h _ q₁, ← hw, map_pow])
  obtain ⟨f, hf⟩ : ∃ f : G.K → k', ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → (f b : ℂ) = val pt b :=
    ⟨fun b => if h : _ then ⟨_, le (hb b h).1⟩ else 0, fun b h => by simp only [dif_pos h]⟩
  have h_loc_20147 : ∀ o, (f (G.ξ o) : ℂ) = o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y) := fun o => (hf _ (.inr ⟨o, rfl⟩)).trans (hp o)
  have rational_box_approximation_of_coordinates : ∀ T : Finset _, ((∏ c ∈ T, f (G.ξ (some c)) : k') : ℂ) = ∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c := fun T => by simp [h_loc_20147]
  obtain ⟨H, scaled_pairing_coeff_square_bound⟩ : ∃ H : ℝ, H = (d * g : ℕ) * (η + 1) := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [scaled_pairing_coeff_square_bound]; positivity
  have hh : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → Height.logHeight₁ (f b) ≤ H := fun b h =>
    ((hb b h).2 k' le _ (hf b h)).trans (by rw [scaled_pairing_coeff_square_bound, Nat.cast_mul, mul_assoc]; gcongr)
  have hz : Height.logHeight₁ w ≤ H := by
    have := hh _ (.inl (i₁ q₁))
    rw [show f ψ₁ = w ^ a ψ₁ from Subtype.ext ((hf _ (.inl (i₁ q₁))).trans hw.symm), Height.logHeight₁_pow] at this
    exact (le_mul_of_one_le_left (Height.zero_le_logHeight₁ _) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero a₁))).trans this
  have h_lt_49 : ∀ {i j : ℕ}, i ≤ j → Height.logHeight₁ (w ^ i) ≤ j * H := fun h => by
    rw [Height.logHeight₁_pow]; exact mul_le_mul (Nat.cast_le.2 h) hz (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hP := log_height_prod_le_1 (fun c => hh _ (.inr ⟨some c, rfl⟩)) H0
  refine LatticeSpanningWitness.lattice_spanning_witness_of_partition (has_prime_valuation_power_bound k' w A') (by positivity) le_rfl (fun s h => scale_estimate_of_bounds hB exists_preimage_of_mem_degree_zero (scaled_pairing_coeff_square_bound ▸ hz) wei_121 s fun p b => (h p b).2) fun s' _ h => .tendsto_of_flat_valuation_transfer ?_
  obtain ⟨y', yz, h_arg_13198, h_arg_12210, pair_condition_1, -, h_arg_11629, h_arg_3074, szp_100⟩ := exists_embedding_tensor_retraction E c₀ false w (f (G.ξ none)) (fun _ => w ^ S / ∏ c ∈ T, f (G.ξ (some c)))
    (fun _ c => f (G.ξ (some c))) (fun _ => 0) (fun T => if T ∈ C.𝒯 3 then (∏ c ∈ T, f (G.ξ (some c))) / w else 0)
    (Sum.elim (fun ψ => f ψ.1) fun i => f (t i) / w ^ a (t i))
  have hat : EtaleSolution (combined_coordinate E c₀ false) ζ (fun _ => y) fun i => y' i := ⟨by simp only [h_arg_13198, h_loc_20147]; rfl, fun j => ⟨hy, n0, fun c => by
    simp only [pair_condition_1, h_loc_20147]; rfl⟩⟩
  obtain ⟨σ, distinguished_filtration⟩ : ∃ σ : G.K → Fin m, ∀ ψ ∈ insert 0 Ψ, y' (σ ψ) = f ψ :=
    ⟨fun ψ => if h : _ then E (.inr (.inr (.inr (.inr (.inr (.inl ⟨ψ, h⟩)))))) else E (.inl true), fun ψ h => by simp only [dif_pos h, h_arg_3074]; rfl⟩
  have r1 := mul_nonneg (C.r 3).cast_nonneg H0
  have r2 := mul_nonneg A.cast_nonneg H0
  have add_le_mul_add_div := mul_nonneg (C.r 3 * A).cast_nonneg H0
  refine ⟨combined_coordinate E c₀ false, fun _ => y, k', ‹_›, y', fun p => (O p).comap (algebraMap k' ℂ), rfl, hat, by rwa [yz], by omega,
    (log_height_cons_one_le hH (szp_100 (Height.logHeight₁ · ≤ (C.r 3 * A : ℕ) * H + C.r 3 * H + A * H + H) (by rw [Height.logHeight₁_zero]; linarith)
      (by linarith) (by linarith [hh _ (.inr ⟨none, rfl⟩)]) (fun _ => (log_height_div_le_1 _ _).trans (by linarith [h_lt_49 S1, hP T]))
      (fun _ c => by linarith [hh _ (.inr ⟨some c, rfl⟩)]) (fun _ => by rw [Height.logHeight₁_zero]; linarith) (fun T => by
        split_ifs
        exacts [(log_height_div_le_1 _ _).trans (by linarith [hP T]), by rw [Height.logHeight₁_zero]; linarith]) (Sum.forall.2
      ⟨fun ψ => (hh _ (.inl ψ.2)).trans (by linarith), fun i => (log_height_div_le_1 _ _).trans (by
        linarith [hh _ (.inl (i₁ (tow.2.1 i))), h_lt_49 (h0 _ (tow.2.1 i)).2.le])⟩))).trans ?_, fun P analytic_derivative_condition_6 => ⟨⟨⟨T, hT, S, by omega,
      nofun, fun j => ?_⟩, nofun, fun _ T h => by simp only [pair_condition_1, yz, h_arg_11629, if_pos h, mul_div_cancel₀ _ wei_121]⟩,
    hL a m _ σ (fun i => E (.inr (.inr (.inr (.inr (.inr (.inr i))))))) _ k' y' U N₀ P v s' _ tow rfl nofun hat (by omega) (by rwa [yz])
      eventually_det_norm_controls_sum hpr (fun F q => (algebraMap k' ℂ).injective ?_) (fun o => Subtype.ext ?_)
      (fun i => by rw [distinguished_filtration _ (i₁ (tow.2.1 i)), yz, h_arg_3074, Sum.elim_inr, mul_div_cancel₀ _ (pow_ne_zero _ wei_121)]) fun p b => ?_⟩⟩
  · have : ((m * ((C.r 3 + 1) * (A + 1) * (d * g)) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right this (by positivity))
    rw [scaled_pairing_coeff_square_bound]; push_cast; ring
  · simp only [h_arg_12210, pair_condition_1, yz]
    exact div_mul_cancel₀ _ fun q => Finset.prod_ne_zero_iff.2 adjoint_relation_of_local_coordinates ((rational_box_approximation_of_coordinates T).symm.trans (congrArg Subtype.val q))
  · have := place_aeval pt (fun ψ : ↥(insert 0 Ψ) => mem_field_of_mem_valuation_set (hΨ _ ψ.2)) F
    rw [q, place_val_zero] at this
    rw [map_zero, this]
    exact (MvPolynomial.comp_aeval_apply _ (algebraMap k' ℂ).toIntAlgHom F).trans
      (congrArg (aeval · F) (funext fun ψ => (congrArg Subtype.val (distinguished_filtration _ ψ.2)).trans (hf _ (.inl ψ.2))))
  · rw [distinguished_filtration _ (exists_subst_hom_preserving_constant o), hf _ (.inl (exists_subst_hom_preserving_constant o)), vb]
    cases o <;> simp [h_arg_13198, pair_condition_1, h_loc_20147]
  obtain ⟨b, nb⟩ := h p b
  have wp := (valuation_comap_lt_one_iff_map_lt_one (algebraMap k' ℂ) (O p) (p : k')).2 (by simpa using vp p b)
  have tez_100 := (valuation_le_pow_of_mem_pow p b).ge.trans_lt (h_loc_14093 p b)
  have complex_differentiable_iff_antilinear_zero : ∀ ψ ∈ Ψ, (O p).valuation (f ψ) = (O p).valuation w ^ a ψ := fun ψ q => by rw [hf _ (.inl (i₁ q)), ord p b _ q, valuation_le_pow_of_mem_pow p b]
  obtain ⟨ϖ, -, h_arg_9419, homogeneous_relation_matrix, sum_109⟩ := eventually_norm_sub_fderiv_le_second_variable _ (Nat.cast_ne_zero.2 (pp p b).ne_zero) wp
  obtain ⟨i, hi⟩ := sum_109 w (((O p).valuation_le_one_iff _).1 tez_100.le) wei_121
  refine ⟨pp p b, wp, szp_100 (fun x => (x : ℂ) ∈ O p) (zero_mem _) (((O p).valuation_le_one_iff _).1 tez_100.le)
    (h_loc_20147 none ▸ SiegelGeometry.ArithmeticMatrixTheory.is_integral_div_pow_of_chart _ z.1) (fun _ => ?_) (fun _ c => h_loc_20147 (some c) ▸ mem p b c) (fun _ => zero_mem _) (fun T => ?_)
    (Sum.forall.2 ⟨fun ψ => ?_, fun i => ?_⟩), fun ψ q => ⟨by have := (h0 ψ q).2; omega, by
      rw [distinguished_filtration _ (i₁ q), yz, ← map_pow, SiegelGeometry.ArithmeticMatrixTheory.comap_valuation_eq_iff, map_pow, map_pow]; exact complex_differentiable_iff_antilinear_zero ψ q⟩, ϖ, i,
    Nat.pos_of_ne_zero fun q => ((valuation_comap_lt_one_iff_map_lt_one _ _ _).2 tez_100).ne (by rw [hi, q, pow_zero]), not_lt.1 fun q => nb ⟨wei_121, pp p b, _, ϖ, wp, h_arg_9419,
      hi.trans_le (pow_le_pow_right_of_le_one' h_arg_9419.le (by omega))⟩, h_arg_9419, homogeneous_relation_matrix, by rwa [yz]⟩ <;> rw [← ValuationSubring.valuation_le_one_iff]
  · rw [IntermediateField.coe_div, rational_box_approximation_of_coordinates, IntermediateField.coe_pow, map_div₀, map_pow, paired_coordinate_locus_1 p b, valuation_le_pow_of_mem_pow p b]
    exact div_le_one_of_le₀ le_rfl zero_le
  · split_ifs with q
    · rw [IntermediateField.coe_div, rational_box_approximation_of_coordinates, map_div₀]
      exact div_le_one_of_le₀ ((reduction_of_canonical_height_hypotheses p b T q).trans_eq (valuation_le_pow_of_mem_pow p b)) zero_le
    · simp
  · rcases Finset.mem_insert.1 ψ.2 with q | q
    · rw [Sum.elim_inl, hf _ (.inl ψ.2), q, place_val_zero, map_zero]; exact zero_le
    · exact (complex_differentiable_iff_antilinear_zero _ q).trans_le (pow_le_one' tez_100.le _)
  · rw [Sum.elim_inr, IntermediateField.coe_div, IntermediateField.coe_pow, map_div₀, map_pow, complex_differentiable_iff_antilinear_zero _ (tow.2.1 i)]
    exact div_le_one_of_le₀ le_rfl zero_le

theorem exists_bounded_irreducibility_constant (symplectic_comparison_of_auxiliary_bounds : PolynomialMethods.analytic_descent_1.bounded_degree_extension_containing_integral) (al : PolynomialMethods.is_dependent_over_set X ζ) (mem_span_variables_of_constant_coeff_zero : m ≤ X) (h_loc_15993 : ∀ ψ ∈ insert 0 Ψ, WeightedIrreducibilityBounds G.ξ ψ X)
    (tow : ∀ a, ∃ t : Fin G.n → G.K, weighted_tuple_condition Ψ N e a t ∧ ∀ ψ ∈ Ψ, WeightedIrreducibilityBounds t (N * ψ) X) : ∃ c ≤ PolynomialMatrix_4.E 12 X, ∀ y (k : Equ_100) η U N₀ v (P : ℕ) (s : Finset ℕ) (pt : divisor_section_space_1 G.x →+* ℂ),
    C.GeneratedFunctionAlgebra k y → C.arithmetic_point_condition k y η → root_coordinate_condition D U y → D.HomogeneousMetricData U N₀ v → 2 ≤ P → Module.finrank ℚ k ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ p ∈ s, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (∀ c, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) < 1) →
    LatticeSpanningWitness (SubspaceDivisorData C ζ m₀ m c (P ^ c) η y v) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  obtain ⟨c₁, e₁⟩ : ∃ c₁, c₁ = PolynomialMatrix_4.E 9 X := ⟨_, rfl⟩
  have nonvanishing_on_closed_ball_of_frequently := divisor_section_valuation_bound loc hB hH z operator_relations_of_anticommutation G is_compatible_lie_extension e0 hΨ exists_subst_hom_preserving_constant x0 n₀ hj E hX sz fr e₁
  obtain ⟨a, a1, a0, ho, -, exists_bounded_conjugate_fields⟩ := symplectic_comparison_of_auxiliary_bounds ζ X hX z.1 al
  have period_function_space := G.pos
  obtain ⟨F, cF, hF⟩ : ∃ F : Finset G.K, Fintype.card F ≤ X ∧ ∀ b, b ∈ F ↔ b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ :=
    ⟨insert 0 Ψ ∪ Finset.univ.image G.ξ, (Fintype.card_coe _).trans_le ((Finset.card_union_le _ _).trans ((add_le_add
      (Finset.card_insert_le _ _) Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega))),
      fun b => by rw [Finset.mem_union]; simp⟩
  have section_coordinate_condition : ∀ b : F, b.1 ∈ divisor_section_space_1 G.x ∧ WeightedIrreducibilityBounds G.ξ b.1 X := fun b => ((hF _).1 b.2).elim (fun h => ⟨mem_field_of_mem_valuation_set (hΨ _ h), h_loc_15993 _ h⟩)
    fun ⟨o, h⟩ => h ▸ ⟨G.matrix_relation_of_mem o, weighted_irreducibility_at_coordinate hX o⟩
  obtain ⟨M, M0, FreeGradedGenerators, hM⟩ : ∃ M : ℕ, 0 < M ∧ M ≤ 1 ∧ ∀ b : F, WeightedIrreducibilityBounds G.ξ (M * b.1) X :=
    ⟨1, one_pos, le_rfl, fun b => by rw [Nat.cast_one, one_mul]; exact (section_coordinate_condition b).2⟩
  obtain ⟨q, hq, definable_coordinate_bounds⟩ := exists_bounded_common_annihilator hX cF hM
  have AnalyticPolynomials_1 : PolynomialMatrix_4.E 1 X ≤ c₁ := e₁ ▸ exp_bound_mono (by omega) X
  generalize PolynomialMatrix_4.E 1 X = Y at hq AnalyticPolynomials_1
  obtain ⟨g, hg⟩ : ∃ g, g = (Y + 1) * (a + 1) + M := ⟨_, rfl⟩
  obtain ⟨c, total_degree_X_and_coeff_le_one, hc⟩ : ∃ c, c + c₁ ≤ PolynomialMatrix_4.E 12 X ∧ ∀ P, 2 ≤ P → (fun d => (fun A => m * ((C.r 3 + 1) * (A + 1) * (d * A * g)) + d * A +
      (C.r 3 + 1) * A + eventually_eq_chart_transition (A ^ Ψ.card) (d * A * g) P + (A ^ Ψ.card + (c₁ + (M * G.M + 1)))) (eventually_eq_chart_transition Ψ.card (d * g) P))
        (P * a * Y ^ Fintype.card F) ≤ P ^ c := by
    have exists_minor_with_bounded_coordinates_1 : X ≤ c₁ := e₁ ▸ le_expansion 9 X
    have h₁ := hX.mono exists_minor_with_bounded_coordinates_1
    replace a1 : a ≤ c₁ := a1.trans (e₁ ▸ exp_bound_mono (by omega) X)
    have tez_100 : Y ^ Fintype.card F ≤ PolynomialMatrix_4.E 1 c₁ := map_bilinear_expression h₁
    have twm_100 : g ≤ PolynomialMatrix_4.E 1 c₁ := by rw [hg]; exact map_bilinear_expression h₁
    have analytic_tensor_entry : c₁ + (M * G.M + 1) ≤ PolynomialMatrix_4.E 1 c₁ := map_bilinear_expression h₁
    have hW := h₁.E 1
    have invariant_period_coefficient := (le_expansion 1 c₁).trans (le_expansion 1 _)
    have h_le_6298 : PolynomialMatrix_4.E 1 (PolynomialMatrix_4.E 1 c₁) + c₁ ≤ PolynomialMatrix_4.E 12 X := le_trans (map_bilinear_expression (hW.E 1)) (by rw [e₁, exp_iterate_add, exp_iterate_add, exp_iterate_add])
    generalize PolynomialMatrix_4.E 1 c₁ = W at tez_100 twm_100 analytic_tensor_entry h_le_6298 hW
    have exists_configuration_pair := assemble_block_matrix hW
    have pd := ((PadicComplexValuation.analytic_at_matrix_of (X := W)).mul (.const a)).mul (.const (Y ^ Fintype.card F))
    have function_subring_on := fun {j j' n d} (n' : PadicComplexValuation j W n) (d' : PadicComplexValuation j' W d) => show PadicComplexValuation _ W (fun P => eventually_eq_chart_transition (n P) (d P) P) from
      (((PadicComplexValuation.const 2).mul .analytic_at_matrix_of).mul (n'.mul d')).add (.const 1)
    have is_term_of_coordinate_selection := function_subring_on (.const Ψ.card) (pd.mul (.const g))
    have pr := PadicComplexValuation.const (X := W) (C.r 3 + 1)
    exact ⟨_, h_le_6298, ((((((PadicComplexValuation.const m).mul ((pr.mul (is_term_of_coordinate_selection.add (.const 1))).mul ((pd.mul is_term_of_coordinate_selection).mul (.const g)))).add (pd.mul is_term_of_coordinate_selection)).add
      (pr.mul is_term_of_coordinate_selection)).add (function_subring_on (is_term_of_coordinate_selection.pow Ψ.card) ((pd.mul is_term_of_coordinate_selection).mul (.const g)))).add ((is_term_of_coordinate_selection.pow Ψ.card).add
        (.const (c₁ + (M * G.M + 1))))).ex hW⟩
  refine ⟨c + c₁, total_degree_X_and_coeff_le_one, fun y k η U N₀ v P s pt combine_arithmetic_bounds hs eventually_det_norm_controls_sum hpr BinaryPolynomial_1 hk n0 hp h0 hQ => ?_⟩
  clear total_degree_X_and_coeff_le_one e₁ sz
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
  · obtain ⟨t, exists_ring_maps_with_nilpotent_images, cont_diff_at_smul_fderiv_apply⟩ := tow (ex a)
    exact (nonvanishing_on_closed_ball_of_frequently t cont_diff_at_smul_fderiv_apply _ exists_ring_maps_with_nilpotent_images y k₁ η U N₀ v s pt g _ A A' B combine_arithmetic_bounds.1 eta_pos eventually_det_norm_controls_sum hpr n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb (Nat.mul_le_mul_right A r₁) A1 (by omega) ne h).mono (fun _ h => h.mono eta_pos le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end

theorem _root_.PolynomialMethods.analytic_descent_1.span_mul_mono : PolynomialMethods.analytic_descent_1.analytic_system_condition := by
  intro complex_linear_part_basis _ _ field_tower_derivation_property_of_uniformity mono symplectic_comparison_of_auxiliary_bounds free loc hB hH D C ζ z m₀ R prime_dvd_of_deriv_eq_zero_of_residue_eq_zero mem_theta_addition_law_iff operator_relations_of_anticommutation
  have fr := free D C ζ z m₀ R prime_dvd_of_deriv_eq_zero_of_residue_eq_zero mem_theta_addition_law_iff
  have maximal_valuation_difference := le_expanded_bound_of_level_le 3 R
  have object_condition : PolynomialMethods.A 3 (PolynomialMethods.A 3 R) ≤ PolynomialMethods.A 9 R := (le_expanded_bound_of_level_le 3 _).trans_eq (by rw [iterate_bound_add, iterate_bound_add])
  generalize PolynomialMethods.A 3 R = R₁ at fr maximal_valuation_difference object_condition
  have h₁ : PolynomialMatrix_4.ContainsSpecialLinear_1 R₁ := le_trans prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.1 maximal_valuation_difference
  have rR := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.2.1.trans maximal_valuation_difference
  obtain ⟨Y, split_variable_equiv⟩ : ∃ Y, Y = PolynomialMatrix_4.E (20 * R₁ + 20) (PolynomialMatrix_4.E ((20 * R₁ + 20 + R₁ + 9) * (R₁ + 1)) R₁) := ⟨_, rfl⟩
  have h_le_4566 : R₁ ≤ Y := split_variable_equiv ▸ (le_expansion _ _).trans (le_expansion _ _)
  have hY := h₁.mono h_le_4566
  have top : PolynomialMatrix_4.E 15 Y ≤ PolynomialMethods.A 9 R := le_trans (by rw [split_variable_equiv, exp_iterate_add, exp_iterate_add]; exact complex_linear_part_basis _ R₁ h₁ (map_bilinear_expression h₁)) object_condition
  obtain ⟨m, em⟩ : ∃ m, m = PolynomialMatrix_4.E 1 Y := ⟨_, rfl⟩
  have h_mem_2325 : Y ≤ m := em ▸ le_expansion 1 Y
  have hm := hY.mono h_mem_2325
  obtain ⟨c, aeval_tower_eq_eval_map⟩ : ∃ c, c = PolynomialMatrix_4.E 12 m := ⟨_, rfl⟩
  have com_124 : m ≤ c := aeval_tower_eq_eval_map ▸ le_expansion 12 m
  obtain ⟨d, bounded_polynomial_projection, hd⟩ : ∃ d, d + c ≤ PolynomialMethods.A 9 R ∧ ∀ P, 2 ≤ P → (C.r 3 + 1) * ((C.r 3 + 1) * P) ^ c ≤ P ^ d := by
    have := le_expansion 1 c
    exact ⟨PolynomialMatrix_4.E 1 c, le_trans (map_bilinear_expression ((hm.mono com_124).E 1)) (le_trans (by rw [aeval_tower_eq_eval_map, em, exp_iterate_add, exp_iterate_add, exp_iterate_add]) top),
      ((PadicComplexValuation.const (X := c) (C.r 3 + 1)).mul (((PadicComplexValuation.const (C.r 3 + 1)).mul .analytic_at_matrix_of).pow c)).ex (hm.mono com_124)⟩
  refine ⟨m, d + c, by omega, bounded_polynomial_projection, fun y k η U N₀ P v 𝒬 combine_arithmetic_bounds hs eventually_det_norm_controls_sum hpr BinaryPolynomial_1 hk hQ => ?_⟩
  replace hd := (hd P BinaryPolynomial_1).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have eta_pos := hs.1
  have PP : P ≤ (C.r 3 + 1) * P := Nat.le_mul_of_pos_left P (Nat.succ_pos _)
  rw [add_mul _ 1 (_ ^ c), one_mul] at hd
  refine (LatticeSpanningWitness.lattice_spanning_card_mul (W := SubspaceDivisorData C ζ m₀ m (d + c) B η y v) (n := ((C.r 3 + 1) * P) ^ c)
    (b := η / ((C.r 3 + 1) * P : ℕ) + (((C.r 3 + 1) * P) ^ c : ℕ)) (fun c₀ p => C.θ 3 y c₀ ≠ 0 ∧ p.Prime ∧ ∃ O : ValuationSubring ℂ,
      O.valuation (p : ℂ) < 1 ∧ (∀ c, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c ∈ O) ∧ ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) < 1)
    (by positivity) (fun p b => ?_) fun c₀ s ⟨p, b⟩ g => ?_).mono (fun _ => id) (by rw [Fintype.card_fin]; omega) ?_
  · obtain ⟨pp, O, vp, reduction_of_canonical_height_hypotheses, -⟩ := hQ p b
    obtain ⟨c₀, a1, a2, a3⟩ := reduction_of_canonical_height_hypotheses.2 nofun
    exact ⟨c₀, a2, pp, O, vp, a1, a3⟩
  · obtain ⟨G, pt, X, h_arg_3758, distribution_condition, nR, q⟩ := field_tower_derivation_property_of_uniformity _ (fun o : Option _ => o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y)) (20 * R₁ + 20) R₁ h₁
      (by rw [Fintype.card_option, Fintype.card_fin]; omega)
    obtain ⟨p₀, x0, n₀, hj⟩ := PolynomialMethods.analytic_descent_1.theta_coordinate_injection_bound prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (maximal_valuation_difference.trans h_arg_3758) q Function.injective_id combine_arithmetic_bounds.1 (g p b).1 fun _ => rfl
    obtain ⟨Ψ, N, e, sub, is_compatible_lie_extension, e0, exists_symplectic_action_with_shift, h_loc_19995, c1, hΨ, tow⟩ := mono G.n G.K G.x ((Finset.univ.image fun o => G.M * G.ξ o).erase 0) X _
      (h₁.mono h_arg_3758) q.le.1 (exp_bound_mono (show 20 * G.n + 20 ≤ 20 * R₁ + 20 by omega) X) G.bas.1 (Finset.card_erase_le.trans
        (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega))) fun φ h => by
      obtain ⟨a, h⟩ := Finset.mem_erase.1 h
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨a, q.int o⟩
    have l1 : PolynomialMatrix_4.E (20 * R₁ + 20) X ≤ Y := split_variable_equiv ▸ bound_mono_right _ distribution_condition
    have analytic_at_of_local_condition := (le_expansion _ X).trans l1
    have FreeGradedGenerators := q.le.2
    have ci := Finset.card_insert_le 0 Ψ
    have s1 : C.r 3 + m₀ + G.n + N + e + G.M + Ψ.card + 1 ≤ PolynomialMatrix_4.E 1 Y := map_bilinear_expression hY
    have s2 : 2 + (2 + (2 * C.r 3 + (C.r 3 + (2 ^ C.r 3 + (Ψ.card + 1 + G.n))))) ≤ PolynomialMatrix_4.E 1 Y := map_bilinear_expression hY
    rw [← em] at s1 s2
    obtain ⟨c', l, hcc⟩ := exists_bounded_irreducibility_constant (m := m) loc hB hH z operator_relations_of_anticommutation G is_compatible_lie_extension e0 ((Finset.forall_mem_insert _ _ _).2 ⟨zero_mem _, fun ψ h => (hΨ ψ h).2.mem_of_automorphic_norm_identity⟩)
      (fun o => Finset.mem_insert.2 (or_iff_not_imp_left.2 fun a => sub (Finset.mem_erase.2
        ⟨a, Finset.mem_image_of_mem _ (Finset.mem_univ o)⟩))) x0 n₀ hj (Function.Embedding.nonempty_of_card_le (by
          simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_finset, Fintype.card_coe]
          omega)).some hm s1 (fr.mono (h_le_4566.trans h_mem_2325)) symplectic_comparison_of_auxiliary_bounds (PolynomialMethods.analytic_descent_1.is_dependent_over_set_mono_1 prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.2.2.1 (by omega)) le_rfl
      ((Finset.forall_mem_insert _ _ _).2 ⟨weighted_irreducibility_zero hm, fun ψ h => em ▸ ((hΨ ψ h).2.mono l1).trdeg_of_independent_coordinate_polynomials hY (by rw [Fintype.card_fin]; omega)
        fun i => (q.cont_diff_and_polynomial_of_linear_generators i).mono analytic_at_of_local_condition⟩) fun a => (tow a).imp fun t h => ⟨h.1, fun ψ u => (h.2 ψ u).mono (l1.trans h_mem_2325)⟩
    rw [← aeval_tower_eq_eval_map] at l
    have l' := Nat.pow_le_pow_right (show 0 < (C.r 3 + 1) * P by omega) l
    exact (hcc y k η U N₀ v _ s pt combine_arithmetic_bounds hs eventually_det_norm_controls_sum hpr (BinaryPolynomial_1.trans PP) (hk.trans PP) (g p b).1 q.ev
      (fun ψ h u => (hΨ ψ h).1 (q.field_tower_derivation_property_of_uniformity ψ (hΨ ψ h).2 u)) fun p b => (g p b).2).mono (fun _ h => h.mono eta_pos (by omega) (by omega)) l'
      (add_le_add le_rfl (Nat.cast_le.2 l'))
  · have a : ((C.r 3 * ((C.r 3 + 1) * P) ^ c : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
    rw [Fintype.card_fin, mul_add, ← Nat.cast_mul]
    refine add_le_add ?_ a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) P0]
    push_cast
    nlinarith [mul_nonneg eta_pos P0.le]

end finite_scale_index.H.U
