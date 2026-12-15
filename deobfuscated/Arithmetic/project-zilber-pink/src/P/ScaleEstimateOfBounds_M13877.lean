import P.ReduceMatrixMul_M04160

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

theorem scale_estimate_of_bounds (hB : SiegelGeometry.weighted_degree_sequence_condition.eventual_linear_change_height_criterion) {k : Equ_100} [NumberField k] {x : k} {A : ℕ} {H : ℝ} (exists_preimage_of_mem_degree_zero : 0 < A) (h : Height.logHeight₁ x ≤ H)
    (x0 : x ≠ 0) (s : Finset ℕ) (hs : ∀ p ∈ s, has_prime_valuation_power_bound k x A p) : ∑ p ∈ s, Real.log p ≤ H / A :=
  (le_div_iff₀' (Nat.cast_pos.2 exists_preimage_of_mem_degree_zero)).2 ((hB k x A s x0 fun p b => (hs p b).2).trans h)
def weighted_value_condition {K : Type} {r : ℕ} (𝒯 : Finset (Finset (Fin r))) (u : Fin r → ℂ) (M : ℕ) (Ψ : Finset K) (f : K → ℂ) (a : K → ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ (O : ValuationSubring ℂ) (π : ℂ), O.valuation (p : ℂ) < 1 ∧ O.valuation (M : ℂ) = 1 ∧ O.valuation π < 1 ∧ (∀ c, u c ∈ O) ∧
    (∀ T ∈ 𝒯, O.valuation (∏ c ∈ T, u c) ≤ O.valuation π) ∧ ∀ ψ ∈ Ψ, O.valuation (f ψ) = O.valuation π ^ a ψ
variable (loc : tagged_matrix_uniform_bound) (hB : SiegelGeometry.weighted_degree_sequence_condition.eventual_linear_change_height_criterion) (hH : SiegelGeometry.weighted_degree_sequence_condition.theta_field_condition) (z : complex_valuation_condition C ζ) (operator_relations_of_anticommutation : graded_family_valuation_condition C) (G : ConvexEquivariantParametrization (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (is_compatible_lie_extension : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ mem_valuation_subring_of_over G.x) (exists_subst_hom_preserving_constant : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ p₀))
  (E : ExtendedLieSubalgebraData (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m)
include loc hB hH z operator_relations_of_anticommutation is_compatible_lie_extension e0 hΨ exists_subst_hom_preserving_constant x0 n₀ hj E
theorem exists_uniform_valuation_constant_1 (t : Fin G.n → G.K) : ∃ c : ℕ, ∀ a, weighted_tuple_condition Ψ N e a t → ∀ y (k : Equ_100) [NumberField k] (η : ℝ) U N₀ v (s : Finset ℕ)
    (pt : divisor_section_space_1 G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → root_coordinate_condition D U y → D.HomogeneousMetricData U N₀ v → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : Equ_100) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1))) → Module.finrank ℚ k * A ≤ d → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * (d * g)) + d + (C.r 3 + 1) * A + A' + c ≤ B → s.Nonempty →
    (∀ p ∈ s, weighted_value_condition (C.𝒯 3) (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → LatticeSpanningWitness (SubspaceDivisorData C ζ m₀ m c B η y v) 1 ((d * g : ℕ) * (η + 1) / A' + 0) s := by
  by_cases ht : AlgebraicIndependent ℚ t
  swap
  · exact ⟨0, fun a h => absurd h.1 ht⟩
  obtain ⟨c, hL⟩ := loc D C ζ z m₀ G.n N e G.M G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 operator_relations_of_anticommutation is_compatible_lie_extension e0 G.pos n₀
    (ht.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) fun o => ⟨exists_subst_hom_preserving_constant o, by rw [map_mul, map_natCast, hj]⟩
  refine ⟨c, fun a tow y k _ η U N₀ v s pt g d A A' B hy eta_pos eventually_det_norm_controls_sum hpr n0 hp h0 hb hd exists_preimage_of_mem_degree_zero hc ⟨p₁, h₁⟩ hQ => ?_⟩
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

end finite_scale_index.H.U
