import P.ExistsRightInverseMinorBound_M93949

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.U.AffineLieDomainMap
open Matrix Complex SiegelGeometry.scalar_extension_condition_1 SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open MvPolynomial (aeval)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open SiegelGeometry.weighted_degree_sequence_condition (preserves_tagged_data)
open is_admissible_matrix.galois_equivariant_correspondence_growth (ht DifferentialHeightData)
open ArithmeticMatrix.R (PadicComplexValuation)
open NumberField finite_scale_index.H.ValuedFieldIntegration Height Module Classical
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {ζ : ℂ} {m m₀ : ℕ}

theorem coordinate_valuation_of_le {k : Equ_100} {x π : k} {A : ℕ} {O : ValuationSubring ℂ} (a : (O.comap (algebraMap k ℂ)).valuation π < 1)
    (b : (O.comap (algebraMap k ℂ)).valuation x ≤ (O.comap (algebraMap k ℂ)).valuation π ^ A) : coordinate_valuation_1 k x A O :=
  ⟨π, (valuation_comap_lt_one_iff_map_lt_one _ _ _).1 a, by rwa [← map_pow, residue_finrank_bound_of_degree, map_pow, map_pow] at b⟩
def weighted_value_condition {K : Type} {r : ℕ} (𝒯 : Finset (Finset (Fin r))) (u : Fin r → ℂ) (M : ℕ) (Ψ : Finset K) (f : K → ℂ) (a : K → ℕ) : PadicComplexValuation := fun O =>
  ∃ π : ℂ, O.valuation (M : ℂ) = 1 ∧ O.valuation π < 1 ∧ (∀ c, u c ∈ O) ∧
    (∀ T ∈ 𝒯, O.valuation (∏ c ∈ T, u c) ≤ O.valuation π) ∧ ∀ ψ ∈ Ψ, O.valuation (f ψ) = O.valuation π ^ a ψ
section
variable (loc : ArithmeticMatrix.R.tagged_matrix_uniform_bound) (wt : is_admissible_matrix.galois_equivariant_correspondence_growth.FiniteVariableFamily) (z : complex_valuation_condition C ζ) (G : ConvexEquivariantParametrization (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (is_compatible_lie_extension : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ mem_valuation_subring_of_over G.x) (exists_subst_hom_preserving_constant : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ p₀))
  (E : ExtendedLieSubalgebraData (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m)
include loc wt z is_compatible_lie_extension e0 hΨ exists_subst_hom_preserving_constant x0 n₀ hj E
theorem exists_uniform_valuation_constant_1 (t : Fin G.n → G.K) : ∃ c : ℕ, ∀ a, weighted_tuple_condition Ψ N e a t → ∀ y (k₀ k : Equ_100) [NumberField k₀] [NumberField k] (η : ℝ) (s : PadicComplexValuation)
    (pt : divisor_section_space_1 G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → k₀ ≤ k → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : Equ_100) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      logHeight₁ x ≤ finrank ℚ k' * (g * (η + 1))) → finrank ℚ k * A ≤ d * finrank ℚ k₀ → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * g) + d + (C.r 3 + 1) * A + A' + c ≤ B → (∃ O, s O) →
    (∀ p, s p → weighted_value_condition (C.𝒯 3) (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → LatticeSpanningWitness k₀ (SubspaceDivisorData C ζ m₀ m c B η k₀ y) 1 (d * (g * (η + 1)) / A' + 0) s := by
  by_cases ht : AlgebraicIndependent ℚ t
  swap
  · exact ⟨0, fun a h => absurd h.1 ht⟩
  obtain ⟨c, hL⟩ := loc D C ζ z m₀ G.n N e G.M G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 is_compatible_lie_extension e0 G.pos n₀
    (ht.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) fun o => ⟨exists_subst_hom_preserving_constant o, by rw [map_mul, map_natCast, hj]⟩
  refine ⟨c, fun a tow y k₀ k _ _ η s pt g d A A' B hy eta_pos l₀ n0 hp h0 hb hd exists_preimage_of_mem_degree_zero hc ⟨p₁, h₁⟩ hQ => ?_⟩
  rw [add_mul _ 1 A, one_mul] at hc
  choose! π h_loc_22997 h_loc_14093 mem reduction_of_canonical_height_hypotheses ord using hQ
  have vb : ∀ o, val pt (G.M * G.ξ o) = G.M * o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y) := fun o => by
    rw [residue_congr_mul pt (natCast_mem _ _) (G.matrix_relation_of_mem o), val_nat_cast, hp]
  obtain ⟨T, hT, adjoint_relation_of_local_coordinates⟩ := (C.base 3 three_pos dvd_rfl).1.model.exists_bounded_eliminant_of_invariant_family y hy
  replace adjoint_relation_of_local_coordinates : ∀ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c ≠ 0 := fun c h => div_ne_zero (Finset.prod_ne_zero_iff.1 adjoint_relation_of_local_coordinates c h) n0
  have h_mem_1321 : ∀ c ∈ T, G.M * G.ξ (some c) ∈ Ψ := fun c h => (Finset.mem_insert.1 (exists_subst_hom_preserving_constant _)).resolve_left fun q =>
    mul_ne_zero (Nat.cast_ne_zero.2 G.pos.ne') (adjoint_relation_of_local_coordinates c h) ((vb (some c)).symm.trans (by rw [q, place_val_zero]))
  obtain ⟨S, S1, ⟨ψ₁, q₁, a₁⟩, paired_coordinate_locus_1⟩ : ∃ S ≤ C.r 3 * A, (∃ ψ ∈ Ψ, a ψ ≠ 0) ∧
      ∀ p, s p → p.valuation (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) = p.valuation (π p) ^ S := by
    have k : ∀ p, s p → p.valuation (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) = p.valuation (π p) ^ ∑ c ∈ T, a (G.M * G.ξ (some c)) :=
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
  have valuation_le_pow_of_mem_pow : ∀ p, s p → p.valuation (π p) = p.valuation w := fun p h =>
    (pow_left_inj₀ zero_le zero_le a₁).1 (by rw [← ord p h _ q₁, ← hw, map_pow])
  obtain ⟨f, hf⟩ : ∃ f : G.K → k', ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → (f b : ℂ) = val pt b :=
    ⟨fun b => if h : _ then ⟨_, le (hb b h).1⟩ else 0, fun b h => by simp only [dif_pos h]⟩
  have h_loc_20147 : ∀ o, (f (G.ξ o) : ℂ) = o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y) := fun o => (hf _ (.inr ⟨o, rfl⟩)).trans (hp o)
  have rational_box_approximation_of_coordinates : ∀ T : Finset _, ((∏ c ∈ T, f (G.ξ (some c)) : k') : ℂ) = ∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c := fun T => by simp [h_loc_20147]
  obtain ⟨H, scaled_pairing_coeff_square_bound⟩ : ∃ H : ℝ, H = finrank ℚ k' * (g * (η + 1)) := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [scaled_pairing_coeff_square_bound]; positivity
  have hh : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → logHeight₁ (f b) ≤ H := fun b h =>
    scaled_pairing_coeff_square_bound ▸ (hb b h).2 k' le _ (hf b h)
  have hz : logHeight₁ w ≤ H := by
    have := hh _ (.inl (i₁ q₁))
    rw [show f ψ₁ = w ^ a ψ₁ from Subtype.ext ((hf _ (.inl (i₁ q₁))).trans hw.symm), logHeight₁_pow] at this
    exact (le_mul_of_one_le_left (zero_le_logHeight₁ _) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero a₁))).trans this
  have h_lt_49 : ∀ {i j : ℕ}, i ≤ j → logHeight₁ (w ^ i) ≤ j * H := fun h => by
    rw [logHeight₁_pow]; exact mul_le_mul (Nat.cast_le.2 h) hz (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hP := log_height_prod_le_1 (fun c => hh _ (.inr ⟨some c, rfl⟩)) H0
  refine LatticeSpanningWitness.lattice_spanning_witness_of_partition wt (exi_138 wt (l₀.trans le) rk exists_preimage_of_mem_degree_zero wei_121 (scaled_pairing_coeff_square_bound ▸ hz)) (.tendsto_of_flat_valuation_transfer wt ?_)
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
  refine ⟨combined_coordinate E c₀ false, fun _ => y, k', ‹_›, y', l₀.trans le, rfl, hat, by rwa [yz], rk.trans (Nat.mul_le_mul_right _ (by omega)),
    pointed_extension_bound (szp_100 (logHeight₁ · ≤ (C.r 3 * A : ℕ) * H + C.r 3 * H + A * H + H) (by rw [logHeight₁_zero]; linarith)
      (by linarith) (by linarith [hh _ (.inr ⟨none, rfl⟩)]) (fun _ => (log_height_div_le_1 _ _).trans (by linarith [h_lt_49 S1, hP T]))
      (fun _ c => by linarith [hh _ (.inr ⟨some c, rfl⟩)]) (fun _ => by rw [logHeight₁_zero]; linarith) (fun T => by
        split_ifs
        exacts [(log_height_div_le_1 _ _).trans (by linarith [hP T]), by rw [logHeight₁_zero]; linarith]) (Sum.forall.2
      ⟨fun ψ => (hh _ (.inl ψ.2)).trans (by linarith), fun i => (log_height_div_le_1 _ _).trans (by
        linarith [hh _ (.inl (i₁ (tow.2.1 i))), h_lt_49 (h0 _ (tow.2.1 i)).2.le])⟩)) ?_, fun P analytic_derivative_condition_6 => ⟨⟨⟨T, hT, S, by omega,
      nofun, fun j => ?_⟩, nofun, fun _ T h => by simp only [pair_condition_1, yz, h_arg_11629, if_pos h, mul_div_cancel₀ _ wei_121]⟩,
    hL a m _ σ (fun i => E (.inr (.inr (.inr (.inr (.inr (.inr i))))))) _ k' y' P _ tow rfl nofun hat (by omega) (by rwa [yz])
      (fun F q => (algebraMap k' ℂ).injective ?_) (fun o => Subtype.ext ?_)
      (fun i => by rw [distinguished_filtration _ (i₁ (tow.2.1 i)), yz, h_arg_3074, Sum.elim_inr, mul_div_cancel₀ _ (pow_ne_zero _ wei_121)]) fun p ⟨b, nb⟩ => ?_⟩⟩
  · have : ((m * ((C.r 3 + 1) * (A + 1) * g) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) number_field_finrank_pos.le)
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
  have tez_100 := (valuation_le_pow_of_mem_pow p b).ge.trans_lt (h_loc_14093 p b)
  have complex_differentiable_iff_antilinear_zero : ∀ ψ ∈ Ψ, p.valuation (f ψ) = p.valuation w ^ a ψ := fun ψ q => by rw [hf _ (.inl (i₁ q)), ord p b _ q, valuation_le_pow_of_mem_pow p b]
  obtain ⟨ϖ, -, h_arg_9419, homogeneous_relation_matrix, sum_109⟩ := eventually_norm_sub_fderiv_le_second_variable _ wei_121 ((valuation_comap_lt_one_iff_map_lt_one (algebraMap k' ℂ) p w).2 tez_100)
  obtain ⟨i, hi⟩ := sum_109 w ((p.valuation_le_one_iff _).1 tez_100.le) wei_121
  refine ⟨szp_100 (fun x => (x : ℂ) ∈ p) (zero_mem _) ((p.valuation_le_one_iff _).1 tez_100.le)
    (h_loc_20147 none ▸ SiegelGeometry.ArithmeticMatrixTheory.is_integral_div_pow_of_chart _ z.1) (fun _ => ?_) (fun _ c => h_loc_20147 (some c) ▸ mem p b c) (fun _ => zero_mem _) (fun T => ?_)
    (Sum.forall.2 ⟨fun ψ => ?_, fun i => ?_⟩), fun ψ q => ⟨by have := (h0 ψ q).2; omega, by
      rw [distinguished_filtration _ (i₁ q), yz, ← map_pow, SiegelGeometry.ArithmeticMatrixTheory.comap_valuation_eq_iff, map_pow, map_pow]; exact complex_differentiable_iff_antilinear_zero ψ q⟩, ϖ, i,
    Nat.pos_of_ne_zero fun q => ((valuation_comap_lt_one_iff_map_lt_one _ _ _).2 tez_100).ne (by rw [hi, q, pow_zero]), not_lt.1 fun q => nb (coordinate_valuation_of_le h_arg_9419
      (hi.trans_le (pow_le_pow_right_of_le_one' h_arg_9419.le (by omega)))), h_arg_9419, homogeneous_relation_matrix, by rwa [yz]⟩ <;> rw [← ValuationSubring.valuation_le_one_iff]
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

theorem two_le_parameter (tow : ∀ a, ∃ t : Fin G.n → G.K, weighted_tuple_condition Ψ N e a t) : ∃ c : ℕ, ∀ y (k : Equ_100) [NumberField k] η (P : ℕ) (s : PadicComplexValuation) (pt : divisor_section_space_1 G.x →+* ℂ),
    C.GeneratedFunctionAlgebra k y → 0 ≤ η → (∀ c, finite_feature_condition η (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c)) → 2 ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ O, s O → (∀ c, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) < 1) →
    LatticeSpanningWitness k (SubspaceDivisorData C ζ m₀ m c (P ^ c) η k y) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  choose cl nonvanishing_on_closed_ball_of_frequently using exists_uniform_valuation_constant_1 (m₀ := m₀) loc wt z G is_compatible_lie_extension e0 hΨ exists_subst_hom_preserving_constant x0 n₀ hj E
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
  obtain ⟨g₁, hg₁⟩ := exists_log_height_bound_of_monic hq.1
  obtain ⟨g, hg⟩ : ∃ g, g = g₁ * (a + 1) + M := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = a * Y ^ Fintype.card F := ⟨_, rfl⟩
  have pd := SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.const d
  have function_subring_on : ∀ {n d}, SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100 n → SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100 d → SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100 fun P => eventually_eq_chart_transition (n P) (d P) P := fun n d =>
    (((SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.const 2).mul .analytic_at_matrix_of).mul (n.mul d)).add (.const 1)
  have is_term_of_coordinate_selection := function_subring_on (.const Ψ.card) (pd.mul (.const g))
  have pr := SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.const (C.r 3 + 1)
  obtain ⟨c, hc⟩ := (((((SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.const m).mul ((pr.mul (is_term_of_coordinate_selection.add (.const 1))).mul (.const g))).add (pd.mul is_term_of_coordinate_selection)).add
    (pr.mul is_term_of_coordinate_selection)).add (function_subring_on (is_term_of_coordinate_selection.pow Ψ.card) ((pd.mul is_term_of_coordinate_selection).mul (.const g)))).add ((is_term_of_coordinate_selection.pow Ψ.card).add (.const (c₁ + (M * G.M + 1))))
  refine ⟨c + c₁, fun y k _ η P s pt combine_arithmetic_bounds eta_pos hs BinaryPolynomial_1 n0 hp h0 hQ => ?_⟩
  replace hc := (hc P BinaryPolynomial_1).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c₁))
  beta_reduce at hc
  generalize P ^ (c + c₁) = B at hc ⊢
  have valuation_intertwining_error_le : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  replace definable_coordinate_bounds : ∀ b : F, q.eval₂ (eval_int_mv_polynomial fun o : Option _ => o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y)) (M * val pt b) = 0 := fun b => by
    have := PolynomialValuations.eval_residue_eq_zero pt G.matrix_relation_of_mem (mul_mem (natCast_mem _ M) (section_coordinate_condition b).1) (definable_coordinate_bounds b)
    rwa [funext hp, residue_congr_mul pt (natCast_mem _ M) (section_coordinate_condition b).1, val_nat_cast] at this
  obtain ⟨k₀, _, l₀, rational_box_approximation_of_definable_1, r₀⟩ := exists_bounded_conjugate_fields k
  have h_loc_6929 : ∀ o : Option _, o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y) ∈ k₀ := Option.forall.2 ⟨rational_box_approximation_of_definable_1, fun c => l₀ (combine_arithmetic_bounds.2.2.2 c c₀)⟩
  obtain ⟨k₁, _, l₁, mk, r₁⟩ := exists_equivariant_coordinate_extension k₀ hq.1 h_loc_6929 definable_coordinate_bounds
  replace r₁ : finrank ℚ k₁ ≤ d * finrank ℚ k :=
    (r₁.trans (Nat.mul_le_mul r₀ (Nat.pow_le_pow_left hq.2.1 _))).trans_eq (by rw [hd]; ring)
  have hb : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k₁ ∧ ∀ (k' : Equ_100) [NumberField k'], k₁ ≤ k' → ∀ x : k',
      x = val pt b → logHeight₁ x ≤ finrank ℚ k' * (g * (η + 1)) := fun b h => by
    have i := mul_mem (inv_mem (natCast_mem k₁ M)) (mk ⟨b, (hF b).2 h⟩)
    rw [inv_mul_cancel_left₀ valuation_intertwining_error_le] at i
    have triple_sub_one_mul_eq_zero : analytic_image_condition M M := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := M), fun σ => by
      rw [map_natCast, Complex.norm_natCast]; linarith [Real.add_one_le_exp M]⟩
    refine ⟨i, fun k' _ le x e => ?_⟩
    have d0 := (number_field_finrank_pos (k := k')).le
    have d1 := mul_nonneg d0 eta_pos
    have d2 := mul_nonneg d0 a.cast_nonneg
    have d3 := mul_nonneg d2 eta_pos
    have u1 := hg₁ k' (fun o => ⟨_, le (l₁ (h_loc_6929 o))⟩) (M * x) (finrank ℚ k' * ((a + 1) * (η + 1))) (by linarith) (Option.forall.2
      ⟨(log_height_le_finrank_mul_2 _ (one_mem _) one_ne_zero (analytic_image_zero_one.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith),
        fun c => (hs c k' _ rfl).trans (by linarith)⟩) ((map_eq_zero _).1 ((map_eval_int_polynomial (algebraMap k' ℂ)).symm.trans (by
          rw [map_mul, map_natCast, show algebraMap k' ℂ x = val pt b from e]; exact definable_coordinate_bounds ⟨b, (hF b).2 h⟩)))
    have mem_subfield_of_algebraic_sequence := log_height_le_finrank_mul_2 (M : k') (one_mem _) one_ne_zero (analytic_image_zero_one.mono M.cast_nonneg) (by simpa using triple_sub_one_mul_eq_zero)
    have u4 := log_height_div_le_1 (M * x) M
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')] at u4
    rw [hg]; push_cast
    linarith [mul_nonneg d1 M.cast_nonneg]
  obtain ⟨f, hf⟩ : ∃ f : Ψ → k₁, ∀ ψ, (f ψ : ℂ) = val pt ψ := ⟨fun ψ => ⟨_, (hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).1⟩, fun _ => rfl⟩
  have pair_eq_code_of_equality : ∀ ψ, f ψ ≠ 0 := fun ψ e => h0 ψ ψ.2 ((hf ψ).symm.trans (congrArg Subtype.val e))
  have evr_100 := mat_110 (n := Ψ.card) (d := d * g) eta_pos BinaryPolynomial_1 (A := eventually_eq_chart_transition _ _ P) rfl
  have exists_preimage_of_mem_degree_zero : 0 < eventually_eq_chart_transition Ψ.card (d * g) P := Nat.succ_pos _
  generalize eventually_eq_chart_transition Ψ.card (d * g) P = A at hc evr_100 exists_preimage_of_mem_degree_zero
  have blm_100 := mat_110 (n := A ^ Ψ.card) (d := d * A * g) eta_pos BinaryPolynomial_1 (A := eventually_eq_chart_transition _ _ P) rfl
  have A1 : 0 < eventually_eq_chart_transition (A ^ Ψ.card) (d * A * g) P := Nat.succ_pos _
  generalize eventually_eq_chart_transition (A ^ Ψ.card) (d * A * g) P = A' at hc blm_100 A1
  let ex : (Ψ → Fin A) → G.K → ℕ := fun a ψ => if h : ψ ∈ Ψ then a ⟨ψ, h⟩ else 0
  refine (LatticeSpanningWitness.lattice_spanning_witness_of_partition wt (differential_height_nat_cast wt (Nat.mul_pos M0 G.pos)) (LatticeSpanningWitness.lattice_spanning_witness_of_partition wt (R := fun O => ∃ ψ, coordinate_valuation_1 k₁ (f ψ) A O) (b := (η / P + 1) / 2)
    (b' := (η / P + 1) / 2) (n := B) (differential_height_data_mono ((wt k).1 Ψ Finset.univ (fun ψ => coordinate_valuation_1 k₁ (f ψ) A) (fun _ => d * (g * (η + 1)) / A) _
      (fun ψ _ => exi_138 wt (l₀.trans l₁) r₁ exists_preimage_of_mem_degree_zero (pair_eq_code_of_equality ψ) ((hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).2 k₁ le_rfl _ (hf ψ)))
      fun O _ h => h.imp fun ψ b => ⟨Finset.mem_univ ψ, b⟩) (fun _ => id) (by simpa [mul_assoc] using evr_100))
    ((LatticeSpanningWitness.homogeneous_ideal_linear_specialization wt (ι := Ψ → Fin A) (n := 1) (b := (d * A : ℕ) * (g * (η + 1)) / A' + 0)
      (fun a => weighted_value_condition (C.𝒯 3) (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y) G.M Ψ (val pt) (ex a)) (by positivity) (fun O ⟨p, pp, vp⟩ ⟨⟨b, nd⟩, nb⟩ => ?_)
      fun a ne => ?_).mono (fun _ => id) (by simpa using (by omega : A ^ Ψ.card ≤ B)) (by simpa [mul_assoc] using blm_100)))).mono
    (fun _ => id) le_rfl ?_
  rotate_right
  · obtain ⟨mem, reduction_of_canonical_height_hypotheses⟩ := hQ O b
    have wp := (valuation_comap_lt_one_iff_map_lt_one (algebraMap k₁ ℂ) O (p : k₁)).2 (by simpa using vp)
    obtain ⟨π, -, h_loc_14093, homogeneous_relation_matrix, sum_109⟩ := eventually_norm_sub_fderiv_le_second_variable _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
    choose j hj using fun ψ => sum_109 (f ψ) (by
      have := (O.valuation_le_one_iff _).2 (mem_valuation_intersection_iff.1 (mem_iff_is_integral.2 ⟨q, hq.1, definable_coordinate_bounds ⟨ψ, (hF _).2 (.inl (Finset.mem_insert_of_mem ψ.2))⟩⟩) O
        (Option.forall.2 ⟨SiegelGeometry.ArithmeticMatrixTheory.is_integral_div_pow_of_chart O z.1, mem⟩))
      rwa [map_mul, PolynomialValuations.is_unit_of_common_dvd (dvd_mul_right _ _) (exists_adjoin_coeffs_of_valuation_cover nd), one_mul, O.valuation_le_one_iff, ← hf] at this) (pair_eq_code_of_equality ψ)
    refine ⟨fun ψ => ⟨j ψ, not_le.1 fun c => nb ⟨ψ, coordinate_valuation_of_le h_loc_14093 ((hj ψ).trans_le (pow_le_pow_right_of_le_one' h_loc_14093.le c))⟩⟩,
      π, PolynomialValuations.is_unit_of_common_dvd (dvd_mul_left _ _) (exists_adjoin_coeffs_of_valuation_cover nd), (valuation_comap_lt_one_iff_map_lt_one _ O π).1 h_loc_14093, mem, fun T h => (residue_finrank_bound_of_degree _ O
        ⟨_, prod_mem fun c _ => l₁ (l₀ (combine_arithmetic_bounds.2.2.2 c c₀))⟩ π).1 (homogeneous_relation_matrix _ ((valuation_comap_lt_one_iff_map_lt_one _ O _).2 (reduction_of_canonical_height_hypotheses T h))), fun ψ h => ?_⟩
    have := hj ⟨ψ, h⟩
    rw [← map_pow, SiegelGeometry.ArithmeticMatrixTheory.comap_valuation_eq_iff, map_pow, map_pow] at this
    simp only [ex, dif_pos h]
    exact (congrArg _ (hf ⟨ψ, h⟩).symm).trans this
  · obtain ⟨t, exists_ring_maps_with_nilpotent_images⟩ := tow (ex a)
    have := hc₁ t exists_ring_maps_with_nilpotent_images.2.1
    exact (nonvanishing_on_closed_ball_of_frequently t _ exists_ring_maps_with_nilpotent_images y k k₁ η _ pt g _ A A' B combine_arithmetic_bounds.1 eta_pos (l₀.trans l₁) n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb ((Nat.mul_le_mul_right A r₁).trans_eq (mul_right_comm _ _ _)) A1 (by omega) ne fun _ => id).mono (fun _ h => h.mono eta_pos le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end

theorem _root_.ArithmeticMatrix.R.span_mul_mono (exists_injective_aeval_in_adjoin : subst_hom_valuation_extension) (eqn : finite_equations_for_tangent_minor_image) (mono : finite_enlargement_for_weighted_tuples) : ArithmeticMatrix.R.analytic_system_condition := by
  intro wt hh loc D C ζ z m₀
  choose Ψ N e h is_compatible_lie_extension e0 hΨ exists_subst_hom_preserving_constant tow h0 nz using exists_limit_polynomial_system mono (κ := Option (Fin (C.r 3)))
  choose ℒ fin gen local_orbit_comparison using fun c₀ => smooth_exterior_expression exists_injective_aeval_in_adjoin z.1 none
    {s | ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ s = fun o : Option _ => o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x)} (by rintro _ ⟨_, _, _, rfl⟩; rfl) h h0
  have off : ∀ c₀, ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → uniform_polynomial_criterion C (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x) := fun c₀ x a b =>
    ((C.base 3 three_pos dvd_rfl).1.model.exists_bounded_eliminant_of_invariant_family x a).imp fun T t => ⟨t.1, Finset.prod_ne_zero_iff.2 fun c d =>
      div_ne_zero (Finset.prod_ne_zero_iff.1 t.2 c d) b⟩
  let ι := {i : Fin (C.r 3) × ConvexEquivariantParametrization (Option (Fin (C.r 3))) | i.2 ∈ ℒ i.1 ∧ uniform_polynomial_criterion C fun c => i.2.j (i.2.ξ (some c))}
  have : Finite ι := ((Set.finite_univ.prod (Set.finite_iUnion fin)).subset fun i a => ⟨trivial, Set.mem_iUnion.2 ⟨_, a.1⟩⟩).to_subtype
  choose p₀ x0 n₀ hj using fun i : ι => show ∃ p ∈ D.X, C.θ 3 p i.1.1 ≠ 0 ∧ ∀ o, i.1.2.j (i.1.2.ξ o) = o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) i.1.1 p) by
    obtain ⟨⟨c₀, G⟩, a, b⟩ := i
    obtain ⟨𝓔, q⟩ := eqn D C ζ z c₀
    obtain ⟨g1, g2⟩ := gen c₀ G a
    obtain ⟨p, p1, p2, projection_eq_of_bracket_eq_zero⟩ := (q _ b).1 fun f c => by
      have := congrArg G.j.toIntAlgHom (g2 f (by rintro _ ⟨x, d, d', rfl⟩; exact (q _ (off _ x d d')).2 ⟨x, d, d', rfl⟩ f c))
      rw [map_zero, MvPolynomial.comp_aeval_apply] at this
      rw [← this]
      exact congrArg (aeval · f) (funext fun o => by cases o; exacts [g1.symm, rfl])
    exact ⟨p, p1, p2, Option.forall.2 ⟨g1, fun c => (congrFun projection_eq_of_bracket_eq_zero c).symm⟩⟩
  obtain ⟨m, hm⟩ := Finite.bddAbove_range fun i : ι => Fintype.card (ExtendedLieSubalgebraData (C.r 3) (↥(insert 0 (Ψ i.1.2)) ⊕ Fin i.1.2.n))
  choose cc hcc using fun i : ι => two_le_parameter (m := m) (m₀ := m₀) loc wt z i.1.2 (is_compatible_lie_extension _) (e0 _) (hΨ _) (exists_subst_hom_preserving_constant _) (x0 i) (n₀ i) (hj i)
    (Function.Embedding.nonempty_of_card_le ((hm ⟨i, rfl⟩).trans_eq (Fintype.card_fin m).symm)).some (tow _)
  obtain ⟨c, hc⟩ := Finite.bddAbove_range cc
  obtain ⟨d, hd⟩ := (SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.const (C.r 3 + 1)).mul (((SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.const (C.r 3 + 1)).mul .analytic_at_matrix_of).pow c)
  refine ⟨m, d + c, fun y y' k _ ξ P base_bound_of_witness _ BinaryPolynomial_1 => ?_⟩
  have combine_arithmetic_bounds := base_bound_of_witness.1
  have hs := fun c₀ c => finite_feature_height_bound hh base_bound_of_witness c₀ c (.refl ℂ)
  replace hd := (hd P BinaryPolynomial_1).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have eta_pos := tuple_height_nonneg_1 ξ
  generalize ht ξ = η at hs eta_pos ⊢
  have PP : P ≤ (C.r 3 + 1) * P := Nat.le_mul_of_pos_left P (Nat.succ_pos _)
  rw [add_mul _ 1 (_ ^ c), one_mul] at hd
  suffices key : LatticeSpanningWitness k (SubspaceDivisorData C ζ m₀ m (d + c) B η k y) B (η / P + B) (CoprimeTripleSequence C y) from
    let ⟨F, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := key; ⟨F, f1, differential_height_data_mono f2 (fun O b => ⟨b.1.2 nofun, b.2.2⟩) le_rfl, map_ring_bifiltration_exp_mul_exp⟩
  refine (LatticeSpanningWitness.homogeneous_ideal_linear_specialization wt (W := SubspaceDivisorData C ζ m₀ m (d + c) B η k y) (n := ((C.r 3 + 1) * P) ^ c)
    (b := η / ((C.r 3 + 1) * P : ℕ) + (((C.r 3 + 1) * P) ^ c : ℕ)) (fun c₀ O => C.θ 3 y c₀ ≠ 0 ∧
      (∀ c, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c ∈ O) ∧ ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) < 1)
    (by positivity) (fun O _ ⟨c₀, a1, a2, a3⟩ => ⟨c₀, a2, a1, a3⟩) fun c₀ ⟨_, n0, _⟩ => ?_).mono (fun _ => id)
    (by rw [Fintype.card_fin]; omega) ?_
  · obtain ⟨G, a1, a2, pt, a3⟩ := local_orbit_comparison c₀ _ ⟨y, combine_arithmetic_bounds.1, n0, rfl⟩
    have o : uniform_polynomial_criterion C fun c => G.j (G.ξ (some c)) := (off c₀ y combine_arithmetic_bounds.1 n0).imp fun T t => ⟨t.1, Finset.prod_ne_zero_iff.2 fun c d =>
      (map_ne_zero G.j).2 fun q => Finset.prod_ne_zero_iff.1 t.2 c d ((a3 (some c)).symm.trans (by rw [q, place_val_zero]))⟩
    have l := hc ⟨⟨(c₀, G), a1, o⟩, rfl⟩
    have l' := Nat.pow_le_pow_right (show 0 < (C.r 3 + 1) * P by omega) l
    exact (hcc ⟨(c₀, G), a1, o⟩ y k η _ _ pt combine_arithmetic_bounds eta_pos (hs c₀) (BinaryPolynomial_1.trans PP) n0 a3
      (nz G pt (by rwa [funext a3])) fun p b => b.2).mono (fun _ h => h.mono eta_pos (by omega) (by omega)) l'
      (add_le_add le_rfl (Nat.cast_le.2 l'))
  · have a : ((C.r 3 * ((C.r 3 + 1) * P) ^ c : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
    rw [Fintype.card_fin, mul_add, ← Nat.cast_mul]
    refine add_le_add ?_ a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) P0]
    push_cast
    nlinarith [mul_nonneg eta_pos P0.le]

end finite_scale_index.H.U.AffineLieDomainMap
