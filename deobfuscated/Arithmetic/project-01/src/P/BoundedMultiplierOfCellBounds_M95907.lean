import P.IntegralChainMatrixSpecialization_M35668
import P.IntegralFieldRealization_M23029

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6.polynomial_identity_property_1
open MvPolynomial IntermediateField rational_matrix_subspace_power_bounds
noncomputable section
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {S : BigradedVariableIdeal k} {O V : ValuationSubring Ω}
  {x x' : S.ι → Ω} {y y' : ℤ → S.ι → Ω} {D D' : Ideal S.R}

theorem determinant_choice_bound (hS : S.SublatticeShiftAndTailConditions) (l : ℕ) (h : D.IsPrime) (h' : S.I ≤ D) : S.Loc l D (S.exists_column_choice_for_det_product l D) ∧ 0 < S.exists_column_choice_for_det_product l D ∧
    S.exists_column_choice_for_det_product l D ≤ S.d ^ (l * S.n) ∧ ∀ e, S.Loc l D e → S.exists_column_choice_for_det_product l D = e := by
  obtain ⟨e, h1, h2, h3, h4⟩ := S.exists_ratfunc_local_filtration hS l h h'
  have : S.exists_column_choice_for_det_product l D = e := h4 _ (Nat.sInf_mem (s := {e | S.Loc l D e}) ⟨e, h3⟩)
  rw [this]
  exact ⟨h3, h1, h2, fun e' he => (h4 e' he).symm⟩
theorem iterate_push_preserves_interpolant_1 (h : D.IsPrime) (h' : S.I ≤ D) (l : ℕ) : (S.push^[l] D).IsPrime ∧ S.I ≤ S.push^[l] D ∧
    (S.is_metric_interpolant (S.push^[l] D) ↔ S.is_metric_interpolant D) := by
  induction l with
  | zero => exact ⟨h, h', Iff.rfl⟩
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    have := ih.1
    exact ⟨Ideal.comap_isPrime _ _, fun P hP => ih.2.1 (S.maps P hP), (S.push_preserves_metric_interpolation ih.1 ih.2.1).trans ih.2.2⟩
theorem column_choice_push (hS : S.SublatticeShiftAndTailConditions) (h : D.IsPrime) (h' : S.I ≤ D) (a b : ℕ) :
    S.exists_column_choice_for_det_product (a + b) D = S.exists_column_choice_for_det_product a D * S.exists_column_choice_for_det_product b (S.push^[a] D) ∧ S.exists_column_choice_for_det_product 0 D = 1 := by
  have hp := iterate_push_preserves_interpolant_1 h h' a
  refine ⟨(determinant_choice_bound hS _ h h').2.2.2 _ (S.local_degree_add hS (determinant_choice_bound hS a h h').1 (determinant_choice_bound hS b hp.1 hp.2.1).1), ?_⟩
  have := determinant_choice_bound hS 0 h h'
  have h2 := this.2.2.1
  rw [zero_mul, pow_zero] at h2
  exact le_antisymm h2 this.2.1
omit [IsAlgClosed k] in
theorem aeval_mem_of_integral_coeffs {ι : Type} {t : ι → Ω} (hO : Over k O) (ht : ∀ i, t i ∈ O) (P : MvPolynomial ι k) : aeval t P ∈ O :=
  mem_valuation_subring_of_integral hO ht (integral_aeval_of_invariants t P)
omit [IsAlgClosed k] in
theorem valuation_relation_iterate_2 (h : valuation_relation_condition O x D) (l : ℕ) : valuation_relation_condition O (S.cont_diff_at_complex_linear_apply^[l] x) (S.push^[l] D) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨ih.1, fun i => aeval_mem_of_integral_coeffs ih.1 ih.2.1 _, fun P => (ih.2.2 (bind₁ S.F P)).trans ?_⟩
    rw [aeval_bind₁]; rfl
omit [IsAlgClosed k] in
theorem iterate_eq_shift_sub (h : S.valuation_sequence_condition y) (b : ℤ) (l : ℕ) : S.cont_diff_at_complex_linear_apply^[l] (y b) = y (b - l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, ← h.2 (b - (l + 1 : ℕ))]
    congr 2; push_cast; ring
omit [IsAlgClosed k] in
theorem bounded_multiplier_of_cell_bounds (h : S.BlockNormalForm y y') (b : ℤ) : ∃ l₀ : ℕ, ∀ l ≥ l₀, S.cont_diff_at_complex_linear_apply^[l] (y' b) = S.cont_diff_at_complex_linear_apply^[l] (y b) := by
  obtain ⟨a, ha⟩ := h.meet
  refine ⟨(b - a).toNat, fun l hl => ?_⟩
  rw [iterate_eq_shift_sub h.valuation_condition_at, iterate_eq_shift_sub h.target_condition, show b - l = a - ((a - (b - l)).toNat : ℤ) by omega, ← iterate_eq_shift_sub h.valuation_condition_at,
    ← iterate_eq_shift_sub h.target_condition, ha]
theorem is_integral_adjoin_iff_monic_eval_eq_zero (h : S.power_series_evaluation_condition x) (h' : S.power_series_evaluation_condition x') {l l' : ℕ} (he : S.cont_diff_at_complex_linear_apply^[l] x = S.cont_diff_at_complex_linear_apply^[l'] x') (a : Ω) :
    IsIntegral (weierstrass_invariants_and_torsion_mem k x) a ↔ IsIntegral (weierstrass_invariants_and_torsion_mem k x') a := by
  have : ∀ (x : S.ι → Ω) (l : ℕ), S.power_series_evaluation_condition x → (IsIntegral (weierstrass_invariants_and_torsion_mem k x) a ↔ IsIntegral (weierstrass_invariants_and_torsion_mem k (S.cont_diff_at_complex_linear_apply^[l] x)) a) := fun x l h =>
    ⟨integral_over_generated_ring (coordinate_algebraic_over_iterate h l),
      integral_over_generated_ring fun j => isIntegral_algebraMap (x := (⟨_, iterate_coordinates_mem_subfield x l j⟩ : weierstrass_invariants_and_torsion_mem k x))⟩
  rw [this x l h, this x' l' h', he]
omit [IsAlgClosed k] in
theorem eventually_aeval_at_single_stage (P : MvPolynomial (ℤ × S.ι) k) : ∀ᶠ b in Filter.atTop, ∃ P' : S.R, ∀ w : ℤ → S.ι → Ω, S.valuation_sequence_condition w →
    aeval (fun p : ℤ × S.ι => w p.1 p.2) P = aeval (w b) P' := by
  have hX : ∀ (l : ℕ) (i), ∃ P' : S.R, ∀ x : S.ι → Ω, S.cont_diff_at_complex_linear_apply^[l] x i = aeval x P' := fun l => by
    induction l with
    | zero => exact fun i => ⟨X i, fun x => by simp⟩
    | succ l ih =>
      intro i
      obtain ⟨P, hP⟩ := ih i
      exact ⟨bind₁ S.F P, fun x => by rw [Function.iterate_succ_apply, hP, aeval_bind₁]; rfl⟩
  induction P using MvPolynomial.induction_on with
  | C a => exact Filter.Eventually.of_forall fun b => ⟨C a, fun w _ => by simp⟩
  | add p q hp hq =>
    filter_upwards [hp, hq] with b ⟨p', h1⟩ ⟨q', h2⟩
    exact ⟨p' + q', fun w hw => by rw [map_add, map_add, h1 w hw, h2 w hw]⟩
  | mul_X p n hp =>
    filter_upwards [hp, Filter.eventually_ge_atTop n.1] with b ⟨p', h1⟩ hb
    obtain ⟨q', h2⟩ := hX (b - n.1).toNat n.2
    refine ⟨p' * q', fun w hw => ?_⟩
    rw [map_mul, map_mul, h1 w hw, ← h2, iterate_eq_shift_sub hw, aeval_X, show b - ((b - n.1).toNat : ℤ) = n.1 by omega]
theorem exists_automorphism_of_valuation_sequences [IsAlgClosed Ω] (h_mem_2487 : S.NaturalScalarFamilyCondition Ω) (h : S.valuation_sequence_condition y) (h' : S.valuation_sequence_condition y') :
    ∃ τ : Ω ≃ₐ[k] Ω, ∀ b, τ ∘ y b = y' b := by
  have ha : ∀ w : ℤ → S.ι → Ω, S.valuation_sequence_condition w → Algebra.IsAlgebraic (fderiv_block_component k fun p : ℤ × S.ι => w p.1 p.2) Ω := fun w hw =>
    is_algebraic_of_subalgebra_inclusion (adjoin.mono k _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨(0, i), rfl⟩)) (h_mem_2487 _ (hw.1 0))
  obtain ⟨τ, hτ⟩ := exists_action_comp_embedding (k := k) (Ideal.ext fun P => by
    obtain ⟨b, P', hP⟩ := (eventually_aeval_at_single_stage (Ω := Ω) P).exists
    have := SetLike.ext_iff.1 ((h.1 b).trans (h'.1 b).symm) P'
    simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker] at this ⊢
    rw [hP y h, hP y' h', this]) (ha y h) (ha y' h')
  exact ⟨τ, fun b => funext fun i => congrFun hτ (b, i)⟩
omit [IsAlgClosed k] in
theorem relations_comp_embedding {ι L : Type} [Field L] [Algebra k L] (f : L →ₐ[k] Ω) (w : ι → L) : eval_eq_zero_of_mapped_theta_vanishing k (f ∘ w) = eval_eq_zero_of_mapped_theta_vanishing k w := by
  ext P
  simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker]
  rw [show aeval (f ∘ w) P = f (aeval w P) from (comp_aeval_apply w f P).symm, map_eq_zero]
omit [IsAlgClosed k] in
theorem relations_comp_aut {ι : Type} (τ : Ω ≃ₐ[k] Ω) (w : ι → Ω) : eval_eq_zero_of_mapped_theta_vanishing k (τ ∘ w) = eval_eq_zero_of_mapped_theta_vanishing k w := relations_comp_embedding (τ : Ω →ₐ[k] Ω) w
theorem valuation_sequence_shift_aut (h : S.valuation_sequence_condition y) (τ : Ω ≃ₐ[k] Ω) (c : ℤ) : S.valuation_sequence_condition fun b => τ ∘ y (b + c) := by
  refine ⟨fun b => (relations_comp_aut τ _).trans (h.1 _), fun b => ?_⟩
  show S.cont_diff_at_complex_linear_apply^[1] (τ ∘ y (b + 1 + c)) = τ ∘ y (b + c)
  rw [iterate_comp_automorphism, iterate_eq_shift_sub h]
  congr 2; push_cast; ring
theorem block_normal_form_shift_aut (hS : S.SublatticeShiftAndTailConditions) (h : S.BlockNormalForm y y') (τ : Ω ≃ₐ[k] Ω) (c : ℤ) :
    S.BlockNormalForm (fun b => τ ∘ y (b + c)) fun b => τ ∘ y' (b + c) :=
  BigradedVariableIdeal.BlockNormalForm.paired_vanishing_ideal_eq S hS h (valuation_sequence_shift_aut h.valuation_condition_at τ c) (valuation_sequence_shift_aut h.target_condition τ c) c fun b => by
    rw [← Sum.comp_elim, relations_comp_aut]
omit [IsAlgClosed k] in
theorem block_normal_form_refl (h : S.valuation_sequence_condition y) : S.BlockNormalForm y y :=
  ⟨h, h, ⟨0, rfl⟩, ∅, Set.finite_empty, fun _ _ _ _ _ _ _ _ _ => ⟨fun a ha => ⟨a, ha, rfl⟩, fun a ha => ⟨a, ha, rfl⟩⟩⟩
theorem exists_aut_filtered_model_lift [IsAlgClosed Ω] (h_mem_2487 : S.NaturalScalarFamilyCondition Ω) (h : S.GeneralPosition_1 x) (h' : S.GeneralPosition_1 x') (hc : valuation_relation_condition V x D) (hc' : valuation_relation_condition O x' D') (hle : D ≤ D') :
    ∃ τ : Ω ≃ₐ[k] Ω, τ ∘ x = x' ∧ rooted_direction_relation k x V (O.comap (τ : Ω →+* Ω)) := by
  obtain ⟨τ, hτ⟩ := exists_action_comp_embedding (k := k) (h.trans h'.symm) (h_mem_2487 _ h) (h_mem_2487 _ h')
  rw [← hτ] at hc'
  have h0 := (valuation_relation_comap_1 τ _ _).2 hc'
  obtain ⟨ρ, h1, h2⟩ := g_of_lefschetz_and_symmetric_operators (V := V) (O := O.comap (τ : Ω →+* Ω)) (weierstrass_invariants_and_torsion_mem k x) (integrally_closed_of_general_position h) (algebraic_over_invariant_field (h_mem_2487 _ h))
    (fun a ha => by obtain ⟨P, rfl⟩ := mem_generated_algebra_iff_aeval.1 ha; exact aeval_mem_of_integral_coeffs hc.1 hc.2.1 P)
    (fun a ha => by obtain ⟨P, rfl⟩ := mem_generated_algebra_iff_aeval.1 ha; exact aeval_mem_of_integral_coeffs h0.1 h0.2.1 P)
    (fun a ha wed_100 => by obtain ⟨P, rfl⟩ := mem_generated_algebra_iff_aeval.1 ha; exact (h0.2.2 P).1 (hle ((hc.2.2 P).2 wed_100)))
  refine ⟨τ * ρ, ?_, fun a ha wed_100 => (comap_valuation_lt_one_iff_map_lt_one_1 _ _ _).2 ((comap_valuation_lt_one_iff_map_lt_one_1 (τ : Ω →+* Ω) O (ρ a)).1 (h2 a ha wed_100))⟩
  rw [← hτ]; funext i
  show τ (ρ (x i)) = τ (x i)
  rw [h1 _ (Algebra.subset_adjoin ⟨i, rfl⟩)]
theorem general_position_prime_relation [IsAlgClosed Ω] (h_mem_2487 : S.NaturalScalarFamilyCondition Ω) (h : S.GeneralPosition_1 x) (hc : valuation_relation_condition O x D') (hD : D.IsPrime) (hI : S.I ≤ D)
    (hle : D ≤ D') : ∃ V, valuation_relation_condition V x D ∧ rooted_direction_relation k x V O := by
  obtain ⟨V, hV⟩ := exists_valuation_relation_1 x hD (h.le.trans hI)
  obtain ⟨τ, h1, h2⟩ := exists_aut_filtered_model_lift h_mem_2487 h h hV hc hle
  have h3 : ∀ i, τ.symm (x i) = x i := fun i => τ.symm_apply_eq.2 (congrFun h1 i).symm
  refine ⟨V.comap (τ.symm : Ω →+* Ω), (valuation_relation_comap_1 τ.symm _ _).2 (by rwa [show τ.symm ∘ x = x from funext h3]),
    fun a ha wed_100 => ?_⟩
  have := (comap_valuation_lt_one_iff_map_lt_one_1 _ _ _).1 (h2 _ (integral_adjoin_map h3 ha) ((comap_valuation_lt_one_iff_map_lt_one_1 _ _ _).1 wed_100))
  simpa using this
theorem is_algebraic_of_mul_le_span_pow (h : S.GeneralPosition_1 x) (ha : Algebra.IsAlgebraic (S.exists_bounded_conjugate_fields x) Ω) : S.NaturalScalarFamilyCondition Ω := fun x' h' => by
  have e1 := trdeg_add_eq k (S.exists_bounded_conjugate_fields x) (A := Ω)
  have e2 := trdeg_add_eq k (S.exists_bounded_conjugate_fields x') (A := Ω)
  have spe_100 : Algebra.trdeg k (S.exists_bounded_conjugate_fields x) = S.n := (S.general_position_iff (evaluation_of_general_position h)).1 h
  have finite_prime_condition_of_max_valuation_diff : Algebra.trdeg k (S.exists_bounded_conjugate_fields x') = S.n := (S.general_position_iff (evaluation_of_general_position h')).1 h'
  rw [trdeg_eq_zero (A := Ω), spe_100] at e1
  rw [finite_prime_condition_of_max_valuation_diff, ← e1, add_comm, add_comm _ 0, Cardinal.add_nat_inj] at e2
  exact trdeg_eq_zero_iff.1 e2
theorem iterate_push_ideal (S : BigradedVariableIdeal k) (l : ℕ) : S.push^[l] S.I = S.I := by
  obtain ⟨L, _, _, w, hw, -⟩ := S.exists_witt_coefficients_of_support_bound
  have := ideal_iterate_eq_push_iterate w l
  rw [(general_position_iterate_iff_2 (evaluation_of_general_position hw) l).2 hw, hw] at this
  exact this.symm
theorem finite_separated_interpolants (hS : S.SublatticeShiftAndTailConditions) : {c | S.is_metric_interpolant c ∧ S.SeparatedCriticalValues c}.Finite := by
  obtain ⟨Δ, h1, -, h2, -⟩ := S.cardinality_and_separated_critical_values hS
  exact (S.finite_interpolants_containing_element (g := bind₁ S.F Δ) fun h => h1 ((iterate_push_ideal S 1).le h)).subset fun c hc =>
    ⟨hc.1, h2 c hc.1.1 hc.1.2.1 hc.2⟩
omit [IsAlgClosed k] in
theorem square_corner_bounds_mono_1 {l l' : ℕ} (h : l ≤ l') : S.mab_100 O l x ⊆ S.mab_100 O l' x := fun w hw => by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact ⟨hw.1, by rw [Function.iterate_add_apply, Function.iterate_add_apply, hw.2.1], hw.2.2⟩
theorem general_position_valuation_estimate [IsAlgClosed Ω] (hS : S.SublatticeShiftAndTailConditions) (h : S.GeneralPosition_1 x) (hc : valuation_relation_condition V x D) (hc' : valuation_relation_condition O x D') (hb : rooted_direction_relation k x V O) {l : ℕ}
    (h₁ : x' ∈ S.mab_100 O l x) (h₂ : x' ∉ S.mab_100 V l x) : S.exists_column_choice_for_det_product l D < S.exists_column_choice_for_det_product l D' := by
  have hX : ∀ (w : S.ι → Ω) (i), IsIntegral (weierstrass_invariants_and_torsion_mem k w) (w i) := fun w i => by simpa using integral_aeval_of_invariants (k := k) w (X i)
  rw [← (determinant_choice_bound hS l (prime_and_contains_annihilator_of_valuation hc).1 ((evaluation_of_general_position h).trans (prime_and_contains_annihilator_of_valuation hc).2)).1 Ω x V h hc,
    ← (determinant_choice_bound hS l (prime_and_contains_annihilator_of_valuation hc').1 ((evaluation_of_general_position h).trans (prime_and_contains_annihilator_of_valuation hc').2)).1 Ω x O h hc']
  refine Set.ncard_lt_ncard ⟨fun w hw => ⟨hw.1, hw.2.1, fun i => hb _ ?_ (hw.2.2 i)⟩, fun hs => h₂ (hs h₁)⟩
    ((S.exists_finite_field_parameters l _).subset fun w hw => ⟨hw.1, hw.2.1⟩)
  exact ((is_integral_adjoin_iff_monic_eval_eq_zero hw.1 (evaluation_of_general_position h) hw.2.1 _).1 (hX w i)).sub (hX x i)
omit [IsAlgClosed k] in
theorem generated_field_comp_aut (τ : Ω ≃ₐ[k] Ω) (x : S.ι → Ω) : S.exists_bounded_conjugate_fields (τ ∘ x) = (S.exists_bounded_conjugate_fields x).map (τ : Ω →ₐ[k] Ω) := by
  rw [BigradedVariableIdeal.exists_bounded_conjugate_fields, BigradedVariableIdeal.exists_bounded_conjugate_fields, adjoin_map, Set.range_comp]; rfl
omit [IsAlgClosed k] in
theorem valuation_parameter_aut (τ : Ω ≃ₐ[k] Ω) (h : S.mem_and_fixed_by_compatible_automorphisms x x' D) : S.mem_and_fixed_by_compatible_automorphisms (τ ∘ x) (τ ∘ x') D := by
  intro O D' h1 h2 h3 a ha
  rw [generated_field_comp_aut] at ha ⊢
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨r, b, hb, e⟩ := h _ D' h1 h2 ((valuation_relation_comap_1 τ _ _).2 h3) a ha
  refine ⟨r, τ b, ⟨b, hb, rfl⟩, ?_⟩
  rw [← map_pow] at e
  have := le_antisymm ((residue_finrank_bound_of_degree _ _ _ _).1 e.le) ((residue_finrank_bound_of_degree _ _ _ _).1 e.ge)
  simpa using this
omit [IsAlgClosed k] in
theorem independent_triple_of_iterate {C : Set (Ideal S.R)} {i : ℕ} (h : S.IndependentTriple C (S.push^[i] D)) : S.IndependentTriple C D := fun j c hc e =>
  h (i + j) c hc (by rw [Function.iterate_add_apply, e])

end
end ValuedFieldExtensions_6.polynomial_identity_property_1
