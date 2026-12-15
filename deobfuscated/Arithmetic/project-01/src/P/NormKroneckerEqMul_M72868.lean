import P.BoundedMultiplierOfCellBounds_M95907

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6.polynomial_identity_property_1
open MvPolynomial IntermediateField rational_matrix_subspace_power_bounds
noncomputable section
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {S : BigradedVariableIdeal k} {O V : ValuationSubring Ω}
  {x x' : S.ι → Ω} {y y' : ℤ → S.ι → Ω} {D D' : Ideal S.R}

omit [IsAlgClosed k] in
theorem trdeg_succ_le_of_nonzero_kernel {A A' : Type} [CommRing A] [CommRing A'] [IsDomain A] [IsDomain A'] [Algebra k A] [Algebra k A']
    (φ : A →ₐ[k] A') (hφ : Function.Surjective φ) {g : A} (hg : g ≠ 0) (h0 : φ g = 0) :
    Algebra.trdeg k A' + 1 ≤ Algebra.trdeg k A := by
  obtain ⟨ι, x', hx'⟩ := exists_isTranscendenceBasis' k A'
  choose x hx using fun i => hφ (x' i)
  have e : φ ∘ x = x' := funext hx
  have hi : AlgebraicIndependent k x := AlgebraicIndependent.of_comp φ (e ▸ hx'.1)
  have ht : Transcendental (Algebra.adjoin k (Set.range x)) g := fun ha => by
    obtain ⟨⟨r, hr⟩, h1, c, h2⟩ := ha.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hg)
    rw [Algebra.adjoin_range_eq_range_aeval] at hr
    obtain ⟨P, rfl⟩ := hr
    have h3 : φ (aeval x P) = φ (g * c) := congrArg φ h2
    rw [map_mul, h0, zero_mul, comp_aeval_apply, show (fun i => φ (x i)) = x' from e] at h3
    have := hx'.1.eq_zero_of_aeval_eq_zero P h3
    subst this
    exact h1 (Subtype.ext (map_zero _))
  have := (AlgebraicIndependent.option_iff.2 ⟨hi, ht⟩).cardinalMk_le_trdeg
  rwa [Cardinal.mk_option, hx'.cardinalMk_eq_trdeg] at this

theorem adjoint_separator_translation (h : S.power_series_evaluation_condition x) : trdeg_of_independent_coordinate_polynomials k (Set.range (S.cont_diff_at_complex_linear_apply x)) = trdeg_of_independent_coordinate_polynomials k (Set.range x) := by
  have hle : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply x) ≤ S.exists_bounded_conjugate_fields x := adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩; exact algebra_adjoin_le_adjoin _ _ (iterate_coordinates_mem_subfield x 1 i))
  have h1 : Algebra.IsAlgebraic (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply x)) (extendScalars hle) := by
    rw [show extendScalars hle = adjoin (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply x)) (Set.range x) from extendScalars_adjoin hle]
    refine isAlgebraic_adjoin ?_
    rintro _ ⟨i, rfl⟩
    exact (IsAlgebraic.tower_top_of_subalgebra_le (B := (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply x)).toSubalgebra)
      (algebra_adjoin_le_adjoin _ _) (S.coordinate_algebraic_over_generated_algebra h i).isAlgebraic).isIntegral
  exact trdeg_eq_of_algebraic_extension k (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply x)) (extendScalars hle)

theorem exists_independent_coordinate_family (S : BigradedVariableIdeal k) : ∃ dim : Ideal S.R → ℕ, ∀ D : Ideal S.R, D.IsPrime → S.I ≤ D →
    dim D ≤ S.n + S.M ∧ dim (S.push D) = dim D ∧ (S.is_metric_interpolant D ↔ dim D + 1 = S.n) ∧
      ∀ D' : Ideal S.R, D'.IsPrime → D < D' → dim D' < dim D := by
  have hb : ∀ D : Ideal S.R, Algebra.trdeg k (S.R ⧸ D) ≤ (S.n + S.M : ℕ) := fun D => by
    refine (trdeg_le_of_surjective (Ideal.Quotient.mkₐ k D) Ideal.Quotient.mk_surjective).trans ?_
    rw [MvPolynomial.trdeg_of_isDomain]; simp
  choose dim hd using fun D => Cardinal.lt_aleph0.1 ((hb D).trans_lt (Cardinal.natCast_lt_aleph0))
  refine ⟨dim, fun D h1 h2 => ⟨by have := hb D; rw [hd] at this; exact_mod_cast this, ?_, ?_, fun D' h3 h4 => ?_⟩⟩
  · obtain ⟨K, _, _, _, z, rfl⟩ := cone_condition_of_prime_windows h1
    have := adjoint_separator_translation (S := S) (x := z) h2
    rw [← (range_valuation_eq _).2, ← (range_valuation_eq _).1, ← (range_valuation_eq _).2, ← (range_valuation_eq _).1, S.annihilation_of_stable_ideal, hd, hd] at this
    exact_mod_cast this
  · rw [BigradedVariableIdeal.is_metric_interpolant, hd]
    exact ⟨fun h => by exact_mod_cast h.2.2, fun h => ⟨h1, h2, by exact_mod_cast h⟩⟩
  · obtain ⟨g, a1, a2⟩ := SetLike.exists_of_lt h4
    have := trdeg_succ_le_of_nonzero_kernel (Ideal.Quotient.factorₐ k h4.le) (Ideal.Quotient.factor_surjective h4.le)
      (g := Ideal.Quotient.mk D g) (fun h => a2 (Ideal.Quotient.eq_zero_iff_mem.1 h))
      (Ideal.Quotient.eq_zero_iff_mem.2 a1)
    rw [hd, hd] at this
    exact_mod_cast this
theorem exists_periodic_push_data (hS : S.SublatticeShiftAndTailConditions) {π : ℕ} (hπ : 0 < π) : ∃ c : SymmetricCocycleRelations S.R, c.I = S.I ∧
    (∀ j D, c.Φ^[j] D = S.push^[j * π] D) ∧ ∀ a D, c.ε a D = S.exists_column_choice_for_det_product (a * π) D := by
  obtain ⟨G, -, hG⟩ := S.exists_iterated_polynomial_lift π hπ
  obtain ⟨dim, hd⟩ := exists_independent_coordinate_family S
  have e : Ideal.comap (bind₁ G : S.R →ₐ[k] S.R).toRingHom = S.push^[π] := funext fun D => (hG D).symm
  have e' : ∀ j D, (Ideal.comap (bind₁ G : S.R →ₐ[k] S.R).toRingHom)^[j] D = S.push^[j * π] D := fun j D => by
    rw [e, ← Function.iterate_mul, mul_comm]
  have hd' : ∀ (l : ℕ) (D : Ideal S.R), D.IsPrime → S.I ≤ D → dim (S.push^[l] D) = dim D := fun l D h1 h2 => by
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', (hd _ (iterate_push_preserves_interpolant_1 h1 h2 l).1 (iterate_push_preserves_interpolant_1 h1 h2 l).2.1).2.1, ih]
  refine ⟨⟨(bind₁ G : S.R →ₐ[k] S.R).toRingHom, S.I, fun a D => S.exists_column_choice_for_det_product (a * π) D, dim, S.d ^ (π * S.n), S.n + S.M,
    ?_, fun D h1 h2 => ?_, fun a b D h1 h2 => ?_, fun a D h1 h2 => (determinant_choice_bound hS _ h1 h2).2.1, fun a D h1 h2 => ?_,
    fun a D D' h1 h2 h3 h4 => S.local_exponent_mono hS h1 h2 h3 h4 (determinant_choice_bound hS _ h1 h3).1 (determinant_choice_bound hS _ h2 (h3.trans h4)).1,
    fun a D h1 h2 => ?_, fun D h1 h2 => (hd D h1 h2).1, fun D h1 h2 => ?_,
    fun D D' h1 h2 h3 h4 => (hd D h1 h3).2.2.2 D' h2 h4⟩, rfl, e', fun _ _ => rfl⟩
  · rw [e, iterate_push_ideal]
  · rw [zero_mul]; exact (column_choice_push hS h1 h2 0 0).2
  · rw [e', add_mul]; exact (column_choice_push hS h1 h2 _ _).1
  · rw [← pow_mul, mul_comm (π * S.n), ← mul_assoc]; exact (determinant_choice_bound hS _ h1 h2).2.2.1
  · obtain ⟨ρ, a1, a2⟩ := S.loc_stable_under_specialization hS h1 h2 (determinant_choice_bound hS (a * π) h1 h2).1
    exact ⟨ρ, a1, fun D' evr_100 blm_100 def_100 => (determinant_choice_bound hS _ evr_100 (h2.trans blm_100)).2.2.2 _ (a2 D' evr_100 blm_100 def_100)⟩
  · rw [e]; exact hd' π D h1 h2
theorem linear_form_sum_cancel (h : S.is_metric_interpolant D) (h' : S.is_metric_interpolant D') (hle : D ≤ D') : D = D' := by
  obtain ⟨dim, hd⟩ := exists_independent_coordinate_family S
  by_contra eva_108
  have a := (hd D h.1 h.2.1).2.2
  have a1 := a.1.1 h
  have a2 := (hd D' h'.1 h'.2.1).2.2.1.1 h'
  have := a.2 D' h'.1 (lt_of_le_of_ne hle eva_108)
  omega
theorem nat_cast_ne_zero_of_bounded_sum (hS : S.SublatticeShiftAndTailConditions) {r : ℕ} (h0 : 0 < r) (hr : r ≤ S.d ^ S.n) : (r : k) ≠ 0 := fun h => by
  have hd := (ringChar.spec k r).1 h
  have hp : (ringChar k).Prime := CharP.char_prime_of_ne_zero k (fun e => by rw [e] at hd; omega)
  obtain ⟨L, _, _, w, hw, -⟩ := S.exists_witt_coefficients_of_support_bound
  have h1 := hS _ hp ((ringChar.spec k _).2 dvd_rfl) L w hw
  have hle : adjoin k (Set.range fun i => w (.inl i)) ≤ S.exists_bounded_conjugate_fields w :=
    adjoin.mono k _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)
  have h2 : FiniteDimensional (adjoin k (Set.range fun i => w (.inl i))) (extendScalars hle) := by
    rw [show extendScalars hle = adjoin _ (Set.range w) from extendScalars_adjoin hle]
    refine finiteDimensional_adjoin ?_
    rintro _ ⟨i, rfl⟩
    exact (IsAlgebraic.tower_top_of_subalgebra_le (B := (adjoin k (Set.range fun i => w (.inl i))).toSubalgebra)
      (algebra_adjoin_le_adjoin _ _) (coordinate_is_integral (evaluation_of_general_position hw) i).isAlgebraic).isIntegral
  rw [relfinrank_eq_finrank_of_le hle] at h1
  have h3 := Nat.le_mul_of_pos_left (S.d ^ S.n) 
    (Module.finrank_pos (R := adjoin k (Set.range fun i => w (.inl i))) (M := extendScalars hle))
  have := Nat.le_of_dvd h0 hd
  omega
theorem interpolant_valuation_compatibility [IsAlgClosed Ω] (hS : S.SublatticeShiftAndTailConditions) (hV : Over k V) (τ : Ω ≃ₐ[k] Ω)
    (hτ : ∀ a, a ≠ 0 → V.valuation (τ a - a) < V.valuation a) (h : S.GeneralPosition_1 x) (l : ℕ)
    (hl : τ ∘ S.cont_diff_at_complex_linear_apply^[l] x = S.cont_diff_at_complex_linear_apply^[l] x) : τ ∘ x = x := by
  induction l generalizing x with
  | zero => exact hl
  | succ l ih =>
    have hg := (S.general_position_transform_iff (evaluation_of_general_position h)).2 h
    have h1 := ih hg hl
    have hf := S.exists_finite_field_parameters 1 (S.cont_diff_at_complex_linear_apply x)
    have hc := S.ncard_iterate_fiber hS 1 hg
    rw [one_mul, Set.ncard_eq_toFinset_card _ hf] at hc
    have hp : ∀ n : ℕ, ⇑(τ ^ n) ∘ S.cont_diff_at_complex_linear_apply x = S.cont_diff_at_complex_linear_apply x := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ]; exact (congrArg (⇑(τ ^ n) ∘ ·) h1).trans ih
    obtain ⟨a, ha, b, hb, eva_108, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (S.d ^ S.n + 1))
      (t := hf.toFinset) (by rw [hc, Finset.card_range]; omega) (f := fun n => ⇑(τ ^ n) ∘ x) fun n _ => by
        rw [Set.Finite.coe_toFinset]
        exact ⟨evaluation_condition_map (evaluation_of_general_position h) _, (iterate_comp_automorphism _ x 1).trans (hp n)⟩
    wlog hab : a < b generalizing a b
    · exact this b hb a ha eva_108.symm e.symm (by omega)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [Finset.mem_range] at hb
    funext i
    refine fixed_of_pow_fixed_of_tame_order hV τ hτ (nat_cast_ne_zero_of_bounded_sum hS (Nat.succ_pos r) (by omega)) ((τ ^ a).injective ?_)
    have := congrFun e i
    rw [add_assoc, pow_add] at this
    exact this.symm
theorem ne_zero_of_derivation_condition (h : S.is_metric_interpolant D) : ∃ g ∈ D, g ∉ S.I := by
  refine SetLike.exists_of_lt (lt_of_le_of_ne h.2.1 fun e => ?_)
  obtain ⟨L, _, _, w, hw, -⟩ := S.exists_witt_coefficients_of_support_bound
  have h1 := h.2.2
  rw [← e, ← hw, (range_valuation_eq w).1, (range_valuation_eq w).2, (S.general_position_iff (evaluation_of_general_position hw)).1 hw] at h1
  have : S.n + 1 = S.n := by exact_mod_cast h1
  omega
theorem projection_of_general_position {A : Set (Ideal S.R)} (hA : A.Finite) (h : ∀ D ∈ A, S.is_metric_interpolant D) : ∃ g ∉ S.I, ∀ D ∈ A, g ∈ D := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨1, (Ideal.ne_top_iff_one _).1 S.prime.ne_top, fun _ h => h.elim⟩
  | @insert D A _ _ ih =>
    obtain ⟨g, h1, h2⟩ := ih fun D hD => h D (Or.inr hD)
    obtain ⟨g', h3, h4⟩ := ne_zero_of_derivation_condition (h D (Or.inl rfl))
    refine ⟨g * g', fun h => (S.prime.mem_or_mem h).elim h1 h4, ?_⟩
    rintro D' (rfl | hD')
    · exact D'.mul_mem_left _ h3
    · exact D'.mul_mem_right _ (h2 D' hD')
theorem finite_nonempty_iterate_fiber (h : S.is_metric_interpolant D) (l : ℕ) :
    {D' | S.is_metric_interpolant D' ∧ S.push^[l] D' = D}.Finite ∧ {D' | S.is_metric_interpolant D' ∧ S.push^[l] D' = D}.Nonempty := by
  constructor
  · have hm : ∀ (l : ℕ) (g : S.R) (D : Ideal S.R), g ∈ S.push^[l] D ↔ (bind₁ S.F)^[l] g ∈ D := fun l => by
      induction l with
      | zero => exact fun _ _ => Iff.rfl
      | succ l ih => intro g D; rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply']; rfl
    obtain ⟨g, h1, h2⟩ := ne_zero_of_derivation_condition h
    refine (S.finite_interpolants_containing_element (g := (bind₁ S.F)^[l] g) fun h => h2 ?_).subset fun D' hD' => ⟨hD'.1, (hm _ _ _).1 ?_⟩
    · rw [← iterate_push_ideal S l]; exact (hm _ _ _).2 h
    · rw [hD'.2]; exact h1
  · induction l with
    | zero => exact ⟨D, h, rfl⟩
    | succ l ih =>
      obtain ⟨D', h1, h2⟩ := ih
      obtain ⟨K, _, _, _, z, rfl⟩ := cone_condition_of_prime_windows h1.1
      obtain ⟨w, h3, rfl⟩ := S.exists_theta_mem_mul_with_smul_identity (z := z) h1.2.1
      rw [S.annihilation_of_stable_ideal] at h1 h2
      exact ⟨eval_eq_zero_of_mapped_theta_vanishing k w, (S.push_preserves_metric_interpolation (RingHom.ker_isPrime _) h3).1 h1, h2⟩
theorem parametric_rank_estimate [IsAlgClosed Ω] (hS : S.SublatticeShiftAndTailConditions) (h_mem_2487 : S.NaturalScalarFamilyCondition Ω) (E : IntermediateField k Ω) [IsAlgClosed E] (hV : Over k V)
    (h : S.GeneralPosition_1 x) (hx : ∀ i, x i ∈ V) {m : ℕ} (hm : trdeg_of_independent_coordinate_polynomials E (Set.range x) = m) {u : Fin m → S.ι} (hu : valuation_subring_coordinate_condition V E (x ∘ u)) :
    (S.valuation_orbit E V x).Finite := by
  have ha := is_algebraic_sup_of_maximal_family hu hm (h_mem_2487 x h)
  have hg : ∀ w ∈ S.valuation_orbit E V x, S.GeneralPosition_1 w := fun w hw => (annihilator_eq_of_overfield le_rfl hw.1).2.trans h
  have H : ∀ w ∈ S.valuation_orbit E V x, ∃ (j : Ω ≃ₐ[k] Ω) (v : S.ι → Ω), (∀ a, a ≠ 0 → V.valuation (j a - a) < V.valuation a) ∧
      w = j ∘ v ∧ ∃ τ : Ω ≃ₐ[k] Ω, (∀ a ∈ (E ⊔ fderiv_block_component k (x ∘ u) : IntermediateField k Ω), τ a = a) ∧ v = τ ∘ x := by
    intro w hw
    obtain ⟨ρ, h1, rfl⟩ := exists_automorphism_fixing_intermediate_field E hw.1.symm (h_mem_2487 x h) (h_mem_2487 w (hg w hw))
    obtain ⟨l, hl⟩ := hw.2
    obtain ⟨η, h2, h3⟩ := exists_integral_closure_conjugacy hV ha ρ (residue_agreement_on_intermediate_field hu (fun a => hx _) ρ h1 fun a => hl.2.2 (u a))
    refine ⟨ρ * η, η.symm ∘ x, fun a h0 => ?_, by funext i; simp, η.symm, fun a ha => η.symm_apply_eq.2 (h2 a ha).symm, rfl⟩
    obtain ⟨θ, evr_100, blm_100⟩ := exists_same_valuation_in_subfield hu (fun a => hx _) ha a
    have def_100 : V.valuation θ ≠ 0 := by rw [← blm_100]; simpa using h0
    have := h3 (a / θ) ((V.valuation_le_one_iff _).1 (by rw [map_div₀, blm_100, div_self def_100]))
    rw [map_div₀, map_div₀, h2 θ ((le_sup_left : E ≤ _) evr_100), h1 θ evr_100, ← sub_div, map_div₀,
      div_lt_one₀ (zero_lt_iff.2 def_100), ← blm_100] at this
    exact this
  choose! j v h1 h2 h3 using H
  refine Set.Finite.of_finite_image (f := v) ((exists_iterate_collision _ x fun i => ha.1 _).subset ?_) fun w hw w' hw' e => ?_
  · rintro _ ⟨w, hw, rfl⟩; exact h3 w hw
  have e1 : ⇑(j w * (j w').symm) ∘ w' = w := by
    funext i
    rw [congrFun (h2 w hw) i, e, Function.comp_apply, congrFun (h2 w' hw') i]; simp
  obtain ⟨l, hl⟩ := hw.2
  obtain ⟨l', hl'⟩ := hw'.2
  rw [← e1]
  refine interpolant_valuation_compatibility hS hV _ (fun a h0 => ?_) (hg w' hw') (l + l') ?_
  · obtain ⟨b, rfl⟩ := (j w').surjective a
    have exi_122 : b ≠ 0 := fun h => h0 (by rw [h, map_zero])
    have evr_100 := h1 w' hw' b exi_122
    have := V.valuation.map_sub_lt (h1 w hw b exi_122) evr_100
    rw [V.valuation.map_eq_of_sub_lt evr_100]
    simpa using this
  · rw [← iterate_comp_automorphism, e1, (square_corner_bounds_mono_1 (Nat.le_add_right l l') hl).2.1, (square_corner_bounds_mono_1 (Nat.le_add_left l' l) hl').2.1]
theorem exists_integral_tuple_nonvanishing [IsAlgClosed Ω] (hS : S.SublatticeShiftAndTailConditions) (h : S.BlockNormalForm y y') {b : ℤ} (hc : valuation_relation_condition O (y b) D) (hc' : valuation_relation_condition O (y' b) D')
    (hD : S.is_metric_interpolant D) (hD' : S.is_metric_interpolant D') (hf : S.IndependentTriple S.projections_preserve_neg_eigenspace D') (hu : ∃ u, S.SeparatedCriticalValues (S.push^[u] D)) :
    ∃ u, S.SeparatedCriticalValues (S.push^[u] D') := by
  by_contra hn
  obtain ⟨u, hu⟩ := hu
  obtain ⟨l, hl⟩ := bounded_multiplier_of_cell_bounds h b
  have h1 : ∀ t, S.exists_column_choice_for_det_product t D' = 1 := fun t => by
    induction t with
    | zero => exact (column_choice_push hS hD'.1 hD'.2.1 0 0).2
    | succ t ih =>
      have a := iterate_push_preserves_interpolant_1 hD'.1 hD'.2.1 t
      rw [(column_choice_push hS hD'.1 hD'.2.1 t 1).1, ih, (determinant_choice_bound hS 1 a.1 a.2.1).2.2.2 1 (not_not.1 fun h => hn ⟨t, h⟩)]
  obtain ⟨p, p1, p2, projection_eq_of_bracket_eq_zero, -, transpose_mul_form_eq_form_mul, -⟩ := S.exists_cofinal_valuation_element hS (h.valuation_condition_at.1 b) hD hc (determinant_choice_bound hS (u + (1 + l)) hD.1 hD.2.1).1
  obtain ⟨q, -, -, eva_104, definable_exists_finite_coefficient_data, -, a, normal_level_polynomial_bound, definable_determinant_product_equations⟩ :=
    S.exists_cofinal_valuation_element hS (h.target_condition.1 b) hD' hc' (determinant_choice_bound hS (u + (1 + l)) hD'.1 hD'.2.1).1
  rw [h1, pow_one] at definable_determinant_product_equations
  rw [hl _ (by omega)] at normal_level_polynomial_bound
  obtain ⟨c, c1, c2⟩ := BigradedVariableIdeal.BlockNormalForm.valuation_relation_of_independent_triple S hS (BigradedVariableIdeal.BlockNormalForm.symm S hS h) b O hD' hc' hf p
    ((le_sup_right : _ ≤ S.exists_bounded_conjugate_fields (y' b) ⊔ S.exists_bounded_conjugate_fields (y b)) p1)
  have p0 : O.valuation p ≠ 0 := by simpa using projection_eq_of_bracket_eq_zero
  obtain ⟨n, e1⟩ := definable_exists_finite_coefficient_data c c1 fun h => p0 (by rw [c2, h, map_zero])
  obtain ⟨n', e2⟩ := transpose_mul_form_eq_form_mul a normal_level_polynomial_bound fun h => eva_104 (by rw [h, map_zero] at definable_determinant_product_equations; simpa using definable_determinant_product_equations.symm)
  rw [← c2, ← definable_determinant_product_equations, e2, ← zpow_mul, mul_assoc] at e1
  have spe_100 : (1 : ℤ) = _ := zpow_right_injective₀ (zero_lt_iff.2 p0) p2.ne ((zpow_one _).trans e1)
  have finite_prime_condition_of_max_valuation_diff := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg _) spe_100.symm
  have a := iterate_push_preserves_interpolant_1 hD.1 hD.2.1 u
  rw [Nat.cast_eq_one, (column_choice_push hS hD.1 hD.2.1 _ _).1, (column_choice_push hS a.1 a.2.1 _ _).1] at finite_prime_condition_of_max_valuation_diff
  have integral_polynomial_hypothesis_of_aux_conditions := (determinant_choice_bound hS 1 a.1 a.2.1).1
  rw [Nat.eq_one_of_mul_eq_one_right (Nat.eq_one_of_mul_eq_one_left finite_prime_condition_of_max_valuation_diff)] at integral_polynomial_hypothesis_of_aux_conditions
  exact hu integral_polynomial_hypothesis_of_aux_conditions

theorem exists_uniform_orbit_shift_bound {α : Type} (f : α → α) {c : α} (hw : (Set.range fun j : ℕ => f^[j] c).Infinite) {K : Set α}
    (hK : K.Finite) : ∃ a : ℕ, ∀ κ ∈ K, ∀ l j, f^[l] κ = f^[j] c → l ≤ j + a ∧ j ≤ l + a := by
  have h0 : ∀ i j, i < j → f^[i] c ≠ f^[j] c := fun i j hij e => hw (((Set.finite_Iio j).image fun j => f^[j] c).subset (by
    rintro _ ⟨t, rfl⟩
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      by_cases ht : t < j
      · exact ⟨t, ht, rfl⟩
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 ht)
        have := ih (r + i) (by omega)
        simpa only [Function.iterate_add_apply, e] using this))
  have h1 : ∀ i j, f^[i] c = f^[j] c → i = j := fun i j e => by
    rcases lt_trichotomy i j with h | h | h
    exacts [absurd e (h0 i j h), h, absurd e.symm (h0 j i h)]
  refine ((Filter.eventually_all_finite hK (l := Filter.atTop)).2 fun κ _ => ?_).exists
  by_cases h : ∃ l j, f^[l] κ = f^[j] c
  · obtain ⟨l₀, j₀, e₀⟩ := h
    filter_upwards [Filter.eventually_ge_atTop (l₀ + j₀)] with a ha l j e
    have := h1 (l₀ + j) (l + j₀) (by
      rw [Function.iterate_add_apply, Function.iterate_add_apply, ← e, ← e₀, ← Function.iterate_add_apply,
        ← Function.iterate_add_apply, add_comm])
    omega
  · exact Filter.Eventually.of_forall fun a l j e => absurd ⟨l, j, e⟩ h
theorem norm_kronecker_eq_mul (hS : S.SublatticeShiftAndTailConditions) {c : Ideal S.R} (hc : S.is_metric_interpolant c) (hw : (Set.range fun j : ℕ => S.push^[j] c).Infinite) {g : S.R}
    (hg : g ∉ S.I) : ∃ h ∉ S.I, ∃ (D : Ideal S.R) (i : ℕ), S.is_metric_interpolant D ∧ S.push^[i] D = c ∧ g ∉ D ∧
      ∀ (D' : Ideal S.R) (l : ℕ), S.is_metric_interpolant D' → S.push^[l] D' = S.push^[l] D →
        S.IndependentTriple S.projections_preserve_neg_eigenspace D' ∧ ((∃ u, S.SeparatedCriticalValues (S.push^[u] D')) → h ∈ D') := by
  obtain ⟨a, ha⟩ := exists_uniform_orbit_shift_bound S.push hw ((finite_separated_interpolants hS).union (S.finite_interpolants_containing_element hg))
  obtain ⟨D, h1, h2⟩ := (finite_nonempty_iterate_fiber hc (a + 1)).2
  obtain ⟨p, p1, p2⟩ := projection_of_general_position ((finite_separated_interpolants hS).biUnion fun κ hκ => (Set.finite_Iic (a + 1 + a)).biUnion fun u _ =>
    (finite_nonempty_iterate_fiber hκ.1 u).1) fun D hD => by
      simp only [Set.mem_iUnion] at hD
      obtain ⟨_, _, _, _, h⟩ := hD
      exact h.1
  refine ⟨p, p1, D, a + 1, h1, h2, fun h => ?_, fun D' l h3 h4 => ?_⟩
  · have := ha D (Or.inr ⟨h1, h⟩) (a + 1) 0 h2
    omega
  have e : S.push^[a + 1 + l] D' = S.push^[l] c := by
    rw [Function.iterate_add_apply, h4, ← h2, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
  constructor
  · rintro j _ ⟨κ, hκ, rfl⟩ rfl
    have := ha κ (Or.inl hκ) (a + 1 + l + (j + 1)) l (by rw [Function.iterate_add_apply]; exact e)
    omega
  · rintro ⟨u, hu⟩
    have hκ : S.is_metric_interpolant (S.push^[u] D') ∧ _ := ⟨(iterate_push_preserves_interpolant_1 h3.1 h3.2.1 u).2.2.2 h3, hu⟩
    have := ha _ (Or.inl hκ) (a + 1 + l) (u + l) (by
      rw [Function.iterate_add_apply _ u, ← e, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm])
    exact p2 D' (Set.mem_biUnion hκ (Set.mem_biUnion (x := u) (show u ≤ a + 1 + a by omega) ⟨h3, rfl⟩))

end
end ValuedFieldExtensions_6.polynomial_identity_property_1
