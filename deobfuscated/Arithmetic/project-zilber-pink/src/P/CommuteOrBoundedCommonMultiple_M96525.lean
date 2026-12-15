import P.ExistsFractionOfAdjoinEq_M66044

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.rational_matrix_bound
open SiegelGeometry is_admissible_matrix SiegelGeometry.scalar_extension_condition_1
open PolynomialMatrix_4 (ContainsSpecialLinear_1 exists_ring_maps_with_nilpotent_images E Le)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 ht field_height_constant DifferentialHeightData)
open is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation

section
variable {γ γ' ν Φ F : Type} [Fintype γ] [Fintype γ'] [Fintype ν] [Fintype Φ] [Field F] {X Y Y' : ℕ} {κ : γ → F} {x : ν → F}
theorem bounded_evaluation_span_antitone {κ' : γ' → F} (l : Y ≤ Y') (hκ : Set.range κ ⊆ Set.range κ') : bounded_evaluation_span Y' κ' x ≤ bounded_evaluation_span Y κ x :=
  fun _ h => comp_mem_evaluation_span h l hκ id
omit [Fintype γ] [Fintype γ'] [Field F] in
theorem partial_derivative_relations (κ : γ → F) (η : γ' → F) : Set.range κ ⊆ Set.range (Sum.elim κ η) := fun _ ⟨i, e⟩ => ⟨.inl i, e⟩
omit [Fintype γ] [Fintype γ'] [Field F] in
theorem commute_or_bounded_common_multiple (κ : γ → F) (η : γ' → F) : Set.range η ⊆ Set.range (Sum.elim κ η) := fun _ ⟨i, e⟩ => ⟨.inr i, e⟩
theorem refinement_on_sum_coordinates [CharZero F] {y : Φ → F} (h : RationalBoxApproximation X Y (Sum.elim κ (Sum.elim x y)))
    (inj : ∀ φ, Sum.elim (0 : ν → F) φ ∈ bounded_evaluation_span (exists_ring_maps_with_nilpotent_images 4 X) κ (Sum.elim x y) → φ = 0) :
    Module.finrank F (bounded_evaluation_span (exists_ring_maps_with_nilpotent_images 4 X) κ (Sum.elim x y)) = Module.finrank F (bounded_evaluation_span (exists_ring_maps_with_nilpotent_images 4 X) κ x) := by
  have r : ∀ v ∈ bounded_evaluation_span (exists_ring_maps_with_nilpotent_images 4 X) κ (Sum.elim x y), v ∘ .inl ∈ bounded_evaluation_span (exists_ring_maps_with_nilpotent_images 4 X) κ x := fun v h => by
    have := comp_mem_evaluation_span h le_rfl subset_rfl Sum.inl
    rwa [Sum.elim_comp_inl] at this
  let f : bounded_evaluation_span (exists_ring_maps_with_nilpotent_images 4 X) κ (Sum.elim x y) →ₗ[F] bounded_evaluation_span (exists_ring_maps_with_nilpotent_images 4 X) κ x :=
    ⟨⟨fun v => ⟨v.1 ∘ .inl, r _ v.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine (LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun v e => ?_, fun w => ?_⟩).finrank_eq
  · have e' : v.1 = Sum.elim (0 : ν → F) (v.1 ∘ .inr) := funext (Sum.rec (congrFun (congrArg Subtype.val e)) fun _ => rfl)
    exact Subtype.ext (e'.trans (by rw [inj (v.1 ∘ .inr) (by rw [← e']; exact v.2)]; exact Sum.elim_zero_zero))
  · obtain ⟨φ, a⟩ := h.exists_extension_mem_evaluation_span w.2
    exact ⟨⟨_, bounded_evaluation_span_antitone h.le subset_rfl a⟩, rfl⟩
end

theorem height_parameter_estimate_1 {X K j K' : ℕ} {h S B : ℝ} (hX : ContainsSpecialLinear_1 X) (a : h ≤ exists_ring_maps_with_nilpotent_images K (exists_ring_maps_with_nilpotent_images j X) * S) (b : S ≤ exists_ring_maps_with_nilpotent_images 3 X * B) (constantZero_1 : 0 ≤ B)
    (l : K + j + 4 ≤ K') : h ≤ exists_ring_maps_with_nilpotent_images K' X * B := by
  have : exists_ring_maps_with_nilpotent_images K (exists_ring_maps_with_nilpotent_images j X) * exists_ring_maps_with_nilpotent_images 3 X ≤ exists_ring_maps_with_nilpotent_images K' X := ((Le.mul (j := K + j + 3) (fun _ => (PolynomialMatrix_4.map_polynomial_map _ _ _).trans_le
    (PolynomialMatrix_4.refinement_mono_left (by omega) X)) fun _ => PolynomialMatrix_4.refinement_mono_left (by omega) X) hX).trans (PolynomialMatrix_4.refinement_mono_left l X)
  refine (a.trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))).trans ?_
  rw [← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) constantZero_1

theorem rigid_equations_of_spanning_family {g r M n : ℕ} {k : Equ_100} {X α : Type} [Fintype X] {D : BoundedCoefficientFamily g r M k X α} {W : Submodule k (D.field_absolute_value → k)}
    {d : Fin n → D.field_absolute_value → k} (hn : n = Module.finrank k W) (hd : ∀ i, d i ∈ W) (b : D.GaloisRigidEquations d) {u} (hu : u ∈ W)
    (h0 : ∀ p, u (D.c₀, .inl p) = 0) : u = 0 := by
  obtain ⟨I, hI⟩ := b
  let f : W →ₗ[k] Fin n → k := ⟨⟨fun v j => D.characteristic_locus v (I j), fun _ _ => funext fun j => by
    simp [BoundedCoefficientFamily.characteristic_locus, mul_add, Finset.sum_add_distrib]⟩, fun _ _ => funext fun j => by
      simp [BoundedCoefficientFamily.characteristic_locus, Finset.mul_sum, mul_left_comm]⟩
  have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) (by rw [← hn, Module.finrank_fin_fun])).2
    fun w => ⟨∑ i, w i • ⟨d i, hd i⟩, funext fun j => by
      have : ∀ i, f ⟨d i, hd i⟩ j = (1 : Matrix _ _ k) j i := congrFun (congrFun hI j)
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, this]
      simp [Matrix.one_apply]⟩
  exact congrArg Subtype.val ((injective_iff_map_eq_zero f).1 this ⟨u, hu⟩ (funext fun j => by simp [f, BoundedCoefficientFamily.characteristic_locus, h0]))

attribute [local irreducible] PolynomialMatrix_4.E PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images in
theorem exists_quartic_duplication_matrix (finite_type_of_open_fiber_point : H.absolute_value_growth_function_condition (exists_ring_maps_with_nilpotent_images 20)) (t0 : number_field_absolute_value_condition_6) (ite_101 : absolute_value_comparison_condition_5) (t2 : absolute_value_height_condition_3) (en : number_field_polynomial_height_condition_6) (uniform_bound_self_adjoint_integral_matrix : ExtendedRiemannHypothesis_1) (exists_subst_hom_preserving_constant : stabilizer_index_and_conjugate_bounds) : bounded_hypersurface_condition_2 := by
  intro g r M k _ X α _ _ _ _ D N _ ok _ t hW
  obtain ⟨p1, p2, -⟩ := height_constant_parameter_rank_nonneg k hW
  have projection_eq_of_bracket_eq_zero : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have hN := ok.exi_138
  have c0 := ok.card
  have c1 : Fintype.card D.Φ ≤ Fintype.card D.field_absolute_value :=
    Fintype.card_le_of_injective (Prod.map id .inr) (Function.injective_id.prodMap Sum.inr_injective)
  have c2 : Fintype.card (is_admissible_complex_matrix g r M) + Fintype.card X ≤ Fintype.card D.field_absolute_value :=
    Fintype.card_sum.ge.trans (Fintype.card_le_of_injective _ (Prod.mk_right_injective D.c₀))
  have curve_point_vanishing_of_fiber_hypotheses : Fintype.card (α ⊕ Option (Fin 4 × FiniteRelationWitnesses g M)) ≤ Fintype.card (α ⊕ differential_function_condition g r M X) := Fintype.card_le_of_injective
    (Sum.map id fun j => .inl (none, true, j)) (Function.injective_id.sumMap fun _ _ e => by simpa using e)
  obtain ⟨n, hn⟩ : ∃ n, n = exists_ring_maps_with_nilpotent_images 9 N := ⟨_, rfl⟩
  have bounded_range_condition : N ≤ n := hn ▸ PolynomialMatrix_4.term_le_fibre_bound 9 N
  have transfer_invariant_valuation_predicate : ∀ {X : ℕ} {a b B : ℝ}, n ≤ X → a + (field_height_constant k + t + Module.finrank ℚ k) ≤ B → 0 ≤ B → b ≤ exists_ring_maps_with_nilpotent_images 9 N * B →
      a + b + (field_height_constant k + t + Module.finrank ℚ k) ≤ exists_ring_maps_with_nilpotent_images 3 X * B := fun {X a b B} l h1 h2 h3 => by
    have : ((1 + n : ℕ) : ℝ) ≤ exists_ring_maps_with_nilpotent_images 3 X := Nat.cast_le.2 ((show Le 3 X (1 + n) by with_reducible_and_instances repeat' first | exact .measure_singleton_eq_zero le_rfl | exact .measure_singleton_eq_zero ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .bounded_projection_nat_cast (by omega)) ((hN.mono bounded_range_condition).mono l))
    rw [← hn] at h3
    push_cast at this
    nlinarith
  have key : ∀ ρ (γ : Type) [Fintype γ] (κ : γ → k) P, Set.range D.extended_coordinate_values ⊆ Set.range κ → Fintype.card γ + ρ * (2 * N) ≤ n →
      n ≤ P → Module.finrank k (bounded_evaluation_span P κ D.x) < ρ →
      ht D.x ≤ exists_ring_maps_with_nilpotent_images (exists_ring_maps_with_nilpotent_images (99 * ρ) n) P * (ht κ + (field_height_constant k + t + Module.finrank ℚ k)) := by
    intro ρ
    induction ρ with
    | zero => exact fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ ρ ih =>
    intro γ _ κ P hκ h_loc_7326 prime_measure_cutoff rk
    rw [Nat.succ_mul] at h_loc_7326
    have nonarchimedean_sum_le_one_mul := PolynomialMatrix_4.term_le_fibre_bound (99 * ρ) n
    rw [mul_add 99, mul_one, add_comm _ 99, ← PolynomialMatrix_4.map_polynomial_map]
    generalize exists_ring_maps_with_nilpotent_images (99 * ρ) n = a at ih nonarchimedean_sum_le_one_mul ⊢
    generalize ρ * (2 * N) = m at ih h_loc_7326
    have fin : ∀ (γ : Type) [Fintype γ] (κ : γ → k) P (W : Submodule k _) δ Δ φ₀, Set.range D.extended_coordinate_values ⊆ Set.range κ →
        Set.range (D.characteristic_locus δ) ∪ Set.range (D.gaussian_twist_jet δ φ₀ D.c₀) ⊆ Set.range κ → Fintype.card γ + m + N ≤ n → n ≤ P →
        Module.finrank k W < ρ + 1 → bounded_evaluation_span P κ D.x ≤ W → δ ∈ W → δ ≠ 0 → D.automorphy_factor_submodule δ Δ →
        (∀ φ, Sum.elim δ φ ∈ bounded_evaluation_span P κ (Sum.elim D.x (D.admissible_weight_valuation_bound_1 δ)) → φ = φ₀) →
        ht D.x ≤ exists_ring_maps_with_nilpotent_images (a + 4 + 44 * 2 ^ n) P * (ht κ + (field_height_constant k + t + Module.finrank ℚ k)) := by
      intro γ _ κ P W δ Δ φ₀ h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 h_loc_102 un
      have cc : Fintype.card (γ ⊕ D.field_absolute_value ⊕ D.Φ) ≤ n := by rw [Fintype.card_sum, Fintype.card_sum]; omega
      obtain ⟨X, x1, deformed_anticommutator, s⟩ := optional_place_transition (Sum.elim κ (Sum.elim D.x (D.admissible_weight_valuation_bound_1 δ))) 0 ((hN.mono bounded_range_condition).mono h4) (cc.trans h4)
      have l := x1.trans (PolynomialMatrix_4.term_le_fibre_bound 4 X)
      rcases ((bounded_evaluation_span_antitone l subset_rfl).trans abv_100).eq_or_lt with e | e
      · obtain ⟨φ, b⟩ := s.exists_extension_mem_evaluation_span (e.ge h7)
        obtain rfl := un φ (bounded_evaluation_span_antitone l subset_rfl b)
        exact absurd (en _ _ _ k _ _ _ D N κ ok h1 X _ δ Δ φ (hn ▸ h4.trans x1) s h_loc_102 h2 b) h_loc_9582
      · have := Submodule.finrank_lt_finrank_of_lt e
        refine (ih γ κ _ h1 (by omega) (h4.trans l) (by omega)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_)
          (by linarith [exc_101 κ]))
        rw [PolynomialMatrix_4.map_polynomial_map, ← PolynomialMatrix_4.map_polynomial_map (a + 4)]
        exact PolynomialMatrix_4.matrix_diff_mono _ (deformed_anticommutator.trans (PolynomialMatrix_4.refinement_mono_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos cc)) P))
    obtain ⟨b, hb⟩ : ∃ b, b = (a + 4 + 44 * 2 ^ n + 8 + 99) * (2 ^ n + 1) := ⟨_, rfl⟩
    have norm_bound_operator_action : a + 4 + 44 * 2 ^ n + 8 + 99 ≤ b := hb ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have integer_ring_criterion_of_saturation : Fintype.card (γ ⊕ D.field_absolute_value) ≤ n := by rw [Fintype.card_sum]; omega
    refine (exists_uniform_homogeneous_map_bound finite_type_of_open_fiber_point hW (κ := κ) (x := D.x) id (K := b + 17) ((hN.mono bounded_range_condition).mono prime_measure_cutoff) integer_ring_criterion_of_saturation prime_measure_cutoff
      (fun v _ e => by simpa using e) fun X Y B x1 s fr hB => ?_).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2
        (PolynomialMatrix_4.refinement_mono_left ((show Le 99 a _ by rw [hb]; with_reducible_and_instances repeat' first | exact .measure_singleton_eq_zero le_rfl | exact .measure_singleton_eq_zero ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .bounded_projection_nat_cast (by omega)) ((hN.mono bounded_range_condition).mono nonarchimedean_sum_le_one_mul)) P)) (by linarith [exc_101 κ]))
    have measure_element := prime_measure_cutoff.trans x1
    have l := PolynomialMatrix_4.term_le_fibre_bound 4 X
    have vector_submodule_of_matrix : ht κ + 1 ≤ B := by linarith
    have constantZero_1 : 0 ≤ B := by linarith [exc_101 κ]
    replace rk := (Submodule.finrank_mono (bounded_evaluation_span_antitone (x := D.x) (x1.trans l) (subset_refl (Set.range κ)))).trans_lt rk
    have first_factor_relation_of_product := t0 _ _ _ k _ _ _ D N κ ok hκ X Y (bounded_range_condition.trans measure_element) s
    by_cases z : bounded_evaluation_span (exists_ring_maps_with_nilpotent_images 4 X) κ D.x = ⊥
    · refine ((height_comp_injective_le (Sum.elim κ D.x) Sum.inr_injective).trans (s.ht .inl fun v wed_100 e => ?_)).trans (mul_le_mul
        (Nat.cast_le.2 (PolynomialMatrix_4.refinement_mono_left (by omega) X)) vector_submodule_of_matrix (by linarith [exc_101 (Sum.elim κ D.x ∘ .inl)]) (Nat.cast_nonneg _))
      have e' : v = Sum.elim (0 : γ → k) (v ∘ .inr) := funext (Sum.rec (congrFun e) fun _ => rfl)
      rw [e', show v ∘ .inr = 0 from z.le (mem_span_iff_zero_extension.2 (by rw [← e']; exact finite_submodule_antitone s.le wed_100))]
      exact Sum.elim_zero_zero
    rcases uniform_bound_self_adjoint_integral_matrix _ _ _ k _ _ _ D N κ ok hκ _ B z first_factor_relation_of_product fr vector_submodule_of_matrix with ⟨δ, d1, d2, d3, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc⟩ | ⟨q, d, d1, d2, d3, analytic_complexity_bound⟩
    · obtain ⟨Δ, hΔ⟩ := first_factor_relation_of_product δ d1
      have z0 : (0 : k) ∈ Set.range (Sum.elim κ (D.admissible_weight_valuation_bound_1 δ)) := partial_derivative_relations _ _ (hκ ⟨.inr (some (2, D.c₀.1 none)), rfl⟩)
      refine height_parameter_estimate_1 s.exi_138 (fin _ (Sum.elim κ (D.admissible_weight_valuation_bound_1 δ)) _ _ δ Δ 0 (hκ.trans (partial_derivative_relations _ _)) (by
        rw [d3, analytic_complexity_bound]; rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> exact z0) (by rw [Fintype.card_sum]; omega) (measure_element.trans l) rk
        (bounded_evaluation_span_antitone le_rfl (partial_derivative_relations _ _)) d1 d2 hΔ fun φ h => funext fun j => ?_) (by rw [height_sum_elim_1]; exact transfer_invariant_valuation_predicate measure_element hB constantZero_1 valuation_bound_of_zero_free_polydisc) constantZero_1 (by omega)
      have := h _ ((weighted_bounds_subst (.inr (.inr j)) (.inl (.inr j))).mono (le_trans (by norm_num) (s.exi_138.exists_ring_maps_with_nilpotent_images 4))) (by simp)
      rw [homogeneous_derivative_sub_smul, coordinate_vanishes_on_variable, coordinate_vanishes_on_variable] at this
      exact (sub_zero _).symm.trans this
    choose Δ hΔ using fun i => first_factor_relation_of_product _ (d2 i)
    have mul_106 := hκ.trans (partial_derivative_relations κ (D.characteristic_locus (d 0)))
    have inj : ∀ φ, Sum.elim (0 : D.field_absolute_value → k) φ ∈ bounded_evaluation_span (exists_ring_maps_with_nilpotent_images 9 (exists_ring_maps_with_nilpotent_images 4 X)) (Sum.elim κ (D.characteristic_locus (d 0))) (Sum.elim D.x (D.admissible_weight_valuation_bound_1 (d 0))) →
        φ = 0 := fun φ h => funext fun j => (mul_eq_zero.1 (congrFun (rigid_equations_of_spanning_family d1 d2 d3 (ite_101 _ _ _ k _ _ _ D N κ ok hκ _ _ _ _ _ φ
          ((bounded_range_condition.trans measure_element).trans l) (by omega) (d2 0) (hΔ 0) (Set.union_subset (partial_derivative_relations _ _) (commute_or_bounded_common_multiple _ _)) h) fun _ => rfl)
          (j.1, .inr j.2))).resolve_left fun e => Finset.prod_ne_zero_iff.2 (fun o _ => zpow_ne_zero _ (j.1.2 o))
            ((ok.x j.1 (.inr j.2)).symm.trans (congrArg Subtype.val e))
    rw [PolynomialMatrix_4.map_polynomial_map] at inj
    have exists_square_decomposition_of_quartic := measure_element.trans (PolynomialMatrix_4.term_le_fibre_bound (9 + 4) X)
    have cc : Fintype.card ((γ ⊕ is_admissible_complex_matrix g r M) ⊕ D.field_absolute_value ⊕ D.Φ) ≤ n := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]; omega
    refine height_parameter_estimate_1 s.exi_138 (exists_uniform_homogeneous_map_bound finite_type_of_open_fiber_point hW (κ := Sum.elim κ (D.characteristic_locus (d 0))) (x := Sum.elim D.x (D.admissible_weight_valuation_bound_1 (d 0))) .inl
      (K := a + 4 + 44 * 2 ^ n + 8) (s.exi_138.exists_ring_maps_with_nilpotent_images (9 + 4)) cc exists_square_decomposition_of_quartic
      (fun v wed_100 e => ?_) fun X' Y' B' mixed_anticommutator_eq_scaled_delta s' fr' hB' => ?_)
      (by rw [height_sum_elim_1]; exact transfer_invariant_valuation_predicate measure_element hB constantZero_1 analytic_complexity_bound) constantZero_1 (by omega)
    · have e' : v = Sum.elim (0 : γ ⊕ is_admissible_complex_matrix g r M → k) (Sum.elim (0 : D.field_absolute_value → k) (v ∘ .inr ∘ .inr)) :=
        funext (Sum.rec (fun i => congrFun e (.inl i)) (Sum.rec (fun i => congrFun e (.inr i)) fun _ => rfl))
      rw [e', inj (v ∘ .inr ∘ .inr) (mem_span_iff_zero_extension.2 (by rw [← e']; exact wed_100)), Sum.elim_zero_zero, Sum.elim_zero_zero]
    have exi_119 := mixed_anticommutator_eq_scaled_delta.trans (PolynomialMatrix_4.term_le_fibre_bound 4 X')
    have le := bounded_evaluation_span_antitone (x := D.x) ((PolynomialMatrix_4.refinement_mono_left (by norm_num : 4 ≤ 9 + 4) X).trans exi_119) (partial_derivative_relations κ (D.characteristic_locus (d 0)))
    have h_le_5114 : 0 ≤ B' := by linarith [exc_101 (Sum.elim κ (D.characteristic_locus (d 0)))]
    rcases le.eq_or_lt with e | e
    · choose φ hφ using fun i => s'.exists_extension_mem_evaluation_span (e.ge (d2 i))
      replace hφ := fun i => bounded_evaluation_span_antitone s'.le subset_rfl (hφ i)
      obtain ⟨S, -, hS⟩ := t2 _ _ _ k _ _ _ D N _ ok mul_106 _ _ _ (hΔ 0) (commute_or_bounded_common_multiple _ _) (bounded_evaluation_span_antitone (hn ▸ exists_square_decomposition_of_quartic.trans exi_119) subset_rfl (hφ 0))
      have hγ := exists_subst_hom_preserving_constant _ _ _ k _ _ _ D N _ ok mul_106 _ B' q d φ (by
        rw [refinement_on_sum_coordinates s' fun φ h => inj φ (bounded_evaluation_span_antitone exi_119 subset_rfl h), e, d1]) (fun i => ⟨hφ i, _, hΔ i⟩) d3 (commute_or_bounded_common_multiple _ _)
        (fun c => funext fun χ => Subtype.ext ((hS c χ).trans (hS _ χ).symm)) fr' (by linarith)
      refine height_parameter_estimate_1 s'.exi_138 (fin _ (Sum.elim (Sum.elim κ (D.characteristic_locus (d 0))) (D.gaussian_twist_jet (d 0) (φ 0) D.c₀)) _ _ _ _ (φ 0)
        (mul_106.trans (partial_derivative_relations _ _)) (Set.union_subset ((commute_or_bounded_common_multiple _ _).trans (partial_derivative_relations _ _)) (commute_or_bounded_common_multiple _ _))
        (by rw [Fintype.card_sum, Fintype.card_sum]; omega) (exists_square_decomposition_of_quartic.trans exi_119) rk ((bounded_evaluation_span_antitone le_rfl (partial_derivative_relations _ _)).trans le) (d2 0)
        (fun e => by obtain ⟨I, hI⟩ := d3; simpa [e, BoundedCoefficientFamily.characteristic_locus] using congrFun (congrFun hI 0) 0) (hΔ 0)
        fun ψ h => sub_eq_zero.1 (inj _ ?_)) (by rw [height_sum_elim_1]; exact transfer_invariant_valuation_predicate (exists_square_decomposition_of_quartic.trans mixed_anticommutator_eq_scaled_delta) hB' h_le_5114 hγ) h_le_5114 le_rfl
      convert bounded_evaluation_span_antitone exi_119 subset_rfl (sub_mem (bounded_evaluation_span_antitone le_rfl (partial_derivative_relations _ _) h) (hφ 0)) using 1
      exact funext (Sum.rec (fun _ => (sub_self _).symm) fun _ => rfl)
    · have := Submodule.finrank_lt_finrank_of_lt e
      exact height_parameter_estimate_1 s'.exi_138 (ih _ _ _ mul_106 (by rw [Fintype.card_sum]; omega) (exists_square_decomposition_of_quartic.trans exi_119) (by omega))
        (hB'.trans (le_mul_of_one_le_left h_le_5114 (Nat.one_le_cast.2 (le_trans (by norm_num) (s'.exi_138.exists_ring_maps_with_nilpotent_images 3))))) h_le_5114 (by omega)
  have b : 65536 ≤ N := hN
  have evr_100 : Fintype.card (α ⊕ Option (Fin 4 × FiniteRelationWitnesses g M)) ≤ N := by omega
  have blm_100 : Fintype.card D.field_absolute_value + 1 ≤ N := by omega
  have def_100 : exists_ring_maps_with_nilpotent_images (99 * (Fintype.card D.field_absolute_value + 1)) n ≤ E 2 N := by
    rw [hn, PolynomialMatrix_4.map_polynomial_map]
    exact (PolynomialMatrix_4.refinement_mono_left (by omega) N).trans (PolynomialMatrix_4.iterated_finite_family_bound hN (show Fintype.card D.field_absolute_value + 2 ≤ N by omega))
  refine (key (Fintype.card D.field_absolute_value + 1) _ D.extended_coordinate_values n subset_rfl (((show Le 9 N _ from .add (.measure_singleton_eq_zero evr_100) (.mul (.measure_singleton_eq_zero blm_100)
    (.mul .exists_exponential_counting_parameters (.measure_singleton_eq_zero le_rfl)))) hN).trans hn.ge) le_rfl (Nat.lt_succ_of_le ((Submodule.finrank_le _).trans_eq
    (Module.finrank_fintype_fun_eq_card k)))).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by linarith [exc_101 D.extended_coordinate_values]))
  exact ((PolynomialMatrix_4.refinement_mono_left def_100 n).trans (PolynomialMatrix_4.matrix_diff_mono _ ((PolynomialMatrix_4.term_le_fibre_bound _ n).trans def_100))).trans_eq (PolynomialMatrix_4.growth_succ_1 2 N).symm

end differentiable_function_integral_estimate.rational_matrix_bound
