import P.ExistsBalancingAutomorphism_M38880

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_index_list_1
open finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations finite_scale_index.IntegralValuations.P finite_scale_index.ValuationLinearAlgebra
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext
open matrix_coordinate_polynomial (IsRationalIsomorphismWithDenominators)
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p j N : ℕ} {f : T.R} {w w' : ValuationSubring T.Ω} {A : Subgroup T.G} {g γ β : T.G}
  {s s' : ℂˣ} {Φ Φ' : InvariantTensorStabilizer T} {x : T.X} {I : FiniteRelationWitnesses m} {τ : determinant_product_equations T} {𝓗 : Set T.G}

theorem exists_common_weight_family (G : PairedRepresentationBounds m V p) {ι : Type} [Fintype ι] (y : ι → T.R) (a : ∀ i, y i ∈ T.exists_base_coordinates_of_galois_stable_line (m.Γ ⊓ exists_alg_equiv_of_fixed_values g m.Γ) ∧ T.ideal_tuple_condition j (y i))
    (n : reindex_sigma_of_admissible m m g⁻¹ < Fintype.card ι) : ∃ (k : ℕ) (c : ι → m.A V ⊤), (∀ i, T.ideal_tuple_condition k (c i).1) ∧ (∃ i, c i ∉ m.map_aeval_eq_zero_of_ker_le V ⊤) ∧
      ∀ s Φ, Int_100 s g Φ → ∑ i, Φ (c i).1 * y i = 0 := by
  obtain ⟨k, c, d, u, e⟩ := rel G (arithmetic_family_mem g⁻¹) (fun i => T.ρ g (y i)) (fun i => ⟨fun γ l => by
    rw [← rho_mul_apply, show γ * g = g * (g⁻¹ * γ * g⁻¹⁻¹) by group, rho_mul_apply,
      (a i).1 (g⁻¹ * γ * g⁻¹⁻¹) ⟨l.2, show g * (g⁻¹ * γ * g⁻¹⁻¹) * g⁻¹ ∈ m.Γ by simpa [mul_assoc] using l.1⟩], ideal_tuple_condition_action (a i).2⟩)
    (by rwa [Subgroup.inf_relIndex_left])
  refine ⟨k, c, d, u, fun s Φ b => hypersurface_adjoint_relation fun x => ?_⟩
  have := congrArg (fun f => s.1 ^ k * T.ev (g • x) f) e
  simp only [map_sum, map_mul, T.eval_smul_transform, map_zero, mul_zero, Finset.mul_sum, b _ _] at this ⊢
  exact (Finset.sum_congr rfl fun i _ => by rw [← mul_assoc]; exact congrArg (· * _) (d i s _)).trans this
theorem FinitaryPlaceInvolution.le (G : PairedRepresentationBounds m V p) (b : Int_100 s g Φ) (h : FinitaryPlaceInvolution m V p Φ w) : p ^ T.n ≤ reindex_sigma_of_admissible m m g⁻¹ := le_of_not_gt fun n => by
  obtain ⟨-, -, d, μ, a, h⟩ := h
  obtain ⟨k, c, e, ⟨i, u⟩, r⟩ := exists_common_weight_family G μ (fun i => ⟨mem_span_of_mem_bounded inf_le_left (m.mem_of_mem_function_space (a i).1), (a i).2⟩) (by simpa using n)
  exact u (h k c e (by simp [r s Φ b]) i)
theorem primitive_extension_bound (G : PairedRepresentationBounds m V p) (n : reindex_sigma_of_admissible m m g⁻¹ < 2 * p ^ T.n) {d d' e e' : ℕ} {μ μ' : (Fin T.n → Fin p) → T.R} {u u' : T.R}
    (a : ∀ i, μ i ∈ m.A V ⊤ ∧ T.ideal_tuple_condition d (μ i)) (a' : ∀ i, μ' i ∈ m.A V ⊤ ∧ T.ideal_tuple_condition d' (μ' i)) (b : u ∈ T.exists_base_coordinates_of_galois_stable_line (m.Γ ⊓ exists_alg_equiv_of_fixed_values g m.Γ))
    (b' : u' ∈ T.exists_base_coordinates_of_galois_stable_line (m.Γ ⊓ exists_alg_equiv_of_fixed_values g m.Γ)) (l : T.ideal_tuple_condition e u) (l' : T.ideal_tuple_condition e' u') (q : d' + e' = d + e) : ∃ (k : ℕ) (c c' : _ → m.A V ⊤),
      (∀ i, T.ideal_tuple_condition k (c i).1) ∧ (∀ i, T.ideal_tuple_condition k (c' i).1) ∧ ((∀ i, c i ∈ m.map_aeval_eq_zero_of_ker_le V ⊤) → ¬ ∀ i, c' i ∈ m.map_aeval_eq_zero_of_ker_le V ⊤) ∧ ∀ s Φ, Int_100 s g Φ →
        T.ι u * T.ι (∑ i, Φ (c i).1 * μ i) = -(T.ι u' * T.ι (∑ i, Φ (c' i).1 * μ' i)) := by
  obtain ⟨k, c, h, ⟨i, v⟩, r⟩ := exists_common_weight_family G (j := d + e) (Sum.elim (μ · * u) (μ' · * u')) (by
    rintro (i | i)
    exacts [⟨(ThetaLevelHypotheses _).mul_mem (mem_span_of_mem_bounded inf_le_left (m.mem_of_mem_function_space (a i).1)) b, total_degree_mul_le_of_add_le (a i).2 l⟩,
      ⟨(ThetaLevelHypotheses _).mul_mem (mem_span_of_mem_bounded inf_le_left (m.mem_of_mem_function_space (a' i).1)) b', q ▸ total_degree_mul_le_of_add_le (a' i).2 l'⟩]) (by simpa [two_mul] using n)
  refine ⟨k, c ∘ .inl, c ∘ .inr, fun _ => h _, fun _ => h _, fun y z => v (i.rec y z), fun s Φ b => eq_neg_of_add_eq_zero_left ?_⟩
  rw [← map_mul, ← map_mul, ← map_add, ← map_zero T.ι, ← r s Φ b, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  congr 2 <;> exact Finset.sum_congr rfl fun _ _ => by simp only [Function.comp, Sum.elim_inl, Sum.elim_inr]; ring
theorem linear_combination_mem_valuation (u : m.ValuationIntegralityCriterion V w) (v : m.ValuationIntegralityCriterion V (bilinear_operation_bound Φ w)) {ι : Type} [Fintype ι] {μ : ι → T.R} (a : ∀ i, μ i ∈ m.A V ⊤) (c : ι → m.A V ⊤) :
    T.ι (∑ i, Φ (c i).1 * μ i) ∈ w ∧ ((∀ i, c i ∈ m.map_aeval_eq_zero_of_ker_le V ⊤) → w.valuation (T.ι (∑ i, Φ (c i).1 * μ i)) < 1) := by
  simp only [map_sum, map_mul T.ι]
  exact ⟨sum_mem fun i _ => mul_mem (mem_pullback_iff.1 (v _).1) (u ⟨_, a i⟩).1, fun h => w.valuation.map_sum_lt one_ne_zero fun i _ =>
    small (valuation_transform_lt_one_iff.1 ((v _).2.2 (h i))) (u ⟨_, a i⟩).1⟩
theorem exists_rescaled_parameter_bounds (G : PairedRepresentationBounds m V p) (n : reindex_sigma_of_admissible m m g⁻¹ < 2 * p ^ T.n) (b : Int_100 s g Φ) (b' : Int_100 s' g Φ') (h : FinitaryPlaceInvolution m V p Φ w) (h' : FinitaryPlaceInvolution m V p Φ' w')
    (a : f ∈ T.exists_base_coordinates_of_galois_stable_line (m.Γ ⊓ exists_alg_equiv_of_fixed_values g m.Γ)) (l : T.ideal_tuple_condition j f) (o : T.ι f ∈ w) (k : w'.valuation (T.ι f) < 1) : w.valuation (T.ι f) < 1 := by
  obtain ⟨u, v, d, μ, r, h⟩ := h
  obtain ⟨u', v', d', μ', r', h'⟩ := h'
  obtain ⟨i, z⟩ := exists_coordinate_valuation_one G u
  have z' : w'.valuation (T.ι (m.z i)) = 1 := u'.exists_adjoin_coeffs_of_valuation_cover (a := projective_filtration_family m V i) fun y => ((u _).2.2 y).ne z
  have t := fun k => (ThetaLevelHypotheses _).pow_mem (mem_span_of_mem_bounded (H := m.Γ) (A := m.Γ ⊓ exists_alg_equiv_of_fixed_values g m.Γ) inf_le_left (m.mem_subgroup_space_of_mem_top i)) k
  obtain ⟨e, c, c', d1, d2, q, y⟩ := primitive_extension_bound G n r r' ((ThetaLevelHypotheses _).mul_mem a (t d')) (t (d + j)) (total_degree_mul_le_of_add_le l (ideal_tuple_pow i d')) (ideal_tuple_pow i (d + j)) (by ring)
  have s1 := h' e c' d2 (by
    have := small (small k (pow_mem (mixed_monomial_reconstruction u' i) d')) (linear_combination_mem_valuation u' v' (fun i => (r i).1) c).1
    rw [← map_pow, ← map_mul T.ι, y s' Φ' b'] at this
    simpa only [Valuation.map_neg, map_mul, map_pow, z', one_pow, one_mul] using this)
  refine valuation_eval_var_lt_one o fun o => q (h e c d1 ?_) s1
  have := homogeneous_system_change_of_basis (pow_mem (mixed_monomial_reconstruction u i) (d + j)) ((linear_combination_mem_valuation u v (fun i => (r' i).1) c').2 s1)
  rw [← map_pow, ← Valuation.map_neg, ← y s Φ b] at this
  simpa only [map_mul, map_pow, z, o, one_pow, one_mul] using this
theorem lie_102 (h : IsRationalIsomorphismWithDenominators m.Γ 𝓗 N) (a : g ∈ 𝓗) : reindex_sigma_of_admissible m m g⁻¹ < N ∧ ∀ β ∈ 𝓗, N ≤ reindex_sigma_of_admissible m m g⁻¹ + reindex_sigma_of_admissible m m β⁻¹ → ∃ γ ∈ m.Γ, β * γ * g⁻¹ ∈ m.Γ := by
  obtain ⟨h, S, n, k⟩ := h
  choose! t t1 t2 using k
  have e : ∀ a ∈ 𝓗, ∀ b ∈ 𝓗, t a = t b → a⁻¹ * b ∈ m.Γ := fun a x b y z => by
    simpa [mul_assoc, z] using mul_mem (inv_mem (t2 a x)) (t2 b y)
  let φ : ∀ β ∈ 𝓗, CartierOperator m.Γ (exists_alg_equiv_of_fixed_values β⁻¹ m.Γ) → S := fun β b q => ⟨t (q.out * β), t1 _ (h β b _ q.out.2).1⟩
  have i : ∀ β b, Function.Injective (φ β b) := fun β b q q' z => by
    rw [← q.out_eq, ← q'.out_eq]
    exact QuotientGroup.eq.2 (show β⁻¹ * (q.out⁻¹ * q'.out : m.Γ) * β⁻¹⁻¹ ∈ m.Γ by
      simpa [mul_assoc] using e _ (h β b _ q.out.2).1 _ (h β b _ q'.out.2).1 (congrArg Subtype.val z))
  refine ⟨(Nat.card_le_card_of_injective _ (i g a)).trans_lt (by simpa using n), fun β b l => by_contra fun z => l.not_gt ?_⟩
  have := Finite.of_injective _ (i g a)
  have := Finite.of_injective _ (i β b)
  refine Nat.card_sum.symm.trans_lt ((Nat.card_le_card_of_injective _ ((i g a).sumElim (i β b) fun q q' y => z ⟨_,
    e _ (h β b _ q'.out.2).1 _ (h g a _ q.out.2).1 (congrArg Subtype.val y.symm), ?_⟩)).trans_lt (by simpa using n))
  simpa [mul_assoc] using mul_mem (inv_mem q'.out.2) q.out.2
theorem FinitaryPlaceInvolution.aeval_preserves_congruence (h : FinitaryPlaceInvolution m V p Φ w) (a : γ ∈ m.Γ) (e : ∀ f ∈ m.A V ⊤, T.ρ γ (Φ' f) = Φ f) : FinitaryPlaceInvolution m V p Φ' (bilinear_operation_bound (T.ρ γ) w) := by
  obtain ⟨u, v, d, μ, r, h⟩ := h
  refine ⟨integrality_of_group_action u a, fun b => ?_, d, μ, r, fun k c l y => h k c l ?_⟩
  · simpa only [mem_pullback_iff, valuation_transform_lt_one_iff, e _ b.2] using v b
  · simpa only [map_sum (T.ρ γ), map_mul (T.ρ γ), e _ (c _).2, m.mem_of_mem_function_space (r _).1 γ a] using valuation_transform_lt_one_iff.1 y
theorem lift_unique_of_jacobian (G : PairedRepresentationBounds m V p) (B : IsRationalIsomorphismWithDenominators m.Γ 𝓗 (2 * p ^ T.n)) (a : g ∈ 𝓗) (a' : β ∈ 𝓗) (b : Int_100 s g Φ) (b' : Int_100 s' β Φ') (h : FinitaryPlaceInvolution m V p Φ w)
    (h' : FinitaryPlaceInvolution m V p Φ' w') : ∃ γ ∈ m.Γ, β * γ * g⁻¹ ∈ m.Γ ∧ ∀ j, ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line (m.Γ ⊓ exists_alg_equiv_of_fixed_values g m.Γ), T.ideal_tuple_condition j f → T.ι f ∈ w →
      w'.valuation (T.ι (T.ρ γ f)) < 1 → w.valuation (T.ι f) < 1 := by
  obtain ⟨γ, k, l⟩ := (lie_102 B a).2 β a' (two_mul (p ^ T.n) ▸ add_le_add (h.le G b) (h'.le G b'))
  refine ⟨γ, k, l, fun j f c d o y => exists_rescaled_parameter_bounds G (lie_102 B a).1 b (integral_realization_translate b' g) h (h'.aeval_preserves_congruence k fun f r => ?_) c d o (valuation_transform_lt_one_iff.2 y)⟩
  rw [AlgEquiv.trans_apply, ← rho_mul_apply, ← realization_intertwines_conjugate_action b', show β * (γ * (g⁻¹ * β)) * β⁻¹ = β * γ * g⁻¹ by group, m.mem_of_mem_function_space r _ l]
theorem exists_scalar_inverse_factorization (G : PairedRepresentationBounds m V p) (u : m.ValuationIntegralityCriterion V w) (h : w.valuation (T.ι f) < 1) : ∃ c : Alg_100, V.valuation (c : ℂ) < 1 ∧
    T.ι (algebraMap Alg_100 T.R c⁻¹ * f) ∈ w ∧ f = algebraMap Alg_100 T.R c * (algebraMap Alg_100 T.R c⁻¹ * f) := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨c, e⟩ := G.val u (T.ι f)
  refine ⟨c, (u.valuation_map_lt_one_iff_2 c).1 (e ▸ h), ?_, ?_⟩
  · rw [map_mul, show T.ι _ = _ from map_inv₀ (T.ι.comp (algebraMap Alg_100 T.R)) c, inv_mul_eq_div]; exact exists_monic_division_degree_bound e.le
  · by_cases z : c = 0
    · simpa [z] using e
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ z, map_one, one_mul]
theorem DualLieFrames.exists_approx_of_decomposition_invariant (G : PairedRepresentationBounds m V p) (n : reindex_sigma_of_admissible m m g⁻¹ < 2 * p ^ T.n) (b : Int_100 s g Φ) (F : DualLieFrames m V p Φ w) (h : FinitaryPlaceInvolution m V p Φ w) :
    padic_operator_condition m V w (m.Γ ⊓ exists_alg_equiv_of_fixed_values g m.Γ) := by
  intro γ a k
  obtain ⟨u, v, d, μ, r, h⟩ := h
  obtain ⟨i, z⟩ := exists_coordinate_valuation_one G u
  have z' := F.valuation_map_eq_one_1 z
  let E := T.ext (T.ρ γ).toRingEquiv
  have eι : ∀ f, E (T.ι f) = T.ι (T.ρ γ f) := ext_apply_inclusion _
  have shifted_commutator_sandwich_eq_zero : ∀ j, ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line (m.Γ ⊓ exists_alg_equiv_of_fixed_values g m.Γ), T.ideal_tuple_condition j f → T.ι f ∈ w →
      E (T.ι f) ∈ w ∧ (w.valuation (T.ι f) = 1 → w.valuation (E (T.ι f)) = 1) := fun j f c l o => by
    obtain ⟨t, e, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := projective_image_valuation G inf_le_left u c o l
    have integral_polynomial_hypothesis_of_aux_conditions := bounded_doubled_coordinates (map_mem_valuation_subring_of_integrality u (convergent_power_series a e1)) fun y => (k t e e1 e2 y).ne spe_100
    have eval_zero_combination_eq_sq := map_mem_valuation_subring_of_integrality u (convergent_power_series a finite_prime_condition_of_max_valuation_diff)
    have h_loc_14860 := k _ _ finite_prime_condition_of_max_valuation_diff (total_degree_mul_le_of_add_le e2 l)
    simp only [map_mul (T.ρ γ), map_mul T.ι, valuation_mul_of_left_eq_one integral_polynomial_hypothesis_of_aux_conditions, valuation_mul_of_left_eq_one spe_100] at eval_zero_combination_eq_sq h_loc_14860
    exact (eι f).symm ▸ ⟨mem_of_valuation_one_of_mul_mem integral_polynomial_hypothesis_of_aux_conditions eval_zero_combination_eq_sq, fun y => bounded_doubled_coordinates (mem_of_valuation_one_of_mul_mem integral_polynomial_hypothesis_of_aux_conditions eval_zero_combination_eq_sq) fun q => (h_loc_14860 q).ne y⟩
  have mul_106 := fun l => shifted_commutator_sandwich_eq_zero 1 _ (fixed_of_conjugate_fixed b (m.mem_subgroup_space_of_mem_top l)) ((ideal_tuple_map b).2 (m.map_zeta_ratio_inv_action l)) (F.mem l)
  let ξ := fun l => T.ι (Φ (m.z l)) * (T.ι (Φ (m.z i)))⁻¹
  haveI : Nonempty m.κ := ⟨i⟩
  obtain ⟨l, homogeneous_relation_matrix⟩ := Finite.exists_max fun l => w.valuation (E (ξ l) - ξ l)
  set M := w.valuation (E (ξ l) - ξ l) with hM
  have scaled_det_eq_of_mem_span : ∀ x y, x ∈ w → w.valuation y ≤ M → w.valuation (x * y) ≤ M := fun x y q t =>
    (map_mul _ x y).trans_le ((mul_le_mul' (diagonal_exponent_le_add_one q) t).trans_eq (one_mul M))
  let S : Subring T.Ω :=
    { carrier := {y | y ∈ w ∧ E y ∈ w ∧ w.valuation (E y - y) ≤ M}
      mul_mem' := fun {x y} q t => ⟨mul_mem q.1 t.1, map_mul E x y ▸ mul_mem q.2.1 t.2.1, by
        rw [map_mul E, show E x * E y - x * y = E x * (E y - y) + y * (E x - x) by ring]
        exact w.valuation.map_add_le (scaled_det_eq_of_mem_span _ _ q.2.1 t.2.2) (scaled_det_eq_of_mem_span _ _ t.1 q.2.2)⟩
      one_mem' := ⟨one_mem _, by simp, by simp⟩
      add_mem' := fun {x y} q t => ⟨add_mem q.1 t.1, map_add E x y ▸ add_mem q.2.1 t.2.1, by
        rw [map_add E, add_sub_add_comm]; exact w.valuation.map_add_le q.2.2 t.2.2⟩
      zero_mem' := ⟨zero_mem _, by simp, by simp⟩
      neg_mem' := fun {x} q => ⟨neg_mem q.1, map_neg E x ▸ neg_mem q.2.1, by
        rw [map_neg E, ← neg_sub', Valuation.map_neg]; exact q.2.2⟩ }
  have can : ∀ D ∈ S, w.valuation D = 1 → ∀ y, E y ∈ w → y * D ∈ S → y ∈ S := fun D q t y o e => ⟨mem_of_valuation_one_of_mul_mem t (mul_comm y D ▸ e.1), o, by
    rw [← valuation_mul_of_left_eq_one t, show D * (E y - y) = (E (y * D) - y * D) - E y * (E D - D) by rw [map_mul]; ring]
    exact w.valuation.map_sub_le e.2.2 (scaled_det_eq_of_mem_span _ _ o q.2.2)⟩
  have complex_transform_relation : ∀ f ∈ m.A V ⊤, T.ι f ∈ S := fun f q => by
    have : E (T.ι f) = T.ι f := (eι f).trans (congrArg _ (m.mem_of_mem_function_space q γ a))
    exact ⟨(u ⟨f, q⟩).1, this.symm ▸ (u ⟨f, q⟩).1, by simp [this]⟩
  have ist_101 := (is_unit_at_iff_valuation_eq_one.1 z').2.2
  have ite_101 : E (T.ι (Φ (m.z i)))⁻¹ ∈ w := map_inv₀ E _ ▸ (is_unit_at_iff_valuation_eq_one.1 ((mul_106 i).2 z')).2.2
  have h_mem_1409 : ∀ f ∈ m.A V ⊤, exists_ring_maps_with_nilpotent_images (T.ι.comp (Φ : T.R →+* T.R)) (T.ι (Φ (m.z i)))⁻¹ f ∈ S := m.generated_subring_le (S := S.comap _)
    (fun c q => by rw [Subring.mem_comap, refinement_eq_mul_pow _ _ (algebra_map_mem_level_zero c)]; simpa using complex_transform_relation _ (m.derivation_variable_mem_supported q)) fun l => by
      rw [Subring.mem_comap, refinement_eq_mul_pow _ _ (m.map_zeta_ratio_inv_action l), pow_one]
      exact ⟨mul_mem (F.mem l) ist_101, map_mul E _ _ ▸ mul_mem (mul_106 l).1 ite_101, homogeneous_relation_matrix l⟩
  have key : ∀ j, ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line (m.Γ ⊓ exists_alg_equiv_of_fixed_values g m.Γ), T.ideal_tuple_condition j f → T.ι f ∈ w → T.ι f ∈ S := fun j f c t o => by
    obtain ⟨e, c, c', d1, d2, q, y⟩ := primitive_extension_bound G n r r c ((ThetaLevelHypotheses _).pow_mem (mem_span_of_mem_bounded inf_le_left (m.mem_subgroup_space_of_mem_top i)) j) t (ideal_tuple_pow i j) rfl
    replace y := y s Φ b
    have cont_diff_at_smul_fderiv_apply : ∀ c : _ → m.A V ⊤, (∀ a, T.ideal_tuple_condition e (c a).1) → T.ι (∑ a, Φ (c a).1 * μ a) * (T.ι (Φ (m.z i)))⁻¹ ^ e ∈ S := fun c d => by
      rw [map_sum, Finset.sum_mul]
      refine sum_mem fun a _ => ?_
      convert mul_mem (h_mem_1409 _ (c a).2) (complex_transform_relation _ (r a).1) using 1
      rw [refinement_eq_mul_pow _ _ (d a), map_mul]; exact mul_right_comm _ _ _
    refine can _ (cont_diff_at_smul_fderiv_apply c d1) ?_ _ (shifted_commutator_sandwich_eq_zero j f ‹_› t o).1 ?_
    · rw [map_mul, bounded_doubled_coordinates (linear_combination_mem_valuation u v (fun i => (r i).1) c).1 fun x => q (h e c d1 x) (h e c' d2 ?_)]
      · simp [z']
      · simpa only [y, Valuation.map_neg, map_mul w.valuation, map_pow, z, one_pow, one_mul] using homogeneous_system_change_of_basis o x
    · rw [← mul_assoc, y, neg_mul, mul_assoc]; exact neg_mem (mul_mem (complex_transform_relation _ (pow_mem (m.coordinate_mem_of_irreducible_chart V i) j)) (cont_diff_at_smul_fderiv_apply c' d2))
  obtain ⟨c, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_scalar_inverse_factorization G u (F.fr l i)
  have y := (mul_mem (key _ _ ((ThetaLevelHypotheses _).mul_mem ((ThetaLevelHypotheses _).algebraMap_mem _) (similitude_restriction_mem_intersection b l i).2) (weight_algebra_map_mul _ (similitude_restriction_mem_intersection b l i).1) c2)
    (can _ (key 1 _ (fixed_of_conjugate_fixed b (m.mem_subgroup_space_of_mem_top i)) ((ideal_tuple_map b).2 (m.map_zeta_ratio_inv_action i)) (F.mem i)) z' _ ite_101 (by
      rw [inv_mul_cancel₀ (is_unit_at_iff_valuation_eq_one.1 z').1]; exact one_mem _))).2.2
  set Y := T.ι (algebraMap Alg_100 T.R c⁻¹ * symplectic_similitude_restriction p Φ l i) * (T.ι (Φ (m.z i)))⁻¹ with hY
  have e : T.ι (m.z i ^ p) * ξ l = T.ι (algebraMap Alg_100 T.R c) * Y + T.ι (m.z l ^ p) := by
    have := (is_unit_at_iff_valuation_eq_one.1 z').1
    rw [hY, ← mul_assoc (T.ι _) (T.ι _), ← mul_assoc (T.ι _) (T.ι _), ← map_mul T.ι (algebraMap _ _ c), ← curve_point_vanishing_of_fiber_hypotheses]
    simp only [map_sub, map_mul]; field_simp; ring
  have e' := congrArg E e
  simp only [map_mul E, map_add E, eι, AlgEquiv.commutes, m.mem_of_mem_function_space (pow_mem (m.coordinate_mem_of_irreducible_chart (K := ⊤) V _) p) γ a] at e'
  have M0 : M = 0 := by_contra fun q => lt_irrefl M (by
    conv_lhs => rw [hM, ← valuation_mul_of_left_eq_one (x := T.ι (m.z i ^ p)) (by simp [z]), mul_sub, e', e, add_sub_add_right_eq_sub, ← mul_sub, map_mul]
    exact (mul_le_mul' le_rfl y).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 q) ((u.valuation_map_lt_one_iff_2 c).2 c1)))
  obtain ⟨hp, _, _, _, -, G⟩ := G
  obtain ⟨x, -⟩ := G.exists_bounded_eliminant_of_invariant_family
  refine m.mem_of_fixed_evaluations (x := x) (arithmetic_family_mem g) inf_le_left a fun f q => .trans (congrArg _ (.symm ?_)) (T.eval_smul_transform γ f x)
  obtain ⟨e, t⟩ := G.exists_pow_mul_mem hp q
  refine mul_left_cancel₀ (pow_ne_zero e (Nat.cast_ne_zero.2 hp.ne_zero)) (.trans (by simp) (?_ : T.ρ γ (p ^ e * f) = _))
  rw [recursive_weight_coeff_sum ((p : T.R) ^ e * f), map_sum]
  refine Finset.sum_congr rfl fun k _ => local_inclusion_injective ((eι _).symm.trans (sub_eq_zero.1 (w.valuation.zero_iff.1 (le_zero_iff.1 ?_))))
  exact M0 ▸ (key k _ (m.sum_smul_div_pow_mem.1 (PadicComplexRealization.coeff_recursive_weight_mem t k)).1 (recursive_coeff_mem_1 _ k) (map_mem_valuation_subring_of_integrality u (PadicComplexRealization.coeff_recursive_weight_mem t k))).2.2

end finite_scale_index.analytic_index_list_1
