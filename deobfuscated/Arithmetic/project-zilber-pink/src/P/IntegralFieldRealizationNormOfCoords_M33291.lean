import P.ExistsChartForParameterFiber_M37141
import P.FieldRangeLeOfRatiosGenerate_M49056

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.admissible_weight
open finite_scale_index.dist_le_of_observable_family_close.T finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.IntegralValuations MvPolynomial

theorem parabolic_conjugation_integrality : exists_adjoint_weight_projector := fun T => ⟨fun _ => hypersurface_adjoint_relation, eval_scalar_action T, fun s g h => by
  have k : ∀ s : ℂˣ, s.1 ∈ Alg_100 → ∃ Φ : T.R →ₐ[Alg_100] T.R, ∀ x f, T.ev x (Φ f) = T.ev (s • x) f := fun s h =>
    ⟨((Polynomial.aeval (algebraMap Alg_100 T.R ⟨s, h⟩)).restrictScalars Alg_100).comp T.recursive_weight_bound, fun x f => by
      simpa [eval_weight_polynomial] using (Polynomial.eval₂_at_apply (p := T.recursive_weight_bound f) (T.ev x : T.R →+* ℂ) (algebraMap Alg_100 T.R ⟨s, h⟩)).symm⟩
  obtain ⟨Φ, a⟩ := k s h
  obtain ⟨Ψ, b⟩ := k s⁻¹ (by simpa using h)
  exact ⟨(AlgEquiv.ofAlgHom Φ Ψ (AlgHom.ext fun f => eq_of_agree_on_eigenvectors fun x => by simp [a, b]) (AlgHom.ext fun f => eq_of_agree_on_eigenvectors fun x => by
    simp [a, b])).trans (T.ρ g⁻¹), fun x f => (eval_action _ _ _).trans (by rw [inv_inv]; exact a _ _)⟩⟩
theorem integral_field_realization_norm_of_coords : weighted_residue_transform := fun T m V p ⟨hp, K, π, s, _, h⟩ => ⟨h.pow_dvd_of_mem_sup_span, fun f => ⟨h.den hp f, h.integral_field_realization_norm_of_coords, fun i => by
  classical
  by_cases pair_eq_code_of_equality : f = 0
  · exact ⟨1, fun w _ _ => by simp [pair_eq_code_of_equality]⟩
  obtain ⟨P, a, b, c⟩ := m.alg_hom_eq_of_separable_pow f
  have isa_101 := fun n => h.exi_104 (c n).1 ((c n).2 (integralClosure (m.A V ⊤) T.R).toSubring fun g r => m.is_integral_group_action r i)
  have top : (⟨_, isa_101 P.natDegree⟩ : m.A V ⊤) ∉ m.map_aeval_eq_zero_of_ker_le V ⊤ := fun z => (Ideal.ne_top_iff_one _).1 h.linear_dependence_of_minpoly_degree_bound.ne_top
    ((Subtype.ext a.coeff_natDegree : (⟨_, isa_101 P.natDegree⟩ : m.A V ⊤) = 1) ▸ z)
  have ex : ∃ n, (⟨_, isa_101 n⟩ : m.A V ⊤) ∉ m.map_aeval_eq_zero_of_ker_le V ⊤ := ⟨_, top⟩
  obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ : ∃ j, (⟨_, isa_101 j⟩ : m.A V ⊤) ∉ m.map_aeval_eq_zero_of_ker_le V ⊤ ∧ ∀ n < j, (⟨_, isa_101 n⟩ : m.A V ⊤) ∈ m.map_aeval_eq_zero_of_ker_le V ⊤ :=
    ⟨_, Nat.find_spec ex, fun _ l => not_not.1 (Nat.find_min ex l)⟩
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le (not_lt.1 (mt (deriv_eq_sub_base_value _) top))
  rw [Polynomial.eval_eq_sum_range, e, add_assoc, Finset.sum_range_add, add_eq_zero_iff_eq_neg] at b
  choose N hN using fun n : Fin j => show (⟨_, isa_101 n⟩ : m.A V ⊤) ∈ (Ideal.span {(p : m.A V ⊤)}).radical by
    rw [Ideal.radical_eq_sInf]
    exact Ideal.mem_sInf.2 fun {q} ⟨l, _⟩ => h.chart_bound_le_of_column_choice hp q (l (Ideal.subset_span rfl)) (deriv_eq_sub_base_value n n.2)
  refine ⟨j * ∑ n, N n, fun w u l => ?_⟩
  have z : 0 < w.valuation (T.ι f) := by simpa [zero_lt_iff] using pair_eq_code_of_equality
  have le := fun a => (w.valuation_le_one_iff _).2 (u a).1
  have u1 : w.valuation (T.ι (P.coeff (j + 0) * f ^ (j + 0))) = w.valuation (T.ι f) ^ j := by
    rw [add_zero, map_mul, map_mul, u.exists_adjoin_coeffs_of_valuation_cover derivation_coordinate_eq_sum, one_mul, map_pow, map_pow]
  have e2 := congrArg (fun y => w.valuation (T.ι y)) b
  simp only [map_neg, Valuation.map_neg, map_sum] at e2
  rw [Valuation.map_sum_eq_of_lt _ (Finset.mem_range.2 k.succ_pos) fun n r => by
    rw [u1, map_mul, map_mul, map_pow, map_pow]
    exact (mul_le_of_le_one_left' (le ⟨_, isa_101 _⟩)).trans_lt (pow_lt_pow_right_of_lt_one₀ z l (by simp at r; omega)), u1] at e2
  by_contra! q
  refine (Valuation.map_sum_lt _ (pow_pos z j).ne' fun n r => lt_of_pow_lt_pow_left₀ (∑ n, N n) zero_le ?_).ne e2
  obtain ⟨d, t⟩ := Ideal.mem_span_singleton.1 (hN ⟨n, Finset.mem_range.1 r⟩)
  replace t : P.coeff n ^ _ = p * d.1 := congrArg Subtype.val t
  rw [← pow_mul, map_mul, map_mul, map_pow, map_pow]
  refine ((pow_le_pow_left₀ zero_le (mul_le_of_le_one_right' (pow_le_one' l.le _)) _).trans ((pow_le_pow_of_le_one zero_le (le ⟨_, isa_101 n⟩)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨n, Finset.mem_range.1 r⟩))).trans ?_)).trans_lt q
  rw [← map_pow, ← map_pow, t, map_mul, map_mul, map_natCast]
  exact mul_le_of_le_one_right' (le d)⟩, fun w u => h.val u⟩
theorem exists_embedding_transcendental_image : continuous_measure_condition := fun _ _ _ _ ⟨hp, _, _, _, _, h⟩ _ => ⟨fun o l e _ a _ => h.exists_embedding_transcendental_image hp o l e a, fun l _ _ => h.exists_translate_conjugate_period_lattice l⟩
theorem inertia_action_of_finite_order : valuative_polynomial_condition := fun _ _ _ _ ⟨hp, _, _, _, _, h⟩ _ => h.inertia_action_of_finite_order hp
theorem star : binary_polynomial_valuation_condition := fun _ _ _ _ ⟨hp, _, _, _, _, h⟩ _ _ _ _ l e a b c d i j k _ => h.star hp l e a b c d i j k
theorem polynomial_valuation_holds : witt_lift_transfer_and_valuation_maxima := fun T m m' V p g ⟨hp, _, _, _, _, h⟩ k => ⟨fun x c => exists_maximal_valuation_coordinate_1.2 (by
    simpa only [RingHom.coe_coe, eval_action, inv_inv] using h.exists_common_valuation_denominator hp k (T.ev x : T.R →+* ℂ) V (fun c => by simp) c.1 c.2),
  fun w u => h.exists_common_valuation_denominator hp k T.ι w u.algebraic_relation_of_cofinite_specializations (fun i => (u ⟨_, m.coordinate_mem_of_irreducible_chart V i⟩).1) (h.exists_character_of_unit_valuation u)⟩
theorem valuation_condition_of_analytic_hypotheses : valuation_condition_1 := fun T m m' V p g A A' can d d' le le' exists_unique_adic_variable_lift et' c c' k => by
  have shifted_commutator_sandwich_eq_zero : ∀ x, m.WittCoordinateLift V x → ∃ s : ℂˣ, m'.WittCoordinateLift V (s • g • x) := fun x a => (k x).1 ⟨1, by simpa using a⟩
  have mul_106 : ∀ x, m'.WittCoordinateLift V x → ∃ s : ℂˣ, m.WittCoordinateLift V (s • g⁻¹ • x) := fun x a => (k _).2 ⟨1, by simpa using a⟩
  have evr_100 := (polynomial_valuation_holds T m m' V p g d fun x _ => shifted_commutator_sandwich_eq_zero x).2
  have blm_100 := (polynomial_valuation_holds T m' m V p g⁻¹ d' fun x _ => mul_106 x).2
  obtain ⟨-, _, _, _, -, h⟩ := d
  obtain ⟨-, _, _, _, -, h'⟩ := d'
  have a := h.val_151 can h' le exists_unique_adic_variable_lift c evr_100
  have b := h'.val_151 can h le' et' (by simpa using c') blm_100
  exact ordered_family_iso_of_lift a (by simpa using b) (fun x t => coordinate_lift_of_unit_smul a (by simpa using b) t (shifted_commutator_sandwich_eq_zero x t).choose_spec)
    fun x t => coordinate_lift_of_unit_smul b a t (mul_106 x t).choose_spec
theorem exists_pullback_evaluation : valuation_extension_principle := fun T m m' V K π s π' s' p g can hp d d' h h' A _ le le' exists_unique_adic_variable_lift et' =>
  valuation_condition_of_analytic_hypotheses T m m' V p g A _ can ⟨hp, K, π, s, d, h⟩ ⟨hp, K, π', s', d', h'⟩ le le' exists_unique_adic_variable_lift et' (fun a r => le' ⟨a, r, rfl⟩) (by
    rintro _ ⟨a, r, rfl⟩; simpa [mul_assoc] using le r)

section
variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem valuation_prime_mono (h : eventual_valuation_property P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) : eventual_valuation_property Q :=
  h.imp fun _ a => ⟨a.1, fun p b c V d => k p V b d (a.2 p b c V d)⟩
theorem eventual_valuation_of_forall (k : ∀ p V, P p V) : eventual_valuation_property P := ⟨1, one_pos, fun p _ _ V _ => k p V⟩
theorem valuation_property_and (h : eventual_valuation_property P) (k : eventual_valuation_property Q) : eventual_valuation_property fun p V => P p V ∧ Q p V :=
  let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l => ⟨b p i (mt (·.mul_right N) j) V l, d p i (mt (·.mul_left M) j) V l⟩⟩
theorem eventual_valuation_forall_1 {ι : Type} [Finite ι] {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, eventual_valuation_property (P i)) : eventual_valuation_property fun p V => ∀ i, P i p V := by
  haveI := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l⟩
theorem algebraic_eventually_mem_valuation_ring {c : ℂ} (h : IsAlgebraic ℚ c) : eventual_valuation_property fun _ V => c ∈ V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p a b V l => ?_⟩
  have := (V.valuation_le_one_iff _).2 (SiegelGeometry.ArithmeticMatrixTheory.is_integral_div_pow_of_chart V (i.smul d.sign))
  rwa [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, map_mul, Int.cast_natCast, valuation_nat_eq_one_of_not_dvd_1 V a l b, one_mul,
    V.valuation_le_one_iff] at this
variable {T : CompatibleLevelOperators} (m : T.PadicComplexRealization)
theorem eventually_mem_coefficient_ring {f : T.R} (h : f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ) : eventual_valuation_property fun _ V => f ∈ m.A V ⊤ := by
  replace h := (m.full f).1 h
  induction h using Algebra.adjoin_induction with
  | mem x a => exact eventual_valuation_of_forall fun _ _ => Subring.subset_closure (.inr a)
  | algebraMap c => exact valuation_prime_mono (algebraic_eventually_mem_valuation_ring (mem_algebraicClosure_iff.1 c.2)) fun _ _ _ _ => m.derivation_variable_mem_supported
  | add a b _ _ i j => exact valuation_prime_mono (valuation_property_and i j) fun _ _ _ _ k => add_mem k.1 k.2
  | mul a b _ _ i j => exact valuation_prime_mono (valuation_property_and i j) fun _ _ _ _ k => mul_mem k.1 k.2
theorem eventually_integral (f : T.R) : eventual_valuation_property fun _ V => IsIntegral (m.A V ⊤) f :=
  let ⟨P, a, b, c⟩ := m.alg_hom_eq_of_separable_pow f
  valuation_prime_mono (eventual_valuation_forall_1 fun n : P.support => eventually_mem_coefficient_ring m (c n).1) fun _ _ _ _ k => is_integral_of_monic_eval_eq_zero _ a (fun n => by
    by_cases q : n ∈ P.support
    exacts [k ⟨n, q⟩, Polynomial.notMem_support_iff.1 q ▸ zero_mem _]) b
theorem exists_action_preserving_coordinate_lifts (m' : T.PadicComplexRealization) (g : T.G) : eventual_valuation_property fun _ V => (∀ j, IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j))) ∧ ∀ x, m.WittCoordinateLift V x → m'.WittCoordinateLift V (g • x) := by
  obtain ⟨A, l, fx⟩ := m.valuation_polynomial_estimate_of_field_hypotheses fun c : m'.χ => T.ρ g⁻¹ (m'.compare_compatible_matrix_images c)
  choose N hN using fun c : m.χ => m.inv_product_pos_and_le_inv_mul_pow l.op _ (Set.range_subset_iff.2 fx) (ThetaLevelHypotheses A).one_mem (fun x q => by
    obtain ⟨c, k, n⟩ := ((m'.homogeneous_system_of_integral_extension _).1 ⟨g • x, rfl⟩).1
    exact absurd (by simpa only [RingHom.coe_coe, eval_action, inv_inv] using q _ ⟨⟨c, k⟩, rfl⟩) ((m'.auxiliary_bound_of_tangent_identity (T.ev (g • x) : T.R →+* ℂ)).2 n)) c.2
  choose a ha using fun c => Ideal.mem_span_range_iff_exists_fun.1 (hN c)
  refine valuation_prime_mono (valuation_property_and (eventual_valuation_forall_1 fun j => eventually_integral m _) (eventual_valuation_forall_1 fun c => eventual_valuation_forall_1 fun c' => eventually_integral m (a c c'))) fun p V _ _ ⟨i, j⟩ =>
    ⟨i, fun x ⟨z, c, k, u⟩ => ?_⟩
  have v := fun f => m.mem_valuation_subring_of_is_integral (f := f) (K := ⊤) (T.ev x : T.R →+* ℂ) V (m.eval_mem_of_generators_mem_1 z)
  have z' : ∀ j, T.ev (g • x) (m'.z j) ∈ V := fun j => by simpa only [RingHom.coe_coe, eval_action, inv_inv] using v _ (i j)
  refine ⟨z', by_contra fun n => ?_⟩
  have := congrArg (fun y => V.valuation (T.ev x y)) (ha ⟨c, k⟩)
  simp only [mul_one, map_pow, u, one_pow, map_sum, map_mul (T.ev x), eval_action, inv_inv] at this
  exact (Valuation.map_sum_lt _ one_ne_zero fun c' _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right
    ((V.valuation_le_one_iff _).2 (v _ (j _ c'))) zero_le (lt_of_le_of_ne ((V.valuation_le_one_iff _).2
      (m'.eval_mem_of_generators_mem_1 (K := ⊤) z' _ (m'.mem_submonoid_of_conjugate_period_lattice V _))) fun e => n ⟨_, c'.2, e⟩))).ne this
theorem mem_algebraic_span_of_eval_mem_span {S : Set T.R} {f : T.R} (h : (T.ev · f) ∈ Submodule.span ℂ ((fun f x => T.ev x f) '' S)) : f ∈ Submodule.span Alg_100 S := by
  obtain ⟨b, -, e, i⟩ := exists_linearIndependent Alg_100 S
  rw [← e]
  by_contra n
  refine (T.ind _ (LinearIndepOn.id_insert i n)).notMem_span_of_insert (mt (Submodule.subset_span ·) n) (Submodule.span_le.2 ?_ h)
  rintro _ ⟨a, r, rfl⟩
  exact (Submodule.span_le (p := ((Submodule.span ℂ ((fun f x => T.ev x f) '' b)).restrictScalars Alg_100).comap (LinearMap.pi fun x => (T.ev x).toLinearMap))).2
    (fun y t => Submodule.subset_span ⟨y, t, rfl⟩) (e.ge (Submodule.subset_span r))
end
theorem eventually_mem_span_over_subring : local_coordinate_bound_of_large_subset := fun T m m' => ⟨fun g => valuation_prime_mono (valuation_property_and (exists_action_preserving_coordinate_lifts m m' g) (exists_action_preserving_coordinate_lifts m' m g⁻¹)) fun _ _ _ _ ⟨a, b⟩ =>
  ordered_family_iso_of_lift a.1 (by simpa using b.1) a.2 b.2, fun x r => by
  obtain ⟨c, k, n⟩ := ((m.homogeneous_system_of_integral_extension _).1 ⟨x, rfl⟩).1
  exact valuation_prime_mono (eventual_valuation_forall_1 fun i => valuation_property_and (algebraic_eventually_mem_valuation_ring (is_algebraic_eval_of_cartier_image r (m.z i))) (algebraic_eventually_mem_valuation_ring (is_algebraic_eval_of_cartier_image r (m.z i)).inv)) fun _ V _ _ h =>
    witt_coordinate_lift_iff.2 ⟨fun i => (h i).1, c, k, fun i q => (is_unit_at_iff_valuation_eq_one V (h i).1).2 fun z => ((norm_lt_one_iff_mem_of_fraction V).1 z).elim (n i q) fun z => z (h i).2⟩⟩

theorem exists_uniform_lattice_bound_1 (p1 : SiegelGeometry.F.scaled_corrections_mem_valuation_subring) (symmetric_shear_conjugation : SiegelGeometry.F.frame_zilber_pink_height_bound) (ib : number_field_valuation_hypothesis_1) : theta_stabilizer_action_norm_bound := by
  intro T m ι _ _ j f u C eventually_eq_of_equal_invariants f1 u1 hC
  classical
  let r : m.κ ⊕ Option ι → T.R := Sum.elim m.z fun o => o.elim f u
  obtain ⟨A, l, fx⟩ := m.valuation_polynomial_estimate_of_field_hypotheses r
  have complex_linear_part_basis : ∀ x P, eval (fun a => T.ev x (r a)) (map (algebraMap Alg_100 ℂ) P) = T.ev x (aeval r P) := fun x P => by
    rw [eval_map, ← aeval_def, comp_aeval_apply]
  haveI := RingHom.ker_isPrime (aeval (R := Alg_100) r)
  obtain ⟨P₀, a0, exi_122⟩ := (Ideal.comap_map_eq_self_iff_of_isPrime (f := map (algebraMap Alg_100 ℂ)) (RingHom.ker (aeval (R := Alg_100) r))).1
    (le_antisymm (fun Q q => hypersurface_adjoint_relation fun x => (complex_linear_part_basis x Q).symm.trans ((Ideal.map_le_iff_le_comap (K := RingHom.ker
      (eval fun a => T.ev x (r a)))).2 (fun R z => (complex_linear_part_basis x R).trans (by rw [show aeval r R = 0 from z, map_zero])) q)) Ideal.le_comap_map)
  obtain ⟨η, h_le_2666, h_le_4011⟩ := symmetric_shear_conjugation _ P₀ SiegelGeometry.F.Alg_100 a0 ((Algebraic.countable ℚ ℂ).mono fun x a => mem_algebraicClosure_iff.1 a)
  have pt : ∀ x, (fun a => T.ev x (r a)) ∈ zeroLocus ℂ (SiegelGeometry.F.polynomial_relation_ideal SiegelGeometry.F.Alg_100 η) := fun x =>
    (Ideal.span_le (I := RingHom.ker (eval _))).2 fun Q ⟨q, e⟩ => by
      obtain ⟨R, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap Alg_100 ℂ)).2 fun a k =>
        let ⟨d, _, k⟩ := mem_coeffs_iff.1 k; ⟨⟨_, q d⟩, k.symm⟩
      exact (complex_linear_part_basis x R).trans (by rw [show aeval r R = 0 from exi_122.le (h_le_4011 _ q e), map_zero])
  obtain ⟨x₀⟩ : Nonempty T.X := by_contra fun n => one_ne_zero (hypersurface_adjoint_relation (f := 1) fun x => (n ⟨x⟩).elim)
  obtain ⟨c, k, n⟩ := ((m.homogeneous_system_of_integral_extension _).1 ⟨x₀, rfl⟩).1
  replace n := (m.auxiliary_bound_of_tangent_identity (T.ev x₀ : T.R →+* ℂ)).2 n
  let b : MvPolynomial (m.κ ⊕ Option ι) ℂ := ∏ i ∈ c.support, X (.inl i) ^ c i
  have antilinear_part_eq : ∀ x, eval (fun a => T.ev x (r a)) b = T.ev x (m.compare_compatible_matrix_images c) := fun x => by simp [b, r, PadicComplexRealization.compare_compatible_matrix_images, Finsupp.prod]
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := ib _ (SiegelGeometry.F.polynomial_relation_ideal SiegelGeometry.F.Alg_100 η) (X (.inr none) * b) b (Set.range fun i => .inr (some i))
    ((p1 _ _ η).1 (inferInstanceAs (IsAlgClosed Alg_100))) (fun z => n ((antilinear_part_eq x₀).symm.trans (pt x₀ b z))) fun B => ⟨|C| * |B|, fun y mixed_anticommutator_eq_scaled_delta y2 h_le_4472 => by
      obtain ⟨x, e⟩ := m.specialize_of_kernel_inclusion (aeval r) (aeval y) l.op (fun P => (Algebra.adjoin_le (S := ThetaLevelHypotheses A) (Set.range_subset_iff.2 fx))
        ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨P, rfl⟩)) (fun P z => (aeval_map_algebraMap ℂ y P).symm.trans (mixed_anticommutator_eq_scaled_delta _
          (Ideal.subset_span ⟨fun d => by rw [coeff_map]; exact Subtype.property _, h_le_2666 _ (exi_122.ge z)⟩))) (fun i => X (.inl i))
        (fun i => aeval_X _ _) ⟨c, k, fun i q z => y2 (by
          rw [map_prod]
          exact Finset.prod_eq_zero q (by simp [show y (.inl i) = 0 by simpa using z, Finsupp.mem_support_iff.1 q]))⟩
      replace e : ∀ a, y a = T.ev x (r a) := fun a => by simpa using e (X a)
      rw [map_mul, mul_div_cancel_right₀ _ y2, eval_X, e]
      exact (hC x).trans (mul_le_mul (le_abs_self C) ((pi_norm_le_iff_of_nonneg (abs_nonneg B)).2 fun i =>
        ((congrArg _ (e _)).symm.trans_le (h_le_4472 _ ⟨i, rfl⟩)).trans (le_abs_self B)) (norm_nonneg _) (abs_nonneg C))⟩
  let S := {y | ∃ a ∈ Submonoid.closure (Set.range u), ∃ i < Q.natDegree, y = m.compare_compatible_matrix_images c * (a * f ^ i)}
  have s1 : ∀ i < Q.natDegree, ∀ q : MvPolynomial (Set.range fun i => (.inr (some i) : m.κ ⊕ Option ι)) ℂ,
      ∀ a ∈ Submonoid.closure (Set.range u), (fun x => eval (fun j => T.ev x (r j.1)) q * T.ev x (m.compare_compatible_matrix_images c * (a * f ^ i))) ∈
        Submodule.span ℂ ((fun f x => T.ev x f) '' S) := fun i l q => by
    induction q using MvPolynomial.induction_on with
    | C d =>
      intro a t
      simp only [eval_C]; exact Submodule.smul_mem _ d (Submodule.subset_span (Set.mem_image_of_mem _ ⟨a, t, i, l, rfl⟩))
    | add a b v w => exact fun a t => by simp only [map_add, add_mul]; exact add_mem (v a t) (w a t)
    | mul_X q e v =>
      obtain ⟨_, e, rfl⟩ := e
      intro a t
      convert v _ (mul_mem t (Submonoid.subset_closure ⟨e, rfl⟩)) using 2 with x
      simp [r]; ring
  have s2 : m.compare_compatible_matrix_images c * f ^ Q.natDegree ∈ Submodule.span Alg_100 S := mem_algebraic_span_of_eval_mem_span (by
    convert neg_mem (sum_mem fun i t => s1 i (Finset.mem_range.1 t) (Q.coeff i) 1 (one_mem _)) using 2 with x
    by_cases z : T.ev x (m.compare_compatible_matrix_images c) = 0
    · simp [z]
    have := definable_formula_exists_arrays _ (pt x) (antilinear_part_eq x ▸ z)
    rw [map_mul, mul_div_cancel_right₀ _ (antilinear_part_eq x ▸ z), eval_X, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, bracket_quadratic_form_le.coeff_natDegree,
      map_one, one_mul, add_eq_zero_iff_eq_neg'] at this
    rw [map_mul, map_pow, show T.ev x f ^ _ = _ from this]
    simp [Finset.mul_sum, mul_left_comm, r])
  have mul_vec_eq_zero_of_det_ne_zero : ∀ y ∈ Submodule.span Alg_100 S, ∃ y', y = m.compare_compatible_matrix_images c * y' ∧ eventual_valuation_property fun _ V => ∀ x, (∀ i, T.ev x (u i) ∈ V) → 1 < V.valuation (T.ev x f) →
      V.valuation (T.ev x y') < V.valuation (T.ev x f) ^ Q.natDegree := fun y t => by
    induction t using Submodule.span_induction with
    | mem y t =>
      obtain ⟨a, t, i, l, rfl⟩ := t
      refine ⟨_, rfl, eventual_valuation_of_forall fun _ V x v w => ?_⟩
      rw [map_mul, map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 ((Submonoid.closure_le (S := V.toSubring.toSubmonoid.comap (T.ev x))).2
        (Set.range_subset_iff.2 v) t))).trans_lt (pow_lt_pow_right₀ w l)
    | zero => exact ⟨0, by simp, eventual_valuation_of_forall fun _ V x _ w => by simpa using pow_pos (zero_lt_one.trans w) _⟩
    | add _ _ _ _ v w =>
      obtain ⟨a, rfl, v⟩ := v
      obtain ⟨b, rfl, w⟩ := w
      exact ⟨a + b, by ring, valuation_prime_mono (valuation_property_and v w) fun _ V _ _ k x s t => by
        rw [map_add]; exact Valuation.map_add_lt _ (k.1 x s t) (k.2 x s t)⟩
    | smul d _ _ v =>
      obtain ⟨a, rfl, v⟩ := v
      exact ⟨d • a, (mul_smul_comm _ _ _).symm, valuation_prime_mono (valuation_property_and v (algebraic_eventually_mem_valuation_ring (mem_algebraicClosure_iff.1 d.2))) fun _ V _ _ k x s t => by
        rw [map_smul, Algebra.smul_def, map_mul]
        exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 k.2)).trans_lt (k.1 x s t)⟩
  obtain ⟨y, e, determinant_product_equations_of_pos⟩ := mul_vec_eq_zero_of_det_ne_zero _ s2
  obtain rfl := mul_left_cancel₀ (fun z => n (by simp [z])) e
  refine valuation_prime_mono determinant_product_equations_of_pos fun _ V _ _ h x => ?_
  obtain ⟨i, -, homogeneous_relation_matrix⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (T.ev x (u i))) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  by_cases z : T.ev x (u i) = 0
  · have : (fun i => T.ev x (u i)) = 0 := funext fun a => by simpa [z] using homogeneous_relation_matrix a (Finset.mem_univ a)
    simp [show T.ev x f = 0 by simpa [this] using hC x]
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (T.ev x (u i))⁻¹ eventually_eq_of_equal_invariants
  have t0 : t ≠ 0 := fun e => inv_ne_zero z (by rw [← ht, e, zero_pow eventually_eq_of_equal_invariants.ne'])
  have sc : ∀ a, T.ideal_tuple_condition j a → (V.valuation (T.ev (Units.mk0 t t0 • x) a) ≤ 1 ↔ V.valuation (T.ev x a) ≤ V.valuation (T.ev x (u i))) :=
    fun a d => by
      rw [show T.ev _ a = _ from d _ x, Units.val_mk0, ht, map_mul, map_inv₀, inv_mul_le_one₀ (by simpa [zero_lt_iff] using z)]
  exact (sc f f1).1 (not_lt.1 fun w => (h _ (fun a => (V.valuation_le_one_iff _).1 ((sc _ (u1 a)).2 (homogeneous_relation_matrix a (Finset.mem_univ a)))) w).ne
    (by rw [map_pow, map_pow]))

end finite_scale_index.admissible_weight
