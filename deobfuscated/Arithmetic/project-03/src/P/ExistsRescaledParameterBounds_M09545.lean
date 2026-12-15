module
public import P.LocalOrderEqValuationExponent_M54283

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace has_bounded_polynomial_representation.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

theorem zero_locus_antitone_1 {D E : Isr_100 k F} (hD : D ≤ E) : D.degree - lie_residual_commutes D ≤ E.degree - lie_residual_commutes E := by
  have := dimension_le_sub_add_degree E (sub_nonneg.2 hD)
  rw [sub_sub_cancel, map_sub] at this
  omega

omit [IsAlgClosed k] [Mie_100 k F] in
theorem principal_divisor_mem_submodule (f : F) : exists_monic_division_degree_bound k f ∈ relative_derivation_submodule k F := Submodule.subset_span ⟨f, rfl⟩

omit [IsAlgClosed k] [Mie_100 k F] in
theorem exists_complex_zero_of_prime {D : Isr_100 k F} (hD : 0 < lie_residual_commutes D) : ∃ f ∈ galois_double_theta_translate D, f ≠ 0 :=
  (galois_double_theta_translate D).exists_mem_ne_zero_of_ne_bot fun e => by
    rw [lie_residual_commutes, e, finrank_bot] at hD
    exact hD.false

theorem exists_effective_of_positive_dimension {D : Isr_100 k F} (hD : 0 < lie_residual_commutes D) :
    ∃ A : Isr_100 k F, A.degree = 0 ∧ 0 ≤ D + A ∧ ∀ E, lie_residual_commutes (E + A) = lie_residual_commutes E := by
  obtain ⟨f, f1, pair_eq_code_of_equality⟩ := exists_complex_zero_of_prime hD
  exact ⟨exists_monic_division_degree_bound k f, total_degree_pderiv_le_4 f, add_comm D _ ▸ (mem_divisor_space_iff_1 pair_eq_code_of_equality).1 f1, lie_residual_add_relative (principal_divisor_mem_submodule f)⟩

theorem exists_effective_divisor (f : F) : ∃ E : Isr_100 k F, 0 ≤ E ∧ f ∈ galois_double_theta_translate E := by
  rcases eq_or_ne f 0 with rfl | pair_eq_code_of_equality
  · exact ⟨0, le_rfl, zero_mem _⟩
  exact ⟨-exists_monic_division_degree_bound k f ⊔ 0, le_sup_right, theta_translate_mono le_sup_left ((mem_divisor_space_iff_1 pair_eq_code_of_equality).2 (by simp))⟩

omit [IsAlgClosed k] [Mie_100 k F] in
theorem pow_mem_multiple_divisor {H : Isr_100 k F} {t : F} (hH : t ∈ galois_double_theta_translate H) (i : ℕ) : t ^ i ∈ galois_double_theta_translate (i • H) := by
  induction i with
  | zero => exact mem_divisor_space_iff.2 fun v => by simp
  | succ i ih =>
    rw [pow_succ, succ_nsmul]
    exact mul_mem_divisor_space_add ih hH

omit [IsAlgClosed k] [Mie_100 k F] in
theorem linear_independent_transcendental_powers {t : F} (h : Transcendental k t) : LinearIndependent k fun i : ℕ => t ^ i := by
  have := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval t).toLinearMap (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 h))
  simpa [Function.comp_def, Polynomial.aeval_monomial] using this

theorem degree_defect_multiples_bounded {t : F} (h : Transcendental k t) :
    ∃ M : ℤ, ∀ n : ℕ, (n • (exists_monic_division_degree_bound k t)⁻).degree - lie_residual_commutes (n • (exists_monic_division_degree_bound k t)⁻) ≤ M := by
  have := finite_dimensional_adjoin_transcendental h
  have t0 : t ≠ 0 := fun c => h (c ▸ isAlgebraic_zero)
  have hH : t ∈ galois_double_theta_translate (exists_monic_division_degree_bound k t)⁻ := (mem_divisor_space_iff_1 t0).2 (by
    rw [← eq_add_of_sub_eq (posPart_sub_negPart (exists_monic_division_degree_bound k t))]
    exact posPart_nonneg _)
  have hd := degree_eq_finrank h
  have H0 := negPart_nonneg (exists_monic_division_degree_bound k t)
  generalize (exists_monic_division_degree_bound k t)⁻ = H at hH hd H0
  let e := finBasis k⟮t⟯ F
  choose E inverse_matrix_relations decode_assignment using fun j => exists_effective_divisor (k := k) (e j)
  have s0 : 0 ≤ ∑ j, E j := Finset.sum_nonneg fun j _ => inverse_matrix_relations j
  refine ⟨(∑ j, E j).degree, fun n => (zero_locus_antitone_1 (le_add_of_nonneg_right s0)).trans ?_⟩
  have exists_square_decomposition_of_quartic : LinearIndependent k fun i : Fin n => AdjoinSimple.gen k t ^ i.val :=
    .of_comp k⟮t⟯.val.toLinearMap ((linear_independent_transcendental_powers h).comp _ Fin.val_injective)
  have exi_119 := linearIndependent_smul exists_square_decomposition_of_quartic e.linearIndependent
  have m : ∀ q : Fin n × Fin (finrank k⟮t⟯ F),
      AdjoinSimple.gen k t ^ q.1.val • e q.2 ∈ galois_double_theta_translate (n • H + ∑ j, E j) := fun q =>
    mul_mem_divisor_space_add (theta_translate_mono (nsmul_le_nsmul_left H0 q.1.2.le) (pow_mem_multiple_divisor hH _))
      (theta_translate_mono (Finset.single_le_sum (fun j _ => inverse_matrix_relations j) (Finset.mem_univ _)) (decode_assignment q.2))
  have exists_affine_fourth_power_repr := (LinearIndependent.of_comp (v := fun q => (⟨_, m q⟩ : galois_double_theta_translate _)) (galois_double_theta_translate _).subtype
    exi_119).fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at exists_affine_fourth_power_repr
  rw [map_add, map_nsmul, hd, nsmul_eq_mul, lie_residual_commutes]
  have : (n : ℤ) * finrank k⟮t⟯ F ≤ finrank k (galois_double_theta_translate (n • H + ∑ j, E j)) := by exact_mod_cast exists_affine_fourth_power_repr
  omega

theorem uniform_degree_defect_bound : ∃ M : ℤ, ∀ D : Isr_100 k F, D.degree - lie_residual_commutes D ≤ M := by
  obtain ⟨t, h, _⟩ := Mie_100.ex (k := k) (F := F)
  obtain ⟨M, hM⟩ := degree_defect_multiples_bounded h
  have hd := degree_eq_finrank h
  generalize (exists_monic_division_degree_bound k t)⁻ = H at hM hd
  refine ⟨M, fun D => (zero_locus_antitone_1 (le_sup_left (b := 0))).trans ?_⟩
  let n := (M + (D ⊔ 0).degree + 1).toNat
  have h1 := hM n
  have h2 := dimension_le_sub_add_degree (n • H) (le_sup_right : 0 ≤ D ⊔ 0)
  have h3 : (n : ℤ) ≤ (n • H).degree := by
    rw [map_nsmul, hd, nsmul_eq_mul]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast finrank_pos)
  obtain ⟨A, a1, a2, a3⟩ := exists_effective_of_positive_dimension (D := n • H - D ⊔ 0) (by omega)
  have h4 := zero_locus_antitone_1 (D := D ⊔ 0 - A) (E := n • H) (by
    rw [← sub_nonneg]; convert a2 using 1; abel)
  rw [← a3, sub_add_cancel, map_sub, a1] at h4
  omega

theorem exists_genus : ∃ g, Genus_1 k F g := by
  obtain ⟨M, hM⟩ := uniform_degree_defect_bound (k := k) (F := F)
  obtain ⟨_, ⟨D₀, rfl⟩, h⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ D : Isr_100 k F, D.degree - lie_residual_commutes D = z) ⟨M, by rintro _ ⟨D, rfl⟩; exact hM D⟩
    ⟨_, 0, rfl⟩
  replace h := fun D : Isr_100 k F => h _ ⟨D, rfl⟩
  have com_109 := h 0
  have shifted_commutator_sandwich_eq_zero := parametrization_le_iff (k := k) (F := F) (D := 0) (by simp)
  rw [map_zero] at com_109 shifted_commutator_sandwich_eq_zero
  refine ⟨(D₀.degree - lie_residual_commutes D₀ + 1).toNat, D₀.degree + (D₀.degree - lie_residual_commutes D₀ + 1), fun D hD => ?_⟩
  have mul_106 := h (D - D₀)
  rw [map_sub] at mul_106
  obtain ⟨A, a1, a2, a3⟩ := exists_effective_of_positive_dimension (D := D - D₀) (by omega)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := zero_locus_antitone_1 (D := D₀) (E := D + A) (by rw [← sub_nonneg]; convert a2 using 1; abel)
  have scaled_product_le_scaled_sq := h D
  rw [a3, map_add, a1] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  omega

omit [IsAlgClosed k] [Mie_100 k F] in
theorem valuation_le_exp_pred_of_lt {P : PadicComplexValuation k F} {f : F} {n : ℤ} (h : P.1 f < WithZero.exp n) :
    P.1 f ≤ WithZero.exp (n - 1) := by
  rcases eq_or_ne (P.1 f) 0 with z | z
  · rw [z]; exact zero_le
  rw [← WithZero.exp_log z, WithZero.exp_lt_exp] at h
  rw [← WithZero.exp_log z, WithZero.exp_le_exp]
  omega

omit [IsAlgClosed k] [Mie_100 k F] in
theorem valuation_eq_exp_divisor {D : Isr_100 k F} {P : PadicComplexValuation k F} {f : F} (h : f ∈ galois_double_theta_translate D) (h' : f ∉ galois_double_theta_translate (D - field_range_le_of_ratios_generate P)) :
    P.1 f = WithZero.exp (D P) := by
  by_contra c
  refine h' (mem_divisor_space_iff.2 fun v => ?_)
  rcases eq_or_ne v P with rfl | e
  · rw [Finsupp.sub_apply, Finsupp.single_eq_same]
    exact valuation_le_exp_pred_of_lt (lt_of_le_of_ne (mem_divisor_space_iff.1 h v) c)
  · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne e, sub_zero]
    exact mem_divisor_space_iff.1 h v

omit [IsAlgClosed k] [Mie_100 k F] in
theorem not_mem_of_exact_valuation {D : Isr_100 k F} {P : PadicComplexValuation k F} {f : F} (h : P.1 f = WithZero.exp (D P)) :
    f ∉ galois_double_theta_translate (D - field_range_le_of_ratios_generate P) := fun c => by
  have := mem_divisor_space_iff.1 c P
  rw [h, WithZero.exp_le_exp, Finsupp.sub_apply, Finsupp.single_eq_same] at this
  omega

omit [Mie_100 k F] in
theorem exists_simultaneous_exact_valuations {A : Isr_100 k F} {W : Submodule k F} (hW : W ≤ galois_double_theta_translate A) (S : Finset (PadicComplexValuation k F))
    (h : ∀ P ∈ S, ¬ W ≤ galois_double_theta_translate (A - field_range_le_of_ratios_generate P)) : ∃ f ∈ W, ∀ P ∈ S, P.1 f = WithZero.exp (A P) := by
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun P : S => (galois_double_theta_translate (A - field_range_le_of_ratios_generate P.1)).comap W.subtype) fun P e => h P P.2 fun x hx =>
      e.ge (Submodule.mem_top (x := (⟨x, hx⟩ : W)))
  exact ⟨x, x.2, fun P hP => valuation_eq_exp_divisor (hW x.2) (hx ⟨P, hP⟩)⟩

omit [IsAlgClosed k] [Mie_100 k F] in
theorem order_eq_neg_exponent {P : PadicComplexValuation k F} {f : F} {n : ℤ} (h : P.1 f = WithZero.exp n) : P.valuation_pow_degree_le_of_total_degree_le f = -n := by
  rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, h, WithZero.log_exp]

theorem genus_of_minpoly_criterion : Genus_1 k F (prime_matrix_condition_of_siegel_geometry k F) := by
  rw [prime_matrix_condition_of_siegel_geometry, dif_pos exists_genus]
  exact exists_genus.choose_spec

theorem Genus_1.eq {g : ℕ} (h : Genus_1 k F g) : g = prime_matrix_condition_of_siegel_geometry k F := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := genus_of_minpoly_criterion (k := k) (F := F)
  obtain ⟨P⟩ := (infinite_padic_complex_valuation (k := k) (F := F)).nonempty
  have a := hN (Finsupp.single P (max N N')) (by simp)
  have b := hN' (Finsupp.single P (max N N')) (by simp)
  omega

theorem local_section_differential (D : Isr_100 k F) : D.degree + 1 ≤ (lie_residual_commutes D : ℤ) + prime_matrix_condition_of_siegel_geometry k F := by
  obtain ⟨N, hN⟩ := genus_of_minpoly_criterion (k := k) (F := F)
  obtain ⟨P⟩ := (infinite_padic_complex_valuation (k := k) (F := F)).nonempty
  have a := hN (D + Finsupp.single P ((N - D.degree).toNat : ℤ)) (by
    rw [map_add, Finsupp.degree_single]; omega)
  have b := zero_locus_antitone_1 (D := D) (E := D + Finsupp.single P ((N - D.degree).toNat : ℤ))
    (le_add_of_nonneg_right (Finsupp.single_nonneg.2 (by omega)))
  omega

theorem riemann_roch_equality_mono {D E : Isr_100 k F} (h : D ≤ E) (hD : (lie_residual_commutes D : ℤ) + prime_matrix_condition_of_siegel_geometry k F = D.degree + 1) :
    (lie_residual_commutes E : ℤ) + prime_matrix_condition_of_siegel_geometry k F = E.degree + 1 := by
  have := zero_locus_antitone_1 h
  have := local_section_differential E
  omega

theorem exists_rescaled_parameter_bounds {A : Isr_100 k F} (L : Submodule k F) (hL : L ≤ galois_double_theta_translate A)
    (hb : ∀ P : PadicComplexValuation k F, ∃ s ∈ L, P.1 s = WithZero.exp (A P)) :
    ∃ a ∈ L, ∃ b ∈ L, ∀ P : PadicComplexValuation k F, P.1 a = WithZero.exp (A P) ∨ P.1 b = WithZero.exp (A P) := by
  obtain ⟨P₀⟩ := (infinite_padic_complex_valuation (k := k) (F := F)).nonempty
  obtain ⟨s, hs, hi⟩ := hb P₀
  have s0 : s ≠ 0 := fun c => by simpa [c] using hi.symm
  obtain ⟨b, b₁, b₂⟩ := exists_simultaneous_exact_valuations hL (A + exists_monic_division_degree_bound k s).support fun P _ c =>
    (hb P).elim fun j hj => not_mem_of_exact_valuation hj.2 (c hj.1)
  refine ⟨s, hs, b, b₁, fun P => ?_⟩
  by_cases c : P ∈ (A + exists_monic_division_degree_bound k s).support
  · exact .inr (b₂ P c)
  · rw [Finsupp.notMem_support_iff, Finsupp.add_apply, local_order_eq_valuation_exponent] at c
    exact .inl (by rw [P.valuation_eq_exp_neg_valuation_exponent s0, show -P.valuation_pow_degree_le_of_total_degree_le s = A P by omega])

theorem exists_stable_degree_threshold : ∃ N : ℕ, (∀ D : Isr_100 k F, (N : ℤ) ≤ D.degree →
    (lie_residual_commutes D : ℤ) + prime_matrix_condition_of_siegel_geometry k F = D.degree + 1) ∧ ∀ A : Isr_100 k F, (N : ℤ) ≤ A.degree →
      ∀ P : PadicComplexValuation k F, ∃ s ∈ galois_double_theta_translate A, P.1 s = WithZero.exp (A P) := by
  obtain ⟨N, hN⟩ := genus_of_minpoly_criterion (k := k) (F := F)
  refine ⟨(N + 1).toNat, fun D h => hN D (by omega), fun A h P => ?_⟩
  have b := hN A (by omega)
  have b' := hN (A - field_range_le_of_ratios_generate P) (by rw [map_sub, Finsupp.degree_single]; omega)
  rw [map_sub, Finsupp.degree_single] at b'
  obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.1 fun c : galois_double_theta_translate A ≤ galois_double_theta_translate (A - field_range_le_of_ratios_generate P) => by
    have a : lie_residual_commutes _ ≤ lie_residual_commutes _ := Submodule.finrank_mono c
    omega
  exact ⟨s, s1, valuation_eq_exp_divisor s1 s2⟩

theorem compatible_family_eq_expansion (o : PadicComplexValuation k F) (f : F) : ∃ (n : ℕ) (a b : F), a ∈ galois_double_theta_translate (n • field_range_le_of_ratios_generate o) ∧
    b ∈ galois_double_theta_translate (n • field_range_le_of_ratios_generate o) ∧ b ≠ 0 ∧ f = a / b := by
  obtain ⟨E, inverse_matrix_relations, hE⟩ := exists_effective_divisor (k := k) f
  let n := (E.degree + prime_matrix_condition_of_siegel_geometry k F).toNat
  have r := local_section_differential (n • field_range_le_of_ratios_generate o - E)
  rw [map_sub, map_nsmul, Finsupp.degree_single, nsmul_eq_mul, mul_one] at r
  obtain ⟨b, hb, exi_122⟩ := exists_complex_zero_of_prime (D := n • field_range_le_of_ratios_generate o - E) (by omega)
  refine ⟨n, f * b, b, ?_, theta_translate_mono (sub_le_self _ inverse_matrix_relations) hb, exi_122, (mul_div_cancel_right₀ f exi_122).symm⟩
  simpa using mul_mem_divisor_space_add hE hb

theorem invariant_eq_zero_of_simple_generator {t : F} (ht : k⟮t⟯ = ⊤) : prime_matrix_condition_of_siegel_geometry k F = 0 := by
  obtain ⟨e, e1, e2⟩ := exists_generator_ratio_family ht
  obtain ⟨N, hN⟩ := genus_of_minpoly_criterion (k := k) (F := F)
  have tr : Transcendental k t := transcendental_iff_not_mem_range.2 (by
    rintro ⟨a, rfl⟩
    rw [PadicComplexValuation.order_constant_eq_zero] at e1
    omega)
  have t0 : t ≠ 0 := fun c => tr (c ▸ isAlgebraic_zero)
  have hH : t ∈ galois_double_theta_translate (field_range_le_of_ratios_generate (e none)) := (mem_divisor_space_iff_1 t0).2 (by
    have := e2 0
    rw [map_zero, sub_zero] at this
    rw [this, sub_add_cancel]
    exact Finsupp.single_nonneg.2 zero_le_one)
  have m : ∀ i : Fin (N.toNat + 1), t ^ i.1 ∈ galois_double_theta_translate (N.toNat • field_range_le_of_ratios_generate (e none)) := fun i =>
    theta_translate_mono (nsmul_le_nsmul_left (Finsupp.single_nonneg.2 zero_le_one) (Nat.le_of_lt_succ i.2))
      (pow_mem_multiple_divisor hH _)
  have l := (LinearIndependent.of_comp (v := fun i => (⟨_, m i⟩ : galois_double_theta_translate _)) (galois_double_theta_translate _).subtype
    ((linear_independent_transcendental_powers tr).comp _ Fin.val_injective)).fintype_card_le_finrank
  have d : (N.toNat • field_range_le_of_ratios_generate (e none)).degree = N.toNat := by simp
  have := hN (N.toNat • field_range_le_of_ratios_generate (e none)) (by omega)
  rw [Fintype.card_fin] at l
  rw [lie_residual_commutes] at this
  omega

end has_bounded_polynomial_representation.V

end
