import P.ExistsPolynomialOfUnitDerivative_M79760

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.P
open MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.IntegralValuations finite_scale_index.IntegralValuations.P finite_scale_index.dist_le_of_observable_family_close.T
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : FiniteRelationWitnesses m} {τ : determinant_product_equations T}
variable {w : ValuationSubring T.Ω} {y : T.X}

theorem valuation_sub_lt_one_of_frobenius {L : Type} [Field L] (O : ValuationSubring L) (hp : p.Prime) (lt : O.valuation p < 1) {a b : L} (ha : a ∈ O) (hb : b ∈ O)
    {e : ℕ} (h : O.valuation (a ^ p ^ e - b ^ p ^ e) < 1) : O.valuation (a - b) < 1 := by
  have k : ∀ a : O, IsLocalRing.residue O a = 0 ↔ O.valuation (a : L) < 1 := fun a =>
    (IsLocalRing.residue_eq_zero_iff _).trans (O.valuation_lt_one_iff _)
  haveI : CharP (IsLocalRing.ResidueField O) p :=
    (CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast (IsLocalRing.residue O), k]; simpa using lt)
  haveI := Fact.mk hp
  have := (k ((⟨a, ha⟩ : O) ^ p ^ e - (⟨b, hb⟩ : O) ^ p ^ e)).2 h
  rw [map_sub, map_pow, map_pow, ← sub_pow_char_pow, ← map_sub] at this
  exact (k ((⟨a, ha⟩ : O) - ⟨b, hb⟩)).1 (pow_eq_zero_iff (pow_ne_zero e hp.ne_zero) |>.1 this)
theorem differential_height_of_entry_bound (W : DifferentialHeightData m V τ w) {f : T.R} (h : CompatibleRingLift V (τ f)) (u : V.valuation (constantCoeff (τ f)) = 1) : w.valuation (T.ι f) = 1 :=
  (is_unit_at_iff_valuation_eq_one w (W.2 f h).1).2 fun l => u.not_lt ((W.2 f h).2.1 l 0)
theorem with_top_add_lt_add_of_lt_of_le (W : DifferentialHeightData m V τ w) {f : T.R} (h : WeightedIrreducibilityBounds V (τ f)) : w.valuation (T.ι f) < 1 := (W.2 f (compatible_lift_of_weighted_bounds h)).2.2 h
theorem sum_mul_pow_eq_pow_mul_sum {L : Type} [Field L] (O : ValuationSubring L) (a : T.R →+ L) (h : ∀ j, ∀ f ∈ m.B V A, T.ideal_tuple_condition j f → O.valuation (a f) < 1) :
    ∀ f ∈ m.B V A, O.valuation (a f) < 1 := fun f r => by
  rw [recursive_weight_coeff_sum f, map_sum]; exact O.valuation.map_sum_lt one_ne_zero fun j _ => h j _ (coeff_recursive_weight_mem r j) (recursive_coeff_mem_1 f j)
theorem prime_valuation_of_theta_relations (cn : cocharacter_continuation_condition) (inj : ratio_data_of_finite_fiber_images) : even_theta_relations_condition := by
  intro T m V p G e s g Φ x I τ σ Ψ A B F S l exists_unique_adic_variable_lift cp γ hγ
  obtain ⟨exists_subst_hom_preserving_constant, cg⟩ := valuation_minor_bound inj T m V p G e s g Φ x I τ σ Ψ A B F S l exists_unique_adic_variable_lift
  obtain ⟨c, -⟩ := B.exists_maximal_ideal_of_valuation
  obtain ⟨w, W⟩ := structure_map_mem_centralizer inj T m V p G x I τ c
  obtain ⟨hp, K, π, s', transfer_definable_iff_from_distinguished_model, g_of_lefschetz_and_symmetric_operators⟩ := id G
  obtain ⟨A', le, l'⟩ := m.monomial_circuit_antitone ((T.up A l.1).2.1 _ (subspace_image_mem_open l.1 g))
  obtain ⟨ι, _, a, a1, ⟨i₀, a2⟩, a3⟩ := paired_frame_bound_of_det (m := m) l.2.1 l'.op
  have cm : ∀ d f, (w.comap (T.ext (T.ρ d).toRingEquiv).toRingHom).valuation (T.ι f) < 1 ↔ w.valuation (T.ι (T.ρ d f)) < 1 := fun d f =>
    (comap_valuation_lt_one_iff_3 _ _ _).trans (by rw [show (T.ext (T.ρ d).toRingEquiv).toRingHom (T.ι f) = T.ι (T.ρ d f) from ext_apply_inclusion _ _])
  obtain ⟨Q, _, hQ⟩ := W.1.exists_common_valuation_denominator A'
  choose R maximal_valuation_difference has_prescribed_valuation_weights_1 using fun i => (W.1.exi_108 (mul_mem hγ (l.2.1 (a1 i)))).exists_common_valuation_denominator A'
  obtain ⟨i, -, hi⟩ := (Ideal.subset_union_prime (s := Finset.univ) (f := R) i₀ i₀ (fun i _ _ _ => maximal_valuation_difference i) (I := Q)).1 fun b hb => by
    have n := (hQ (∏ i, ⟨_, l'.trace_span_of_paired_scalars V (l.2.1 (a1 i)) b.2⟩)).1 (Q.mem_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀))
      ((congrArg (· ∈ Q) (Subtype.ext ((m.sum_smul_div_pow_mem.1 b.2).1 _ a2) : ⟨_, l'.trace_span_of_paired_scalars V (l.2.1 (a1 i₀)) b.2⟩ = b)).mpr hb))
    rw [SubmonoidClass.coe_finset_prod] at n
    have := (cm _ _).1 (cn T m V K π s' p hp transfer_definable_iff_from_distinguished_model g_of_lefschetz_and_symmetric_operators cp A l.1 l.2.1 exists_unique_adic_variable_lift w _ W.1 (W.1.exi_108 hγ) _ (m.sum_smul_div_pow_mem.2 ⟨(a3 _ (m.sum_smul_div_pow_mem.1 b.2).1).2.2,
      (m.sum_smul_div_pow_mem.1 (prod_mem fun i _ => l'.trace_span_of_paired_scalars V (l.2.1 (a1 i)) b.2)).2⟩) n)
    by_contra z
    refine this.ne ?_
    rw [map_prod, map_prod, map_prod]
    exact Finset.prod_eq_one fun i t => (is_unit_at_iff_valuation_eq_one w (W.1.int (m.sum_smul_div_pow_mem.1 (l'.trace_span_of_paired_scalars V hγ (l'.trace_span_of_paired_scalars V (l.2.1 (a1 i)) b.2))).2)).2 fun v =>
      z (Set.mem_biUnion t ((has_prescribed_valuation_weights_1 i b).2 ((cm _ _).2 (rho_mul_apply γ (a i) b.1 ▸ v))))
  have d0 := mul_mem hγ (l.2.1 (a1 i))
  have st : ∀ n : ℕ, ∀ b ∈ m.B V A', w.valuation (T.ι b) < 1 → w.valuation (T.ι (T.ρ ((γ * a i) ^ n) b)) < 1 := fun n b r v => by
    induction n with
    | zero => simpa using v
    | succ n k => rw [pow_succ', rho_mul_apply]; exact (cm _ _).1 ((has_prescribed_valuation_weights_1 i _).1 (hi ((hQ ⟨_, l'.trace_span_of_paired_scalars V (pow_mem d0 n) r⟩).2 k)))
  have d1 := Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd (m.op.2 _ (subspace_image_mem_open m.op.1 g)) d0 (n := (reindex_sigma_of_admissible m m g).factorial)
    fun _ => Nat.dvd_factorial
  have d2 : ((γ * a i) ^ (reindex_sigma_of_admissible m m g).factorial)⁻¹ * γ ^ (reindex_sigma_of_admissible m m g).factorial ∈ A := by
    haveI := l.2.2
    refine (QuotientGroup.eq (s := A.subgroupOf m.Γ) (a := (⟨_, d0⟩ : m.Γ) ^ (reindex_sigma_of_admissible m m g).factorial) (b := (⟨γ, hγ⟩ : m.Γ) ^ (reindex_sigma_of_admissible m m g).factorial)).1 ?_
    rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.eq.2 (show (⟨_, d0⟩ : m.Γ)⁻¹ * ⟨γ, hγ⟩ ∈ A.subgroupOf m.Γ by
      simpa [Subgroup.mem_subgroupOf] using a1 i)]
  have sf : ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A', w.valuation (T.ι f) < 1 → w.valuation (T.ι (T.ρ ((γ * a i) ^ (reindex_sigma_of_admissible m m g).factorial) f)) < 1 := fun f r v => by
    obtain ⟨t, t1, u, u1, t2, matrix_submodule_bound_combined⟩ := g_of_lefschetz_and_symmetric_operators.exists_column_choice_for_det_product l'.le W.1 r (ThetaLevelHypotheses _).one_mem one_ne_zero (by simpa using (w.valuation_le_one_iff _).1 v.le)
    obtain ⟨M, M0, -, hM⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (m.op.2 _ l'.op) d1.2
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero M0.ne'
    rw [mul_one] at matrix_submodule_bound_combined
    have := st (reindex_sigma_of_admissible m m g).factorial u u1 (by rwa [← matrix_submodule_bound_combined, map_mul, map_mul, t2, one_mul])
    rwa [← matrix_submodule_bound_combined, map_mul, map_mul, map_mul, (is_unit_at_iff_valuation_eq_one w (W.1.int (m.sum_smul_div_pow_mem.1 (l'.trace_span_of_paired_scalars V d1.2 t1)).2)).2 fun z => t2.not_lt (by
      have := st ((reindex_sigma_of_admissible m m g).factorial * M) _ (l'.trace_span_of_paired_scalars V d1.2 t1) z
      rwa [← rho_mul_apply, pow_mul, ← pow_succ, (m.sum_smul_div_pow_mem.1 t1).1 _ hM.1] at this), one_mul] at this
  refine ⟨_, ⟨d1.2, d1.1⟩, d2, ?_⟩
  generalize (γ * a i) ^ (reindex_sigma_of_admissible m m g).factorial = d at d1 sf
  obtain ⟨γ', r, k⟩ := (analytic_polynomial_bound_condition_holds T m A l.1).1 T.R ((T.ρ (g * d * g⁻¹) : T.R →+* T.R).comp Ψ.toRingHom) Ψ.toRingHom _ le_rfl fun f t =>
    m.mem_of_mem_function_space (V := ⊤) (K := ⊤) (m.generated_subring_le (S := (m.A ⊤ ⊤).comap Ψ.toRingHom) (fun c _ => let ⟨_, _, e⟩ := exists_algebraic_conjugate_lift S.1.1 c
      e.symm.subst (motive := (· ∈ m.A ⊤ ⊤)) (m.derivation_variable_mem_supported trivial)) (fun j => (S.2.1 j).symm.subst (motive := (· ∈ m.A ⊤ ⊤)) (m.coordinate_mem_of_irreducible_chart ⊤ j))
      (m.lie_span_eq_top t)) _ d1.1
  replace k : ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, T.ρ (g * d * g⁻¹) (Ψ f) = Ψ (T.ρ γ' f) := k
  have monodromy_sup : ∀ {d}, d ∈ m.Γ → ∀ f ∈ m.B V A, T.ι (T.ρ d f) ∈ w := fun r f t => W.1.int (m.sum_smul_div_pow_mem.1 ((arithmetic_function_family_of_intertwining l).trace_span_of_paired_scalars V r t)).2
  let φ (d : T.G) (r : d ∈ m.Γ) := (T.ι.comp ((T.ρ d : T.R →+* T.R).comp (m.B V A).subtype)).codRestrict w fun f => monodromy_sup r f.1 f.2
  have := (ideal_condition_of_analytic_extension inj T m V p G A l.1 l.2.1 exists_unique_adic_variable_lift).2 w _ (φ d d1.2) (φ γ' r) (IsLocalRing.maximalIdeal.isMaximal w).ne_top
    (fun f t => Subtype.ext (congrArg T.ι ((m.mem_of_mem_function_space t _ d1.2).trans (m.mem_of_mem_function_space t _ r).symm)))
    (c.1.2.imp fun n v => ⟨v.1, fun f t => (w.valuation_eq_one_iff _).2 (by
      change w.valuation (T.ι (T.ρ d f.1)) = 1
      rw [t, m.mem_of_mem_function_space (m.mem_submonoid_of_conjugate_period_lattice V (K := ⊤) n) _ d1.2]
      exact differential_height_of_entry_bound W (compatible_lift_of_generators inj G c (m.mem_submonoid_of_conjugate_period_lattice V n)) (by rw [c.2.2.1, v.2]))⟩) fun f => (w.valuation_lt_one_iff _).2
    (sum_mul_pow_eq_pow_mul_sum w ((T.ι.comp (T.ρ d : T.R →+* T.R)).toAddMonoidHom - (T.ι.comp (T.ρ γ' : T.R →+* T.R)).toAddMonoidHom) (fun j f t h => by
      have f1 := (m.sum_smul_div_pow_mem.1 t).1
      have valuation_subring_coordinate_criterion := m.mem_subgroup_space_of_mem_top (I 0)
      have u := w.valuation.map_sub_lt (with_top_add_lt_add_of_lt_of_le W ((cg j _ ((arithmetic_function_family_of_intertwining l).trace_span_of_paired_scalars V r t) (ideal_tuple_condition_action h)).2 (I 0))) (sf _ (mem_span_of_mem_bounded le ((ThetaLevelHypotheses _).sub_mem
        ((ThetaLevelHypotheses _).mul_mem ((ThetaLevelHypotheses _).pow_mem (mem_span_of_mem_bounded (inf_le_left.trans l.2.1) valuation_subring_coordinate_criterion) _) (mem_span_of_mem_bounded inf_le_right
          (fixed_of_conjugate_fixed B.pb.1 ((S.2.2.1 f).2 f1)))) ((ThetaLevelHypotheses _).mul_mem ((ThetaLevelHypotheses _).pow_mem (mem_span_of_mem_bounded inf_le_right (fixed_of_conjugate_fixed B.pb.1 (mem_span_of_mem_bounded l.2.1 valuation_subring_coordinate_criterion))) _)
          ((ThetaLevelHypotheses _).pow_mem (mem_span_of_mem_bounded inf_le_left f1) _)))) (with_top_add_lt_add_of_lt_of_le W ((cg j f t h).2 (I 0))))
      simp only [map_sub, map_mul, map_pow, (realization_intertwines_conjugate_action B.pb.1 d _).trans (congrArg Φ (k f f1)), fixed_of_conjugate_fixed B.pb.1 valuation_subring_coordinate_criterion d d1.1, valuation_subring_coordinate_criterion _ d1.2] at u
      rw [sub_sub_sub_cancel_left, ← mul_sub, map_mul, map_pow, differential_height_of_entry_bound W (B.fr _).1 (by rw [c.2.2.1, eval_monodromy B, (evaluation_valuation_eq_one G c).2]), one_pow,
        one_mul] at u
      exact valuation_sub_lt_one_of_frobenius w hp (by simpa using (W.1.valuation_map_lt_one_iff_2 p).2 (by simpa using g_of_lefschetz_and_symmetric_operators.derivation_of_leibniz_1.1)) (monodromy_sup d1.2 f t) (monodromy_sup r f t) u) f.1 f.2)
  intro f t
  obtain ⟨n, v⟩ := g_of_lefschetz_and_symmetric_operators.exists_pow_mul_mem hp t
  have := local_inclusion_injective (congrArg Subtype.val (RingHom.congr_fun this ⟨_, v⟩))
  rw [k f t, show T.ρ d f = T.ρ γ' f by simpa [hp.ne_zero] using this]
theorem ratio_range_smul (h : m.WittCoordinateLift V y) : ∃ i, V.valuation (T.ev y (m.z i)) = 1 := by
  obtain ⟨c, k, u⟩ := h.2
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.common_positive_degree.1.ne (by simpa using m.common_positive_degree.2 _ k))
  obtain ⟨a, e⟩ := (dvd_pow_self (projective_filtration_family m V i) (Finsupp.mem_support_iff.1 r)).trans (Finset.dvd_prod_of_mem (fun i => projective_filtration_family m V i ^ c i) r)
  have e' : m.compare_compatible_matrix_images c = m.z i * a.1 := by simpa [projective_filtration_family, compare_compatible_matrix_images, Finsupp.prod] using congrArg Subtype.val e
  rw [e', map_mul, map_mul] at u
  exact ⟨i, eq_one_of_one_le_mul_left ((V.valuation_le_one_iff _).2 (h.1 i)) ((V.valuation_le_one_iff _).2 (m.eval_mem_of_generators_mem_1 h.1 _ a.2)) u.ge⟩
theorem witt_coordinate_lift_unit_smul (h : m.WittCoordinateLift V y) {t : ℂˣ} (u : V.valuation t.1 = 1) : m.WittCoordinateLift V (t • y) :=
  ⟨fun i => (m.map_zeta_ratio_inv_action i t y).symm.subst (motive := (· ∈ V)) (mul_mem (pow_mem ((V.valuation_le_one_iff _).1 u.le) 1) (h.1 i)),
    h.2.imp fun c k => ⟨k.1, (congrArg _ (m.monomial_degree_condition c t y)).trans (by rw [map_mul, map_pow, u, one_pow, one_mul, k.2])⟩⟩
theorem exists_residue_matrix_witness (inj : ratio_data_of_finite_fiber_images) : even_theta_relations_condition_2 := by
  rintro T m V p G e s g Φ x I τ σ Ψ A B F S l exists_unique_adic_variable_lift w A' y y' W le on pt ⟨ε, e1, e2, spe_100⟩ mv fr
  obtain ⟨exists_subst_hom_preserving_constant, cg⟩ := valuation_minor_bound inj T m V p G e s g Φ x I τ σ Ψ A B F S l exists_unique_adic_variable_lift
  have legendre_parameter := le.trans inf_le_left
  have projective_reduction_family := fun i => m.top_bound_le_subgroup_bound l.2.1 (m.coordinate_mem_of_irreducible_chart V i)
  obtain ⟨θ, t1⟩ := exists_polynomial_of_unit_derivative (Φ : T.R →ₐ[Alg_100] T.R) ε
  replace t1 : ∀ j f, T.ideal_tuple_condition j f → θ f = Φ f * ε ^ j := t1
  obtain ⟨i, u⟩ := ratio_range_smul on.1
  have key : ∀ j, ∀ f ∈ m.B V A, T.ideal_tuple_condition j f → V.valuation (T.ev y (m.z i) ^ (p ^ e * j) * T.ev (s • g • y) (Ψ f) -
      T.ev (s • g • y) (m.z i) ^ j * T.ev y f ^ p ^ e) < 1 := fun j f t h => by
    have b : Φ (Ψ f) * ε ^ j ∈ m.B V A' := m.sum_smul_div_pow_mem.2 ⟨(ThetaLevelHypotheses _).mul_mem (mem_span_of_mem_bounded (le.trans inf_le_right) (fixed_of_conjugate_fixed B.pb.1
      (m.sum_smul_div_pow_mem.1 ((exists_subst_hom_preserving_constant f).2 t)).1)) ((ThetaLevelHypotheses _).pow_mem (m.sum_smul_div_pow_mem.1 e1).1 j), t1 j _ (S.1.2.1 j f h) ▸ m.integral_elem_map (θ : T.R →+* T.R)
      (fun a r => (m.sum_smul_div_pow_mem.1 (m.generated_subring_le (S := (m.B V A').comap (θ : T.R →+* T.R)) (fun c v => (θ.commutes c).symm.subst
        (motive := (· ∈ m.B V A')) (m.top_bound_le_subgroup_bound (legendre_parameter.trans l.2.1) (m.derivation_variable_mem_supported v))) (fun k => ((t1 1 _ (m.map_zeta_ratio_inv_action k)).trans (by ring)).symm.subst
        (motive := (· ∈ m.B V A')) (spe_100 k)) r)).2) (m.sum_smul_div_pow_mem.1 ((exists_subst_hom_preserving_constant f).2 t)).2⟩
    have := on.2 (ε ^ j * (m.z i ^ (p ^ e * j) * Φ (Ψ f) - Φ (m.z i) ^ j * f ^ p ^ e)) (by
      convert sub_mem (mul_mem (pow_mem (weighted_log_prime_bound legendre_parameter (projective_reduction_family i)) (p ^ e * j)) b) (mul_mem (pow_mem (spe_100 i) j) (pow_mem (weighted_log_prime_bound legendre_parameter t) (p ^ e))) using 1
      ring) (by
      rw [map_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((w.valuation_le_one_iff _).2 (W.1.int (m.sum_smul_div_pow_mem.1 (pow_mem e1 j)).2)))
        (with_top_add_lt_add_of_lt_of_le W ((cg j f t h).2 i)))
    rwa [map_mul, map_mul, map_pow, map_pow, e2, one_pow, one_mul, map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, B.pb.1,
      B.pb.1] at this
  have u' : V.valuation (T.ev (s • g • y) (m.z i)) = 1 := by
    obtain ⟨k, v⟩ := ratio_range_smul pt
    have := key 1 _ (projective_reduction_family k) (m.map_zeta_ratio_inv_action k)
    rw [Valuation.map_sub_swap, S.2.1, pow_one] at this
    exact eq_one_of_one_le_mul_left ((V.valuation_le_one_iff _).2 (pt.1 i)) ((V.valuation_le_one_iff _).2 (pow_mem (on.1.1 k) (p ^ e)))
      (by rw [← map_mul, valuation_one_of_close this (by rw [map_mul, map_pow, u, v, one_pow, one_mul])])
  have n0 : T.ev (s • g • y) (m.z i) ≠ 0 := fun z => by simp [z] at u'
  have valuation_bound_weighted_family : V.valuation (T.ev y (m.z i) ^ p ^ e / T.ev (s • g • y) (m.z i)) = 1 := by rw [map_div₀, map_pow, u, u', one_pow, div_one]
  let t := Units.mk0 _ fun z => zero_ne_one ((map_zero V.valuation).symm.trans (z ▸ valuation_bound_weighted_family))
  have exists_specialization_aeval_ne_zero := witt_coordinate_lift_unit_smul pt (t := t) valuation_bound_weighted_family
  have c : ∀ f ∈ m.B V A, V.valuation (T.ev (t • s • g • y) f - T.ev y' f) < 1 := fun f r => by
    obtain ⟨f, rfl⟩ := Ψ.surjective f
    refine sum_mul_pow_eq_pow_mul_sum V (((T.ev (t • s • g • y) : T.R →+* ℂ).comp Ψ.toRingHom).toAddMonoidHom -
      ((T.ev y' : T.R →+* ℂ).comp Ψ.toRingHom).toAddMonoidHom) (fun j f r h => ?_) f ((exists_subst_hom_preserving_constant f).1 r)
    change V.valuation (T.ev (t • s • g • y) (Ψ f) - T.ev y' (Ψ f)) < 1
    rw [mv f (m.sum_smul_div_pow_mem.1 r).1, ← sub_sub_sub_cancel_right _ _ (T.ev y f ^ p ^ e)]
    refine V.valuation.map_sub_lt (lt_of_eq_of_lt ?_ (key j f r h)) (fr f r)
    rw [← one_mul (V.valuation _), ← one_pow j, ← u', ← map_pow, ← map_mul, show T.ev (t • s • g • y) (Ψ f) = _ from S.1.2.1 j f h t _,
      mul_sub, ← mul_assoc, ← mul_pow, show _ * t.1 = _ from mul_div_cancel₀ _ n0, pow_mul]
  have c' := fun f r => (Valuation.map_sub_swap _ _ _).trans_lt (c f r)
  exact ⟨t * s, mul_smul t s (g • y) ▸ ⟨exists_specialization_aeval_ne_zero, ⟨fun k => mem_of_valuation_sub_lt_one_1 (c' _ (projective_reduction_family k)) (exists_specialization_aeval_ne_zero.1 k), exists_specialization_aeval_ne_zero.2.imp fun d k =>
    ⟨k.1, valuation_one_of_close (c' _ (m.top_bound_le_subgroup_bound l.2.1 (m.mem_submonoid_of_conjugate_period_lattice V d))) k.2⟩⟩, c⟩⟩

end finite_scale_index.ValuationLinearAlgebra.P
