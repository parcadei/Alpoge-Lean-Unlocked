import P.ExistsChartForParameterFiber_M89560
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.padic_differential_family
open MvPolynomial ValuedFieldExtensions_6 E291425 AlgebraicCoordinates_1.admissible_local_sections
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
noncomputable section

theorem exists_uniform_arithmetic_bound (S : Finset base_field) : ∃ T : Finset scaled_corrections_mem_valuation_subring, T.card ≤ S.card + 1 ∧
    ∀ a : scaled_corrections_mem_valuation_subring, (a.rep 0 ≠ 0 → a.rep 1 / a.rep 0 ∈ S) → a ∈ T := by
  classical
  refine ⟨insert (.mk base_field ![0, 1] fun e => one_ne_zero (congrFun e 1))
    (S.image fun P => .mk base_field ![1, P] fun e => one_ne_zero (congrFun e 0)),
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le), fun a h => Finset.mem_insert.2 ?_⟩
  by_cases z : a.rep 0 = 0
  · refine .inl (a.mk_rep.symm.trans ((Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨a.rep 1, ?_⟩))
    funext i
    fin_cases i <;> simp [z]
  · exact .inr (Finset.mem_image.2 ⟨_, h z, (a.mk_rep.symm.trans
      ((Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨a.rep 0, (exists_chart_for_parameter_fiber z).symm⟩)).symm⟩)

theorem linear_factor_sq_dvd_of_double_root {p : Polynomial base_field} {P : base_field} (h : p.eval P = 0) (h' : p.derivative.eval P = 0) :
    (Polynomial.X - Polynomial.C P) ^ 2 ∣ p := by
  obtain ⟨r, rfl⟩ := Polynomial.dvd_iff_isRoot.2 h
  rw [sq]
  exact mul_dvd_mul_left _ (Polynomial.dvd_iff_isRoot.2 (by simpa using h'))

def homogeneous_gluing_base_change {k : Type} [Field k] (i : Fin 2) (α : k) : GeneratedDegreeBound k 2 := X i.succ - C α * X 0

theorem pderiv_gluing_base_change {k : Type} [Field k] (i j : Fin 2) (α : k) : pderiv j.succ (homogeneous_gluing_base_change i α) = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [homogeneous_gluing_base_change, h, Pi.single_apply, (Fin.succ_ne_zero j).symm]

theorem singular_etale_chart_base_change {k : Type} [Field k] (i : Fin 2) (α : k) : CommonFormallyEtaleHypersurfaceChart (homogeneous_gluing_base_change i α) :=
  (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous ((isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _)) fun e => one_ne_zero
    (((pderiv_gluing_base_change i i α).trans (if_pos rfl)).symm.trans ((congrArg (pderiv i.succ) e).trans (map_zero _)))).1

theorem exists_gluing_root {k : Type} [Field k] {A B : GeneratedDegreeBound k 2} (hA : CommonFormallyEtaleHypersurfaceChart A) (hB : CommonFormallyEtaleHypersurfaceChart B) (h : IsRelPrime A B) (i : Fin 2) :
    ∃ R : Finset k, ∀ y : Fin 3 → k, y 0 ≠ 0 → eval y A = 0 → eval y B = 0 → ∃ α ∈ R, eval y (homogeneous_gluing_base_change i α) = 0 := by
  classical
  obtain ⟨ρ, U, V, h0, e⟩ := elim hA hB h 0 i.succ (Fin.succ_ne_zero i).symm
  refine ⟨ρ.roots.toFinset, fun y frame_residual a b => ⟨(y 0)⁻¹ * y i.succ, Multiset.mem_toFinset.2
    ((Polynomial.mem_roots h0).2 ?_), by simp [homogeneous_gluing_base_change, mul_right_comm _ _ (y 0), frame_residual]⟩⟩
  have := e k ((y 0)⁻¹ • y) (inv_mul_cancel₀ frame_residual)
  rw [aeval_smul_of_homogeneous_3 hA.2, aeval_smul_of_homogeneous_3 hB.2, show aeval y A = 0 from a, show aeval y B = 0 from b] at this
  simpa [Polynomial.coe_aeval_eq_eval] using this

theorem exists_finite_coordinates_of_rel_prime {A B : GeneratedDegreeBound Q 2} (hA : CommonFormallyEtaleHypersurfaceChart A) (hB : CommonFormallyEtaleHypersurfaceChart B) (h : IsRelPrime A B) (i : Fin 2) : ∃ R : Finset Q,
    ∀ᶠ n in root_coroot_span, ∀ p : Fin 3 → base_field, p 0 ≠ 0 → eval p (power_series_map_of_derivations n A) = 0 → eval p (power_series_map_of_derivations n B) = 0 →
      ∃ α ∈ R, eval p (power_series_map_of_derivations n (homogeneous_gluing_base_change i α)) = 0 := by
  obtain ⟨R, hR⟩ := exists_gluing_root hA hB h i
  refine ⟨R, eventually_forall_of_all_sequences fun y => ?_⟩
  by_cases h0 : y 0 = 0
  · exact (eq_zero_iff_eventually_representative_zero.1 h0).mono fun n e c => absurd e c
  by_cases h1 : eval y A = 0
  swap
  · exact (eventually_not_of_not_eventually (mt hom_103.2 h1)).mono fun n e _ c => absurd c e
  by_cases h2 : eval y B = 0
  swap
  · exact (eventually_not_of_not_eventually (mt hom_103.2 h2)).mono fun n e _ _ c => absurd c e
  obtain ⟨α, a, e⟩ := hR y h0 h1 h2
  exact (hom_103.1 e).mono fun n e _ _ _ => ⟨α, a, e⟩

theorem regular_away_from_pole_criterion {k : Type} [Field k] [CharZero k] {A : GeneratedDegreeBound k 2} (h : Squarefree A) :
    ∃ l : k, IsRelPrime A (pderiv 0 A + (C l * pderiv 1 A + C (l ^ 2) * pderiv 2 A)) := by
  have fin : ∀ π ∈ {π | π ∈ UniqueFactorizationMonoid.factors A},
      {l : k | π ∣ pderiv 0 A + (C l * pderiv 1 A + C (l ^ 2) * pderiv 2 A)}.Finite := fun π hπ => by
    have p := UniqueFactorizationMonoid.prime_of_factor π hπ
    obtain ⟨c, hc⟩ := E291425.not_dvd_partial_derivative p h (UniqueFactorizationMonoid.dvd_of_mem_factors hπ)
    haveI := (Ideal.span_singleton_prime p.ne_zero).2 p
    have z : ∀ x, Ideal.Quotient.mk (Ideal.span {π}) x = 0 ↔ π ∣ x := fun x =>
      Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
    generalize Ideal.Quotient.mk (Ideal.span {π}) = ψ at z
    refine ((Polynomial.finite_setOf_isRoot (p := Polynomial.C (ψ (pderiv 0 A)) + (Polynomial.X *
      Polynomial.C (ψ (pderiv 1 A)) + Polynomial.X ^ 2 * Polynomial.C (ψ (pderiv 2 A)))) fun e => hc ((z _).1 ?_)).preimage
      (ψ.comp C).injective.injOn).subset fun l hl => ?_
    · have := congrArg (Polynomial.coeff · c) e
      fin_cases c <;> simpa [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] using this
    · have := (z _).2 hl
      simp only [map_add, map_mul, map_pow] at this
      simpa only [Set.mem_preimage, Set.mem_setOf_eq, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, RingHom.comp_apply] using this
  obtain ⟨l, hl⟩ := ((Multiset.finite_toSet _).biUnion fin).exists_notMem
  refine ⟨l, (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors h.ne_zero).2 fun d h1 h2 p => ?_⟩
  obtain ⟨π, a, b⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd h.ne_zero p.irreducible h1
  exact hl (Set.mem_biUnion a (b.symm.dvd.trans h2))

theorem exists_coprime_singular_locus_bound {A : GeneratedDegreeBound Q 2} (hA : CommonFormallyEtaleHypersurfaceChart A) (h : Squarefree A) : ∃ B, CommonFormallyEtaleHypersurfaceChart B ∧ IsRelPrime A B ∧ ∀ᶠ n in root_coroot_span,
    ∀ p : Fin 3 → base_field, eval p (power_series_map_of_derivations n A) = 0 → (∀ i, eval p (pderiv i (power_series_map_of_derivations n A)) = 0) → eval p (power_series_map_of_derivations n B) = 0 := by
  by_cases u : IsUnit A
  · exact ⟨A, hA, u.isRelPrime_left, .of_forall fun _ _ e _ => e⟩
  obtain ⟨l, hl⟩ := regular_away_from_pole_criterion h
  refine ⟨_, (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (hA.2.pderiv.add ((hA.2.pderiv.C_mul _).add (hA.2.pderiv.C_mul _)))
    fun e => u (isRelPrime_zero_right.1 (e ▸ hl))).1, hl, ?_⟩
  filter_upwards [derivation_power_series_map_add (pderiv 0 A) (C l * pderiv 1 A + C (l ^ 2) * pderiv 2 A),
    derivation_power_series_map_add (C l * pderiv 1 A) (C (l ^ 2) * pderiv 2 A), derivation_series_mul (C l) (pderiv 1 A), derivation_series_mul (C (l ^ 2)) (pderiv 2 A),
    eventually_all.2 fun i => power_series_map_pderiv i A] with n h1 h2 h3 h4 h5 p _ e
  rw [h1, h2, h3, h4, h5, h5, h5, map_add, map_add, map_mul, map_mul, e, e, e, mul_zero, mul_zero, add_zero, add_zero]

theorem both {m : ℕ → ℕ} {ι : ℕ → Fin 3 → GeneratedDegreeBound base_field 1} (co : Core m ι)
    (hm : Tendsto m root_coroot_span atTop) {A B : GeneratedDegreeBound Q 2} (hA : CommonFormallyEtaleHypersurfaceChart A) (hB : CommonFormallyEtaleHypersurfaceChart B)
    (h : IsRelPrime A B) : ∀ᶠ n in root_coroot_span, ∃ T : Finset scaled_corrections_mem_valuation_subring, T.card ≤ 8 * m n ∧ ∀ a : scaled_corrections_mem_valuation_subring, (∀ P p, a.rep 0 ≠ 0 →
      P = a.rep 1 / a.rep 0 → (p = fun i => (is_homogeneous_det_1 (ι n i)).eval P) → p 0 ≠ 0 →
        eval p (power_series_map_of_derivations n A) = 0 ∧ eval p (power_series_map_of_derivations n B) = 0 ∨ (∃ i : Fin 2, eval p (pderiv i.succ (power_series_map_of_derivations n A)) ≠ 0) ∧
          (Polynomial.X - Polynomial.C P) ^ 2 ∣ aeval (fun i => is_homogeneous_det_1 (ι n i)) (power_series_map_of_derivations n A)) → a ∈ T := by
  obtain ⟨R, hR⟩ := exists_finite_coordinates_of_rel_prime hA hB h 0
  obtain ⟨R', hR'⟩ := exists_finite_coordinates_of_rel_prime hA hB h 1
  let f : R × R' ⊕ Fin 2 → Fin 2 → GeneratedDegreeBound Q 2 := Sum.elim (fun b => ![homogeneous_gluing_base_change 0 b.1, homogeneous_gluing_base_change 1 b.2]) ![![A, homogeneous_gluing_base_change 1 0], ![homogeneous_gluing_base_change 0 0, A]]
  have d := fun i j α => pderiv_gluing_base_change (k := Q) i j α
  have d0 : ∀ i α, pderiv 1 (homogeneous_gluing_base_change i α) = _ := fun i α => d i 0 α
  have d1 : ∀ i α, pderiv 2 (homogeneous_gluing_base_change i α) = _ := fun i α => d i 1 α
  have derivation_coordinate_eq_sum : ∀ b, eval_complexity_bound (f (.inl b)) = C 1 := fun b => by simp [f, eval_complexity_bound, d0, d1]
  have deriv_eq_sub_base_value : ∀ i : Fin 2, eval_complexity_bound (f (.inr i)) = pderiv i.succ A := fun i => by fin_cases i <;> simp [f, eval_complexity_bound, d0, d1]
  filter_upwards [co _ f (by
      rintro (b | b) i
      · fin_cases i <;> exact singular_etale_chart_base_change _ _
      · fin_cases b <;> fin_cases i
        exacts [hA, singular_etale_chart_base_change _ _, singular_etale_chart_base_change _ _, hA]),
    hR, hR', eventually_all.2 fun b => derivation_series_mul (f b 0) (f b 1), eventually_all.2 fun i => power_series_map_pderiv i A,
    polynomial_lift_constant (τ := Fin 3) (1 : Q), eventually_representative_ne_zero_1 (one_ne_zero : (1 : Q) ≠ 0), hm.eventually_ge_atTop 1]
    with n ⟨S, s1, s2⟩ r1 r2 c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation m1
  obtain ⟨T, t1, t2⟩ := exists_uniform_arithmetic_bound S
  refine ⟨T, by omega, fun a ha => t2 a fun a0 => s2 _ fun p0 => ?_⟩
  rcases ha _ _ a0 rfl rfl p0 with ⟨h1, h2⟩ | ⟨⟨i, h1⟩, h2⟩
  · obtain ⟨α, a1, a2⟩ := r1 _ p0 h1 h2
    obtain ⟨β, evr_100, blm_100⟩ := r2 _ p0 h1 h2
    refine ⟨.inl (⟨α, a1⟩, ⟨β, evr_100⟩), by rw [derivation_coordinate_eq_sum, curve_point_vanishing_of_fiber_hypotheses, eval_C]; exact integer_ring_criterion_of_saturation, ?_⟩
    rw [c1, map_mul, sq]
    exact mul_dvd_mul (Polynomial.dvd_iff_isRoot.2 ((eval_aeval_eq_aeval_eval_1 _ _ _).trans a2))
      (Polynomial.dvd_iff_isRoot.2 ((eval_aeval_eq_aeval_eval_1 _ _ _).trans blm_100))
  · refine ⟨.inr i, by rw [deriv_eq_sub_base_value, c2]; exact h1, ?_⟩
    rw [c1, map_mul]
    fin_cases i
    exacts [h2.mul_right _, h2.mul_left _]

theorem prime_family_of_eventual_core (co : ∀ m ι (q : ℕ → GeneratedDegreeBound base_field 2), (∀ n, IntegralFieldRealization (m n) (ι n) (q n)) → Tendsto m root_coroot_span atTop → Core m ι) : arithmetic_approximation_condition_1 := by
  refine fun _ => ⟨8, fun m ι q hp hm A hA _ => ⟨fun B hB _ h => (both (co m ι q hp hm) hm hA hB h).mono
    fun n ⟨T, t1, t2⟩ => ⟨T, t1, fun a h1 h2 => t2 a fun P p a0 e1 e2 _ => .inl ?_⟩, fun h => ?_⟩⟩
  · rw [show field_range_le_of_ratios_generate (ι n) a.rep = a.rep 0 ^ m n • p from _root_.funext fun i => by
      rw [e2, e1]; exact eval_homogeneous_eq_dehomogenized ((hp n).hom.1 i) a0] at h1 h2
    rw [eval_smul_of_homogeneous (homogeneous_power_series_map hA.2 n)] at h1
    rw [eval_smul_of_homogeneous (homogeneous_power_series_map hB.2 n)] at h2
    exact ⟨(mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (pow_ne_zero _ a0)),
      (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (pow_ne_zero _ a0))⟩
  obtain ⟨B, hB, c, e⟩ := exists_coprime_singular_locus_bound hA h
  filter_upwards [both (co m ι q hp hm) hm hA hB c, e] with n ⟨T, t1, t2⟩ e
  refine ⟨T, t1, fun a ⟨h1, h2⟩ => t2 a fun P p a0 e1 e2 p0 => ?_⟩
  have hh := homogeneous_power_series_map hA.2 n
  have hG : (bind₁ (ι n) (power_series_map_of_derivations n A)).IsHomogeneous _ := hh.aeval _ (hp n).hom.1
  have h_loc_16674 : is_homogeneous_det_1 (bind₁ (ι n) (power_series_map_of_derivations n A)) = aeval (fun i => is_homogeneous_det_1 (ι n i)) (power_series_map_of_derivations n A) :=
    DFunLike.congr_fun (comp_aeval (ι n) is_homogeneous_det_1) _
  have shifted_commutator_sandwich_eq_zero := (mul_eq_zero.1 ((eval_homogeneous_eq_dehomogenized hG a0).symm.trans h1)).resolve_left (pow_ne_zero _ a0)
  have mul_106 := (mul_eq_zero.1 ((eval_homogeneous_eq_dehomogenized hG.pderiv a0).symm.trans (h2 1))).resolve_left (pow_ne_zero _ a0)
  rw [← derivative_eq_specialized_pderiv] at mul_106
  rw [h_loc_16674, ← e1] at shifted_commutator_sandwich_eq_zero mul_106
  refine or_iff_not_imp_right.2 fun c => ?_
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ i : Fin 2, eval p (pderiv i.succ (power_series_map_of_derivations n A)) = 0 := fun i => by_contra fun h => c ⟨⟨i, h⟩, linear_factor_sq_dvd_of_double_root shifted_commutator_sandwich_eq_zero mul_106⟩
  have scaled_product_le_scaled_sq : eval p (power_series_map_of_derivations n A) = 0 := e2 ▸ (eval_aeval_eq_aeval_eval_1 _ _ _).symm.trans shifted_commutator_sandwich_eq_zero
  refine ⟨scaled_product_le_scaled_sq, e p scaled_product_le_scaled_sq (Fin.cases ?_ ad_mul_vec_eq_inclusion_mul_ad_mul_projection)⟩
  have := congrArg (eval p) hh.sum_X_mul_pderiv
  rw [map_nsmul, scaled_product_le_scaled_sq, nsmul_zero, map_sum, Fin.sum_univ_succ] at this
  simp only [map_mul, eval_X, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, mul_zero, Finset.sum_const_zero, add_zero] at this
  exact (mul_eq_zero.1 this).resolve_left p0

end
end AlgebraicCoordinates_1.padic_differential_family
