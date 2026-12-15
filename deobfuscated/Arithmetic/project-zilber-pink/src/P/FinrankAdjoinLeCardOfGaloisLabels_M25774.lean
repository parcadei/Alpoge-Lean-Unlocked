import P.AdditionFormulaDerivatives_M18384

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.InvariantOrthogonalityConditions
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module Polynomial
open scoped Classical
variable {L K M : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Field M] [NumberField M] {S S₁ : Set (PadicComplexValuation L)}
  {T : Set (PadicComplexValuation K)} {Y : Set (PadicComplexValuation M)} {k i j e e' l : ℕ} {φ : Isr_100 K →+ Isr_100 L} {ψ : Isr_100 M →+ Isr_100 K}

variable (S k e T i φ) in
structure MonomialPhaseOperator : Prop where
  a : ∀ z ∈ V T i, ∃ z' ∈ V S k, φ (exists_monic_division_degree_bound z) = exists_monic_division_degree_bound z'
  b : ∀ d ∈ uniform_polynomial_criterion T, derivation_place_bound_1 S k e (φ d)
  c : ∀ v : PadicComplexValuation L, ∃ w : PadicComplexValuation K, (∀ n : ℕ, (n : 𝓞 L) ∈ v.asIdeal → (n : 𝓞 K) ∈ w.asIdeal) ∧
    (w.asIdeal.absNorm.Prime → v.asIdeal.absNorm.Prime ∧ φ (.single w 1) = .single v 1)
theorem MonomialPhaseOperator.comp (p : MonomialPhaseOperator S T k i e φ) (q : MonomialPhaseOperator T Y i j e' ψ) : MonomialPhaseOperator S Y k j (e' * e) (φ.comp ψ) :=
  ⟨fun z m => (q.a z m).elim fun y r => (p.a y r.1).imp fun _ s => ⟨s.1, (congrArg φ r.2).trans s.2⟩, fun d m => by
    obtain ⟨z, a, c, b, r⟩ := q.b d m
    obtain ⟨y, a', s⟩ := p.a z a
    obtain ⟨x, a'', c', b', t⟩ := p.b c b
    exact ⟨y + e' • x, add_mem a' (nsmul_mem a'' _), c', b', by
      rw [AddMonoidHom.comp_apply, r, map_add, map_nsmul, s, t, map_add, map_nsmul, smul_add, mul_smul, add_assoc]⟩,
  fun v => (p.c v).elim fun w r => (q.c w).imp fun _ s => ⟨fun n m => s.1 n (r.1 n m), fun m =>
    (r.2 (s.2 m).1).imp_right (congrArg φ (s.2 m).2).trans⟩⟩
theorem monomial_phase_operator_id (h : S ⊆ S₁) : MonomialPhaseOperator S S₁ k k 1 (.id _) := ⟨fun z m => ⟨z, ScaledAdjointWitness h le_rfl m, rfl⟩, fun d m =>
  ⟨0, zero_mem _, d, uniform_criterion_iff_congruent.2 fun v q => uniform_criterion_iff_congruent.1 m v (h q), by simp⟩, fun v => ⟨v, fun _ => id, fun m => ⟨m, rfl⟩⟩⟩

theorem exists_monomial_phase_operator [Algebra L K] [IsGalois L K] (f : S.Finite) (h : ∀ (w : PadicComplexValuation K) (n : ℕ), exi_145 L w ∉ S →
    w.asIdeal.absNorm = (exi_145 L w).asIdeal.absNorm ^ n → derivation_place_bound_1 S k e (.single (exi_145 L w) n)) : ∃ i φ, MonomialPhaseOperator (K := K) S (exi_145 L ⁻¹' S) k i e φ := by
  obtain ⟨φ, e1⟩ : ∃ φ : Isr_100 K →+ Isr_100 L, ∀ w, φ (.single w 1) = generated_algebra_coordinate_derivation (w.asIdeal.relNorm (𝓞 L)) :=
    ⟨Finsupp.liftAddHom fun w => zmultiplesHom _ (generated_algebra_coordinate_derivation (w.asIdeal.relNorm (𝓞 L))), by simp⟩
  have e2 : ∀ w : PadicComplexValuation K, ∃ n : ℕ, w.asIdeal.absNorm = (exi_145 L w).asIdeal.absNorm ^ n ∧ φ (.single w 1) = .single (exi_145 L w) n := fun w => by
    have := w.isMaximal
    have := (exi_145 L w).isMaximal
    have : w.asIdeal.LiesOver (exi_145 L w).asIdeal := ⟨rfl⟩
    have q := Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (exi_145 L w).asIdeal
    exact ⟨_, by rw [← map_pow, ← q, Ideal.absNorm_relNorm], by rw [e1, q, ideal_divisor_prime_pow]⟩
  have spe_100 : ∀ I : Ideal (𝓞 K), I ≠ 0 → φ (generated_algebra_coordinate_derivation I) = generated_algebra_coordinate_derivation (I.relNorm (𝓞 L)) := fun I =>
    UniqueFactorizationMonoid.induction_on_prime I (absurd rfl) (fun x u _ => by
      have o : ∀ (F : Type) [Field F] [NumberField F], generated_algebra_coordinate_derivation (1 : Ideal (𝓞 F)) = 0 := fun F _ _ =>
        left_eq_add.1 ((congrArg generated_algebra_coordinate_derivation (mul_one 1)).symm.trans (ideal_divisor_mul one_ne_zero one_ne_zero))
      rw [isUnit_iff_eq_one.1 u, map_one, o, o, map_zero]) fun a p z q r _ => by
      rw [map_mul, ideal_divisor_mul q.ne_zero z, ideal_divisor_mul (mt Ideal.relNorm_eq_bot_iff.1 q.ne_zero) (mt Ideal.relNorm_eq_bot_iff.1 z), map_add, r z,
        ← e1 ⟨p, Ideal.isPrime_of_prime q, q.ne_zero⟩, ← Nat.cast_one, ← ideal_divisor_prime_pow, pow_one]
  have finite_prime_condition_of_max_valuation_diff : ∀ a p, φ (exists_monic_division_degree_bound (is_hypersurface_presentation_snd a p)) = exists_monic_division_degree_bound (sum_sq_norm_inner_matrix_mul_vec_eq L (is_hypersurface_presentation_snd a p)) := fun a p => by
    rw [coordinate_derivation_span_singleton, spe_100 _ (mt Ideal.span_singleton_eq_bot.1 p), Ideal.relNorm_singleton, ← coordinate_derivation_span_singleton (mt Algebra.intNorm_eq_zero.1 p)]
    exact congrArg exists_monic_division_degree_bound (equivariant_parametrization_injective (Algebra.algebraMap_intNorm (K := L) (L := K) a))
  obtain ⟨ρ, o⟩ := exists_prescribed_valuations f (fun _ => k) 0
  obtain ⟨i, q⟩ := exists_polynomial_relation_of_finrank_lt (local_contribution_bound_1 (algebraMap L K) f) fun w => valuation_eigenvalue_ne_zero (v := w) (window_unit_ne_zero (up K ρ))
  refine ⟨i, φ, fun z m => ⟨sum_sq_norm_inner_matrix_mul_vec_eq L z, fun v t => ?_, ?_⟩, fun d m => gen (H := AddSubgroup.comap φ
    { carrier := {d | derivation_place_bound_1 S k e d}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
      add_mem' := fun ⟨x, a, c, b, r⟩ ⟨y, a', c', b', r'⟩ => ⟨x + y, add_mem a a', c + c', add_mem b b', by
        rw [r, r', map_add, smul_add, add_add_add_comm]⟩
      neg_mem' := fun ⟨x, a, c, b, r⟩ => ⟨-x, neg_mem a, -c, neg_mem b, by rw [r, map_neg, smul_neg, neg_add]⟩ })
    fun w t => (e2 w).elim fun n r => (congrArg (derivation_place_bound_1 S k e) r.2).mpr (h w n (mt (uniform_criterion_iff_congruent.1 m w) t) r.1), fun v => ?_⟩
  · obtain ⟨w, rfl⟩ := exists_residue_specialization_preimage (algebraMap L K) v
    have : up K (sum_sq_norm_inner_matrix_mul_vec_eq L z) ∈ V (exi_145 L ⁻¹' S) i := by rw [normalized_weight_up]; exact sum_mem fun g _ => gaussian_twist_mem g m
    rw [← valuation_exponent_eq_of_agree.1 (o _ t).1, ← div_lt_one₀ (zero_lt_iff.2 (valuation_eigenvalue_ne_zero (window_unit_ne_zero ρ))), ← map_div₀, ← (valuation_le_one_iff_specialization _ w _).1, map_div₀, map_div₀,
      map_sub, map_one]
    exact (div_lt_one₀ (zero_lt_iff.2 (valuation_eigenvalue_ne_zero (window_unit_ne_zero (up K ρ))))).2 ((this w t).trans_le (q w t))
  · obtain ⟨a, p, b, q, rfl⟩ := exists_valuation_extension_adjoin z
    simp only [map_sub, finite_prime_condition_of_max_valuation_diff]
  · obtain ⟨w, rfl⟩ := exists_residue_specialization_preimage (algebraMap L K) v
    obtain ⟨n, r, s⟩ := e2 w
    refine ⟨w, fun n m => Set.mem_of_eq_of_mem (map_natCast (algebraMap (𝓞 L) (𝓞 K)) n).symm m, fun m => ?_⟩
    obtain rfl := (r ▸ m).eq_one_of_pow
    exact ⟨(r.trans (pow_one _)) ▸ m, s⟩

theorem norm_sub_one_smul_mem (v : PadicComplexValuation L) {x : ConvexEquivariantParametrization L} (m : x ∈ U {v}) : (v.asIdeal.absNorm - 1) • x ∈ V {v} 0 := by
  obtain ⟨g, -, a, b⟩ := exists_residue_unit_generator v
  obtain ⟨n, c⟩ := a x m
  exact mem_add_subgroup_of_eq (by rw [smul_sub, mul_smul, sub_add_cancel]) 
    (add_mem (nsmul_mem c (v.asIdeal.absNorm - 1)) ((b ((v.asIdeal.absNorm - 1) * n)).2 (dvd_mul_right _ n)))
theorem primitive_root_specialization (p : l.Prime) {ζ : L} (z : IsPrimitiveRoot ζ l) (ι : L →+* K) (w : PadicComplexValuation K) (h : eigenvalue_valuation_eq_of_integral_left_mul (exists_residue_specialization ι w) l = 1) {a : ConvexEquivariantParametrization L}
    (m : a ∈ U {exists_residue_specialization ι w}) (n : a ∉ V {exists_residue_specialization ι w} 0 ⊔ EtaleChartExtension l) {α : ConvexEquivariantParametrization K} (e : l • α = exists_congruent_lift_of_small_coordinates ι a) {f : ℕ}
    (r : w.asIdeal.absNorm = (exists_residue_specialization ι w).asIdeal.absNorm ^ f) : l ∣ f := by
  obtain ⟨t, q⟩ : l ∣ (exists_residue_specialization ι w).asIdeal.absNorm - 1 := z.dvd_of_pow_eq_one _ (by_contra fun c =>
    (norm_sub_one_smul_mem _ (x := mk ζ (z.ne_zero p.ne_zero)) (fun v _ => exists_finite_span_of_integral_generators.2 (valuation_eq_one_of_pow_eq_one_1 _ p.ne_zero ((congrArg _ z.1).trans (map_one _)))) _ rfl).not_ge
      (h.ge.trans ((mem_zero_locus_iff _ p.ne_zero (by rw [pow_right_comm, z.1, one_pow]) c).trans_eq (by rw [character_nsmul]; rfl))))
  have q0 := mt Ideal.absNorm_eq_zero_iff.1 (exists_residue_specialization ι w).ne_bot
  have bracket_quadratic_form_le := mt Ideal.absNorm_eq_one_iff.1 (exists_residue_specialization ι w).isPrime.ne_top
  obtain ⟨g, -, a1, a2⟩ := exists_residue_unit_generator (exists_residue_specialization ι w)
  obtain ⟨s, c⟩ := a1 a m
  have y := norm_sub_one_smul_mem w (x := α) (fun v i => i ▸ (smul_eq_zero.1 ((map_nsmul _ _ _).symm.trans
    (e ▸ (vanishing_iff_residue_specialization ι w a).2 (m _ rfl)))).resolve_left p.ne_zero) w rfl
  rw [r, show (exists_residue_specialization ι w).asIdeal.absNorm = l * t + 1 by omega, ← geom_sum_mul_add, Nat.add_sub_cancel, mul_comm l, ← mul_assoc,
    mul_smul, e, ← map_nsmul] at y
  generalize hs : ∑ i ∈ Finset.range f, (t * l + 1) ^ i = σ at y
  have y : (σ * t) • a ∈ V {exists_residue_specialization ι w} 0 := fun v i => i ▸ (valuation_le_one_iff_specialization ι w _).1.1 (by rw [map_sub, map_one]; exact y)
  have d := (a2 (σ * t * s)).1 (mem_add_subgroup_of_eq (by rw [smul_sub, mul_smul _ s, sub_sub_cancel]) (sub_mem y (nsmul_mem c (σ * t))))
  rw [q, mul_right_comm, Nat.mul_dvd_mul_iff_right (Nat.pos_of_ne_zero (by rintro rfl; omega)), p.dvd_mul] at d
  have d := d.resolve_right fun ⟨b, i⟩ => n (mem_sup_multiples_iff.2 ⟨b • g, by rwa [← mul_smul, ← i]⟩)
  simpa [← hs, ← ZMod.natCast_eq_zero_iff] using d
theorem weighted_monomial_mem (s : Finset L[X]) (h : ∀ f ∈ s, 0 < f.degree) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K)
    (_ : IsGalois L K), ∀ f ∈ s, ∃ x, (f.map (algebraMap L K)).eval x = 0 :=
  ⟨(∏ f ∈ s, f).SplittingField, _, .of_module_finite L _, _, ⟨⟩, fun f m => ((SplittingField.splits _).of_dvd (map_ne_zero
    (Finset.prod_ne_zero_iff.2 fun f m => ne_zero_of_degree_gt (h f m))) (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ m))).exists_eval_eq_zero
      (by rw [degree_map]; exact (h f m).ne')⟩

theorem map_coefficients_of_algebra_compatibility (e : ℕ) : e ≠ 0 → ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (S : Set (PadicComplexValuation L)) (k : ℕ), S.Finite →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (T : Set (PadicComplexValuation K)) (i : ℕ) (φ : Isr_100 K →+ Isr_100 L), T.Finite ∧ MonomialPhaseOperator S T k i e φ := by
  induction e using induction_on_primes with
  | zero => exact absurd rfl
  | one => exact fun _ L _ _ _ S k f => ⟨L, _, _, S, k, _, f, monomial_phase_operator_id subset_rfl⟩
  | prime_mul l e p ih =>
    intro z L _ _ _ S k f
    obtain ⟨F, _, _, _, _, r⟩ := weighted_monomial_mem {cyclotomic l L} (by simpa using degree_cyclotomic_pos l L p.pos)
    obtain ⟨ζ, r⟩ := r _ (Finset.mem_singleton_self _)
    rw [map_cyclotomic] at r
    have r := (isRoot_cyclotomic_iff_charZero p.pos).1 r
    have := isTotallyComplex_of_algebra L F
    obtain ⟨i, φ, m1⟩ := exists_monomial_phase_operator (K := F) (k := k) (e := 1) f fun w n q _ => ⟨0, zero_mem _, _,
      uniform_criterion_iff_congruent.2 fun v t => Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem t q), by rw [map_zero, zero_add, one_smul]⟩
    obtain ⟨B, evr_100, blm_100⟩ := exists_finite_exceptional_valuation_set F
    choose π blm_100 using fun P => blm_100 (.single P 1)
    obtain ⟨S₁, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ : ∃ S₁ : Set (PadicComplexValuation F), S₁.Finite ∧ exi_145 L ⁻¹' S ⊆ S₁ ∧ B ⊆ S₁ ∧ ∀ v ∉ S₁, eigenvalue_valuation_eq_of_integral_left_mul v l = 1 :=
      ⟨_, ((local_contribution_bound_1 _ f).union evr_100).union (exists_monic_division_degree_bound (mk (l : F) (Nat.cast_ne_zero.2 p.ne_zero))).hasFiniteSupport, fun _ m => .inl (.inl m),
        fun _ m => .inl (.inr m), fun v m => (exists_finite_span_of_integral_generators (x := mk _ _)).1 (by_contra fun q => m (.inr q))⟩
    obtain ⟨A, a1, a2, a3⟩ := addition_formula_derivatives p r s1 determinant_product_equations_of_pos π (fun P v m => blm_100 P v fun q => m (mul_vec_eq_zero_of_det_ne_zero q)) i
    obtain ⟨K, _, _, _, _, t⟩ := weighted_monomial_mem (a1.toFinset.image fun a => X ^ l - C (u a)) (Finset.forall_mem_image.2 fun a _ => by
      rw [degree_X_pow_sub_C p.pos]; exact Nat.cast_pos.2 p.pos)
    have := isTotallyComplex_of_algebra F K
    obtain ⟨j, ψ, dot_product_singleton_words⟩ := exists_monomial_phase_operator (K := K) (k := i) (e := l) s1 fun w n q y => by
      by_cases c : ∀ a ∈ A, a ∈ V {exi_145 F w} 0 ⊔ EtaleChartExtension l
      · obtain ⟨x, c1, d, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := a3 _ q c
        exact ⟨n • x, nsmul_mem c1 n, n • d, nsmul_mem c2 n, by
          rw [map_nsmul, smul_comm, ← smul_add, ← curve_point_vanishing_of_fiber_hypotheses, Finsupp.smul_single, nsmul_one]⟩
      obtain ⟨a, c⟩ := not_forall.1 c
      obtain ⟨c1, c2⟩ := Classical.not_imp.1 c
      obtain ⟨α, curve_point_vanishing_of_fiber_hypotheses⟩ := t _ (Finset.mem_image_of_mem _ (a1.mem_toFinset.2 c1))
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at curve_point_vanishing_of_fiber_hypotheses
      obtain ⟨b, rfl⟩ := primitive_root_specialization p r _ w (determinant_product_equations_of_pos _ q) (fun _ g => g ▸ a2 c1 _ q) c2 (α := mk α fun g => window_unit_ne_zero (up K a)
        (curve_point_vanishing_of_fiber_hypotheses.symm.trans (by rw [g, zero_pow p.ne_zero]))) (equivariant_parametrization_injective ((character_nsmul _ _).trans curve_point_vanishing_of_fiber_hypotheses)) y
      exact ⟨0, zero_mem _, .single (exi_145 F w) b, uniform_criterion_iff_congruent.2 fun v t => Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem t q), by simp⟩
    obtain ⟨M, _, _, Y, n, χ, mixed_anticommutator_eq_scaled_delta, ad_cube_apply_eq_ad_apply⟩ := ih (right_ne_zero_of_mul z) K _ j (local_contribution_bound_1 _ s1)
    exact ⟨M, _, _, Y, n, _, mixed_anticommutator_eq_scaled_delta, by simpa only [mul_one, mul_comm e] using ((m1.comp (monomial_phase_operator_id s2)).comp dot_product_singleton_words).comp ad_cube_apply_eq_ad_apply⟩

variable (K) in
theorem finrank_adjoin_le_card_of_galois_labels : ∃ f : ℤ[X], f.Monic ∧ ∀ p : ℕ, p.Prime → (f.map (Int.castRingHom (ZMod p))).Splits → ∀ w : PadicComplexValuation K,
    (p : 𝓞 K) ∈ w.asIdeal → w.asIdeal.absNorm = p := by
  let b := RingOfIntegers.basis K
  have m := monic_prod_of_monic Finset.univ _ fun i _ => minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℤ) (b i))
  refine ⟨_, m, fun p q s w h => ?_⟩
  have := Fact.mk q
  have := w.isPrime
  have := (CharP.charP_iff_prime_eq_zero q).2 ((map_natCast _ p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 h))
  let ι := ZMod.castHom dvd_rfl (𝓞 K ⧸ w.asIdeal) (n := p)
  refine (Nat.card_eq_of_bijective ι ⟨ι.injective, fun y => ?_⟩).symm.trans (Nat.card_zmod p)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← b.sum_repr y, map_sum]
  refine sum_mem (S := ι.range) fun i _ => ?_
  rw [map_zsmul]
  refine zsmul_mem (s.mem_range_of_isRoot (m.map _).ne_zero ?_) _
  rw [Polynomial.map_map, IsRoot, eval_map, RingHom.ext_int (ι.comp _) ((Ideal.Quotient.mk _).comp (algebraMap ℤ _)), ← hom_eval₂,
    ← aeval_def, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval _ _), map_zero]

variable (L) in
theorem exists_principal_prime_above [IsTotallyComplex L] {m : ℕ} (z : 0 < m) : ∃ (N : ℕ) (f : ℤ[X]), 0 < N ∧ f.Monic ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    (f.map (Int.castRingHom (ZMod p))).Splits → ∀ v : PadicComplexValuation L, (p : 𝓞 L) ∈ v.asIdeal →
      ∃ a, Ideal.span {a} = v.asIdeal ∧ (m : 𝓞 L) ∣ a - 1 := by
  have m0 : (m : L) ≠ 0 := Nat.cast_ne_zero.2 z.ne'
  have s := (exists_monic_division_degree_bound (mk _ m0)).hasFiniteSupport
  obtain ⟨k, d⟩ := exists_polynomial_relation_of_finrank_lt s fun v => valuation_eigenvalue_ne_zero (v := v) m0
  obtain ⟨h, h0, c⟩ := exi_103 L
  obtain ⟨K, _, _, T, i, φ, t, o⟩ := map_coefficients_of_algebra_compatibility _ (mul_ne_zero (exists_nonzero_product_inv_mem s k) h0) L _ k s
  obtain ⟨f, f1, f2⟩ := finrank_adjoin_le_card_of_galois_labels K
  refine ⟨∏ w ∈ t.toFinset, w.asIdeal.absNorm, f, Finset.prod_pos fun w _ => Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot), f1, fun p q n r v a => ?_⟩
  obtain ⟨w, tez_100, twm_100⟩ := o.c v
  have e := f2 p q r w (tez_100 p a)
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, g, g1, b⟩ := o.b (.single w 1) (uniform_criterion_iff_congruent.2 fun x j => Finsupp.single_eq_of_ne fun i =>
    n (e ▸ Finset.dvd_prod_of_mem _ (t.mem_toFinset.2 (i ▸ j))))
  obtain ⟨x, j⟩ := c g
  rw [(twm_100 (e ▸ q)).2, mul_smul, ← j, ← map_nsmul, ← map_add] at b
  have y2 := add_mem mixed_anticommutator_eq_scaled_delta (AddSubgroup.nsmul_relIndex_mem _ (show x ∈ U _ from fun v i => (DFunLike.congr_fun j v).trans
    ((Finsupp.smul_apply _ _ _).trans (smul_eq_zero_of_right h (uniform_criterion_iff_congruent.1 g1 v i)))))
  generalize y + (_ : ℕ) • x = y at b y2
  have b : ∀ t, eigenvalue_valuation_eq_of_integral_left_mul t (u y) = if v = t then exp (-1) else 1 := fun t => by
    rw [transfer_of_surjective_reindexing, ← division_bound_eq_valuation_exponent, ← b, Finsupp.single_apply]; split_ifs <;> rfl
  obtain ⟨α, i⟩ := mem_integers_of_valuation_le_one L (u y) fun t => (b t).trans_le (by split_ifs; exacts [definable_exists_bounded_degree 1, le_rfl])
  have exists_continuous_polynomial_divided_difference : ∀ β γ : 𝓞 L, eventually_eq_of_equal_invariants β ≠ 0 → (∀ t, eigenvalue_valuation_eq_of_integral_left_mul t (eventually_eq_of_equal_invariants γ) ≤ eigenvalue_valuation_eq_of_integral_left_mul t (eventually_eq_of_equal_invariants β)) → β ∣ γ := fun β γ n q =>
    (mem_integers_of_valuation_le_one L (eventually_eq_of_equal_invariants γ / eventually_eq_of_equal_invariants β) fun t => (map_div₀ _ _ _).trans_le
      ((div_le_one₀ (zero_lt_iff.2 (valuation_eigenvalue_ne_zero n))).2 (q t))).imp fun δ r => RingOfIntegers.coe_injective (by
        rw [map_mul, r, mul_div_cancel₀ _ n])
  refine ⟨α, le_antisymm ((Ideal.span_singleton_le_iff_mem _).2 (pow_one v.asIdeal ▸ homogeneous_eval_ne_zero_and_place.1 (i ▸ ((b v).trans (if_pos rfl)).le)))
    fun γ g => Ideal.mem_span_singleton.2 (exists_continuous_polynomial_divided_difference _ _ (i ▸ window_unit_ne_zero y) fun t => ?_), exists_continuous_polynomial_divided_difference _ _ m0 fun t => ?_⟩
  · rw [i, b]
    split_ifs with q
    exacts [(homogeneous_eval_ne_zero_and_place (k := 1)).2 (by rwa [pow_one, ← q]), poly_prime_of_valuation_test γ]
  · by_cases q : valuation_pow_degree_le_of_total_degree_le t (mk _ m0) = 0
    · exact (poly_prime_of_valuation_test _).trans (exists_finite_span_of_integral_generators.1 q).ge
    · rw [map_sub, map_one, i]; exact (y2 t q).le.trans (d t q)

end finite_scale_index.InvariantOrthogonalityConditions
