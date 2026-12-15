import P.TendstoOfFlatValuationTransfer_M48540
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace finite_scale_index.weighted_degree_sequence_condition.IntegralPlaces
open IntermediateField IsUltrametricDist
noncomputable section
variable {K C : Type} [Field K] [NormedField C] [IsUltrametricDist C] [Algebra K C] {p : ℕ}

open Filter Topology
theorem norm_algebraic_embeddings_eq (K : Subfield C) (hc : IsComplete (K : Set C)) (mul_le_small_rpow : ∃ x ∈ K, 1 < ‖x‖) {F : Type} [Field F] [Algebra K F]
    [Algebra.IsAlgebraic K F] (f g : F →ₐ[K] C) (a : F) : ‖f a‖ = ‖g a‖ := by
  letI : NontriviallyNormedField K := ⟨mul_le_small_rpow.elim fun x h => ⟨⟨x, h.1⟩, h.2⟩⟩
  haveI := hc.completeSpace_coe
  have key : ∀ f : F →ₐ[K] C, ‖f a‖ = spectralNorm K F a := fun f => spectralNorm_unique_field_norm_ext
    (f := (NormedField.toAbsoluteValue C).comp f.toRingHom.injective) (fun x => congrArg norm (f.commutes x)) a
  rw [key, key]
omit [IsUltrametricDist C] in
theorem exists_compatible_dual_derivation [CompleteSpace C] (A : Subfield C) (d : Dense (A : Set C)) (σ : C →+* C) (h : ∀ a ∈ A, ‖σ a‖ = ‖a‖) :
    ∃ τ : C →+* C, (∀ a, ‖τ a‖ = ‖a‖) ∧ ∀ a ∈ A, τ a = σ a := by
  have unit_of_sub_mem_nonunits : UniformContinuous (σ.comp A.subtype) := 
    (AddMonoidHomClass.isometry_of_norm (σ.comp A.subtype) fun a : A => h a a.2).uniformContinuous
  have valuation_eq_of_uniformization : IsUniformInducing A.subtype := isUniformEmbedding_subtype_val.isUniformInducing
  have bounded_complexity_of_uniform_implication : DenseRange A.subtype := d.denseRange_val
  have e := (valuation_eq_of_uniformization.isDenseInducing bounded_complexity_of_uniform_implication).extend_eq unit_of_sub_mem_nonunits.continuous
  exact ⟨IsDenseInducing.extendRingHom valuation_eq_of_uniformization bounded_complexity_of_uniform_implication unit_of_sub_mem_nonunits, fun a => bounded_complexity_of_uniform_implication.induction_on a (isClosed_eq
    (uniformContinuous_uniformly_extend valuation_eq_of_uniformization bounded_complexity_of_uniform_implication unit_of_sub_mem_nonunits).continuous.norm continuous_norm) fun b => (congrArg norm (e b)).trans (h b b.2),
    fun a ha => e ⟨a, ha⟩⟩
theorem geometric_reduction_of_algebraic_tower [CompleteSpace C] (K : Subfield C) (hc : IsClosed (K : Set C)) (mul_le_small_rpow : ∃ x ∈ K, 1 < ‖x‖)
    (d : Dense {a : C | IsAlgebraic K a}) (σ : C ≃+* C) (fx : ∀ a ∈ K, σ a = a) :
    ∃ τ : C ≃+* C, (∀ a, ‖τ a‖ = ‖a‖) ∧ ∀ a, IsAlgebraic K a → τ a = σ a := by
  have key : ∀ σ : C ≃ₐ[K] C, ∃ τ : C →+* C, (∀ a, ‖τ a‖ = ‖a‖) ∧ ∀ a, IsAlgebraic K a → τ a = σ a := fun σ =>
    (exists_compatible_dual_derivation (algebraicClosure K C).toSubfield (d.mono fun a h => mem_algebraicClosure_iff.2 h) σ fun a ha =>
      norm_algebraic_embeddings_eq K hc.isComplete mul_le_small_rpow (σ.toAlgHom.comp (algebraicClosure K C).val) (algebraicClosure K C).val ⟨a, ha⟩).imp
      fun τ h => ⟨h.1, fun a ha => h.2 a (mem_algebraicClosure_iff.2 ha)⟩
  choose T t1 t2 using key
  have inv : ∀ σ : C ≃ₐ[K] C, (T σ).comp (T σ.symm) = RingHom.id C := fun σ => RingHom.ext fun a => congrFun
    (Continuous.ext_on d (AddMonoidHomClass.isometry_of_norm ((T σ).comp (T σ.symm)) fun a =>
      (t1 _ _).trans (t1 _ _)).continuous continuous_id fun a ha => by
        show T σ (T σ.symm a) = a
        rw [t2 _ a ha, t2 σ (σ.symm a) (ha.algHom σ.symm.toAlgHom), σ.apply_symm_apply]) a
  let s : C ≃ₐ[K] C := AlgEquiv.ofRingEquiv (f := σ) fun x => fx x x.2
  exact ⟨RingEquiv.ofRingHom (T s) (T s.symm) (inv s) (inv s.symm), t1 s, t2 s⟩

variable [CharZero C]
theorem PrimeGeneratedNorm.annihilator_extension (B : PrimeGeneratedNorm K C p) {ζ : C} {n : ℕ} (h : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    minpoly K ζ = Polynomial.cyclotomic (p ^ (n + 1)) K := by
  have exists_residue_unit_generator : Polynomial.aeval ζ (Polynomial.cyclotomic (p ^ (n + 1)) K) = 0 := by
    rw [← Polynomial.eval_map_algebraMap, Polynomial.map_cyclotomic]
    exact h.isRoot_cyclotomic (pow_pos B.prime.pos _)
  have sum_imaginary_smul_eq : IsIntegral K ζ := ⟨_, Polynomial.cyclotomic.monic _ K, exists_residue_unit_generator⟩
  refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic sum_imaginary_smul_eq) (Polynomial.cyclotomic.monic _ K)
    (minpoly.dvd K ζ exists_residue_unit_generator) (not_lt.1 fun c => ?_)).symm
  rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow_succ B.prime, ← Polynomial.natDegree_taylor _ 1] at c
  have o := B.ske_100 h c
  obtain ⟨i, hi⟩ := Polynomial.support_nonempty.2 ((map_ne_zero_iff _ (Polynomial.taylor_injective (1 : K))).2 (minpoly.ne_zero sum_imaginary_smul_eq))
  have z : ∑ i ∈ (Polynomial.taylor 1 (minpoly K ζ)).support, algebraMap K C ((Polynomial.taylor 1 (minpoly K ζ)).coeff i) *
      (ζ - 1) ^ i = 0 := by
    refine Eq.trans ((Polynomial.aeval_def (ζ - 1) _).trans Polynomial.eval₂_eq_sum).symm ?_
    rw [Polynomial.taylor_apply, Polynomial.aeval_comp]
    simp
  rw [z, nnnorm_zero] at o
  exact mul_ne_zero ((map_ne_zero (algebraMap K C)).2 (Polynomial.mem_support_iff.1 hi)) (pow_ne_zero i
    (norm_pos_iff.1 (B.coordinate_derivative_of_simple_root h).1)) (nnnorm_eq_zero.1 ((Finset.sup_eq_bot_iff _ _).1 o.symm i hi))
theorem PrimeGeneratedNorm.exists_bounded_eliminant_of_invariant_family (B : PrimeGeneratedNorm K C p) [IsAlgClosed C] [Algebra.IsAlgebraic K C] (a : ℕ → ℕ) (a1 : ∀ i, a i ≡ a (i + 1) [MOD p ^ i])
    (a2 : ∀ i, ¬ p ∣ a (i + 1)) : ∃ σ : C ≃ₐ[K] C, ∀ i (ζ : C), ζ ^ p ^ i = 1 → σ ζ = ζ ^ a i := by
  haveI := RingHom.charZero (algebraMap K C)
  haveI : IsAlgClosure K C := ⟨inferInstance, inferInstance⟩
  let T : ℕ → Set (C ≃ₐ[K] C) := fun i => {σ | ∀ ζ : C, ζ ^ p ^ i = 1 → σ ζ = ζ ^ a i}
  have local_congruence_of_intertwining : ∀ i, T (i + 1) ⊆ T i := fun i σ h ζ e => by
    rw [h ζ (by rw [pow_succ, pow_mul, e, one_pow]), pow_eq_pow_mod _ e, pow_eq_pow_mod (a i) e, a1 i]
  have cl : ∀ i, IsClosed (T i) := fun i => isClosed_iff_clusterPt.2 fun σ hσ ζ e => by
    obtain ⟨τ, t1, t2⟩ := mem_closure_iff.1 (mem_closure_iff_clusterPt.2 hσ) _ ((stabilizer_isOpen_of_isIntegral (K := K) ζ).preimage
      (continuous_const_mul σ⁻¹)) (by simp)
    rw [← t2 ζ e]
    exact (σ.symm_apply_eq.1 t1).symm
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T local_congruence_of_intertwining (fun i => Set.Nonempty.mono (local_congruence_of_intertwining i) (by
    haveI := NeZero.mk (pow_pos B.prime.pos (i + 1)).ne'
    obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot C (p ^ (i + 1))
    obtain ⟨σ, hσ⟩ := IsConjRoot.exists_algEquiv (K := K) (x := ζ ^ a (i + 1)) (y := ζ) ((B.annihilator_extension (h.pow_of_coprime _
      ((B.prime.coprime_iff_not_dvd.2 (a2 i)).symm.pow_right _))).trans (B.annihilator_extension h).symm)
    refine ⟨σ, fun ξ e => ?_⟩
    obtain ⟨k, -, rfl⟩ := h.eq_pow_of_pow_eq_one e
    rw [map_pow, hσ, pow_right_comm])) (cl 0).isCompact cl
  exact ⟨σ, Set.mem_iInter.1 hσ⟩
theorem PrimeGeneratedNorm.ring {K : Subfield C} (B : PrimeGeneratedNorm K C p) (W : Subring C) (hW : ∀ a, a ∈ W ↔ a ∈ K ∧ ‖a‖ ≤ 1) {j : ℕ} {ζ : C}
    (e : ζ ^ p ^ j = 1) : (∀ x ∈ Subfield.closure (insert ζ K), ‖x‖ ≤ 1 → x ∈ Subring.closure (insert ζ W)) ∧
      IsDiscreteValuationRing (Subring.closure (insert ζ W : Set C)) := by
  have h_loc_24325 : ∀ a : K, ‖(a : C)‖ ≤ 1 → (a : C) ∈ Subring.closure (insert ζ W : Set C) := fun a h =>
    Subring.subset_closure (.inr ((hW _).2 ⟨a.2, h⟩))
  have exists_unimodular_congr_lower_bound_of_diag : ∀ a ∈ K, a ∈ K⟮ζ⟯ := fun a h => IntermediateField.algebraMap_mem K⟮ζ⟯ ⟨a, h⟩
  obtain ⟨l, lR, analytic_at_of_local_condition, l1, h⟩ : ∃ l ∈ Subring.closure (insert ζ W : Set C), 0 < ‖l‖ ∧ ‖l‖ < 1 ∧ ∀ x ∈ K⟮ζ⟯,
      (‖x‖ ≤ 1 → x ∈ Subring.closure (insert ζ W : Set C)) ∧ (x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖l‖ ^ n) := by
    obtain ⟨_ | n, -, hn⟩ := (Nat.dvd_prime_pow B.prime).1 (orderOf_dvd_of_pow_eq_one e)
    · obtain rfl := orderOf_eq_one_iff.1 hn
      refine ⟨p, _root_.natCast_mem _ p, B.localized_indicator_weight_sub_eq, B.lt, fun x hx => ?_⟩
      obtain ⟨a, rfl⟩ := mem_bot.1 (adjoin_one.le hx)
      exact ⟨h_loc_24325 a, fun z => B.scaled_ball_mean_le_integral a ((map_ne_zero _).1 z)⟩
    have h := hn ▸ IsPrimitiveRoot.orderOf ζ
    obtain ⟨analytic_at_of_local_condition, l1⟩ := B.coordinate_derivative_of_simple_root h
    have lR : ζ - 1 ∈ Subring.closure (insert ζ W : Set C) := sub_mem (Subring.subset_closure (.inl rfl)) (one_mem _)
    refine ⟨_, lR, analytic_at_of_local_condition, l1, fun x hx => ?_⟩
    obtain ⟨g, g1, rfl⟩ := B.rep h hx
    have o := B.ske_100 h g1
    refine ⟨fun x1 => sum_mem fun i hi => mul_mem (h_loc_24325 _ (not_lt.1 fun c => ?_)) (pow_mem lR i), fun z => ?_⟩
    · obtain ⟨k, hk⟩ := B.scaled_ball_mean_le_integral _ (Polynomial.mem_support_iff.1 hi)
      have a := (NNReal.coe_le_coe.2 ((Finset.le_sup (f := fun i => ‖algebraMap K C (g.coeff i) * (ζ - 1) ^ i‖₊) hi).trans_eq
        o.symm)).trans x1
      have com_109 := (one_lt_zpow_iff_right_of_lt_one₀ B.localized_indicator_weight_sub_eq B.lt).1 (c.trans_eq hk)
      have ist_101 := (Polynomial.le_natDegree_of_mem_supp i hi).trans_lt g1
      rw [coe_nnnorm, norm_mul, norm_pow, hk, ← norm_primitive_root_sub_one_pow B.prime h, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ analytic_at_of_local_condition.ne', zpow_le_one_iff_right_of_lt_one₀ analytic_at_of_local_condition l1] at a
      generalize p ^ n * (p - 1) = E at a ist_101
      nlinarith
    · obtain ⟨i, hi, a⟩ := Finset.exists_mem_eq_sup _ (Finset.nonempty_of_sum_ne_zero z)
        fun i => ‖algebraMap K C (g.coeff i) * (ζ - 1) ^ i‖₊
      obtain ⟨k, hk⟩ := B.scaled_ball_mean_le_integral _ (Polynomial.mem_support_iff.1 hi)
      exact ⟨_, (congrArg NNReal.toReal (o.trans a)).trans (by
        rw [coe_nnnorm, norm_mul, norm_pow, hk, ← norm_primitive_root_sub_one_pow B.prime h, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
          ← zpow_add₀ analytic_at_of_local_condition.ne'])⟩
  refine ⟨fun x hx => (h x ((Subfield.closure_le (t := K⟮ζ⟯.toSubfield)).2
    (Set.insert_subset (mem_adjoin_simple_self K ζ) exists_unimodular_congr_lower_bound_of_diag) hx)).1, ?_⟩
  have le : Subring.closure (insert ζ W : Set C) ≤ K⟮ζ⟯.toSubfield.toSubring ⊓ Pol_101 C := Subring.closure_le.2 (Set.insert_subset
    ⟨mem_adjoin_simple_self K ζ, (isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos B.prime.pos j, e⟩).norm_eq_one.le⟩
    fun a ha => ⟨exists_unimodular_congr_lower_bound_of_diag a ((hW a).1 ha).1, ((hW a).1 ha).2⟩)
  generalize Subring.closure (insert ζ W : Set C) = R at *
  have un : ∀ x : R, ‖(x : C)‖ = 1 → IsUnit x := fun x x1 => .of_mul_eq_one ⟨_, (h _ (inv_mem (le x.2).1)).1 (by
    rw [norm_inv, x1, inv_one])⟩ (Subtype.ext (mul_inv_cancel₀ (norm_pos_iff.1 (one_pos.trans_eq x1.symm))))
  have nn : ∀ x : R, x ≠ 0 → ∃ n : ℕ, ‖(x : C)‖ = ‖l‖ ^ n := fun x x0 => by
    obtain ⟨n, hn⟩ := (h x (le x.2).1).2 fun z => x0 (Subtype.ext z)
    lift n to ℕ using (zpow_le_one_iff_right_of_lt_one₀ analytic_at_of_local_condition l1).1 (hn.symm.trans_le (le x.2).2)
    exact ⟨n, hn.trans (zpow_natCast _ _)⟩
  have exists_square_decomposition_of_quartic := norm_pos_iff.1 analytic_at_of_local_condition
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨⟨l, lR⟩, ⟨fun u => ?_, fun a b norm_bound_operator_action => ?_⟩, fun {x} x0 => ?_⟩
  · obtain ⟨y, hy⟩ := u.exists_right_inv
    exact l1.not_ge (norm_one.symm.trans_le ((congrArg (fun z : R => ‖(z : C)‖) hy).symm.trans_le (mat_101 le_rfl (le y.2).2)))
  · have z : a * b ≠ 0 := norm_bound_operator_action ▸ fun z => exists_square_decomposition_of_quartic (congrArg Subtype.val z)
    obtain ⟨i, hi⟩ := nn a (left_ne_zero_of_mul z)
    obtain ⟨k, hk⟩ := nn b (right_ne_zero_of_mul z)
    have : 1 = i + k := pow_right_injective₀ analytic_at_of_local_condition l1.ne ((pow_one _).trans ((congrArg (fun z : R => ‖(z : C)‖) norm_bound_operator_action).trans
      ((norm_mul (a : C) b).trans (by rw [hi, hk, ← pow_add]))))
    exact (by omega : i = 0 ∨ k = 0).imp (fun z => un a (by rw [hi, z, pow_zero])) fun z => un b (by rw [hk, z, pow_zero])
  · obtain ⟨n, hn⟩ := nn x x0
    have e1 : ‖(x : C) / l ^ n‖ = 1 := by rw [norm_div, norm_pow, hn, div_self (pow_pos analytic_at_of_local_condition n).ne']
    exact ⟨n, (un ⟨_, (h _ (div_mem (le x.2).1 (pow_mem (le lR).1 n))).1 e1.le⟩ e1).unit, Subtype.ext
      (mul_div_cancel₀ (x : C) (pow_ne_zero n exists_square_decomposition_of_quartic))⟩

theorem exists_independent_descent {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [hp : Fact p.Prime] (ν : AbsoluteValue Ω ℝ) (K : Subfield Ω)
    (W : Subring Ω) (nonarchimedean_sum_le_one_mul : IsNonarchimedean ν) (lt : ν p < 1) (hW : ∀ a, a ∈ W ↔ a ∈ K ∧ ν a ≤ 1)
    (tendsto_of_completion_fixed : ∀ x : ℕ → Ω, Tendsto (fun i => ν (x (i + 1) - x i)) atTop (𝓝 0) →
      ∃ a, Tendsto (fun i => ν (x i - a)) atTop (𝓝 0) ∧ ((∀ i, x i ∈ K) → a ∈ K))
    (derivation_of_leibniz_1 : ∀ a ∈ K, ν a < 1 → ν a ≤ ν p) (den : ∀ a (ε : ℝ), 0 < ε → ∃ b, IsAlgebraic K b ∧ ν (a - b) < ε) :
    (∀ σ : Ω ≃+* Ω, (∀ a ∈ K, σ a = a) → ∃ τ : Ω ≃+* Ω, (∀ a, ν (τ a) = ν a) ∧ ∀ a, IsAlgebraic K a → τ a = σ a) ∧
    (∀ z : ℤ_[p]ˣ, ∃ σ : Ω ≃+* Ω, (∀ a ∈ K, σ a = a) ∧ ∀ (i : ℕ) (ζ : Ω), ζ ^ p ^ i = 1 → IsAlgebraic K ζ ∧ σ ζ = ζ ^ z.1.appr i) ∧
    ∀ (j : ℕ) (ζ : Ω), ζ ^ p ^ j = 1 → (∀ x ∈ Subfield.closure (insert ζ K), ν x ≤ 1 → x ∈ Subring.closure (insert ζ W)) ∧
      IsDiscreteValuationRing (Subring.closure (insert ζ W : Set Ω)) := by
  letI : NormedField Ω := ν.toNormedField
  haveI : IsUltrametricDist Ω := isUltrametricDist_of_forall_norm_add_le_max_norm nonarchimedean_sum_le_one_mul
  have commuting_span_involution_bound : ∀ x : ℕ → Ω, CauchySeq x → ∃ a, Tendsto x atTop (𝓝 a) ∧ ((∀ i, x i ∈ K) → a ∈ K) := fun x hx =>
    (tendsto_of_completion_fixed x (((cauchySeq_iff_tendsto_dist_atTop_0.1 hx).comp (((tendsto_add_atTop_nat 1).prod_atTop tendsto_id).comp
      tendsto_atTop_diagonal)).congr
      fun i => dist_eq_norm (x (i + 1)) (x i))).imp fun a h => ⟨tendsto_iff_norm_sub_tendsto_zero.2 h.1, h.2⟩
  haveI : CompleteSpace Ω := Metric.complete_of_cauchySeq_tendsto fun x hx => (commuting_span_involution_bound x hx).imp fun _ h => h.1
  have B : PrimeGeneratedNorm K Ω p := .reindex_bounded_family hp.1 lt fun a => derivation_of_leibniz_1 a a.2
  refine ⟨geometric_reduction_of_algebraic_tower K (isSeqClosed_iff_isClosed.1 fun x a hx t => (commuting_span_involution_bound x t.cauchySeq).elim fun b h => tendsto_nhds_unique h.1 t ▸ h.2 hx)
    ⟨_, inv_mem (_root_.natCast_mem K p), ((one_lt_inv₀ B.localized_indicator_weight_sub_eq).2 lt).trans_eq (norm_inv _).symm⟩
    (Metric.dense_iff.2 fun a ε e => (den a ε e).imp fun b h => ⟨mem_ball_iff_norm'.2 h.2, h.1⟩), fun z => ?_,
    fun j ζ e => B.ring W hW e⟩
  haveI : IsAlgClosed (algebraicClosure K Ω) := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  obtain ⟨τ, hτ⟩ := PrimeGeneratedNorm.exists_bounded_eliminant_of_invariant_family (K := K) (C := algebraicClosure K Ω) ⟨B.1, B.2, B.3⟩ z.1.appr (fun i => (Nat.modEq_iff_dvd'
    (PadicInt.appr_mono _ i.le_succ)).2 (PadicInt.dvd_appr_sub_appr _ _ _ i.le_succ)) fun i c => PadicInt.prime_p.not_unit
      (isUnit_of_dvd_unit ((dvd_sub_left (Nat.cast_dvd_cast c)).1 ((dvd_pow_self _ i.succ_ne_zero).trans
        (Ideal.mem_span_singleton.1 (PadicInt.appr_spec _ z.1)))) z.isUnit)
  obtain ⟨σ, hσ⟩ := exists_ring_equiv_extending (Ω := Ω) τ.toRingEquiv
  refine ⟨σ, fun a ha => (hσ (algebraMap K _ ⟨a, ha⟩)).trans (congrArg Subtype.val (τ.commutes ⟨a, ha⟩)), fun i ζ e => ?_⟩
  have al : IsAlgebraic K ζ := .of_pow (pow_pos hp.1.pos i) (e ▸ isAlgebraic_one)
  exact ⟨al, (hσ ⟨ζ, mem_algebraicClosure_iff.2 al⟩).trans (congrArg Subtype.val (hτ i _ (Subtype.ext e)))⟩

end
end finite_scale_index.weighted_degree_sequence_condition.IntegralPlaces
