import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_condition_of_ideal_valuation

open Module IsLocalRing

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def exists_adjoin_lift (B : Subalgebra F K) (W : ValuationSubring K) (h : ∀ b : B, b.1 ∈ W) : B →+* W where
  toFun b := ⟨b.1, h b⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem exists_alg_closed_valuation_extension (B : Subalgebra F K) (hB : AffineDedekindModel B) (W : ValuationSubring K) (htop : W ≠ ⊤)
    (h : ∀ b : B, b.1 ∈ W) (happ : ∀ f ∈ W, ∃ s ∈ B, W.valuation s = 1 ∧ s * f ∈ B) :
    Function.Surjective ((residue W).comp (exists_adjoin_lift B W h)) ∧
      (RingHom.ker ((residue W).comp (exists_adjoin_lift B W h))).IsMaximal ∧
      RingHom.ker ((residue W).comp (exists_adjoin_lift B W h)) ≠ ⊥ ∧
      ∀ b, b ∈ RingHom.ker ((residue W).comp (exists_adjoin_lift B W h)) ↔ W.valuation b.1 < 1 := by
  have := hB.is_dedekind_domain
  set q := (residue W).comp (exists_adjoin_lift B W h) with hq
  have hmem : ∀ b, b ∈ RingHom.ker q ↔ W.valuation b.1 < 1 := by
    intro b
    rw [RingHom.mem_ker, hq, RingHom.comp_apply, residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    rfl
  have hprime : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
  have eva_108 : RingHom.ker q ≠ ⊥ := by
    intro hbot
    apply htop
    rw [eq_top_iff]
    intro z _
    have := hB.fraction
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
    have hy1 : W.valuation y.1 = 1 := by
      refine le_antisymm ((W.valuation_le_one_iff _).2 (h y)) ?_
      refine not_lt.1 fun hlt => hy0 ?_
      have : y ∈ RingHom.ker q := (hmem y).2 hlt
      rw [hbot] at this
      exact (Submodule.mem_bot _).1 this
    rw [← W.valuation_le_one_iff, map_div₀]
    change W.valuation x.1 / W.valuation y.1 ≤ 1
    rw [hy1, div_one]
    exact (W.valuation_le_one_iff _).2 (h x)
  have hmax : (RingHom.ker q).IsMaximal := hprime.isMaximal eva_108
  refine ⟨?_, hmax, eva_108, hmem⟩
  intro r
  obtain ⟨w, rfl⟩ := residue_surjective r
  obtain ⟨s, hsB, hs1, finite_place_sum_of_projective_image⟩ := happ w.1 w.2
  have hs : (⟨s, hsB⟩ : B) ∉ RingHom.ker q := fun hk => by
    have := (hmem _).1 hk
    change W.valuation s < 1 at this
    rw [hs1] at this
    exact lt_irrefl _ this
  obtain ⟨y, i, hi, hyi⟩ := hmax.exists_inv hs
  refine ⟨y * ⟨s * w.1, finite_place_sum_of_projective_image⟩, ?_⟩
  have h_mem_1918 : q i = 0 := hi
  have h1 : q y * q ⟨s, hsB⟩ = 1 := by
    have := congrArg q hyi
    rw [map_add, map_mul, h_mem_1918, add_zero, map_one] at this
    exact this
  have h2 : q ⟨s * w.1, finite_place_sum_of_projective_image⟩ = q ⟨s, hsB⟩ * residue W w := by
    rw [hq, RingHom.comp_apply, RingHom.comp_apply, ← map_mul]
    rfl
  rw [map_mul, h2, ← mul_assoc, h1, one_mul]

theorem valuation_subring_le_of_same_center (B : Subalgebra F K) (W W' : ValuationSubring K)
    (h' : ∀ b : B, b.1 ∈ W') (happ : ∀ f ∈ W, ∃ s ∈ B, W.valuation s = 1 ∧ s * f ∈ B)
    (exists_det_difference_representation : ∀ b : B, W.valuation b.1 < 1 ↔ W'.valuation b.1 < 1) : W ≤ W' := by
  intro f hf
  obtain ⟨s, hsB, hs1, finite_place_sum_of_projective_image⟩ := happ f hf
  have hs' : W'.valuation s = 1 := by
    refine le_antisymm ((W'.valuation_le_one_iff _).2 (h' ⟨s, hsB⟩)) (not_lt.1 fun hlt => ?_)
    have := (exists_det_difference_representation ⟨s, hsB⟩).2 hlt
    change W.valuation s < 1 at this
    rw [hs1] at this
    exact lt_irrefl _ this
  rw [← W'.valuation_le_one_iff]
  have := (W'.valuation_le_one_iff _).2 (h' ⟨s * f, finite_place_sum_of_projective_image⟩)
  change W'.valuation (s * f) ≤ 1 at this
  rwa [map_mul, hs', one_mul] at this

theorem valuation_approximation_of_dedekind (B : Subalgebra F K) (hB : AffineDedekindModel B) {ι : Type} [Fintype ι]
    (W : ι → ValuationSubring K) (hinj : Function.Injective W) (htop : ∀ i, W i ≠ ⊤)
    (h : ∀ i (b : B), b.1 ∈ W i)
    (happ : ∀ i, ∀ f ∈ W i, ∃ s ∈ B, (W i).valuation s = 1 ∧ s * f ∈ B) :
    ∃ (I : Ideal B) (p : ι → Ideal B) (_ : ∀ i, (p i).IsMaximal),
      (∀ b, b ∈ I ↔ ∀ i, (W i).valuation b.1 < 1) ∧ I ≠ ⊥ ∧ I.IsRadical ∧
      finrank F (B ⧸ I) = ∑ i, finrank F (B ⧸ p i) ∧
      ∀ i, ∃ ρ : W i →+* B ⧸ p i, Function.Surjective ρ ∧
        ∀ (b : B) (w : W i), w.1 = b.1 → ρ w = Ideal.Quotient.mk (p i) b := by
  have := hB.is_dedekind_domain
  have := hB.finiteType
  let q : ∀ i, B →+* ResidueField (W i) := fun i => (residue (W i)).comp (exists_adjoin_lift B (W i) (h i))
  have hq := fun i => exists_alg_closed_valuation_extension B hB (W i) (htop i) (h i) (happ i)
  let p : ι → Ideal B := fun i => RingHom.ker (q i)
  have hmax : ∀ i, (p i).IsMaximal := fun i => (hq i).2.1
  have eva_108 : ∀ i, p i ≠ ⊥ := fun i => (hq i).2.2.1
  have hmem : ∀ i b, b ∈ p i ↔ (W i).valuation b.1 < 1 := fun i => (hq i).2.2.2
  have hcop : Pairwise (Function.onFun IsCoprime p) := by
    intro i i' hii
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
    refine (hmax i).coprime_of_ne (hmax i') fun hp => hii (hinj (le_antisymm ?_ ?_))
    · exact valuation_subring_le_of_same_center B _ _ (h i') (happ i) fun b => by rw [← hmem, ← hmem, hp]
    · exact valuation_subring_le_of_same_center B _ _ (h i) (happ i') fun b => by rw [← hmem, ← hmem, hp]
  refine ⟨⨅ i, p i, p, hmax, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    simp only [Ideal.mem_iInf, hmem]
  · choose a ha ha0 using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (eva_108 i)
    intro hbot
    have hc : ∏ i, a i ∈ ⨅ i, p i := by
      rw [Ideal.mem_iInf]
      intro i
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
      rw [hd]
      exact Ideal.mul_mem_right _ _ (ha i)
    rw [hbot, Ideal.mem_bot] at hc
    exact Finset.prod_ne_zero_iff.2 (fun i _ => ha0 i) hc
  · exact Ideal.isRadical_iInf _ fun i => (hmax i).isPrime.isRadical
  · have e : (B ⧸ ⨅ i, p i) ≃ₐ[F] ∀ i, B ⧸ p i :=
      AlgEquiv.ofRingEquiv (f := Ideal.quotientInfRingEquivPiQuotient p hcop) fun r => by
        rw [← Ideal.Quotient.mk_algebraMap]
        funext i
        exact (Ideal.quotientInfToPiQuotient_mk' p _ i).trans
          (Ideal.Quotient.mk_algebraMap F (p i) r)
    have : ∀ i, Module.Finite F (B ⧸ p i) := fun i => by
      have := hmax i
      let := Ideal.Quotient.field (p i)
      have : Algebra.FiniteType F (B ⧸ p i) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F (p i))
          (Ideal.Quotient.mkₐ_surjective F (p i))
      exact finite_of_finite_type_of_isJacobsonRing F (B ⧸ p i)
    have : ∀ i, Module.Free F (B ⧸ p i) := fun i => Module.Free.of_divisionRing F _
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  · intro i
    let e := RingHom.quotientKerEquivOfSurjective (hq i).1
    refine ⟨e.symm.toRingHom.comp (residue (W i)), e.symm.surjective.comp residue_surjective, ?_⟩
    intro b w hw
    have hw' : residue (W i) w = q i b := by
      show residue (W i) w = residue (W i) (exists_adjoin_lift B (W i) (h i) b)
      congr 1
      exact Subtype.ext hw
    show e.symm (residue (W i) w) = _
    rw [hw']
    exact RingHom.quotientKerEquivOfSurjective_symm_apply (hq i).1 b

end field_condition_of_ideal_valuation

theorem field_condition_of_ideal_valuation : field_generation_condition_2 := by
  intro b h_loc_22387 hV F _ _ P j hj
  obtain ⟨h_mem_1663, -, hG, -⟩ := b.words' F P.C
  have h_loc_12620 : sharp_mordell_conjecture F P.C.field := h_mem_1663.1
  obtain ⟨φ, h_loc_5430, h_arg_4036⟩ := b.dedekind_condition_6 F P.C.field P.C.prime_matrix_condition_of_siegel_geometry j hG hj.1
  obtain ⟨h_arg_12030, -, h_mem_624⟩ := h_loc_22387 F P.C.field P.C.prime_matrix_condition_of_siegel_geometry j hG hj.1 φ (-(j φ).order).toNat h_loc_5430
    (by omega) (by omega)
  have hB : AffineDedekindModel (exists_seq_lift_with_algebraic_extension F φ) := (b.valuation_submodule_condition_4 F P.C.field h_loc_12620 φ h_arg_12030).1.1
  have eval2_smul_of_is_homogeneous : Algebra.Smooth F (exists_seq_lift_with_algebraic_extension F φ) := (b.ring_algebra_condition_4 F P.C.field h_loc_12620 _ hB).1
  obtain ⟨hreg, h_loc_11455⟩ := b.absolute_value_extension_laws F P.C.field P.C.prime_matrix_condition_of_siegel_geometry j hG hj.1
  have is_unit_of_matrix_base_change : (exists_seq_lift_with_algebraic_extension F φ).map j = regular_away_from_pole_algebra j := by
    ext y
    rw [Subalgebra.mem_map, hreg]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, (h_mem_624 f).1 hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, (h_mem_624 f).2 hf, rfl⟩
  have h_inj_42 : Function.Injective j := j.toRingHom.injective
  let eB : exists_seq_lift_with_algebraic_extension F φ ≃ₐ[F] regular_away_from_pole_algebra j :=
    ((exists_seq_lift_with_algebraic_extension F φ).equivMapOfInjective j h_inj_42).trans (Subalgebra.equivOfEq _ _ is_unit_of_matrix_base_change)
  have heB : ∀ c, ((eB c : regular_away_from_pole_algebra j) : _) = j c.1 := fun c => rfl
  obtain ⟨⟨h_loc_11950, weight_difference_bound⟩, -⟩ := b.card_mul_error_le F P.C.field P.C.prime_matrix_condition_of_siegel_geometry j hG hj.1
  refine ⟨⟨Algebra.Smooth.of_equiv eB, h_loc_11950, weight_difference_bound⟩, ?_⟩
  obtain ⟨-, eL, hme_113⟩ := b.dedekind_domain_data_1 F P.C
  let W : P.Δ → ValuationSubring P.C.field := fun y => (eL y.1).1
  have hW : ∀ y : P.Δ, (W y).toSubring = localRing_1 y.1 := fun y => (hme_113 y.1).1
  have h_loc_25164 : Function.Injective W := fun y y' h_loc_7969 =>
    Subtype.ext (eL.injective (Subtype.ext h_loc_7969))
  have h_ne_176 : ∀ y : P.Δ, W y ≠ ⊤ := fun y =>
    ((hV F P.C y.1 (W y) (hW y)).2.1).1 (P.closed y.1 y.2)
  have hsub : ∀ (y : P.Δ) (c : exists_seq_lift_with_algebraic_extension F φ), c.1 ∈ W y := by
    intro y c
    refine (h_mem_624 c.1).1 c.2 (W y) (eL y.1).2 ?_
    by_contra eva_108
    simp only [not_exists, not_and, not_lt] at eva_108
    have hx : W y = (eL P.x.exists_balanced_affine_rescaling).1 := by
      apply ValuationSubring.toSubring_injective
      rw [(hme_113 P.x.exists_balanced_affine_rescaling).1]
      ext z
      change z ∈ W y ↔ z ∈ localRing_1 P.x.exists_balanced_affine_rescaling
      rw [← hj.2 z]
      exact ⟨eva_108 z, h_loc_11455 (W y) (eL y.1).2 eva_108 z⟩
    have hyx : y.1 = P.x.exists_balanced_affine_rescaling := eL.injective (Subtype.ext hx)
    exact P.off (hyx ▸ y.2)
  have happ : ∀ (y : P.Δ), ∀ f ∈ W y,
      ∃ s ∈ exists_seq_lift_with_algebraic_extension F φ, (W y).valuation s = 1 ∧ s * f ∈ exists_seq_lift_with_algebraic_extension F φ := by
    intro y
    have hO := b.dedekind_condition_7 P.C.field (exists_seq_lift_with_algebraic_extension F φ).toSubring hB.is_dedekind_domain hB.fraction
    exact (hO.2.2 (W y) fun f hf => hsub y ⟨f, hf⟩).1
  obtain ⟨I₀, p, h_loc_6878, hI₀, eva_108, h_loc_1568, hfin, hρ⟩ :=
    field_condition_of_ideal_valuation.valuation_approximation_of_dedekind (exists_seq_lift_with_algebraic_extension F φ) hB W h_loc_25164 h_ne_176 hsub happ
  let I : Ideal (regular_away_from_pole_algebra j) := Ideal.comap (eB.symm : regular_away_from_pole_algebra j →+* exists_seq_lift_with_algebraic_extension F φ) I₀
  have h_iff_25 : ∀ a, a ∈ I ↔ eB.symm a ∈ I₀ := fun a => Ideal.mem_comap
  have h_loc_9656 : I = Ideal.map (eB : exists_seq_lift_with_algebraic_extension F φ →+* regular_away_from_pole_algebra j) I₀ := by
    refine le_antisymm (fun a ha => ?_) (Ideal.map_le_iff_le_comap.2 fun c hc => ?_)
    · have := Ideal.mem_map_of_mem (eB : exists_seq_lift_with_algebraic_extension F φ →+* regular_away_from_pole_algebra j) ((h_iff_25 a).1 ha)
      simpa using this
    · rw [Ideal.mem_comap, h_iff_25]
      simpa using hc
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · intro f a period_pairing_add_left_1
    have hpre : (eB.symm a).1 = f := h_inj_42 (by rw [← heB, AlgEquiv.apply_symm_apply, period_pairing_add_left_1])
    rw [h_iff_25, hI₀, hpre]
    constructor
    · intro H y hy
      exact ((hV F P.C y _ (hW ⟨y, hy⟩)).1 f).2 (H ⟨y, hy⟩)
    · intro H y
      exact ((hV F P.C y.1 _ (hW y)).1 f).1 (H y.1 y.2)
  · intro hbot
    apply eva_108
    rw [eq_bot_iff]
    intro c hc
    have h_mem_2316 : eB c ∈ I := by
      rw [h_iff_25, AlgEquiv.symm_apply_apply]
      exact hc
    rw [hbot, Ideal.mem_bot] at h_mem_2316
    rw [Ideal.mem_bot]
    exact eB.injective (h_mem_2316.trans (map_zero eB).symm)
  · exact h_loc_1568.comap _
  · rw [LinearEquiv.finrank_eq (Ideal.quotientEquivAlg I₀ I eB h_loc_9656).symm.toLinearEquiv, hfin,
      Pair.residue_degree_eq_finrank_of_surjective, ← Finset.sum_coe_sort P.Δ]
    refine Finset.sum_congr rfl fun y _ => ?_
    obtain ⟨ρ, h_le_6177, h_loc_21028⟩ := hρ y
    have := h_loc_6878 y
    let := Ideal.Quotient.field (p y)
    refine ((hV F P.C y.1 (W y) (hW y)).2.2 (exists_seq_lift_with_algebraic_extension F φ ⧸ p y) ρ h_le_6177 fun a w hw => ?_).symm
    rw [h_loc_21028 (algebraMap F (exists_seq_lift_with_algebraic_extension F φ) a) w hw, Ideal.Quotient.mk_algebraMap]

end w_arith.SmoothCurve_1
