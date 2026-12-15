import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace marked_subalgebra_family_of_reduction

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem mem_place_ideal_iff {W : ValuationSubring K} (hW : Over k W) (τ f : K) :
    f ∈ exists_ball_differentiable_scaled_chart k W τ ↔ W.valuation f ≤ W.valuation τ := by
  refine ⟨fun hf => ?_, fun hf => Submodule.subset_span hf⟩
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => simp
  | add x y _ _ hx hy => exact (Valuation.map_add _ _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    rw [Algebra.smul_def, Valuation.map_mul]
    exact (mul_le_mul' ((W.valuation_le_one_iff _).2 (hW c)) hx).trans_eq (one_mul _)

theorem inv_not_mem_adjoin_transcendental {s : K} (hs : Transcendental k s) : s⁻¹ ∉ exists_seq_lift_with_algebraic_extension k s := by
  intro h
  let R := Algebra.adjoin k {s}
  let x : R := ⟨s, Algebra.self_mem_adjoin_singleton k s⟩
  have hx : ¬ IsUnit x := by
    intro hu
    have h2 : IsUnit ((Polynomial.algEquivOfTranscendental k s hs).symm x) := hu.map _
    rw [Polynomial.algEquivOfTranscendental_symm_gen] at h2
    exact Polynomial.not_isUnit_X h2
  obtain ⟨P, hP, hxP⟩ := Ideal.exists_le_maximal (Ideal.span {x})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := integralClosure R K) P (by
      intro y hy
      rw [RingHom.mem_ker] at hy
      have hy' : (y : K) = 0 := by simpa using congrArg Subtype.val hy
      have : y = 0 := Subtype.ext hy'
      rw [this]; exact P.zero_mem)
  have hxQ : algebraMap R (integralClosure R K) x ∈ Q := by
    have : x ∈ Ideal.under R Q := hQP ▸ hxP (Ideal.subset_span rfl)
    exact this
  have h1 : algebraMap R (integralClosure R K) x * ⟨s⁻¹, h⟩ = 1 := by
    apply Subtype.ext
    simp [x, hs.ne_zero]
  exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 (h1 ▸ Q.mul_mem_right _ hxQ))

theorem algebraic_mem_valuation_subring_1 {W : ValuationSubring K} (hW : Over k W) {f : K}
    (hf : IsAlgebraic k f) : f ∈ W := by
  obtain ⟨p, hp, hpf⟩ := hf.isIntegral
  let φ : k →+* W := (algebraMap k K).codRestrict W hW
  have hint : IsIntegral W f := ⟨p.map φ, hp.map φ, by
    rw [Polynomial.eval₂_map]; convert hpf; exact RingHom.ext fun _ => rfl⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hy]; exact y.2

theorem exists_not_mem_of_transcendental {f : K} (hf : Transcendental k f) :
    ∃ W : ValuationSubring K, Over k W ∧ f ∉ W := by
  have hs : Transcendental k f⁻¹ := fun h => hf (IsAlgebraic.inv_iff.1 h)
  have hn := inv_not_mem_adjoin_transcendental hs
  rw [inv_inv] at hn
  have : IsIntegrallyClosedIn (exists_seq_lift_with_algebraic_extension k f⁻¹).toSubring K :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure (Algebra.adjoin k {f⁻¹}) K).toSubring K)
  obtain ⟨V, hV, h_ne_zero_128⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (exists_seq_lift_with_algebraic_extension k f⁻¹).toSubring) hn
  exact ⟨V, fun c => hV ((exists_seq_lift_with_algebraic_extension k f⁻¹).algebraMap_mem c), h_ne_zero_128⟩

theorem ternary_relation_specialization {R : Subalgebra k K} (hR : AffineDedekindModel R) (I : Ideal R) (hI : I ≠ ⊥) :
    Module.Finite k (R ⧸ I) := by
  have := hR.is_dedekind_domain
  have := hR.finiteType
  have : Algebra.FiniteType k (R ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I)
      (Ideal.Quotient.mkₐ_surjective k I)
  refine (Module.finite_iff_krullDimLE_zero k (R ⧸ I)).2
    (Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.2 fun J blo_104 => ?_)
  have hJ1 : J.IsPrime := blo_104.1.1
  exact Ring.DimensionLEOne.maximalOfPrime (fun h => hI (le_bot_iff.1 (h ▸ blo_104.1.2))) hJ1

def valuation_approximation_of_dedekind (R : Subalgebra k K) (W : ValuationSubring K) (h_loc_13004 : (R : Set K) ⊆ W) (τ : K) :
    Ideal R where
  carrier := {r | W.valuation (r : K) ≤ W.valuation τ}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, AddMemClass.coe_add] at *
    exact (Valuation.map_add _ _ _).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, MulMemClass.coe_mul] at *
    rw [Valuation.map_mul]
    exact (mul_le_mul' ((W.valuation_le_one_iff _).2 (h_loc_13004 c.2)) hx).trans_eq (one_mul _)

theorem mem_valuation_ideal_iff_le {R : Subalgebra k K} {W : ValuationSubring K} {h_loc_13004 : (R : Set K) ⊆ W} {τ : K}
    (r : R) : r ∈ valuation_approximation_of_dedekind R W h_loc_13004 τ ↔ W.valuation (r : K) ≤ W.valuation τ := Iff.rfl

theorem finite_dimensional_valuation_quotient {R : Subalgebra k K} (hR : AffineDedekindModel R) {W : ValuationSubring K}
    (hW : Over k W) (h_loc_13004 : (R : Set K) ⊆ W)
    (hunit : ∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R) {τ : K} (hτ : τ ≠ 0) :
    FiniteDimensional k (Quot (exists_ball_differentiable_scaled_chart k W 1) (exists_ball_differentiable_scaled_chart k W τ)) := by
  have := hR.is_dedekind_domain
  have := hR.fraction
  let I := valuation_approximation_of_dedekind R W h_loc_13004 τ
  have hI : I ≠ ⊥ := by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) τ
    have hb : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.2
    have h_le_7069 : ((b : R) : K) ≠ 0 := fun h => hb (Subtype.ext h)
    have hab' : τ * ((b : R) : K) = (a : K) := hab
    intro hbot
    have ha : a ∈ I := by
      change W.valuation (a : K) ≤ W.valuation τ
      rw [← hab', Valuation.map_mul]
      exact (mul_le_mul' le_rfl ((W.valuation_le_one_iff _).2 (h_loc_13004 (b : R).2))).trans_eq
        (mul_one _)
    rw [hbot, Ideal.mem_bot] at ha
    rw [ha] at hab'
    exact hτ ((mul_eq_zero.1 hab').resolve_right h_le_7069)
  have := ternary_relation_specialization hR I hI
  let e : R →ₗ[k] exists_ball_differentiable_scaled_chart k W 1 :=
    { toFun := fun r => ⟨r, (mem_place_ideal_iff hW 1 r).2 (by
        rw [map_one]; exact (W.valuation_le_one_iff _).2 (h_loc_13004 r.2))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : R →ₗ[k] Quot (exists_ball_differentiable_scaled_chart k W 1) (exists_ball_differentiable_scaled_chart k W τ) := (Submodule.mkQ _).comp e
  have exists_det_difference_representation : I.restrictScalars k ≤ LinearMap.ker f := by
    intro r hr
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    change (r : K) ∈ exists_ball_differentiable_scaled_chart k W τ
    exact (mem_place_ideal_iff hW τ r).2 hr
  have : Module.Finite k (R ⧸ I.restrictScalars k) :=
    Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv k I).symm
  refine Module.Finite.of_surjective ((I.restrictScalars k).liftQ f exists_det_difference_representation) ?_
  intro q
  obtain ⟨⟨g, hg⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have h_mem_530 : g ∈ W := (W.valuation_le_one_iff _).1 (by simpa using (mem_place_ideal_iff hW 1 g).1 hg)
  obtain ⟨s, h_lt_54, hs1, hsg⟩ := hunit g h_mem_530
  let m := LinearMap.mulLeft k (Ideal.Quotient.mk I ⟨s, h_lt_54⟩)
  have hinj : Function.Injective m := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hx' : (⟨s, h_lt_54⟩ * r : R) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]; exact hx
    rw [mem_valuation_ideal_iff_le, MulMemClass.coe_mul, Valuation.map_mul] at hx'
    rw [mem_valuation_ideal_iff_le]
    rwa [hs1, one_mul] at hx'
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.1 hinj) (Ideal.Quotient.mk I ⟨s * g, hsg⟩)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨Submodule.Quotient.mk r, ?_⟩
  rw [Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  change ((r : K) - g) ∈ exists_ball_differentiable_scaled_chart k W τ
  rw [mem_place_ideal_iff hW]
  have hd : (⟨s, h_lt_54⟩ * r - ⟨s * g, hsg⟩ : R) ∈ I := by
    rw [← Ideal.Quotient.eq, map_mul]; exact hx
  rw [mem_valuation_ideal_iff_le, AddSubgroupClass.coe_sub, MulMemClass.coe_mul] at hd
  change W.valuation (s * (r : K) - s * g) ≤ _ at hd
  rwa [← mul_sub, Valuation.map_mul, hs1, one_mul] at hd

theorem finite_dimensional_affine_model_of_quotient (hO : dedekind_global_condition_1) {t : K} (ht : Transcendental k t)
    (hA : AffineDedekindModel (exists_seq_lift_with_algebraic_extension k t))
    (hfin : FiniteDimensional k (Quot (exists_seq_lift_with_algebraic_extension k t).toSubmodule
      ((exists_seq_lift_with_algebraic_extension k t).toSubmodule.map (LinearMap.mulLeft k t)))) :
    FiniteDimensional k (algebraicClosure k K) := by
  have hmem : ∀ x : K, IsAlgebraic k x → x ∈ exists_seq_lift_with_algebraic_extension k t := fun x hx =>
    (hO K (exists_seq_lift_with_algebraic_extension k t).toSubring hA.is_dedekind_domain hA.fraction).1 _ le_rfl x
      (fun W hW => algebraic_mem_valuation_subring_1 (fun c => hW ((exists_seq_lift_with_algebraic_extension k t).algebraMap_mem c)) hx)
  let e : algebraicClosure k K →ₗ[k] (exists_seq_lift_with_algebraic_extension k t).toSubmodule :=
    { toFun := fun x => ⟨x, hmem x (mem_algebraicClosure_iff.1 x.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let q : algebraicClosure k K →ₗ[k] Quot (exists_seq_lift_with_algebraic_extension k t).toSubmodule
      ((exists_seq_lift_with_algebraic_extension k t).toSubmodule.map (LinearMap.mulLeft k t)) := (Submodule.mkQ _).comp e
  refine Module.Finite.of_injective q ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  change (x : K) ∈ (exists_seq_lift_with_algebraic_extension k t).toSubmodule.map (LinearMap.mulLeft k t) at hx
  obtain ⟨a, ha, hax⟩ := hx
  rw [LinearMap.mulLeft_apply] at hax
  by_contra hx0
  have h_loc_24277 : (x : K) ≠ 0 := fun h => hx0 (Subtype.ext h)
  have ha0 : a ≠ 0 := by rintro rfl; simp at hax; exact h_loc_24277 hax.symm
  have hinv : (x : K)⁻¹ ∈ exists_seq_lift_with_algebraic_extension k t :=
    hmem _ (IsAlgebraic.inv_iff.2 (mem_algebraicClosure_iff.1 x.2))
  apply inv_not_mem_adjoin_transcendental ht
  have : t⁻¹ = a * (x : K)⁻¹ := by
    rw [← hax]; field_simp [ht.ne_zero, ha0]
  rw [this]
  exact (exists_seq_lift_with_algebraic_extension k t).mul_mem ha hinv

end marked_subalgebra_family_of_reduction

theorem marked_subalgebra_family_of_reduction : marked_subalgebra_of_local_global_conditions := by
  intro hS hO k K _ _ _ _ hK
  obtain ⟨t, ht, hfin⟩ := id hK
  obtain ⟨⟨hA, hB, hcov⟩, -, -, -, hrank⟩ := hS k K hK t ht
  have h_loc_16640 := hO K (exists_seq_lift_with_algebraic_extension k t).toSubring hA.is_dedekind_domain hA.fraction
  have h_loc_11509 := hO K (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubring hB.is_dedekind_domain hB.fraction
  have hQ : FiniteDimensional k (Quot (exists_seq_lift_with_algebraic_extension k t).toSubmodule
      ((exists_seq_lift_with_algebraic_extension k t).toSubmodule.map (LinearMap.mulLeft k t))) := by
    apply Module.finite_of_finrank_pos
    rw [hrank]
    exact Module.finrank_pos
  refine ⟨fun f => ?_, fun f => ⟨fun h => ?_, fun h W hW => marked_subalgebra_family_of_reduction.algebraic_mem_valuation_subring_1 hW h⟩,
    marked_subalgebra_family_of_reduction.finite_dimensional_affine_model_of_quotient hO ht hA hQ, fun W hW => ?_⟩
  · refine ((h_loc_16640.2.1 f).union (h_loc_11509.2.1 f)).subset ?_
    rintro W ⟨hW, h_mem_1994⟩
    rcases hcov W hW with h | h
    exacts [Or.inl ⟨h, h_mem_1994⟩, Or.inr ⟨h, h_mem_1994⟩]
  · by_contra hna
    obtain ⟨W, hW, h_mem_1994⟩ := marked_subalgebra_family_of_reduction.exists_not_mem_of_transcendental (k := k) (f := f) hna
    exact h_mem_1994 (h W hW)
  · have key : ∀ R : Subalgebra k K, AffineDedekindModel R → (R : Set K) ⊆ W →
        (∀ C, R.toSubring ≤ C → ∀ f, (∀ W : ValuationSubring K, (C : Set K) ⊆ W → f ∈ W) →
          f ∈ C) ∧ (∀ f, {W : ValuationSubring K | (R : Set K) ⊆ W ∧ f ∉ W}.Finite) ∧
          (∀ W : ValuationSubring K, (R : Set K) ⊆ W → (∀ f ∈ W, ∃ s ∈ R.toSubring,
            W.valuation s = 1 ∧ s * f ∈ R.toSubring) ∧
            (W ≠ ⊤ → IsDiscreteValuationRing W ∧ IsCoatom W)) →
        (W ≠ ⊤ → IsDiscreteValuationRing W ∧ IsCoatom W) ∧
          ∀ τ : K, (∀ f, f ∈ exists_ball_differentiable_scaled_chart k W τ ↔ W.valuation f ≤ W.valuation τ) ∧
            (τ ≠ 0 → FiniteDimensional k (Quot (exists_ball_differentiable_scaled_chart k W 1) (exists_ball_differentiable_scaled_chart k W τ))) := by
      intro R hR h_loc_13004 h_loc_2138
      exact ⟨(h_loc_2138.2.2 W h_loc_13004).2, fun τ => ⟨marked_subalgebra_family_of_reduction.mem_place_ideal_iff hW τ,
        fun hτ => marked_subalgebra_family_of_reduction.finite_dimensional_valuation_quotient hR hW h_loc_13004 (h_loc_2138.2.2 W h_loc_13004).1 hτ⟩⟩
    rcases hcov W hW with h | h
    exacts [key _ hA h h_loc_16640, key _ hB h h_loc_11509]

end w_arith.SmoothCurve_1
