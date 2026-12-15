import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1


namespace field_relation_condition_holds
open Module IntermediateField Polynomial Filter
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem adjoin_mem_of_generators_mem {W : ValuationSubring K} (hW : Over k W) {t : K} (ht : t ∈ W) :
    ∀ x ∈ Algebra.adjoin k {t}, x ∈ W := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact ht
  | algebraMap c => exact hW c
  | add x y _ _ hx hy => exact W.add_mem _ _ hx hy
  | mul x y _ _ hx hy => exact W.mul_mem _ _ hx hy

theorem mem_valuation_subring_of_integral {W : ValuationSubring K} (hW : Over k W) {t f : K} (ht : t ∈ W)
    (hf : IsIntegral (Algebra.adjoin k {t}) f) : f ∈ W := by
  let φ : Algebra.adjoin k {t} →+* W :=
    { toFun := fun x => ⟨x, adjoin_mem_of_generators_mem hW ht x x.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h : IsIntegral W f := hf.map_of_comp_eq φ (RingHom.id K) rfl
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hy]
  exact y.2

theorem mem_residue_set_of_plane_le (t : K) : t ∈ exists_seq_lift_with_algebraic_extension k t :=
  isIntegral_algebraMap (R := Algebra.adjoin k {t})
    (x := ⟨t, Algebra.self_mem_adjoin_singleton k t⟩)

theorem transcendental_inv {t : K} (ht : Transcendental k t) : Transcendental k t⁻¹ :=
  fun h => ht (IsAlgebraic.inv_iff.mp h)

section
variable [PerfectField k]

theorem affine_dedekind_model_of_finite (E : ArithmeticProductHypotheses) {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K] :
    AffineDedekindModel (exists_seq_lift_with_algebraic_extension k t) := by
  obtain ⟨hfin, h_loc_17024, h_loc_19293, -, -⟩ := E.closure k K t ht inferInstance
  have : Algebra.FiniteType k (Algebra.adjoin k {t}) :=
    (Subalgebra.fg_iff_finiteType _).mp ⟨{t}, by simp⟩
  refine ⟨?_, h_loc_17024, ?_⟩
  · have h1 : Algebra.FiniteType k (Algebra.adjoin k {t}) := this
    have h2 : Algebra.FiniteType (Algebra.adjoin k {t})
        (integralClosure (Algebra.adjoin k {t}) K) := inferInstance
    show Algebra.FiniteType k (integralClosure (Algebra.adjoin k {t}) K)
    exact Algebra.FiniteType.trans (S := Algebra.adjoin k {t}) h1 h2
  · refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨c, hc, hc0, hcz⟩ := h_loc_19293 z
    have hc' : c ∈ exists_seq_lift_with_algebraic_extension k t := isIntegral_algebraMap (R := Algebra.adjoin k {t}) (x := ⟨c, hc⟩)
    refine ⟨⟨c * z, hcz⟩, ⟨c, hc'⟩, ?_⟩
    change z = c * z / c
    field_simp

theorem differential_mem_closure_of_uniformizer (E : ArithmeticProductHypotheses) (O : dedekind_global_condition_1) {t : K} (ht : Transcendental k t)
    [FiniteDimensional k⟮t⟯ K] (f : K) :
    f ∈ exists_seq_lift_with_algebraic_extension k t ↔ ∀ W : ValuationSubring K, Over k W → t ∈ W → f ∈ W := by
  refine ⟨fun hf W hW h_le_4259 => mem_valuation_subring_of_integral hW h_le_4259 hf, fun h => ?_⟩
  have hA := affine_dedekind_model_of_finite E ht
  have := hA.is_dedekind_domain
  have := hA.fraction
  refine (O K (exists_seq_lift_with_algebraic_extension k t).toSubring hA.is_dedekind_domain hA.fraction).1 (exists_seq_lift_with_algebraic_extension k t).toSubring le_rfl f
    fun W hW => h W (fun c => hW ((exists_seq_lift_with_algebraic_extension k t).algebraMap_mem c)) (hW (mem_residue_set_of_plane_le t))

end
end field_relation_condition_holds

namespace field_relation_condition_holds
open Module IntermediateField Polynomial Filter
variable {k K : Type} [Field k] [Field K] [Algebra k K] [PerfectField k]

theorem mem_inverse_adjoin_iff_exists_pow_mul (E : ArithmeticProductHypotheses) (hfin : ∀ φ : K, Transcendental k φ → FiniteDimensional k⟮φ⟯ K)
    {t : K} (ht : Transcendental k t) (f : K) :
    f ∈ exists_seq_lift_with_algebraic_extension k t ⊔ exists_seq_lift_with_algebraic_extension k t⁻¹ ↔ ∃ n : ℕ, t ^ n * f ∈ exists_seq_lift_with_algebraic_extension k t := by
  have exc_101 : t ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  constructor
  · intro hf
    let S' : Subalgebra k K :=
      { carrier := {f | ∃ n : ℕ, t ^ n * f ∈ exists_seq_lift_with_algebraic_extension k t}
        mul_mem' := by
          rintro a b ⟨n, ha⟩ ⟨m, hb⟩
          refine ⟨n + m, ?_⟩
          have : t ^ (n + m) * (a * b) = (t ^ n * a) * (t ^ m * b) := by ring
          rw [this]
          exact mul_mem ha hb
        add_mem' := by
          rintro a b ⟨n, ha⟩ ⟨m, hb⟩
          refine ⟨n + m, ?_⟩
          have : t ^ (n + m) * (a + b) = t ^ m * (t ^ n * a) + t ^ n * (t ^ m * b) := by ring
          rw [this]
          exact add_mem (mul_mem (pow_mem (mem_residue_set_of_plane_le t) m) ha) (mul_mem (pow_mem (mem_residue_set_of_plane_le t) n) hb)
        algebraMap_mem' := fun c => ⟨0, by simp [(exists_seq_lift_with_algebraic_extension k t).algebraMap_mem c]⟩ }
    have hA : exists_seq_lift_with_algebraic_extension k t ≤ S' := fun a ha => ⟨0, by simp [ha]⟩
    have hB : exists_seq_lift_with_algebraic_extension k t⁻¹ ≤ S' := by
      intro b hb
      have hti := transcendental_inv ht
      obtain ⟨-, -, -, h4, h5⟩ := E.closure k K t⁻¹ hti (hfin _ hti)
      obtain ⟨m, hm⟩ := (h5 b hb).exists
      have := ((h4 m b).mp hm).2
      rw [inv_inv] at this
      refine ⟨m, ?_⟩
      have he : t ^ m * b = b / t⁻¹ ^ m := by rw [inv_pow, div_inv_eq_mul, mul_comm]
      rw [he]
      exact this
    exact sup_le hA hB hf
  · rintro ⟨n, h⟩
    have : f = t ^ n * f * t⁻¹ ^ n := by
      rw [mul_comm (t ^ n) f, mul_assoc, ← mul_pow, mul_inv_cancel₀ exc_101, one_pow, mul_one]
    rw [this]
    exact mul_mem (Algebra.mem_sup_left h)
      (pow_mem (Algebra.mem_sup_right (mem_residue_set_of_plane_le t⁻¹)) n)

theorem bounded_degree_iff_valuation_bound (E : ArithmeticProductHypotheses) (O : dedekind_global_condition_1)
    (hfin : ∀ φ : K, Transcendental k φ → FiniteDimensional k⟮φ⟯ K) {t : K}
    (ht : Transcendental k t) (m : ℕ) (f : K) : f ∈ PolynomialLinearAlgebra_1.bounded_degree_values k t m ↔
      ∀ W : ValuationSubring K, Over k W → W.valuation f ≤ max 1 (W.valuation t) ^ m := by
  have exc_101 : t ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  have hti := transcendental_inv ht
  have := hfin t ht
  have := hfin t⁻¹ hti
  have h4 := (E.closure k K t ht inferInstance).2.2.2.1 m f
  rw [h4]
  change f ∈ exists_seq_lift_with_algebraic_extension k t ∧ f / t ^ m ∈ exists_seq_lift_with_algebraic_extension k t⁻¹ ↔ _
  rw [differential_mem_closure_of_uniformizer E O ht, differential_mem_closure_of_uniformizer E O hti]
  constructor
  · rintro ⟨h1, h2⟩ W hW
    rcases W.mem_or_inv_mem t with h_le_4259 | h_le_4259
    · exact ((W.valuation_le_one_iff f).mpr (h1 W hW h_le_4259)).trans (one_le_pow₀ (le_max_left _ _))
    · have h := (W.valuation_le_one_iff _).mpr (h2 W hW h_le_4259)
      have hf : f = f / t ^ m * t ^ m := (div_mul_cancel₀ f (pow_ne_zero m exc_101)).symm
      rw [hf, map_mul]
      calc W.valuation (f / t ^ m) * W.valuation (t ^ m) ≤ 1 * W.valuation (t ^ m) :=
            mul_le_mul_left h _
        _ = W.valuation t ^ m := by rw [one_mul, map_pow]
        _ ≤ max 1 (W.valuation t) ^ m := pow_le_pow_left₀ zero_le (le_max_right _ _) m
  · intro h
    constructor
    · intro W hW h_le_4259
      have := h W hW
      rw [max_eq_left ((W.valuation_le_one_iff t).mpr h_le_4259), one_pow] at this
      exact (W.valuation_le_one_iff f).mp this
    · intro W hW h_le_4259
      have height_cons_one_le_sum : W.valuation t ≠ 0 := (Valuation.ne_zero_iff _).mpr exc_101
      have h1 : 1 ≤ W.valuation t := by
        have := (W.valuation_le_one_iff _).mpr h_le_4259
        rw [map_inv₀] at this
        exact (inv_le_one₀ (zero_lt_iff.mpr height_cons_one_le_sum)).mp this
      have h2 := h W hW
      rw [max_eq_right h1] at h2
      apply (W.valuation_le_one_iff _).mp
      rw [div_eq_mul_inv, map_mul, map_inv₀, map_pow]
      calc W.valuation f * (W.valuation t ^ m)⁻¹ ≤ W.valuation t ^ m * (W.valuation t ^ m)⁻¹ :=
            mul_le_mul_left h2 _
        _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ height_cons_one_le_sum)

end field_relation_condition_holds

namespace field_relation_condition_holds
open Module
variable {k : Type} [Field k]

theorem finrank_simple_extension_tower {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra R S]
    [Algebra k S] [IsScalarTower k R S] (p : Ideal R) [p.IsMaximal] (hk : finrank k (R ⧸ p) = 1) :
    finrank k (S ⧸ p.map (algebraMap R S)) = finrank (R ⧸ p) (S ⧸ p.map (algebraMap R S)) := by
  let := Ideal.Quotient.field p
  have : IsScalarTower k (R ⧸ p) (S ⧸ p.map (algebraMap R S)) :=
    IsScalarTower.of_algebraMap_eq fun c =>
      congrArg (Ideal.Quotient.mk _) (IsScalarTower.algebraMap_apply k R S c)
  rw [← Module.finrank_mul_finrank k (R ⧸ p) (S ⧸ p.map (algebraMap R S)), hk, one_mul]

end field_relation_condition_holds

namespace field_relation_condition_holds
open Module IntermediateField Polynomial Filter
open scoped IntermediateField.algebraAdjoinAdjoin
variable {k K : Type} [Field k] [Field K] [Algebra k K] [PerfectField k]

theorem quotient_finrank_eq_extension_degree (E : ArithmeticProductHypotheses) {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K] :
    finrank k (Quot (exists_seq_lift_with_algebraic_extension k t).toSubmodule
      ((exists_seq_lift_with_algebraic_extension k t).toSubmodule.map (LinearMap.mulLeft k t))) =
      finrank k⟮t⟯ K := by
  obtain ⟨hfin, h_loc_17024, -, -, -⟩ := E.closure k K t ht inferInstance
  have hfr : IsFractionRing (integralClosure (Algebra.adjoin k {t}) K) K :=
    (affine_dedekind_model_of_finite E ht).fraction
  let e : k[X] ≃ₐ[k] Algebra.adjoin k {t} := Polynomial.algEquivOfTranscendental k t ht
  have : IsPrincipalIdealRing (Algebra.adjoin k {t}) :=
    IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  let etale_solution_span_pow : Algebra.adjoin k {t} := ⟨t, Algebra.self_mem_adjoin_singleton k t⟩
  have heX : e Polynomial.X = etale_solution_span_pow := by
    apply Subtype.ext
    simp [e, etale_solution_span_pow]
  let p : Ideal (Algebra.adjoin k {t}) := Ideal.span {etale_solution_span_pow}
  have hq : Ideal.span {(Polynomial.X - Polynomial.C 0 : k[X])} =
      p.map (e.symm : Algebra.adjoin k {t} →+* k[X]) := by
    rw [Ideal.map_span, Set.image_singleton, ← heX]
    simp
  let q : (Algebra.adjoin k {t} ⧸ p) ≃ₐ[k] k :=
    (Ideal.quotientEquivAlg p _ e.symm hq).trans (quotientSpanXSubCAlgEquiv 0)
  have hmax : p.IsMaximal :=
    Ideal.Quotient.maximal_of_isField p (MulEquiv.isField (Field.toIsField k) q.toMulEquiv)
  have key := Ideal.finrank_quotient_map (R := Algebra.adjoin k {t})
    (S := integralClosure (Algebra.adjoin k {t}) K) p k⟮t⟯ K
  have hk : finrank k (Algebra.adjoin k {t} ⧸ p) = 1 := by
    rw [q.toLinearEquiv.finrank_eq, finrank_self]
  have h_loc_3154 := finrank_simple_extension_tower (S := integralClosure (Algebra.adjoin k {t}) K) p hk
  rw [key] at h_loc_3154
  let S := integralClosure (Algebra.adjoin k {t}) K
  let I : Ideal S := p.map (algebraMap (Algebra.adjoin k {t}) S)
  let f : (exists_seq_lift_with_algebraic_extension k t).toSubmodule ≃ₗ[k] S :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have is_unit_of_matrix_base_change : (((exists_seq_lift_with_algebraic_extension k t).toSubmodule.map (LinearMap.mulLeft k t)).submoduleOf
      (exists_seq_lift_with_algebraic_extension k t).toSubmodule).map (f : (exists_seq_lift_with_algebraic_extension k t).toSubmodule →ₗ[k] S) =
        I.restrictScalars k := by
    have hI : I = Ideal.span {algebraMap (Algebra.adjoin k {t}) S etale_solution_span_pow} := by
      simp only [I, p, Ideal.map_span, Set.image_singleton]
    ext x
    rw [Submodule.restrictScalars_mem, hI, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, ⟨a, ha, hay⟩, rfl⟩
      refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
      simp only [LinearMap.mulLeft_apply] at hay
      simp [f, etale_solution_span_pow, mul_comm]
      exact hay
    · rintro ⟨z, rfl⟩
      refine ⟨⟨(z * algebraMap (Algebra.adjoin k {t}) S etale_solution_span_pow : S), (z * algebraMap _ S etale_solution_span_pow).2⟩,
        ?_, rfl⟩
      exact ⟨z, z.2, by simp [etale_solution_span_pow, mul_comm]; rfl⟩
  rw [((Submodule.Quotient.equiv _ _ f is_unit_of_matrix_base_change).trans
    (Submodule.Quotient.restrictScalarsEquiv k I)).finrank_eq]
  exact h_loc_3154

end field_relation_condition_holds

theorem field_relation_condition_holds : field_relation_condition_1 := by
  intro E hS O k K _ _ _ _ hK t ht
  have hfin := (hS k K hK).1
  have hti := field_relation_condition_holds.transcendental_inv ht
  have := hfin t ht
  have := hfin t⁻¹ hti
  refine ⟨⟨field_relation_condition_holds.affine_dedekind_model_of_finite E ht, field_relation_condition_holds.affine_dedekind_model_of_finite E hti, fun W hW => ?_⟩,
    fun W hW => ⟨fun h => h (field_relation_condition_holds.mem_residue_set_of_plane_le t),
      fun h f hf => field_relation_condition_holds.mem_valuation_subring_of_integral hW h hf⟩,
    field_relation_condition_holds.mem_inverse_adjoin_iff_exists_pow_mul E hfin ht, field_relation_condition_holds.bounded_degree_iff_valuation_bound E O hfin ht,
    field_relation_condition_holds.quotient_finrank_eq_extension_degree E ht⟩
  rcases W.mem_or_inv_mem t with h | h
  · exact Or.inl fun f hf => field_relation_condition_holds.mem_valuation_subring_of_integral hW h hf
  · exact Or.inr fun f hf => field_relation_condition_holds.mem_valuation_subring_of_integral hW h hf

end w_arith.SmoothCurve_1
