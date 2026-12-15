import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace integral_of_height_one

open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem ofl_100 {t : K} (ht : Transcendental k t) : IsIntegrallyClosed (Algebra.adjoin k {t}) := by
  have : IsPrincipalIdealRing (Algebra.adjoin k {t}) :=
    .of_surjective _ (Polynomial.algEquivOfTranscendental k t ht).surjective
  infer_instance

theorem binary_eval_eq_map_eval (t x : K) (p : k[X][X]) :
    aevalAeval t x p = eval₂ (aeval t).toRingHom x p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

theorem adjoin_range_eq_singleton (t x : K) : Algebra.adjoin k {t, x} =
    (Algebra.adjoin (Algebra.adjoin k {t}) {x}).restrictScalars k := by
  rw [Set.insert_eq, Algebra.adjoin_union_eq_adjoin_adjoin]

theorem residue_eval_of_small_pderiv {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    [Algebra.IsSeparable k⟮t⟯ K] {x : K} (hx : IsIntegral (Algebra.adjoin k {t}) x)
    (htop : Algebra.adjoin k⟮t⟯ {x} = ⊤) (y : K) :
    (∀ b ∈ Algebra.adjoin k {t, x}, (Algebra.trace k⟮t⟯ K (y * b) : K) ∈ Algebra.adjoin k {t}) ↔
      y * aeval x (derivative (minpoly (Algebra.adjoin k {t}) x)) ∈ Algebra.adjoin k {t, x} := by
  have := ofl_100 ht
  have hd := traceForm_dualSubmodule_adjoin (Algebra.adjoin k {t}) k⟮t⟯ htop hx
  have hD : aeval x (derivative (minpoly k⟮t⟯ x)) =
      aeval x (derivative (minpoly (Algebra.adjoin k {t}) x)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' k⟮t⟯ hx, derivative_map,
      aeval_map_algebraMap]
  have eva_108 : aeval x (derivative (minpoly k⟮t⟯ x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable k⟮t⟯ x).aeval_derivative_ne_zero (minpoly.aeval _ _)
  rw [hD] at hd eva_108
  rw [adjoin_range_eq_singleton]
  have key : y ∈ (Algebra.traceForm k⟮t⟯ K).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Algebra.adjoin k {t}) {x})) ↔ _ :=
    Iff.of_eq (congrArg (y ∈ ·) hd)
  rw [LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_smul_pointwise_iff_exists] at key
  simp only [Subalgebra.mem_restrictScalars]
  constructor
  · intro h
    obtain ⟨b, hb, e⟩ := key.1 fun b hb =>
      Submodule.mem_one.2 ⟨⟨_, h b hb⟩, Subtype.ext (by simp [Algebra.traceForm_apply])⟩
    rw [← e, smul_eq_mul, mul_comm, mul_inv_cancel_left₀ eva_108]
    exact hb
  · intro h b hb
    obtain ⟨⟨a, ha⟩, e⟩ := Submodule.mem_one.1 (key.2 ⟨_, h, by
      rw [smul_eq_mul, mul_comm y, inv_mul_cancel_left₀ eva_108]⟩ b hb)
    have : (Algebra.trace k⟮t⟯ K (y * b) : K) = a := by
      rw [← Algebra.traceForm_apply, ← e]; rfl
    exact this ▸ ha


theorem algebraic_over_adjoin {t f : K} : f ∈ exists_seq_lift_with_algebraic_extension k t ↔ IsIntegral (Algebra.adjoin k {t}) f := Iff.rfl

theorem mem_generated_coordinate_algebra (t : K) : t ∈ exists_seq_lift_with_algebraic_extension k t :=
  algebraic_over_adjoin.2 (isIntegral_algebraMap (x := (⟨t, Algebra.self_mem_adjoin_singleton k t⟩ :
    Algebra.adjoin k {t})))

def bilinear_span_mem {t : K} (ht : Transcendental k t) (x : K) : k[X][X] :=
  (minpoly (Algebra.adjoin k {t}) x).map
    ((Polynomial.algEquivOfTranscendental k t ht).symm : Algebra.adjoin k {t} →+* k[X])

theorem aeval_adjoin_equiv_symm {t : K} (ht : Transcendental k t) :
    (aeval t).toRingHom.comp
      ((Polynomial.algEquivOfTranscendental k t ht).symm : Algebra.adjoin k {t} →+* k[X]) =
      algebraMap (Algebra.adjoin k {t}) K := by
  ext a
  have h := congrArg Subtype.val ((Polynomial.algEquivOfTranscendental k t ht).apply_symm_apply a)
  rw [Polynomial.algEquivOfTranscendental_apply] at h
  rw [Polynomial.aeval_subalgebra_coe] at h
  exact h

theorem aeval_aeval_map_transcendental {t : K} (ht : Transcendental k t) (x : K) (p : (Algebra.adjoin k {t})[X]) :
    aevalAeval t x (p.map
      ((Polynomial.algEquivOfTranscendental k t ht).symm : Algebra.adjoin k {t} →+* k[X])) =
      aeval x p := by
  rw [binary_eval_eq_map_eval, eval₂_map, aeval_adjoin_equiv_symm, aeval_def]

theorem dedekind_valuation_over_parameter (exists_uniformization_lattice : dedekind_local_condition_1) (exists_level_compatible_map : dedekind_global_condition_1) (gen : valuation_extension_bound) (jac : integral_extension_condition)
    [PerfectField k] (hK : sharp_mordell_conjecture k K) {t : K} [FiniteDimensional k⟮t⟯ K]
    (ht : valuation_tuple_condition k t)
    (W : ValuationSubring K) (hW : Over k W) (h_le_4259 : t ∈ W) :
    ∃ x d u : K, u ∈ Algebra.adjoin k {t, x} ∧ W.valuation u = 1 ∧
      (∀ b ∈ exists_seq_lift_with_algebraic_extension k t, u * b ∈ Algebra.adjoin k {t, x}) ∧
      Algebra.adjoin k {t, x} ≤ exists_seq_lift_with_algebraic_extension k t ∧
      (∀ s : K, s • KaehlerDifferential.D k K t ∈ formsOn_1 k (W : Set K) ↔ s * d ∈ W) ∧
      ∀ y : K, (∀ b ∈ Algebra.adjoin k {t, x},
        (Algebra.trace k⟮t⟯ K (y * b) : K) ∈ Algebra.adjoin k {t}) ↔
          y * d ∈ Algebra.adjoin k {t, x} := by
  have h_loc_3014 := exists_uniformization_lattice k K hK t ht.1
  obtain ⟨hB, -, -⟩ := h_loc_3014.1
  have hsep := ht.2
  have h_mem_1894 : (exists_seq_lift_with_algebraic_extension k t : Set K) ⊆ W := (h_loc_3014.2.1 W hW).2 h_le_4259
  have h_loc_24048 := exists_level_compatible_map K (exists_seq_lift_with_algebraic_extension k t).toSubring hB.is_dedekind_domain hB.fraction
  obtain ⟨x, hxB, u, hu, wed_100, valuation_polynomial_data⟩ := gen k K hK t W ht hW h_le_4259
  have hxi : IsIntegral (Algebra.adjoin k {t}) x := algebraic_over_adjoin.1 hxB
  have hle : Algebra.adjoin k {t, x} ≤ exists_seq_lift_with_algebraic_extension k t := by
    rw [Algebra.adjoin_le_iff]
    rintro z (rfl | rfl)
    · exact mem_generated_coordinate_algebra z
    · exact hxB
  have h_loc_4679 : IsAlgebraic k⟮t⟯ x := (Algebra.IsIntegral.isIntegral x).isAlgebraic
  have hsub : ∀ z ∈ Algebra.adjoin k {t, x}, z ∈ k⟮t⟯⟮x⟯ := by
    intro z hz
    rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic h_loc_4679]
    have : Algebra.adjoin k {t, x} ≤ (Algebra.adjoin k⟮t⟯ {x}).restrictScalars k := by
      rw [Algebra.adjoin_le_iff]
      rintro z (rfl | rfl)
      · have := Subalgebra.algebraMap_mem (Algebra.adjoin k⟮z⟯ {x}) (AdjoinSimple.gen k z)
        rwa [AdjoinSimple.algebraMap_gen] at this
      · exact (Subalgebra.mem_restrictScalars k).2 (Algebra.subset_adjoin (Set.mem_singleton _))
    exact this hz
  have h_loc_7392 : k⟮t⟯⟮x⟯ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have := hB.fraction
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := exists_seq_lift_with_algebraic_extension k t) y
    have hu0 : u ≠ 0 := by rintro rfl; simp at wed_100
    have e : (algebraMap (exists_seq_lift_with_algebraic_extension k t) K a) / (algebraMap (exists_seq_lift_with_algebraic_extension k t) K b) =
        (u * a) / (u * b) := by rw [mul_div_mul_left _ _ hu0]; rfl
    rw [e]
    exact div_mem (hsub _ (valuation_polynomial_data _ a.2)) (hsub _ (valuation_polynomial_data _ b.2))
  have htop : Algebra.adjoin k⟮t⟯ {x} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic h_loc_4679, h_loc_7392, top_toSubalgebra]
  have := ofl_100 ht.1
  have exists_weighted_homogeneous_monic_relation : (bilinear_span_mem ht.1 x).natDegree = Module.finrank k⟮t⟯ K := by
    rw [bilinear_span_mem, (minpoly.monic hxi).natDegree_map, ← finrank_top', ← h_loc_7392,
      adjoin.finrank (Algebra.IsIntegral.isIntegral x),
      minpoly.isIntegrallyClosed_eq_field_fractions' k⟮t⟯ hxi, (minpoly.monic hxi).natDegree_map]
  have hloc : ∀ y ∈ W, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧
      u * y ∈ Algebra.adjoin k {t, x} := by
    intro y hy
    obtain ⟨c, h_loc_13642, h_le_1258, h_mem_2362⟩ := (h_loc_24048.2.2 W h_mem_1894).1 y hy
    refine ⟨u * (u * c), mul_mem hu (valuation_polynomial_data c h_loc_13642), by simp [wed_100, h_le_1258], ?_⟩
    rw [show u * (u * c) * y = u * (u * (c * y)) by ring]
    exact mul_mem hu (valuation_polynomial_data _ h_mem_2362)
  have hj := jac k K hK t x W (bilinear_span_mem ht.1 x) ht hW h_le_4259 (h_mem_1894 hxB) ((minpoly.monic hxi).map _) exists_weighted_homogeneous_monic_relation
    (by rw [bilinear_span_mem, aeval_aeval_map_transcendental, minpoly.aeval]) hloc
  refine ⟨x, aeval x (derivative (minpoly (Algebra.adjoin k {t}) x)), u, hu, wed_100, valuation_polynomial_data, hle,
    fun s => ?_, residue_eval_of_small_pderiv ht.1 hxi htop⟩
  rw [hj, bilinear_span_mem, derivative_map, aeval_aeval_map_transcendental]

theorem polynomial_reduction_of_local_bounds (B : Subalgebra k K) [IsDedekindDomain B] [IsFractionRing B K]
    (hint : ∀ f : K, (∀ W : ValuationSubring K, (B : Set K) ⊆ W → f ∈ W) → f ∈ B) (I : Ideal B)
    (h : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → ∃ b ∈ I, W.valuation (b : K) = 1) :
    I = ⊤ := by
  by_contra eva_108
  have hbot : I ≠ ⊥ := by
    obtain ⟨b, hb, wed_100⟩ := h ⊤ (fun _ _ => trivial)
    intro h0
    rw [h0, Ideal.mem_bot] at hb
    simp [hb] at wed_100
  have blo_104 : ¬ ((I : FractionalIdeal (nonZeroDivisors B) K)⁻¹ ≤ 1) := by
    intro hle
    have : (1 : FractionalIdeal (nonZeroDivisors B) K) ≤ I := by
      calc (1 : FractionalIdeal (nonZeroDivisors B) K)
          = I * (I : FractionalIdeal (nonZeroDivisors B) K)⁻¹ :=
            (FractionalIdeal.coe_ideal_mul_inv I hbot).symm
        _ ≤ I * 1 := by gcongr
        _ = I := mul_one _
    exact eva_108 (by
      rw [← Ideal.one_eq_top, ← FractionalIdeal.coeIdeal_eq_one (K := K)]
      exact le_antisymm FractionalIdeal.coeIdeal_le_one this)
  obtain ⟨f, h_ne_zero_517, hf1⟩ := SetLike.not_le_iff_exists.1 blo_104
  have hfB : f ∉ B := fun hfB => hf1 ((FractionalIdeal.mem_one_iff _).2 ⟨⟨f, hfB⟩, rfl⟩)
  apply hfB
  apply hint
  intro W hW
  obtain ⟨b, hb, wed_100⟩ := h W hW
  have hfb : f * b ∈ (1 : FractionalIdeal (nonZeroDivisors B) K) :=
    (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.2 hbot)).1 h_ne_zero_517 _
      ((FractionalIdeal.mem_coeIdeal _).2 ⟨b, hb, rfl⟩)
  obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 hfb
  have h_loc_17032 : f * b ∈ W := hc ▸ hW c.2
  rw [← ValuationSubring.valuation_le_one_iff] at h_loc_17032 ⊢
  rwa [map_mul, wed_100, mul_one] at h_loc_17032

theorem prime_specialization_of_uniformizer : field_generation_property := by
  intro _ sep exists_uniformization_lattice exists_level_compatible_map gen jac k K _ _ _ _ hK t s ht
  have h_loc_3014 := exists_uniformization_lattice k K hK t ht.1
  obtain ⟨hB, -, -⟩ := h_loc_3014.1
  have := hB.is_dedekind_domain
  have := hB.fraction
  have : FiniteDimensional k⟮t⟯ K := (sep k K hK).1 t ht.1
  have h_loc_24048 := exists_level_compatible_map K (exists_seq_lift_with_algebraic_extension k t).toSubring hB.is_dedekind_domain hB.fraction
  have h_mem_1894 : ∀ W : ValuationSubring K, (exists_seq_lift_with_algebraic_extension k t : Set K) ⊆ W → Over k W ∧ t ∈ W :=
    fun W hW => ⟨fun c => hW (Subalgebra.algebraMap_mem _ c), hW (mem_generated_coordinate_algebra t)⟩
  constructor
  · intro hs W hW h_le_4259
    obtain ⟨x, d, u, -, -, -, hle, complex_function_pairing, h_loc_4448⟩ := dedekind_valuation_over_parameter exists_uniformization_lattice exists_level_compatible_map gen jac hK ht W hW h_le_4259
    rw [complex_function_pairing]
    exact (h_loc_3014.2.1 W hW).2 h_le_4259 (hle ((h_loc_4448 s).1 fun b hb => hs b (hle hb)))
  · intro h
    let I : Ideal (exists_seq_lift_with_algebraic_extension k t) :=
      { carrier := {b | ∀ f ∈ exists_seq_lift_with_algebraic_extension k t,
          (Algebra.trace k⟮t⟯ K (s * ((b : K) * f)) : K) ∈ Algebra.adjoin k {t}}
        add_mem' := fun {a b} ha hb f hf => by
          simp only [Subalgebra.coe_add, add_mul, mul_add, map_add,
            IntermediateField.coe_add]
          exact add_mem (ha f hf) (hb f hf)
        zero_mem' := fun f _ => by simp
        smul_mem' := fun c b hb f hf => by
          have := hb _ (mul_mem c.2 hf)
          simp only [smul_eq_mul, Subalgebra.coe_mul]
          rwa [show (c : K) * b * f = b * (c * f) by ring] }
    have hI : I = ⊤ := by
      refine polynomial_reduction_of_local_bounds (exists_seq_lift_with_algebraic_extension k t) (fun f hf => h_loc_24048.1 _ le_rfl f hf) I fun W hW => ?_
      obtain ⟨h_le_2487, h_le_4259⟩ := h_mem_1894 W hW
      obtain ⟨x, d, u, hu, wed_100, valuation_polynomial_data, hle, complex_function_pairing, h_loc_4448⟩ := dedekind_valuation_over_parameter exists_uniformization_lattice exists_level_compatible_map gen jac hK ht W h_le_2487 h_le_4259
      obtain ⟨c, h_loc_13642, h_le_1258, hc⟩ := (h_loc_24048.2.2 W hW).1 _ ((complex_function_pairing s).1 (h W h_le_2487 h_le_4259))
      have h1 : u * c * s * d ∈ Algebra.adjoin k {t, x} := by
        rw [show u * c * s * d = u * (c * (s * d)) by ring]
        exact valuation_polynomial_data _ hc
      have h2 := (h_loc_4448 (u * c * s)).2 h1
      refine ⟨⟨u * u * c, mul_mem (mul_mem (hle hu) (hle hu)) h_loc_13642⟩, fun f hf => ?_, ?_⟩
      · have := h2 _ (valuation_polynomial_data f hf)
        rwa [show u * c * s * (u * f) = s * (u * u * c * f) by ring] at this
      · simp [wed_100, h_le_1258]
    intro f hf
    have h1 : (1 : exists_seq_lift_with_algebraic_extension k t) ∈ I := hI ▸ Submodule.mem_top
    simpa using h1 f hf

end integral_of_height_one

theorem integral_of_height_one : field_generation_property := integral_of_height_one.prime_specialization_of_uniformizer

end w_arith.SmoothCurve_1
