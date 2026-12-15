import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_condition_of_polynomial_valuation

open Polynomial TensorProduct

theorem quotient_polynomial_aeval {R B : Type} [CommRing R] [CommRing B] [Algebra R B] (I : Ideal R)
    (z : B) (h : (aeval z : R[X] →ₐ[R] B).toRingHom.Etale) :
    (aeval (Ideal.Quotient.mk (I.map (algebraMap R B)) z) :
      (R ⧸ I)[X] →ₐ[R ⧸ I] B ⧸ I.map (algebraMap R B)).toRingHom.Etale := by
  set J := I.map (algebraMap R B) with h_loc_2352
  set φ : R[X] →+* B := (aeval z : R[X] →ₐ[R] B).toRingHom with hφ
  set π : R[X] →+* (R ⧸ I)[X] := mapRingHom (Ideal.Quotient.mk I) with hπ
  let mem_period_index_set : Algebra R[X] B := φ.toAlgebra
  let iK : Algebra R[X] (R ⧸ I)[X] := π.toAlgebra
  let polynomial_size_bound_of_real_parameter : Algebra R[X] (B ⧸ J) := ((Ideal.Quotient.mk J).comp φ).toAlgebra
  have : Algebra.Etale R[X] B := RingHom.Etale.toAlgebra h
  have hbase : (algebraMap (R ⧸ I)[X] ((R ⧸ I)[X] ⊗[R[X]] B)).Etale :=
    RingHom.etale_algebraMap.mpr inferInstance
  have hf : ∀ p : R[X], aeval (Ideal.Quotient.mk J z) (π p) = Ideal.Quotient.mk J (φ p) := by
    intro p
    simp only [hπ, hφ, coe_mapRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def,
      eval₂_map, hom_eval₂]
    congr 1
  let f : (R ⧸ I)[X] →ₐ[R[X]] B ⧸ J :=
    { (aeval (Ideal.Quotient.mk J z)).toRingHom with commutes' := fun p => hf p }
  let g : B →ₐ[R[X]] B ⧸ J := { Ideal.Quotient.mk J with commutes' := fun _ => rfl }
  let F : (R ⧸ I)[X] ⊗[R[X]] B →+* B ⧸ J := (Algebra.TensorProduct.productMap f g).toRingHom
  let ι : B →+* (R ⧸ I)[X] ⊗[R[X]] B :=
    (Algebra.TensorProduct.includeRight : B →ₐ[R[X]] (R ⧸ I)[X] ⊗[R[X]] B).toRingHom
  have hι : ∀ b ∈ J, ι b = 0 := by
    intro b hb
    have hle : J ≤ RingHom.ker ι := by
      rw [h_loc_2352, Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker]
      have h1 : algebraMap R B r = (C r : R[X]) • (1 : B) := by
        rw [Algebra.smul_def, mul_one]
        show algebraMap R B r = aeval z (C r)
        rw [aeval_C]
      have h2 : (C r : R[X]) • (1 : (R ⧸ I)[X]) = 0 := by
        rw [Algebra.smul_def, mul_one]
        show map (Ideal.Quotient.mk I) (C r) = 0
        rw [map_C, (Ideal.Quotient.eq_zero_iff_mem).mpr hr, C_0]
      show (1 : (R ⧸ I)[X]) ⊗ₜ[R[X]] algebraMap R B r = 0
      rw [h1, ← smul_tmul, h2, zero_tmul]
    exact hle hb
  let G : B ⧸ J →+* (R ⧸ I)[X] ⊗[R[X]] B := Ideal.Quotient.lift J ι hι
  have hFG : F.comp G = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    ext b
    show F (ι b) = Ideal.Quotient.mk J b
    show (Algebra.TensorProduct.productMap f g) ((1 : (R ⧸ I)[X]) ⊗ₜ[R[X]] b) = _
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
    rfl
  have h_loc_23403 : G.comp F = RingHom.id _ := by
    refine RingHom.ext fun t => ?_
    induction t using TensorProduct.inductionOn with
    | tmul p b =>
      obtain ⟨q, rfl⟩ := map_surjective _ Ideal.Quotient.mk_surjective p
      show G ((Algebra.TensorProduct.productMap f g) (map (Ideal.Quotient.mk I) q ⊗ₜ[R[X]] b)) = _
      rw [Algebra.TensorProduct.productMap_apply_tmul]
      have e1 : f (map (Ideal.Quotient.mk I) q) = Ideal.Quotient.mk J (φ q) := hf q
      have e2 : g b = Ideal.Quotient.mk J b := rfl
      rw [e1, e2, ← map_mul]
      show ι (φ q * b) = _
      have spe_100 : φ q * b = q • b := (Algebra.smul_def q b).symm
      have finite_prime_condition_of_max_valuation_diff : map (Ideal.Quotient.mk I) q = q • (1 : (R ⧸ I)[X]) := by
        rw [Algebra.smul_def, mul_one]; rfl
      rw [spe_100, finite_prime_condition_of_max_valuation_diff]
      show (1 : (R ⧸ I)[X]) ⊗ₜ[R[X]] (q • b) = (q • (1 : (R ⧸ I)[X])) ⊗ₜ[R[X]] b
      rw [smul_tmul]
    | add x y hx hy =>
      simp only [RingHom.comp_apply, RingHom.id_apply] at hx hy ⊢
      rw [map_add, map_add, hx, hy]
  let e : (R ⧸ I)[X] ⊗[R[X]] B ≃+* B ⧸ J := RingEquiv.ofRingHom F G hFG h_loc_23403
  have h_mem_1411 := RingHom.Etale.respectsIso.1 _ e hbase
  convert h_mem_1411 using 1
  refine RingHom.ext fun p => ?_
  show aeval (Ideal.Quotient.mk J z) p = F (algebraMap _ _ p)
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  show _ = (Algebra.TensorProduct.productMap f g) _
  rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  rfl

end field_condition_of_polynomial_valuation

theorem field_condition_of_polynomial_valuation : field_extension_hypothesis := by
  intro h_loc_8050 h_loc_24591 hComp M Γ c hc h_mem_256
  obtain ⟨-, h_loc_14058, h_mem_1411⟩ := M.atlas.exists_chart_for_parameter_fiber c hc
  obtain ⟨-, -, -, -, hch⟩ := h_loc_8050 M Γ
  set J : Ideal c.1 := (IsLocalRing.maximalIdeal M.O).map (algebraMap M.O c.1) with h_loc_2352
  let ι : c.1 →+* Γ.V :=
    { toFun := fun b => ⟨b.1, h_mem_256 b.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let h_loc_5563 : c.1 →+* Γ.L := Γ.ρ.comp ι
  have exists_det_difference_representation : ∀ b ∈ J, h_loc_5563 b = 0 := by
    have hle : J ≤ RingHom.ker h_loc_5563 := by
      rw [h_loc_2352, Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker]
      show Γ.ρ ⟨_, Γ.base r⟩ = 0
      rw [Γ.const r, (IsLocalRing.residue_eq_zero_iff r).mpr hr, map_zero]
    exact fun b hb => hle hb
  let h_loc_9821 : c.1 ⧸ J →+* Γ.L := Ideal.Quotient.lift J h_loc_5563 exists_det_difference_representation
  let _ : Algebra M.extended_coordinate_values (c.1 ⧸ J) := Ideal.Quotient.algebraQuotientMapQuotient
  let χ : (c.1 ⧸ J) →ₐ[M.extended_coordinate_values] Γ.L :=
    { h_loc_9821 with
      commutes' := by
        intro x
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        show h_loc_9821 (algebraMap (M.O ⧸ IsLocalRing.maximalIdeal M.O) (c.1 ⧸ J)
          (Ideal.Quotient.mk _ r)) = _
        rw [Ideal.Quotient.algebraMap_quotient_map_quotient]
        show Γ.ρ ⟨_, Γ.base r⟩ = _
        rw [Γ.const r]
        rfl }
  have hχ : ∀ b : c.1, χ (Ideal.Quotient.mk J b) = Γ.ρ (ι b) := fun _ => rfl
  have h_loc_2386 := field_condition_of_polynomial_valuation.quotient_polynomial_aeval (IsLocalRing.maximalIdeal M.O) (⟨c.2, h_loc_14058⟩ : c.1) h_mem_1411
  have trace_bound_of_entry_bounds : Transcendental M.extended_coordinate_values (χ (Ideal.Quotient.mk J ⟨c.2, h_loc_14058⟩)) :=
    (hch c hc h_mem_256).2 ⟨c.2, h_mem_256 h_loc_14058⟩ rfl
  have h_loc_19293 : IsFractionRing χ.range Γ.L := by
    have : FaithfulSMul χ.range Γ.L :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
    refine IsFractionRing.of_field _ _ fun w => ?_
    obtain ⟨f, rfl⟩ := Γ.exists_theta_mem_mul_with_smul_identity w
    obtain ⟨s, hs, wed_100, finite_place_sum_of_projective_image⟩ := (hch c hc h_mem_256).1 f.1 f.2
    have h_le_6177 : Γ.ρ ⟨s, h_mem_256 hs⟩ ≠ 0 := by
      intro h0
      have h1 := ((hComp M.K Γ.L Γ.V Γ.ρ ⊤ Γ.exists_theta_mem_mul_with_smul_identity).1 ⟨s, h_mem_256 hs⟩).mp h0
      rw [wed_100] at h1
      exact lt_irrefl _ h1
    refine ⟨⟨χ (Ideal.Quotient.mk J ⟨s * f.1, finite_place_sum_of_projective_image⟩), ⟨_, rfl⟩⟩,
      ⟨χ (Ideal.Quotient.mk J ⟨s, hs⟩), ⟨_, rfl⟩⟩, ?_⟩
    show Γ.ρ f = Γ.ρ ⟨s * f.1, h_mem_256 finite_place_sum_of_projective_image⟩ / Γ.ρ ⟨s, h_mem_256 hs⟩
    rw [eq_div_iff h_le_6177]
    have hsf' : (⟨s * f.1, h_mem_256 finite_place_sum_of_projective_image⟩ : Γ.V) = ⟨s, h_mem_256 hs⟩ * f := rfl
    rw [hsf', map_mul, mul_comm]
  obtain ⟨h_loc_19655, -, -, e, he, h_loc_14260⟩ :=
    h_loc_24591 M.extended_coordinate_values (c.1 ⧸ J) Γ.L (Ideal.Quotient.mk J ⟨c.2, h_loc_14058⟩) χ h_loc_2386 trace_bound_of_entry_bounds h_loc_19293
  refine ⟨⟨χ.range, ?_, h_loc_19655⟩, ?_⟩
  · ext w
    rw [AlgHom.coe_range]
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨ι b, b.2, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨Ideal.Quotient.mk J ⟨f.1, hf⟩, rfl⟩
  · obtain ⟨exi_122, analytic_polynomial_condition_of_special_linear⟩ := Ideal.Quotient.mk_surjective (1 - e)
    have h_loc_20582 : χ e = 0 := by
      have : e ∈ RingHom.ker χ := by rw [h_loc_14260]; exact Ideal.subset_span rfl
      exact this
    refine ⟨ι exi_122, exi_122.2, ?_, ?_⟩
    · rw [← hχ, analytic_polynomial_condition_of_special_linear, map_sub, map_one, h_loc_20582, sub_zero]
    · intro f hf h_loc_3213
      have hmem : Ideal.Quotient.mk J ⟨f.1, hf⟩ ∈ RingHom.ker χ := h_loc_3213
      rw [h_loc_14260, Ideal.mem_span_singleton'] at hmem
      obtain ⟨t, ht⟩ := hmem
      have h0 : Ideal.Quotient.mk J (exi_122 * ⟨f.1, hf⟩) = 0 := by
        rw [map_mul, analytic_polynomial_condition_of_special_linear, ← ht]
        calc (1 - e) * (t * e) = t * (e - e * e) := by ring
          _ = 0 := by rw [he.eq, sub_self, mul_zero]
      rw [Ideal.Quotient.eq_zero_iff_mem] at h0
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
      have blo_104 : J = Ideal.span {algebraMap M.O c.1 ϖ} := by
        rw [h_loc_2352, hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
      rw [blo_104, Ideal.mem_span_singleton'] at h0
      obtain ⟨b', hb'⟩ := h0
      refine ⟨ϖ, ?_, b'.1, b'.2, ?_⟩
      · rw [hϖ.maximalIdeal_eq]
        exact Ideal.mem_span_singleton_self ϖ
      · rw [Algebra.smul_def]
        calc (ι exi_122).1 * f.1 = ((exi_122 * ⟨f.1, hf⟩ : c.1) : M.K) := rfl
          _ = ((b' * algebraMap M.O c.1 ϖ : c.1) : M.K) := by rw [hb']
          _ = algebraMap M.O M.K ϖ * b'.1 := by rw [mul_comm]; rfl

end w_arith.SmoothCurve_1
