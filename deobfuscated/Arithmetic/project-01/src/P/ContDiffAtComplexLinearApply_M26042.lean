import P.ExistsMaximalIdealOfValuation_M55674
import P.CoefficientBoundOfAlgebraicIndependenc_M96509
import P.ExistsMaximalIdealOfValuation_M98392
import P.FinrankSpanAevalLe_M41518
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6.BigradedVariableIdeal
open MvPolynomial IntermediateField Filter E291425
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] (S : BigradedVariableIdeal k) {Ω : Type} [Field Ω] [Algebra k Ω]

theorem exists_witt_coefficients_of_support_bound : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (y : S.ι → Ω), S.GeneralPosition_1 y ∧ S.exists_bounded_conjugate_fields y = ⊤ := by
  have := S.prime
  let A := S.R ⧸ S.I
  let Ω := FractionRing A
  let y : S.ι → Ω := fun i => algebraMap A Ω (Ideal.Quotient.mk S.I (X i))
  have hc : (aeval y : S.R →ₐ[k] Ω) =
      (IsScalarTower.toAlgHom k A Ω).comp (Ideal.Quotient.mkₐ k S.I) := by
    ext i; simp [y]; rfl
  refine ⟨Ω, inferInstance, inferInstance, y, ?_, ?_⟩
  · show RingHom.ker (aeval y : S.R →ₐ[k] Ω) = S.I
    rw [hc]
    ext p
    simp only [RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply,
      IsScalarTower.coe_toAlgHom']
    rw [← (algebraMap A Ω).map_zero, (IsFractionRing.injective A Ω).eq_iff,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  · have hA : ∀ a : A, algebraMap A Ω a ∈ S.exists_bounded_conjugate_fields y := by
      intro a
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      have : algebraMap A Ω (Ideal.Quotient.mk S.I p) = aeval y p := by
        rw [hc]; rfl
      rw [this]
      apply IntermediateField.algebra_adjoin_le_adjoin
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨p, rfl⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    exact div_mem (hA a) (hA b)
theorem power_series_evaluation_condition.cont_diff_at_complex_linear_apply {S : BigradedVariableIdeal k} {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) : S.power_series_evaluation_condition (S.cont_diff_at_complex_linear_apply y) := by
  intro P hP
  have h1 : bind₁ S.F P ∈ eval_eq_zero_of_mapped_theta_vanishing k y := h (S.maps P hP)
  simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker] at h1 ⊢
  rw [aeval_bind₁] at h1
  exact h1
theorem annihilation_of_stable_ideal (y : S.ι → Ω) : eval_eq_zero_of_mapped_theta_vanishing k (S.cont_diff_at_complex_linear_apply y) = S.push (eval_eq_zero_of_mapped_theta_vanishing k y) := by
  ext P
  show aeval (S.cont_diff_at_complex_linear_apply y) P = 0 ↔ aeval y (bind₁ S.F P) = 0
  rw [aeval_bind₁]
  rfl
theorem aeval_quotient_left_variables (Q : Ideal S.R) (P : MvPolynomial (Fin S.n) k) :
    aeval (fun i : Fin S.n => Ideal.Quotient.mk Q (X (Sum.inl i) : S.R)) P =
      Ideal.Quotient.mk Q (rename Sum.inl P) := by
  have e : (aeval fun i : Fin S.n => Ideal.Quotient.mk Q (X (Sum.inl i) : S.R)) =
      (Ideal.Quotient.mkₐ k Q).comp (rename Sum.inl) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  rw [e]
  simp

theorem quotient_integral_over_coordinates (Q : Ideal S.R) (hQ : S.I ≤ Q) :
    Algebra.IsIntegral (Algebra.adjoin k (Set.range fun i : Fin S.n =>
      Ideal.Quotient.mk Q (X (Sum.inl i) : S.R))) (S.R ⧸ Q) := by
  set x : Fin S.n → S.R ⧸ Q := fun i => Ideal.Quotient.mk Q (X (Sum.inl i)) with hx
  set B := Algebra.adjoin k (Set.range x) with hB
  let φ : MvPolynomial (Fin S.n) k →ₐ[k] B := aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hφ : (algebraMap B (S.R ⧸ Q)).comp φ.toRingHom =
      (Ideal.Quotient.mk Q).comp
        (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [φ]
      rfl
    · intro i
      simp [φ, x]
  have hgen : ∀ j : S.ι, IsIntegral B (Ideal.Quotient.mk Q (X j : S.R)) := by
    rintro (i | j)
    · exact isIntegral_algebraMap (R := B) (A := S.R ⧸ Q)
        (x := ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      refine ⟨χ.map φ.toRingHom, hm.map _, ?_⟩
      rw [Polynomial.eval₂_map, hφ]
      have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hQ hχ)
      rw [Polynomial.hom_eval₂] at h0
      exact h0
  refine ⟨fun a => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction r using MvPolynomial.induction_on with
  | C c =>
    exact isIntegral_algebraMap (R := B) (A := S.R ⧸ Q) (x := algebraMap k B c)
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p j hp => rw [map_mul]; exact hp.mul (hgen j)

theorem prime_eq_iff_trdeg_eq (Q : Ideal S.R) [Q.IsPrime] (hQ : S.I ≤ Q) :
    Q = S.I ↔ Algebra.trdeg k (S.R ⧸ Q) = S.n := by
  have := S.prime
  have hint := quotient_integral_over_coordinates S Q hQ
  set x : Fin S.n → S.R ⧸ Q := fun i => Ideal.Quotient.mk Q (X (Sum.inl i)) with hx
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) (S.R ⧸ Q) :=
    Algebra.IsIntegral.isAlgebraic
  have : FaithfulSMul k (S.R ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective k _).mpr (algebraMap k _).injective
  have hle : Algebra.trdeg k (S.R ⧸ Q) ≤ S.n :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range x)).trans
      (Cardinal.mk_range_le.trans (by simp))
  constructor
  · intro h_mem_1752
    have hind : AlgebraicIndependent k x := by
      refine algebraicIndependent_iff.mpr fun P hP => S.indep P ?_
      rw [← h_mem_1752]
      exact Ideal.Quotient.eq_zero_iff_mem.mp ((aeval_quotient_left_variables S Q P).symm.trans hP)
    exact le_antisymm hle (by simpa using hind.cardinalMk_le_trdeg)
  · intro trace_bound_of_entry_bounds
    have hbasis := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x
      (by rw [trace_bound_of_entry_bounds]; simp)
    have hind : AlgebraicIndependent k x := hbasis.1
    set x' : Fin S.n → S.R ⧸ S.I := fun i => Ideal.Quotient.mk S.I (X (Sum.inl i)) with hx'
    have hint' := quotient_integral_over_coordinates S S.I le_rfl
    let J : Ideal (S.R ⧸ S.I) := Q.map (Ideal.Quotient.mk S.I)
    have h_loc_14332 : J.under (Algebra.adjoin k (Set.range x')) = ⊥ := by
      refine eq_bot_iff.mpr fun b hb => ?_
      have hb2 : (b : S.R ⧸ S.I) ∈ (aeval (R := k) x').range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact b.2
      obtain ⟨P, hP⟩ := hb2
      have hPJ : Ideal.Quotient.mk S.I (rename Sum.inl P) ∈ J := by
        rw [← aeval_quotient_left_variables S S.I P]
        exact hP ▸ hb
      have hPQ := (Ideal.mem_quotient_iff_mem hQ).mp hPJ
      have hP0 : P = 0 := (algebraicIndependent_iff.mp hind) P
        ((aeval_quotient_left_variables S Q P).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hPQ))
      refine Ideal.mem_bot.mpr (Subtype.ext ?_)
      rw [← hP]
      simp [hP0]
    have blo_104 : J = ⊥ := Ideal.eq_bot_of_under_eq_bot h_loc_14332
    refine le_antisymm (fun r hr => ?_) hQ
    have hr' : Ideal.Quotient.mk S.I r ∈ J := Ideal.mem_map_of_mem _ hr
    rw [blo_104, Ideal.mem_bot] at hr'
    exact Ideal.Quotient.eq_zero_iff_mem.mp hr'

theorem general_position_iff {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) : S.GeneralPosition_1 y ↔ trdeg_of_independent_coordinate_polynomials k (Set.range y) = S.n := by
  have : (eval_eq_zero_of_mapped_theta_vanishing k y).IsPrime := RingHom.ker_isPrime _
  rw [ValuedFieldExtensions_6.D.symplectic_transform_formula y]
  exact prime_eq_iff_trdeg_eq S (eval_eq_zero_of_mapped_theta_vanishing k y) h
theorem aeval_mem_valuation_subring_1 {κ : Type} (O : ValuationSubring Ω) (hO : Over k O) (z : κ → Ω)
    (hz : ∀ i, z i ∈ O) (P : MvPolynomial κ k) : aeval z P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa [MvPolynomial.aeval_C] using hO c
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hz i)

theorem monic_root_mem_valuation_subring (O : ValuationSubring Ω) (p : Polynomial Ω) (hp : p.Monic)
    (hc : ∀ n, p.coeff n ∈ O) (x : Ω) (hx : p.eval x = 0) : x ∈ O := by
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap O Ω)
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  have hint : IsIntegral O x := ⟨q, hqm, by rw [← Polynomial.eval_map, hq, hx]⟩
  have wed_100 : O.valuation.Integers O :=
    { hom_inj := Subtype.val_injective
      map_le_one := fun a => O.valuation_le_one a
      exists_of_le_one := fun r h => ⟨⟨r, O.mem_of_valuation_le_one r h⟩, rfl⟩ }
  exact (O.valuation_le_one_iff x).1 ((Valuation.mem_integer_iff _ _).1 (wed_100.mem_of_integral hint))

theorem coordinate_algebraic_over_generated_algebra {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) (i) : IsIntegral (Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply y))) (y i) := by
  rw [D.is_integral_iff_polynomial_expansion]
  intro O hA
  have hO : Over k O := fun c => hA _ (Subalgebra.algebraMap_mem _ c)
  have hF : ∀ i, O.valuation (S.cont_diff_at_complex_linear_apply y i) ≤ 1 := fun i =>
    (O.valuation_le_one_iff _).2 (hA _ (Algebra.subset_adjoin ⟨i, rfl⟩))
  have h_loc_23654 := S.pole Ω y O hO h
  have h1 : sup_coordinate_valuation O (fun i => aeval y (S.F (.inl i))) ≤ 1 :=
    Finset.sup_le fun i _ => hF (.inl i)
  rw [max_eq_left h1] at h_loc_23654
  have h2 : max 1 (sup_coordinate_valuation O fun i => y (.inl i)) ≤ 1 :=
    calc _ ≤ max 1 (sup_coordinate_valuation O fun i => y (.inl i)) ^ S.d :=
          le_self_pow (le_max_left _ _) (by have := S.two_le; omega)
      _ = 1 := h_loc_23654.symm
  have hinl : ∀ i, y (.inl i) ∈ O := fun i => (O.valuation_le_one_iff _).1
    ((Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans h2))
  rcases i with i | j
  · exact hinl i
  · obtain ⟨χ, hχ, hI⟩ := S.integral j
    have h0 := RingHom.mem_ker.1 (h hI)
    refine monic_root_mem_valuation_subring O (χ.map (aeval fun i => y (.inl i)).toRingHom) (hχ.map _)
      (fun n => by rw [Polynomial.coeff_map]; exact aeval_mem_valuation_subring_1 O hO _ hinl _) _ ?_
    rw [Polynomial.eval_map, ← h0]
    have hc : (aeval y).toRingHom.comp
        (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom =
          (aeval fun i => y (.inl i)).toRingHom :=
      RingHom.ext fun p => by simp [aeval_rename, Function.comp_def]
    have := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
      (aeval y).toRingHom (X (Sum.inr j))
    rw [hc] at this
    simpa using this.symm
theorem image_field_le_coordinate_field (y : S.ι → Ω) : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y) ≤ S.exists_bounded_conjugate_fields y := by
  rw [exists_bounded_conjugate_fields, adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  refine algebra_adjoin_le_adjoin k (Set.range y) ?_
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨S.F i, rfl⟩

theorem coordinate_algebraic_over_image {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) (i : S.ι) :
    IsAlgebraic (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y)) (y i) :=
  (S.coordinate_algebraic_over_generated_algebra h i).isAlgebraic.tower_top_of_subalgebra_le
    (B := (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y)).toSubalgebra) (algebra_adjoin_le_adjoin k _)

theorem trdeg_eq_of_algebraic_inclusion (K L : IntermediateField k Ω) (hKL : K ≤ L)
    (halg : ∀ x ∈ L, IsAlgebraic K x) : Algebra.trdeg k K = Algebra.trdeg k L := by
  have : Algebra.IsAlgebraic K (IntermediateField.extendScalars hKL) :=
    ⟨fun x => IntermediateField.isAlgebraic_iff.mpr (halg x.1 x.2)⟩
  have : FaithfulSMul k K :=
    (faithfulSMul_iff_algebraMap_injective k K).mpr (algebraMap k K).injective
  have : FaithfulSMul K (IntermediateField.extendScalars hKL) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap K _).injective
  have e := trdeg_add_eq k K (A := IntermediateField.extendScalars hKL)
  rw [trdeg_eq_zero (R := K) (A := IntermediateField.extendScalars hKL), add_zero] at e
  exact e

theorem trdeg_range_image_eq {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) :
    trdeg_of_independent_coordinate_polynomials k (Set.range (S.cont_diff_at_complex_linear_apply y)) = trdeg_of_independent_coordinate_polynomials k (Set.range y) := by
  refine trdeg_eq_of_algebraic_inclusion _ _ (image_field_le_coordinate_field S y) fun x hx => ?_
  have hc : S.exists_bounded_conjugate_fields y ≤ (algebraicClosure (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y)) Ω).restrictScalars k := by
    rw [exists_bounded_conjugate_fields, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact mem_algebraicClosure_iff.mpr (coordinate_algebraic_over_image S h i)
  exact mem_algebraicClosure_iff.mp (hc hx)

theorem general_position_transform_iff {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) : S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply y) ↔ S.GeneralPosition_1 y := by
  rw [S.general_position_iff h.cont_diff_at_complex_linear_apply, S.general_position_iff h, trdeg_range_image_eq S h]
theorem exists_ring_hom_of_ker_le {T A K : Type} [CommRing T] [CommRing A] [IsDomain A] [Algebra T A]
    [Algebra.IsIntegral T A] [Field K] [IsAlgClosed K] (ζ : T →+* K)
    (exists_det_difference_representation : RingHom.ker (algebraMap T A) ≤ RingHom.ker ζ) :
    ∃ h : A →+* K, h.comp (algebraMap T A) = ζ := by
  classical
  set P := RingHom.ker ζ with h_loc_20177
  have : P.IsPrime := RingHom.ker_isPrime ζ
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal A)
    (by
      intro t ht
      apply exists_det_difference_representation
      simpa [Ideal.mem_comap, RingHom.mem_ker] using ht)
  have := hQ
  have : Q.LiesOver P := ⟨hQP.symm⟩
  letI : Algebra (T ⧸ P) K := (RingHom.kerLift ζ).toAlgebra
  have : Module.IsTorsionFree (T ⧸ P) K :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 (RingHom.kerLift_injective ζ)
  have : Module.IsTorsionFree (T ⧸ P) (A ⧸ Q) :=
    (Module.isTorsionFree_iff_algebraMap_injective).2
      ((faithfulSMul_iff_algebraMap_injective _ _).1 inferInstance)
  have : Algebra.IsAlgebraic (T ⧸ P) (A ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let g : (A ⧸ Q) →ₐ[T ⧸ P] K := IsAlgClosed.lift
  refine ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext t
  have h1 : Ideal.Quotient.mk Q (algebraMap T A t) =
      algebraMap (T ⧸ P) (A ⧸ Q) (Ideal.Quotient.mk P t) := rfl
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, AlgHom.commutes]
  rfl

theorem exists_theta_mem_mul_with_smul_identity [IsAlgClosed Ω] {z : S.ι → Ω} (h : S.power_series_evaluation_condition z) : ∃ y, S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply y = z := by
  classical
  obtain ⟨h_le_1061, _, _, frame_residual, hy0, -⟩ := S.exists_witt_coefficients_of_support_bound
  have h_loc_24044 : S.power_series_evaluation_condition frame_residual := hy0.ge
  have h_loc_2328 : S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply frame_residual) := (S.general_position_transform_iff h_loc_24044).2 hy0
  set B := Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply frame_residual)) with hB
  let w : S.ι → B := fun i => ⟨S.cont_diff_at_complex_linear_apply frame_residual i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let φ : S.R →ₐ[k] B := aeval w
  have hφ : ∀ t, ((φ t : B) : h_le_1061) = aeval (S.cont_diff_at_complex_linear_apply frame_residual) t := by
    intro t
    have := congrArg (fun f : S.R →ₐ[k] h_le_1061 => f t) (MvPolynomial.comp_aeval (R := k) w B.val)
    simpa [φ, w, Function.comp_def] using this
  have hsurj : Function.Surjective φ := by
    intro b
    have hb : (b : h_le_1061) ∈ (aeval (S.cont_diff_at_complex_linear_apply frame_residual) : S.R →ₐ[k] h_le_1061).range := by
      rw [MvPolynomial.aeval_range]; exact b.2
    obtain ⟨t, ht⟩ := hb
    exact ⟨t, Subtype.ext ((hφ t).trans ht)⟩
  letI : Algebra S.R B := φ.toRingHom.toAlgebra
  letI : Algebra S.R h_le_1061 := (B.val.comp φ).toRingHom.toAlgebra
  have : IsScalarTower S.R B h_le_1061 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral S.R B := Algebra.isIntegral_of_surjective hsurj
  have hcoe : ∀ t, algebraMap S.R h_le_1061 t = aeval (S.cont_diff_at_complex_linear_apply frame_residual) t := hφ
  have hint : ∀ i, frame_residual i ∈ integralClosure S.R h_le_1061 := fun i =>
    isIntegral_trans (R := S.R) (A := B) (frame_residual i) (S.coordinate_algebraic_over_generated_algebra h_loc_24044 i)
  set A' := integralClosure S.R h_le_1061
  obtain ⟨hh, h_loc_6867⟩ := exists_ring_hom_of_ker_le (T := S.R) (A := A') (K := Ω) (aeval z).toRingHom (by
    intro t ht
    rw [RingHom.mem_ker] at ht ⊢
    have h0 : algebraMap S.R h_le_1061 t = 0 := by
      rw [IsScalarTower.algebraMap_apply S.R A' h_le_1061, ht, map_zero]
    rw [hcoe] at h0
    have : t ∈ eval_eq_zero_of_mapped_theta_vanishing k (S.cont_diff_at_complex_linear_apply frame_residual) := RingHom.mem_ker.2 h0
    rw [h_loc_2328] at this
    exact RingHom.mem_ker.1 (h this))
  have hζ : ∀ t, hh (algebraMap S.R A' t) = aeval z t := fun t => RingHom.congr_fun h_loc_6867 t
  let ψ : S.R →+* A' := eval₂Hom ((algebraMap S.R A').comp C) (fun i => ⟨frame_residual i, hint i⟩)
  have hψ : ∀ p, ((ψ p : A') : h_le_1061) = aeval frame_residual p := by
    intro p
    have : (A'.val.toRingHom.comp ψ) = (aeval frame_residual : S.R →ₐ[k] h_le_1061).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [ψ, hcoe]
      · intro i
        simp [ψ]
    exact RingHom.congr_fun this p
  have hy : ∀ p, aeval (fun i => hh ⟨frame_residual i, hint i⟩) p = hh (ψ p) := by
    intro p
    have : (aeval (fun i => hh ⟨frame_residual i, hint i⟩) : S.R →ₐ[k] Ω).toRingHom = hh.comp ψ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [ψ, hζ]
      · intro i
        simp [ψ]
    exact RingHom.congr_fun this p
  refine ⟨fun i => hh ⟨frame_residual i, hint i⟩, ?_, ?_⟩
  · intro p hp
    rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, hy]
    have : ψ p = 0 := Subtype.ext (by rw [hψ]; exact RingHom.mem_ker.1 (h_loc_24044 hp))
    rw [this, map_zero]
  · funext i
    change aeval _ (S.F i) = z i
    rw [hy]
    have : ψ (S.F i) = algebraMap S.R A' (X i) := Subtype.ext (by
      rw [hψ]
      change _ = algebraMap S.R h_le_1061 (X i)
      rw [hcoe, aeval_X]
      rfl)
    rw [this, hζ, aeval_X]
theorem coordinate_monic_relation (i : S.ι) :
    ∃ (N : ℕ) (q : Fin N → S.R), ∀ (y : S.ι → Ω), S.power_series_evaluation_condition y → y i ^ N + ∑ m : Fin N, aeval (S.cont_diff_at_complex_linear_apply y) (q m) * y i ^ (m : ℕ) = 0 := by
  obtain ⟨Ω₀, _, _, y₀, hg, -⟩ := S.exists_witt_coefficients_of_support_bound
  have hon : S.power_series_evaluation_condition y₀ := hg.ge
  obtain ⟨p, projection_intertwines_matrix, hp⟩ := S.coordinate_algebraic_over_generated_algebra hon i
  have hc : ∀ m, ∃ q : S.R, aeval (S.cont_diff_at_complex_linear_apply y₀) q = (p.coeff m : Ω₀) := by
    intro m
    have h : (p.coeff m : Ω₀) ∈ (aeval (R := k) (S.cont_diff_at_complex_linear_apply y₀)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff m).2
    exact h
  choose q hq using hc
  refine ⟨p.natDegree, fun m => q m, fun y hy => ?_⟩
  set Q : S.R := X i ^ p.natDegree + ∑ m : Fin p.natDegree, bind₁ S.F (q m) * X i ^ (m : ℕ)
    with hQ
  have h_loc_5497 : aeval y₀ Q =
      y₀ i ^ p.natDegree + ∑ m : Fin p.natDegree, aeval (S.cont_diff_at_complex_linear_apply y₀) (q m) * y₀ i ^ (m : ℕ) := by
    simp only [hQ, map_add, map_pow, map_sum, map_mul, aeval_X, aeval_bind₁]
    rfl
  have exi_115 : aeval y Q =
      y i ^ p.natDegree + ∑ m : Fin p.natDegree, aeval (S.cont_diff_at_complex_linear_apply y) (q m) * y i ^ (m : ℕ) := by
    simp only [hQ, map_add, map_pow, map_sum, map_mul, aeval_X, aeval_bind₁]
    rfl
  have h0 : aeval y₀ Q = 0 := by
    rw [h_loc_5497]
    have h1 := hp
    rw [projection_intertwines_matrix.as_sum] at h1
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Finset.sum_range] at h1
    simpa [hq] using h1
  have hI : Q ∈ S.I := hg ▸ (RingHom.mem_ker.2 h0)
  rw [← exi_115]
  exact RingHom.mem_ker.1 (hy hI)

theorem finite_point_fiber (z : S.ι → Ω) : {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply y = z}.Finite := by
  have h : ∀ i, ∃ s : Set Ω, s.Finite ∧ ∀ y, S.power_series_evaluation_condition y → S.cont_diff_at_complex_linear_apply y = z → y i ∈ s := by
    intro i
    obtain ⟨N, q, hq⟩ := S.coordinate_monic_relation (Ω := Ω) i
    let P : Polynomial Ω := Polynomial.X ^ N +
      ∑ m : Fin N, Polynomial.C (aeval z (q m)) * Polynomial.X ^ (m : ℕ)
    have hP : P.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
    refine ⟨{x | P.IsRoot x}, Polynomial.finite_setOfPred_isRoot hP.ne_zero,
      fun y hy hz => ?_⟩
    have h2 := hq y hy
    subst hz
    show P.IsRoot (y i)
    rw [Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    exact h2
  choose s hs hmem using h
  refine (Set.Finite.pi (t := s) (fun i => hs i)).subset ?_
  rintro y ⟨hy, hz⟩
  exact Set.mem_univ_pi.2 fun i => hmem i y hy hz

theorem exists_finite_field_parameters (l : ℕ) (z : S.ι → Ω) : {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[l] y = z}.Finite := by
  induction l with
  | zero => exact (Set.finite_singleton z).subset fun y hy => hy.2
  | succ l ih =>
    refine (ih.biUnion fun w _ => S.finite_point_fiber w).subset ?_
    rintro y ⟨hy, hz⟩
    rw [Function.iterate_succ_apply] at hz
    exact Set.mem_biUnion (x := S.cont_diff_at_complex_linear_apply y) ⟨hy.cont_diff_at_complex_linear_apply, hz⟩ ⟨hy, rfl⟩
theorem trdeg_eq_of_intermediate_algebraic {K : Type} [Field K] [Algebra k K] {E' E : IntermediateField k K}
    (hle : E' ≤ E) (halg : ∀ x ∈ E, IsAlgebraic E' x) :
    Algebra.trdeg k E' = Algebra.trdeg k E := by
  letI : Algebra E' E := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k E' E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E' E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic E' E := ⟨fun x =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom E' E K) (algebraMap E K).injective).mp
      (halg x x.2)⟩
  have key := _root_.trdeg_add_eq k E' (A := E)
  rw [_root_.trdeg_eq_zero (R := E') (A := E), add_zero] at key
  exact key

theorem integral_over_intermediate_field {K : Type} [Field K] [Algebra k K] {A : Subalgebra k K}
    {E : IntermediateField k K} (hle : A ≤ E.toSubalgebra) {x : K} (hx : IsIntegral A x) :
    IsIntegral E x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion hle).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem push_preserves_metric_interpolation {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) : S.is_metric_interpolant (S.push D) ↔ S.is_metric_interpolant D := by
  have hI : S.I ≤ S.push D := fun P hP => h' (S.maps P hP)
  have hp : (S.push D).IsPrime := by
    have := h
    exact Ideal.comap_isPrime _ _
  suffices e : Algebra.trdeg k (S.R ⧸ S.push D) = Algebra.trdeg k (S.R ⧸ D) by
    unfold is_metric_interpolant
    rw [e]
    exact ⟨fun H => ⟨h, h', H.2.2⟩, fun H => ⟨hp, hI, H.2.2⟩⟩
  haveI := h
  let K := FractionRing (S.R ⧸ D)
  let y : S.ι → K := fun i => algebraMap (S.R ⧸ D) K (Ideal.Quotient.mk D (X i))
  have hay : ∀ P : S.R, aeval y P = algebraMap (S.R ⧸ D) K (Ideal.Quotient.mk D P) := by
    intro P
    have hh : (aeval y : S.R →ₐ[k] K) =
        (IsScalarTower.toAlgHom k (S.R ⧸ D) K).comp (Ideal.Quotient.mkₐ k D) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [y]
    rw [hh]
    rfl
  have hy : eval_eq_zero_of_mapped_theta_vanishing k y = D := by
    ext P
    simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, hay]
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hy' : eval_eq_zero_of_mapped_theta_vanishing k (S.cont_diff_at_complex_linear_apply y) = S.push D := by
    ext P
    simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker]
    show aeval (fun i => aeval y (S.F i)) P = 0 ↔ bind₁ S.F P ∈ D
    rw [← MvPolynomial.aeval_bind₁, hay, IsFractionRing.to_map_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  have hon : S.power_series_evaluation_condition y := by
    unfold power_series_evaluation_condition
    rw [hy]
    exact h'
  have t1 := ValuedFieldExtensions_6.D.symplectic_transform_formula (k := k) y
  have t2 := ValuedFieldExtensions_6.D.symplectic_transform_formula (k := k) (S.cont_diff_at_complex_linear_apply y)
  rw [hy] at t1
  rw [hy'] at t2
  rw [← t1, ← t2]
  have hsub : Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply y)) ≤ (adjoin k (Set.range y)).toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hm : S.cont_diff_at_complex_linear_apply y i ∈ Algebra.adjoin k (Set.range y) := by
      rw [← MvPolynomial.aeval_range]
      exact ⟨S.F i, rfl⟩
    exact algebra_adjoin_le_adjoin k _ hm
  have h_loc_2927 : Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply y)) ≤
      (adjoin k (Set.range (S.cont_diff_at_complex_linear_apply y))).toSubalgebra := algebra_adjoin_le_adjoin k _
  apply trdeg_eq_of_intermediate_algebraic (adjoin_le_iff.mpr fun _ hx => hsub (Algebra.subset_adjoin hx))
  intro x hx
  have hle : adjoin k (Set.range y) ≤
      (algebraicClosure (adjoin k (Set.range (S.cont_diff_at_complex_linear_apply y))) K).restrictScalars k := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact mem_algebraicClosure_iff.mpr
      (integral_over_intermediate_field h_loc_2927 (S.coordinate_algebraic_over_generated_algebra hon i)).isAlgebraic
  exact mem_algebraicClosure_iff.mp (hle hx)
theorem finite_interpolants_containing_element {g : S.R} (hg : g ∉ S.I) : {D | S.is_metric_interpolant D ∧ g ∈ D}.Finite := by
  obtain ⟨Ω, _, _, y, hy, htop⟩ := S.exists_witt_coefficients_of_support_bound
  have hfd : ∀ E : IntermediateField k Ω, E = ⊤ → FiniteDimensional E Ω := by
    rintro E rfl
    exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; norm_num)
  have htd : ∀ E : IntermediateField k Ω, E = ⊤ →
      Algebra.trdeg k E = Algebra.trdeg k Ω := by
    rintro E rfl
    exact IntermediateField.topEquiv.trdeg_eq
  have _ : FiniteDimensional (adjoin k (Set.range y)) Ω := hfd _ htop
  have trace_bound_of_entry_bounds : Algebra.trdeg k Ω = S.n := by
    rw [← htd _ htop]
    exact (S.general_position_iff hy.ge).1 hy
  have hg' : aeval y g ≠ 0 := fun h0 => hg (hy ▸ (RingHom.mem_ker).2 h0)
  have hfin := (finite_places_with_nonzero_exponent y hg').image
    (fun v : Place_1 k Ω => {P : S.R | (place_valuation_subring v).valuation (aeval y P) < 1})
  refine Set.Finite.of_finite_image (f := fun D : Ideal S.R => (D : Set S.R)) (hfin.subset ?_)
    SetLike.coe_injective.injOn
  rintro _ ⟨D, ⟨hD, h_mem_12⟩, rfl⟩
  obtain ⟨O, hO⟩ := ValuedFieldExtensions_6.D.exists_maximal_ideal_of_valuation y hD.1 (hy.le.trans hD.2.1)
  obtain ⟨v, h_iff_47, wed_100⟩ := exists_place_of_valuation_subring_1 y O D hO (hD.2.2.trans trace_bound_of_entry_bounds.symm)
  refine ⟨v, ⟨wed_100, ?_⟩, ?_⟩
  · have h1 : (place_valuation_subring v).valuation (aeval y g) < 1 := h_iff_47 ▸ (hO.2.2 g).1 h_mem_12
    have h2 : v.val (aeval y g) < 1 :=
      (Valuation.isEquiv_valuation_valuationSubring v.val).lt_one_iff_lt_one.2 h1
    intro h0
    have h3 := v.transfer_of_surjective_reindexing hg'
    rw [h0] at h3
    rw [h3] at h2
    simp at h2
  · ext P
    show (place_valuation_subring v).valuation (aeval y P) < 1 ↔ P ∈ D
    rw [h_iff_47]
    exact (hO.2.2 P).symm
theorem trdeg_integral_extension {K A B : Type} [Field K] [CommRing A] [CommRing B] [IsDomain B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] [FaithfulSMul A B]
    [Algebra.IsIntegral A B] : Algebra.trdeg K B = Algebra.trdeg K A := by
  have : Nontrivial A := nontrivial_of_ne (0 : A) 1 (fun h => by
    have := congrArg (algebraMap A B) h
    simp at this)
  have : Algebra.IsAlgebraic A B := Algebra.IsIntegral.isAlgebraic
  rw [← trdeg_add_eq K A (A := B), trdeg_eq_zero (R := A) (A := B), add_zero]

theorem quotient_mk_eq_aeval {K σ : Type} [Field K] (I : Ideal (MvPolynomial σ K))
    (p : MvPolynomial σ K) :
    Ideal.Quotient.mk I p = aeval (fun i => Ideal.Quotient.mk I (X i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp; rfl
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X]

theorem eval_option_equiv_left {K Q : Type} [Field K] [CommRing Q] [Algebra K Q]
    {n : ℕ} (j : Fin n) (v : Fin n → Q) (p : MvPolynomial (Fin n) K) :
    Polynomial.eval₂ (aeval fun i : {b // b ≠ j} => v i).toRingHom (v j)
      (optionEquivLeft K {b // b ≠ j} (rename (Equiv.optionSubtypeNe j).symm p)) = aeval v p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval₂_mul, hp, rename_X]
    by_cases h : i = j
    · subst h; simp [optionEquivLeft_X_none]
    · simp [Equiv.optionSubtypeNe_symm_of_ne h, optionEquivLeft_X_some]

theorem eq_zero_of_dvd_rename {K : Type} [Field K] {n : ℕ} {j : Fin n}
    {f : MvPolynomial (Fin n) K} (hj : f.degreeOf j ≠ 0) (p : MvPolynomial {b // b ≠ j} K)
    (h : f ∣ rename Subtype.val p) : p = 0 := by
  classical
  obtain ⟨c, hc⟩ := h
  by_contra hp
  have h0 : rename Subtype.val p ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (rename_injective _ Subtype.val_injective)]
  have hf : f ≠ 0 := by rintro rfl; rw [zero_mul] at hc; exact h0 hc
  have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact h0 hc
  have h1 : (rename Subtype.val p).degreeOf j = 0 := by
    by_contra eva_108
    obtain ⟨i, -, hi⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr eva_108)
    exact i.2 hi
  rw [hc, degreeOf_mul_eq hf hc0] at h1
  omega

theorem algebraic_independent_quotient_variables {K : Type} [Field K] {n : ℕ} {j : Fin n} {f : MvPolynomial (Fin n) K}
    (hj : f.degreeOf j ≠ 0) : AlgebraicIndependent K
      (fun i : {b // b ≠ j} => Ideal.Quotient.mk (Ideal.span {f}) (X i.1)) := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro p hp
  apply eq_zero_of_dvd_rename hj p
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, quotient_mk_eq_aeval,
    aeval_rename]
  exact hp

theorem quotient_variable_algebraic_over_others {K : Type} [Field K] {n : ℕ} {j : Fin n} {f : MvPolynomial (Fin n) K}
    (hj : f.degreeOf j ≠ 0) :
    IsAlgebraic (Algebra.adjoin K (Set.range
      (fun i : {b // b ≠ j} => Ideal.Quotient.mk (Ideal.span {f}) (X i.1))))
      (Ideal.Quotient.mk (Ideal.span {f}) (X j)) := by
  classical
  let x : {b // b ≠ j} → MvPolynomial (Fin n) K ⧸ Ideal.span {f} :=
    fun i => Ideal.Quotient.mk (Ideal.span {f}) (X i.1)
  have hind : AlgebraicIndependent K x := algebraic_independent_quotient_variables hj
  let A₀ := Algebra.adjoin K (Set.range x)
  let φ : MvPolynomial {b // b ≠ j} K →ₐ[K] A₀ :=
    aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hcomp : A₀.val.comp φ = aeval x := MvPolynomial.algHom_ext fun i => by simp [φ]
  have key : ∀ p, ((φ p : A₀) : MvPolynomial (Fin n) K ⧸ Ideal.span {f}) = aeval x p :=
    fun p => by rw [← hcomp]; rfl
  have hφ : Function.Injective φ := by
    intro a b hab
    apply hind
    rw [← key, ← key, hab]
  have hf : f ≠ 0 := by rintro rfl; simp at hj
  let G := optionEquivLeft K {b // b ≠ j} (rename (Equiv.optionSubtypeNe j).symm f)
  have hG : G ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (AlgEquiv.injective _),
      map_eq_zero_iff _ (rename_injective _ (Equiv.injective _))]
    exact hf
  refine ⟨G.map φ.toRingHom, (Polynomial.map_ne_zero_iff hφ).mpr hG, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hr : (algebraMap A₀ (MvPolynomial (Fin n) K ⧸ Ideal.span {f})).comp φ.toRingHom =
      (aeval x).toRingHom := RingHom.ext fun p => key p
  rw [hr]
  have h2 := eval_option_equiv_left (K := K) j
    (fun i => Ideal.Quotient.mk (Ideal.span {f}) (X i)) f
  rw [← quotient_mk_eq_aeval, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton_self f)] at h2
  exact h2

theorem trdeg_quotient_prime_polynomial_add_one {K : Type} [Field K] {n : ℕ} (f : MvPolynomial (Fin n) K)
    (hf : Prime f) :
    Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ Ideal.span {f}) + 1 = n := by
  classical
  have eq_zero_of_rat_mul_integral := hf.ne_zero
  obtain ⟨j, hj⟩ : ∃ j, f.degreeOf j ≠ 0 := by
    by_contra! h
    have wed_100 : f.vars = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      (mem_vars_iff_degreeOf_ne_zero.mp hi) (h i)
    rw [vars_eq_empty_iff_eq_C] at wed_100
    apply hf.not_isUnit
    rw [wed_100]
    refine IsUnit.map C (IsUnit.mk0 _ ?_)
    intro h0
    rw [h0, C_0] at wed_100
    exact eq_zero_of_rat_mul_integral wed_100
  have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime eq_zero_of_rat_mul_integral).mpr hf
  have hind := algebraic_independent_quotient_variables (K := K) hj
  have hbasis : IsTranscendenceBasis K
      (fun i : {b // b ≠ j} => Ideal.Quotient.mk (Ideal.span {f}) (X i.1)) := by
    rw [hind.isTranscendenceBasis_iff_isAlgebraic]
    constructor
    intro a
    apply IsAlgebraic.adjoin_of_forall_isAlgebraic
      (s := Set.range fun i : Fin n => Ideal.Quotient.mk (Ideal.span {f}) (X i))
    · rintro _ ⟨⟨i, rfl⟩, hnt⟩
      by_cases hij : i = j
      · subst hij; exact quotient_variable_algebraic_over_others hj
      · exact absurd ⟨⟨i, hij⟩, rfl⟩ hnt
    · have hmem : a ∈ Algebra.adjoin K
          (Set.range fun i : Fin n => Ideal.Quotient.mk (Ideal.span {f}) (X i)) := by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨p, (quotient_mk_eq_aeval _ p).symm⟩
      exact isAlgebraic_algebraMap (⟨a, hmem⟩ : Algebra.adjoin K _)
  rw [← hbasis.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
  have hc : Fintype.card {b // b ≠ j} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  rw [hc]
  have := j.pos
  norm_cast
  omega

theorem trdeg_quotient_height_one_add_one {K : Type} [Field K] {n : ℕ} (q : Ideal (MvPolynomial (Fin n) K))
    [q.IsPrime] (hq : q.height = 1) : Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ q) + 1 = n := by
  have hp : q.IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hq
  obtain ⟨f, rfl⟩ := hp.principal
  have tan_101 : Ideal.span {f} ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hq
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by simpa using tan_101
  exact trdeg_quotient_prime_polynomial_add_one f ((Ideal.span_singleton_prime eq_zero_of_rat_mul_integral).mp inferInstance)

theorem trdeg_integral_quotient_height_one {K : Type} [Field K] {n : ℕ} {B : Type} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] [Algebra K B] (φ : MvPolynomial (Fin n) K →ₐ[K] B)
    (hφ : Function.Injective φ) (hi : φ.toRingHom.IsIntegral) (representation_bound : Ideal B) [representation_bound.IsPrime]
    (h1 : representation_bound.height ≤ 1) (h0 : representation_bound ≠ ⊥) : Algebra.trdeg K (B ⧸ representation_bound) + 1 = n := by
  letI := φ.toRingHom.toAlgebra
  haveI : IsScalarTower K (MvPolynomial (Fin n) K) B :=
    IsScalarTower.of_algebraMap_eq (fun c => (φ.commutes c).symm)
  haveI : FaithfulSMul (MvPolynomial (Fin n) K) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hφ
  haveI : Algebra.IsIntegral (MvPolynomial (Fin n) K) B := ⟨hi⟩
  let q := representation_bound.under (MvPolynomial (Fin n) K)
  have tan_101 : q ≠ ⊥ := Ideal.under_ne_bot _ h0
  have h_le_7266 : q.height ≤ representation_bound.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown q representation_bound]
    exact le_self_add
  have tangent_size_one_of_height_axioms : q.height = 1 := by
    have h0 : q.height ≠ 0 := by rwa [Ne, Ideal.height_eq_zero_iff_eq_bot]
    have := h_le_7266.trans h1
    exact le_antisymm this (Order.one_le_iff_ne_zero.mpr h0)
  rw [trdeg_integral_extension (A := MvPolynomial (Fin n) K ⧸ q)]
  exact trdeg_quotient_height_one_add_one q tangent_size_one_of_height_axioms

theorem trdeg_minimal_prime_add_one (S : BigradedVariableIdeal k) {g : S.R} (hg : g ∉ S.I) {D : Ideal S.R}
    (hD : D ∈ (S.I ⊔ Ideal.span {g}).minimalPrimes) : Algebra.trdeg k (S.R ⧸ D) + 1 = S.n := by
  classical
  have hID : S.I ≤ D := le_sup_left.trans hD.1.2
  have h_mem_12 : g ∈ D := (le_sup_right.trans hD.1.2) (Ideal.subset_span rfl)
  have : S.I.IsPrime := S.prime
  let φ : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ S.I :=
    (Ideal.Quotient.mkₐ k S.I).comp (rename Sum.inl)
  have hX : ∀ i, φ.toRingHom.IsIntegralElem (Ideal.Quotient.mk S.I (X i)) := by
    intro i
    rcases i with i | j
    · have : Ideal.Quotient.mk S.I (X (Sum.inl i)) = φ.toRingHom (X i) := by simp [φ]
      rw [this]; exact RingHom.isIntegralElem_map _
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      refine ⟨χ, hm, ?_⟩
      rw [show φ.toRingHom = (Ideal.Quotient.mk S.I).comp (rename Sum.inl).toRingHom from rfl,
        ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
      exact hχ
  have hi : φ.toRingHom.IsIntegral := by
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk S.I (C a) = φ.toRingHom (C a) := by
        simp only [φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply, rename_C,
          Ideal.Quotient.mkₐ_eq_mk]
      rw [this]; exact RingHom.isIntegralElem_map _
    | add p q hp hq => rw [map_add]; exact RingHom.IsIntegralElem.add _ hp hq
    | mul_X p i hp => rw [map_mul]; exact RingHom.IsIntegralElem.mul _ hp (hX i)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact S.indep a (by simpa [φ, Ideal.Quotient.eq_zero_iff_mem] using ha)
  have : D.IsPrime := hD.1.1
  have exists_det_difference_representation : RingHom.ker (Ideal.Quotient.mk S.I) ≤ D := by rwa [Ideal.mk_ker]
  have : (D.map (Ideal.Quotient.mk S.I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective exists_det_difference_representation
  have h_ne_112 : D.map (Ideal.Quotient.mk S.I) ≠ ⊥ := by
    intro h
    have : Ideal.Quotient.mk S.I g ∈ D.map (Ideal.Quotient.mk S.I) := Ideal.mem_map_of_mem _ h_mem_12
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact hg this
  have is_unit_of_matrix_base_change : D.map (Ideal.Quotient.mkₐ k S.I) = D.map (Ideal.Quotient.mk S.I) := rfl
  rw [← (DoubleQuot.quotQuotEquivQuotOfLEₐ k hID).trdeg_eq, is_unit_of_matrix_base_change]
  exact trdeg_integral_quotient_height_one φ hinj hi _ (Ideal.map_height_le_one_of_mem_minimalPrimes hD) h_ne_112

theorem exists_factor_of_residue_zero {P : Ideal S.R} (hP : P.IsPrime) (h : S.I ≤ P) {g : S.R} (hg : g ∉ S.I) (hg' : g ∈ P) :
    ∃ D, S.is_metric_interpolant D ∧ g ∈ D ∧ D ≤ P := by
  obtain ⟨D, hD, h_loc_19178⟩ := Ideal.exists_minimalPrimes_le
    (show S.I ⊔ Ideal.span {g} ≤ P from sup_le h (by simpa [Ideal.span_le] using hg'))
  exact ⟨D, ⟨hD.1.1, le_sup_left.trans hD.1.2, trdeg_minimal_prime_add_one S hg hD⟩,
    (le_sup_right.trans hD.1.2) (Ideal.subset_span rfl), h_loc_19178⟩
theorem aeval_bind_pow (b : ℕ) {Λ : Type} [Field Λ] [Algebra k Λ] (y : S.ι → Λ)
    (P : S.R) :
    aeval y (((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) P) = aeval (S.cont_diff_at_complex_linear_apply^[b] y) P := by
  induction b generalizing y with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', AlgHom.mul_apply, aeval_bind₁, Function.iterate_succ_apply]
    exact ih (S.cont_diff_at_complex_linear_apply y)
theorem iterate_push_eq_comap_pow (b : ℕ) (D : Ideal S.R) :
    S.push^[b] D = D.comap ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) := by
  induction b generalizing D with
  | zero => ext P; simp
  | succ b ih =>
    ext P
    rw [Function.iterate_succ_apply, ih, Ideal.mem_comap, push, Ideal.mem_comap, Ideal.mem_comap,
      pow_succ', AlgHom.mul_apply]
theorem exists_iterated_polynomial_lift (b : ℕ) (hb : 0 < b) : ∃ G : S.ι → S.R, (∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω),
    (fun i => aeval y (G i)) = S.cont_diff_at_complex_linear_apply^[b] y) ∧ ∀ D, S.push^[b] D = D.comap (bind₁ G) := by
  refine ⟨fun i => ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) (X i), fun Λ _ _ y => ?_,
    fun D => ?_⟩
  · funext i
    rw [S.aeval_bind_pow b y (X i), aeval_X]
  · have hG : (bind₁ fun i => ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) (X i)) =
        ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) := by
      ext i
      simp
    rw [hG, iterate_push_eq_comap_pow]
theorem exists_ring_hom_extension_of_ker_le {A B K : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Field K] [IsAlgClosed K] (f : A →+* K)
    (hf : RingHom.ker (algebraMap A B) ≤ RingHom.ker f) :
    ∃ g : B →+* K, g.comp (algebraMap A B) = f := by
  classical
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f)
    (⊥ : Ideal B) (by
      show Ideal.comap (algebraMap A B) ⊥ ≤ _
      rw [← RingHom.ker_eq_comap_bot]; exact hf)
  have := hQ
  have : Q.LiesOver (RingHom.ker f) := ⟨hQp.symm⟩
  letI : Algebra (A ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have : Module.IsTorsionFree (A ⧸ RingHom.ker f) K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (RingHom.kerLift_injective f)
  have : Module.IsTorsionFree (A ⧸ RingHom.ker f) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective _ _)
  have : Algebra.IsAlgebraic (A ⧸ RingHom.ker f) (B ⧸ Q) := inferInstance
  let φ : (B ⧸ Q) →ₐ[A ⧸ RingHom.ker f] K := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext a
  have h1 := φ.commutes (Ideal.Quotient.mk (RingHom.ker f) a)
  rw [Ideal.Quotient.algebraMap_mk_of_liesOver] at h1
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [h1]
  exact RingHom.kerLift_mk f a

theorem aeval_iterate_bind_var (l : ℕ) (x : S.ι → Ω) (i : S.ι) :
    aeval x ((bind₁ S.F)^[l] (X i)) = S.cont_diff_at_complex_linear_apply^[l] x i := by
  induction l generalizing x with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, aeval_bind₁]
    exact ih (S.cont_diff_at_complex_linear_apply x)

theorem exists_iterated_preimage [IsAlgClosed Ω] (l : ℕ) {y : S.ι → Ω} (hy : S.power_series_evaluation_condition y) :
    ∃ w, S.power_series_evaluation_condition w ∧ S.cont_diff_at_complex_linear_apply^[l] w = y := by
  induction l with
  | zero => exact ⟨y, hy, rfl⟩
  | succ l ih =>
    obtain ⟨w, hw, rfl⟩ := ih
    obtain ⟨w', hw', rfl⟩ := S.exists_theta_mem_mul_with_smul_identity hw
    exact ⟨w', hw', by rw [Function.iterate_succ_apply]⟩

theorem general_position_iterate_iff_3 (l : ℕ) {w : S.ι → Ω} (h : S.power_series_evaluation_condition w) :
    S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply^[l] w) ↔ S.GeneralPosition_1 w := by
  induction l generalizing w with
  | zero => exact Iff.rfl
  | succ l ih => rw [Function.iterate_succ_apply, ih h.cont_diff_at_complex_linear_apply, S.general_position_transform_iff h]

theorem aeval_mem_valuation_subring_of_over {ι : Type} (V : ValuationSubring Ω) (hV : Over k V) (x : ι → Ω)
    (hx : ∀ i, x i ∈ V) (P : MvPolynomial ι k) : aeval x P ∈ V := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hV a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hx i)

theorem polynomial_relation_over_subring {ι K : Type} [Field K] [Algebra k K] (V : ValuationSubring Ω)
    (hV : Over k V) (ρ : V →+* K) (hρ : ∀ c, ρ ⟨_, hV c⟩ = algebraMap k K c) (x : ι → Ω)
    (hx : ∀ i, x i ∈ V) (P : MvPolynomial ι k) (a : Ω) (ha : a ∈ V) (hP : aeval x P = a) :
    ρ ⟨a, ha⟩ = aeval (fun i => ρ ⟨x i, hx i⟩) P := by
  subst hP
  have key : ρ.comp ((aeval x).toRingHom.codRestrict V (aeval_mem_valuation_subring_of_over V hV x hx)) =
      (aeval fun i => ρ ⟨x i, hx i⟩ : MvPolynomial ι k →ₐ[k] K).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have e : (aeval x).toRingHom.codRestrict V (aeval_mem_valuation_subring_of_over V hV x hx) (C c) =
          ⟨_, hV c⟩ := Subtype.ext (by simp)
      rw [RingHom.comp_apply, e, hρ]
      simp
    · intro i
      have e : (aeval x).toRingHom.codRestrict V (aeval_mem_valuation_subring_of_over V hV x hx) (X i) =
          ⟨x i, hx i⟩ := Subtype.ext (by simp)
      rw [RingHom.comp_apply, e]
      simp
  exact RingHom.congr_fun key P

theorem mem_subring_of_iterate (l : ℕ) {w : S.ι → Ω} (h : S.power_series_evaluation_condition w) (V : ValuationSubring Ω)
    (hV : Over k V) (hw : ∀ i, S.cont_diff_at_complex_linear_apply^[l] w i ∈ V) (i : S.ι) : w i ∈ V := by
  induction l generalizing w i with
  | zero => exact hw i
  | succ l ih =>
    have h1 : ∀ j, S.cont_diff_at_complex_linear_apply w j ∈ V := fun j =>
      ih h.cont_diff_at_complex_linear_apply (by simpa only [Function.iterate_succ_apply] using hw) j
    refine (D.is_integral_iff_polynomial_expansion _ _).1 (S.coordinate_algebraic_over_generated_algebra h i) V (fun a ha => ?_)
    refine Algebra.adjoin_induction (fun x hx => ?_) (fun c => hV c)
      (fun x y _ _ hx hy => add_mem hx hy) (fun x y _ _ hx hy => mul_mem hx hy) ha
    obtain ⟨j, rfl⟩ := hx
    exact h1 j

theorem integral_subring_iff_subalgebra (A : Subalgebra k Ω) (x : Ω) : IsIntegral A.toSubring x ↔ IsIntegral A x :=
  Iff.rfl

theorem valuation_bound_of_iterated_coordinates [IsAlgClosed Ω] (l : ℕ) {y : S.ι → Ω} (hy : S.GeneralPosition_1 y) (O : ValuationSubring Ω) (hO : Over k O)
    (z : S.ι → Ω) (hz : ∀ i, z i ∈ O) (hz' : ∀ P ∈ S.I, O.valuation (aeval z P) < 1)
    (h : ∀ i, O.valuation (S.cont_diff_at_complex_linear_apply^[l] z i - y i) < 1) :
    ∃ y', S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = y ∧ ∀ i, O.valuation (y' i - z i) < 1 := by
  classical
  obtain ⟨K, _, _, ρ, -, h_loc_19504, hρ, hK⟩ := D.exists_surjective_residue_map_1 O hO
  have : IsAlgClosed K := hK inferInstance
  have h_loc_19426 : ∀ (a b : Ω) (ha : a ∈ O) (hb : b ∈ O),
      ρ ⟨a, ha⟩ = ρ ⟨b, hb⟩ ↔ O.valuation (a - b) < 1 := by
    intro a b ha hb
    rw [← sub_eq_zero, ← map_sub, hρ]
    rfl
  have h_mem_1067 : S.power_series_evaluation_condition y := hy.symm.le
  obtain ⟨w, hw, hwy⟩ := S.exists_iterated_preimage l h_mem_1067
  have h_loc_7995 : S.GeneralPosition_1 w := (S.general_position_iterate_iff_3 l hw).1 (hwy ▸ hy)
  have h_loc_2234 : ∀ i, aeval w ((bind₁ S.F)^[l] (X i)) = y i := fun i => by
    rw [S.aeval_iterate_bind_var, hwy]
  have h_mem_1253 : ∀ P : S.R, aeval z P ∈ O := aeval_mem_valuation_subring_of_over O hO z hz
  have h_mem_1530 : ∀ i, y i ∈ O := fun i => by
    have h1 : S.cont_diff_at_complex_linear_apply^[l] z i - y i ∈ O := (O.valuation_le_one_iff _).1 (h i).le
    have h2 := h_mem_1253 ((bind₁ S.F)^[l] (X i))
    rw [S.aeval_iterate_bind_var] at h2
    have h3 := O.sub_mem h2 h1
    rwa [sub_sub_cancel] at h3
  obtain ⟨ζ, hζ⟩ : ∃ ζ : S.R →ₐ[k] K, ζ = aeval fun i => ρ ⟨z i, hz i⟩ := ⟨_, rfl⟩
  have h_loc_8356 : ∀ P, ρ ⟨aeval z P, h_mem_1253 P⟩ = ζ P := fun P => by
    rw [hζ]; exact polynomial_relation_over_subring O hO ρ h_loc_19504 z hz P _ _ rfl
  have h_mem_2416 : ∀ P ∈ S.I, ζ P = 0 := fun P hP => by
    rw [← h_loc_8356, hρ]; exact hz' P hP
  have h_mem_134 : ∀ i, ρ ⟨y i, h_mem_1530 i⟩ = ζ ((bind₁ S.F)^[l] (X i)) := fun i => by
    rw [← h_loc_8356, h_loc_19426, S.aeval_iterate_bind_var, Valuation.map_sub_swap]; exact h i
  set A : Subalgebra k Ω := (aeval y : S.R →ₐ[k] Ω).range with hA
  set A' : Subalgebra k Ω := (aeval w : S.R →ₐ[k] Ω).range with hA'
  have h_iff_13 : ∀ a, a ∈ A ↔ ∃ P, aeval y P = a := fun a => AlgHom.mem_range _
  have h_iff_57 : ∀ a, a ∈ A' ↔ ∃ P, aeval w P = a := fun a => AlgHom.mem_range _
  have h_mem_503 : ∀ a ∈ A, a ∈ A' := by
    intro a ha
    obtain ⟨P, rfl⟩ := (h_iff_13 a).1 ha
    exact (h_iff_57 _).2 ⟨bind₁ (fun i => (bind₁ S.F)^[l] (X i)) P, by simp only [aeval_bind₁, h_loc_2234]⟩
  have h_loc_7295 : ∀ a ∈ A, a ∈ O := fun a ha => by
    obtain ⟨P, rfl⟩ := (h_iff_13 a).1 ha
    exact aeval_mem_valuation_subring_of_over O hO y h_mem_1530 P
  have automorphy_function_size : ∀ x : Ω, (∀ V : ValuationSubring Ω, (∀ a ∈ A, a ∈ V) → x ∈ V) → IsIntegral A' x :=
    fun x hx => (D.is_integral_iff_polynomial_expansion A' x).2 fun V hV => hx V fun a ha => hV a (h_mem_503 a ha)
  have h_lt_62 : ∀ i, IsIntegral A (w i) := fun i =>
    (D.is_integral_iff_polynomial_expansion A (w i)).2 fun V hV => S.mem_subring_of_iterate l hw V
      (fun c => hV _ (A.algebraMap_mem c))
      (fun j => by rw [hwy]; exact hV _ ((h_iff_13 _).2 ⟨X j, aeval_X _ _⟩)) i
  have := S.normal
  let R : Subring Ω := A.toSubring
  have : IsIntegrallyClosed R := by
    have e : S.R ⧸ S.I ≃+* A := (Ideal.quotEquivOfEq hy.symm).trans
      (Ideal.quotientKerEquivRange (aeval y : S.R →ₐ[k] Ω)).toRingEquiv
    exact IsIntegrallyClosed.of_equiv (S := R) e
  have hRA : ∀ x, IsIntegral R x → ∀ V : ValuationSubring Ω, (∀ a ∈ A, a ∈ V) → x ∈ V :=
    fun x hx => (D.is_integral_iff_polynomial_expansion A x).1 ((integral_subring_iff_subalgebra A x).1 hx)
  let B := integralClosure A' Ω
  have exists_det_difference_representation : ∀ a ∈ RingHom.ker (aeval w : S.R →ₐ[k] Ω), ζ.toRingHom a = 0 := fun a ha => by
    have h4 : a ∈ eval_eq_zero_of_mapped_theta_vanishing k w := ha
    rw [h_loc_7995] at h4
    exact h_mem_2416 a h4
  let f : A' →+* K := (Ideal.Quotient.lift (RingHom.ker (aeval w : S.R →ₐ[k] Ω)) ζ.toRingHom
    exists_det_difference_representation).comp (Ideal.quotientKerEquivRange (aeval w : S.R →ₐ[k] Ω)).symm.toRingEquiv.toRingHom
  have h_loc_5185 : ∀ (a : Ω) (ha : a ∈ A') (P : S.R), aeval w P = a → f ⟨a, ha⟩ = ζ P := by
    rintro a ha P rfl
    have e : (⟨aeval w P, ha⟩ : A') =
        Ideal.quotientKerEquivRange (aeval w : S.R →ₐ[k] Ω) (Ideal.Quotient.mk _ P) :=
      Subtype.ext rfl
    show (Ideal.Quotient.lift _ ζ.toRingHom exists_det_difference_representation)
      ((Ideal.quotientKerEquivRange (aeval w : S.R →ₐ[k] Ω)).symm ⟨aeval w P, ha⟩) = ζ P
    rw [e, AlgEquiv.symm_apply_apply]
    exact Ideal.Quotient.lift_mk _ _ _
  have h_le_5874 : RingHom.ker (algebraMap A' B) ≤ RingHom.ker f := by
    intro a ha
    have h0 : (a : Ω) = 0 := congrArg Subtype.val (RingHom.mem_ker.1 ha)
    rw [RingHom.mem_ker, show a = 0 from Subtype.ext h0, map_zero]
  obtain ⟨g, hg⟩ := exists_ring_hom_extension_of_ker_le (A := A') (B := B) f h_le_5874
  have h_loc_6259 : ∀ (a : Ω) (ha : a ∈ A') (hb : a ∈ B), g ⟨a, hb⟩ = f ⟨a, ha⟩ :=
    fun a ha _ => RingHom.congr_fun hg ⟨a, ha⟩
  let ξ : integralClosure R Ω →+* K :=
    ρ.comp ((integralClosure R Ω).val.toRingHom.codRestrict O fun b => hRA b b.2 O h_loc_7295)
  let coordinate_values : integralClosure R Ω →+* K :=
    g.comp ((integralClosure R Ω).val.toRingHom.codRestrict B fun b => automorphy_function_size b (hRA b b.2))
  have h_loc_19329 : ∀ a : R, ξ (algebraMap _ _ a) = coordinate_values (algebraMap _ _ a) := by
    intro a
    obtain ⟨P, hP⟩ := (h_iff_13 _).1 a.2
    have hb : (a : Ω) ∈ B := automorphy_function_size _ fun V hV => hV _ a.2
    have h1 : ξ (algebraMap R (integralClosure R Ω) a) = ρ ⟨(a : Ω), h_loc_7295 _ a.2⟩ := rfl
    have h2 : coordinate_values (algebraMap R (integralClosure R Ω) a) = g ⟨(a : Ω), hb⟩ := rfl
    rw [h1, h2, h_loc_6259 _ (h_mem_503 _ a.2), h_loc_5185 _ _ (bind₁ (fun i => (bind₁ S.F)^[l] (X i)) P)
      (by simp only [aeval_bind₁, h_loc_2234]; exact hP), polynomial_relation_over_subring O hO ρ h_loc_19504 y h_mem_1530 P _ _ hP]
    simp only [h_mem_134]
    rw [hζ, aeval_bind₁]
  obtain ⟨τ, hτ⟩ := D.exists_integral_closure_conjugacy R ξ coordinate_values h_loc_19329
  have h_mem_354 : ∀ r ∈ A, τ r = r := fun r hr => τ.commutes ⟨r, hr⟩
  have h_loc_4595 : ∀ P : S.R, aeval (fun i => τ (w i)) P = τ (aeval w P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp only [aeval_C]; exact (h_mem_354 _ (A.algebraMap_mem c)).symm
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X]
  have h_loc_11357 : ∀ i, IsIntegral R (w i) := fun i => (integral_subring_iff_subalgebra A _).2 (h_lt_62 i)
  refine ⟨fun i => τ (w i), ?_, ?_, ?_⟩
  · intro P hP
    exact RingHom.mem_ker.2 (by rw [h_loc_4595, RingHom.mem_ker.1 (hw hP), map_zero])
  · funext i
    rw [← S.aeval_iterate_bind_var l (fun i => τ (w i)) i, h_loc_4595, S.aeval_iterate_bind_var, hwy]
    exact h_mem_354 _ ((h_iff_13 _).2 ⟨X i, aeval_X _ _⟩)
  · intro i
    have hb : IsIntegral R (τ (w i)) := (h_loc_11357 i).map τ
    have h5 := hτ ⟨w i, h_loc_11357 i⟩ ⟨τ (w i), hb⟩ rfl
    have e1 : coordinate_values ⟨w i, h_loc_11357 i⟩ = ρ ⟨z i, hz i⟩ := by
      show g ⟨w i, _⟩ = _
      refine (h_loc_6259 _ ((h_iff_57 _).2 ⟨X i, aeval_X _ _⟩) _).trans ?_
      rw [h_loc_5185 _ _ (X i) (aeval_X _ _), hζ, aeval_X]
    have e2 : ξ ⟨τ (w i), hb⟩ = ρ ⟨τ (w i), hRA _ hb O h_loc_7295⟩ := rfl
    rw [e1, e2] at h5
    exact (h_loc_19426 _ _ _ _).1 h5.symm

theorem algebraic_on_intermediate_adjoin {F L : Type} [Field F] [Field L] [Algebra F L] {s B : Set L}
    (h : ∀ x ∈ s, IsAlgebraic (Algebra.adjoin F B) x) :
    ∀ z ∈ IntermediateField.adjoin F s, IsAlgebraic (Algebra.adjoin F B) z := by
  intro z hz
  simp only [← IntermediateField.isAlgebraic_adjoin_iff] at h ⊢
  have hle : IntermediateField.adjoin F s ≤
      (algebraicClosure (IntermediateField.adjoin F B) L).restrictScalars F := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact mem_algebraicClosure_iff.2 (h x hx)
  exact mem_algebraicClosure_iff.1 (hle hz)

theorem trdeg_le_card_of_algebraic {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    {B : Set L} (hB : B ⊆ E) (h : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F B) z) :
    Algebra.trdeg F E ≤ Cardinal.mk B := by
  set B' : Set E := Subtype.val ⁻¹' B with hB'
  set A' := Algebra.adjoin F B' with hA'
  have is_unit_of_matrix_base_change : A'.map E.val = Algebra.adjoin F B := by
    rw [hA', AlgHom.map_adjoin]
    congr 1
    exact Set.image_preimage_eq_of_subset (by simpa using hB)
  let e := A'.equivMapOfInjective E.val E.val.toRingHom.injective
  let _ : Algebra (A'.map E.val) A' := e.symm.toRingHom.toAlgebra
  have : IsScalarTower (A'.map E.val) A' L := .of_algebraMap_eq fun r => by
    show (r : L) = E.val ((e.symm r : A') : E)
    conv_lhs => rw [← e.apply_symm_apply r]
    rfl
  have : Algebra.IsAlgebraic A' E := ⟨fun z => by
    rw [← isAlgebraic_algebraMap_iff (A := L) (algebraMap E L).injective]
    have hz := h z z.2
    rw [← is_unit_of_matrix_base_change] at hz
    exact hz.extendScalars e.symm.injective⟩
  calc Algebra.trdeg F E ≤ Cardinal.mk B' := Algebra.IsAlgebraic.trdeg_le_cardinalMk F B'
    _ ≤ Cardinal.mk B := Cardinal.mk_preimage_of_injective _ _ Subtype.val_injective

theorem trdeg_eq_card_of_basis {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    {B : Set L} (hB : B ⊆ E) (hi : AlgebraicIndepOn F id B)
    (h : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F B) z) : Algebra.trdeg F E = Cardinal.mk B := by
  refine le_antisymm (trdeg_le_card_of_algebraic E hB h) ?_
  let g : B → E := fun b => ⟨b.1, hB b.2⟩
  have hg : AlgebraicIndependent F g := AlgebraicIndependent.of_comp E.val hi
  exact hg.cardinalMk_le_trdeg

theorem trdeg_adjoin_eq_of_algebraic {F L : Type} [Field F] [Field L] [Algebra F L] {s s' : Set L} (hss : s ⊆ s')
    (h : ∀ x ∈ s', IsAlgebraic (Algebra.adjoin F s) x) :
    Algebra.trdeg F (IntermediateField.adjoin F s) =
      Algebra.trdeg F (IntermediateField.adjoin F s') := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid F L).exists_isBasis s (by simp)
  rw [AlgebraicIndependent.matroid_isBasis_iff] at hB
  obtain ⟨hi, hBs, halg⟩ := hB
  rw [trdeg_eq_card_of_basis _ (hBs.trans (IntermediateField.subset_adjoin F s)) hi (algebraic_on_intermediate_adjoin halg),
    trdeg_eq_card_of_basis _ ((hBs.trans hss).trans (IntermediateField.subset_adjoin F s')) hi
      (algebraic_on_intermediate_adjoin fun x hx => (h x hx).adjoin_of_forall_isAlgebraic fun z hz => halg z hz.1)]

theorem trdeg_of_algebraic_span {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    {m : ℕ} (hm : Algebra.trdeg F E = m) (v : Fin m → L) (wed_100 : ∀ a, v a ∈ E)
    (h : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F (Set.range v)) z) : AlgebraicIndependent F v := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid F L).exists_isBasis (Set.range v) (by simp)
  rw [AlgebraicIndependent.matroid_isBasis_iff] at hB
  obtain ⟨hi, hBs, halg⟩ := hB
  have hE : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F B) z := fun z hz =>
    (h z hz).adjoin_of_forall_isAlgebraic fun x hx => halg x hx.1
  have h1 := trdeg_le_card_of_algebraic E (hBs.trans (Set.range_subset_iff.2 wed_100)) hE
  rw [hm] at h1
  have hfin : (Set.range v).Finite := Set.finite_range v
  have h_finite_41 : B.Finite := hfin.subset hBs
  have h_loc_13642 : (B.ncard : Cardinal) = Cardinal.mk B := by
    have := h_finite_41.to_subtype
    rw [← Nat.card_coe_set_eq, Nat.cast_card]
  have h_le_1496 : m ≤ B.ncard := by exact_mod_cast h1.trans h_loc_13642.symm.le
  have hrv : (Set.range v).ncard ≤ m := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  have h_loc_12674 : B = Set.range v :=
    Set.eq_of_subset_of_ncard_le hBs (hrv.trans h_le_1496) hfin
  have hinj : Function.Injective v := by
    have hb := (Set.rangeFactorization_surjective (f := v)).bijective_of_nat_card_le
      (by rw [Nat.card_coe_set_eq, ← h_loc_12674, Nat.card_eq_fintype_card, Fintype.card_fin]; exact h_le_1496)
    intro a b hab
    exact hb.1 (Subtype.ext hab)
  rw [h_loc_12674] at hi
  exact (algebraicIndependent_subtype_range hinj).1 hi

theorem max_one_coordinate_valuation_pow {L ι : Type} [Field L] [Fintype ι] (O : ValuationSubring L) (w : ι → L)
    {e : ℕ} (he : 0 < e) : max 1 (sup_coordinate_valuation O fun a => w a ^ e) = max 1 (sup_coordinate_valuation O w) ^ e := by
  have wed_100 : sup_coordinate_valuation O (fun a => w a ^ e) = sup_coordinate_valuation O w ^ e := by
    apply le_antisymm
    · exact Finset.sup_le fun a _ => by
        rw [map_pow]
        exact pow_le_pow_left'
          (Finset.le_sup (f := fun i => O.valuation (w i)) (Finset.mem_univ a)) e
    · show (Finset.univ.sup fun i => O.valuation (w i)) ^ e ≤
        Finset.univ.sup fun i => O.valuation (w i ^ e)
      rcases isEmpty_or_nonempty ι with hι | hι
      · have h0 : (⊥ : O.ValueGroup) = 0 := le_antisymm bot_le zero_le
        simp [Finset.univ_eq_empty, h0, zero_pow he.ne']
      · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun i => O.valuation (w i))
        rw [ha, ← map_pow]
        exact Finset.le_sup (f := fun i => O.valuation (w i ^ e)) (Finset.mem_univ a)
  rw [wed_100]
  rcases le_total (sup_coordinate_valuation O w) 1 with h | h
  · rw [max_eq_left h, max_eq_left (pow_le_one' h e), one_pow]
  · rw [max_eq_right h, max_eq_right (one_le_pow_of_one_le' h e)]

theorem valuation_control_of_series_evaluation (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) {m : ℕ} (hm : trdeg_of_independent_coordinate_polynomials Ψ (Set.range y) = m)
    (u : Fin m → Ω) (hu : ∀ a, u a ∈ S.exists_bounded_conjugate_fields y) (e : ℕ) (he : 0 < e) (wed_100 : ∀ O : ValuationSubring Ω, Over Ψ O →
      max 1 (sup_coordinate_valuation O u) = max 1 (sup_coordinate_valuation O fun i => y (.inl i)) ^ e) :
    0 < S.coefficient_bound_of_algebraic_independence Ψ y ∧ (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.exists_bounded_conjugate_fields y) = e ^ m * S.coefficient_bound_of_algebraic_independence Ψ y := by
  classical
  set t : Fin S.n → Ω := fun i => y (.inl i) with ht
  set E : IntermediateField Ψ Ω := IntermediateField.adjoin Ψ (Set.range y) with h_loc_18443
  have h_loc_17229 : Algebra.trdeg Ψ E = m := hm
  have h_loc_852 : ∀ O : ValuationSubring Ω, Over Ψ O → Over k O := fun O hO c => by
    rw [IsScalarTower.algebraMap_apply k Ψ Ω]; exact hO _
  have hint : ∀ j, IsIntegral (Algebra.adjoin k (Set.range t)) (y (.inr j)) := by
    intro j
    obtain ⟨χ, hχ, hmem⟩ := S.integral j
    have h0 : aeval y (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 :=
      (RingHom.mem_ker).1 (h hmem)
    let φ := (aeval (fun i => (⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
      Algebra.adjoin k (Set.range t))) : MvPolynomial (Fin S.n) k →ₐ[k] _).toRingHom
    have hφ : (algebraMap (Algebra.adjoin k (Set.range t)) Ω).comp φ =
        (aeval (R := k) y).toRingHom.comp (rename Sum.inl : _ →ₐ[k] _).toRingHom := by
      apply MvPolynomial.ringHom_ext <;> intro <;> simp [φ, t]
    refine ⟨χ.map φ, hχ.map _, ?_⟩
    have hy : y (.inr j) = (aeval (R := k) y).toRingHom (X (Sum.inr j)) := by simp
    rw [Polynomial.eval₂_map, hφ, hy, ← Polynomial.hom_eval₂]
    exact h0
  have h_loc_21958 : ∀ O : ValuationSubring Ω, Over k O → (∀ i, t i ∈ O) → ∀ i, y i ∈ O := by
    intro O hO ht' i
    cases i with
    | inl i => exact ht' i
    | inr j =>
      refine (D.is_integral_iff_polynomial_expansion (Algebra.adjoin k (Set.range t)) (y (.inr j))).1 (hint j) O
        fun a ha => ?_
      let A : Subalgebra k Ω := { O.toSubring with algebraMap_mem' := hO }
      exact (Algebra.adjoin_le (S := A) (by rintro _ ⟨i, rfl⟩; exact ht' i)) ha
  have h_loc_2761 : ∀ {ι' : Type} [Fintype ι'] (w : ι' → Ω),
      (∀ O : ValuationSubring Ω, Over Ψ O → sup_coordinate_valuation O t ≤ max 1 (sup_coordinate_valuation O w)) →
      ∀ i, IsIntegral (Algebra.adjoin Ψ (Set.range w)) (y i) := by
    intro ι' _ w hw i
    rw [D.is_integral_iff_polynomial_expansion]
    intro O hO
    have h_loc_20207 : Over Ψ O := fun c => hO _ (Subalgebra.algebraMap_mem _ c)
    have hw1 : sup_coordinate_valuation O w ≤ 1 := Finset.sup_le fun a _ =>
      (O.valuation_le_one_iff _).2 (hO _ (Algebra.subset_adjoin ⟨a, rfl⟩))
    have mem_base_of_mem_dvr_localizations : ∀ i, t i ∈ O := fun i => (O.valuation_le_one_iff _).1 <|
      (Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i)).trans
        ((hw O h_loc_20207).trans (max_le le_rfl hw1))
    exact h_loc_21958 O (h_loc_852 O h_loc_20207) mem_base_of_mem_dvr_localizations i
  have h_loc_3934 : ∀ {ι' : Type} [Fintype ι'] (w : ι' → Ω),
      (∀ O : ValuationSubring Ω, Over Ψ O → sup_coordinate_valuation O t ≤ max 1 (sup_coordinate_valuation O w)) →
      ∀ z ∈ E, IsAlgebraic (Algebra.adjoin Ψ (Set.range w)) z := fun w hw =>
    algebraic_on_intermediate_adjoin (by rintro _ ⟨i, rfl⟩; exact (h_loc_2761 w hw i).isAlgebraic)
  have hindep : ∀ w : Fin m → Ω, (∀ a, w a ∈ E) →
      (∀ O : ValuationSubring Ω, Over Ψ O → sup_coordinate_valuation O t ≤ max 1 (sup_coordinate_valuation O w)) →
      AlgebraicIndependent Ψ w := fun w h_le_923 hw => trdeg_of_algebraic_span E h_loc_17229 w h_le_923 (h_loc_3934 w hw)
  have hpos : ∀ w : Fin m → Ω, (∀ a, w a ∈ E) →
      (∀ O : ValuationSubring Ω, Over Ψ O → sup_coordinate_valuation O t ≤ max 1 (sup_coordinate_valuation O w)) →
      0 < (IntermediateField.adjoin Ψ (Set.range w)).relfinrank E := by
    intro w h_le_923 hw
    have hle : IntermediateField.adjoin Ψ (Set.range w) ≤ E :=
      IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h_le_923)
    rw [IntermediateField.relfinrank_eq_finrank_of_le hle, IntermediateField.extendScalars_adjoin]
    have : FiniteDimensional (IntermediateField.adjoin Ψ (Set.range w))
        (IntermediateField.adjoin (IntermediateField.adjoin Ψ (Set.range w)) (Set.range y)) :=
      IntermediateField.finiteDimensional_adjoin fun x hx => by
        obtain ⟨i, rfl⟩ := hx
        exact (IntermediateField.isAlgebraic_adjoin_iff.2 (h_loc_2761 w hw i).isAlgebraic).isIntegral
    exact Module.finrank_pos
  have hmt : trdeg_of_independent_coordinate_polynomials Ψ (Set.range t) = m := by
    show Algebra.trdeg Ψ (IntermediateField.adjoin Ψ (Set.range t)) = m
    rw [trdeg_adjoin_eq_of_algebraic (s' := Set.range y) (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩)
      (by rintro _ ⟨i, rfl⟩; exact (h_loc_2761 t (fun O _ => le_max_right _ _) i).isAlgebraic)]
    exact hm
  obtain ⟨u₀, h_arg_6937, h_arg_14650⟩ := D.exists_span_family_controlling_valuations Ψ t hmt
  have h_mem_1879 : ∀ x ∈ Submodule.span k (Set.range t), x ∈ E := fun x hx =>
    (Submodule.span_le (p := (E.restrictScalars k).toSubalgebra.toSubmodule)).2
      (by rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin Ψ _ ⟨.inl i, rfl⟩) hx
  have h_loc_9093 : ∀ O : ValuationSubring Ω, Over k O → ∀ x ∈ Submodule.span k (Set.range t),
      O.valuation x ≤ sup_coordinate_valuation O t := by
    intro O hO x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i)
    | zero => simp
    | add x z _ _ hx hz => exact (Valuation.map_add _ _ _).trans (max_le hx hz)
    | smul a x _ hx =>
      rw [Algebra.smul_def, Valuation.map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO a))).trans hx
  have h_mem_1000 : ∀ x ∈ S.exists_bounded_conjugate_fields y, x ∈ E := fun x hx =>
    (IntermediateField.adjoin_le_iff.2
      (fun z hz => (IntermediateField.subset_adjoin Ψ _ hz : z ∈ E)) :
      S.exists_bounded_conjugate_fields y ≤ E.restrictScalars k) hx
  have h_mem_1312 : ∀ a, u₀ a ∈ E := fun a => h_mem_1879 _ (h_arg_6937 a)
  have h_loc_23869 : ∀ O : ValuationSubring Ω, Over Ψ O → max 1 (sup_coordinate_valuation O u₀) = max 1 (sup_coordinate_valuation O t) :=
    fun O hO => le_antisymm
      (max_le_max le_rfl (Finset.sup_le fun a _ => h_loc_9093 O (h_loc_852 O hO) _ (h_arg_6937 a)))
      (max_le (le_max_left _ _) (h_arg_14650 O hO))
  have h_loc_24055 : ∀ O : ValuationSubring Ω, Over Ψ O →
      max 1 (sup_coordinate_valuation O u) = max 1 (sup_coordinate_valuation O fun a => u₀ a ^ e) := fun O hO => by
    rw [wed_100 O hO, max_one_coordinate_valuation_pow O u₀ he, h_loc_23869 O hO]
  have h_loc_17770 : ∀ O : ValuationSubring Ω, Over Ψ O →
      sup_coordinate_valuation O t ≤ max 1 (sup_coordinate_valuation O fun a => u₀ a ^ e) := fun O hO => by
    rw [max_one_coordinate_valuation_pow O u₀ he, h_loc_23869 O hO]
    exact (le_max_right _ _).trans (le_self_pow (le_max_left _ _) he.ne')
  have h_loc_14276 := hindep u₀ h_mem_1312 h_arg_14650
  have h_mem_1991 : ∀ a, u₀ a ^ e ∈ E := fun a => pow_mem (h_mem_1312 a) e
  have h_loc_16829 := hindep _ h_mem_1991 h_loc_17770
  have h_mem_758 : ∀ a, u a ∈ E := fun a => h_mem_1000 _ (hu a)
  have h_loc_4906 : ∀ O : ValuationSubring Ω, Over Ψ O → sup_coordinate_valuation O t ≤ max 1 (sup_coordinate_valuation O u) :=
    fun O hO => by rw [h_loc_24055 O hO]; exact h_loc_17770 O hO
  have hui := hindep u h_mem_758 h_loc_4906
  have h1 := D.finite_conjugates_of_integral_tuple u (fun a => u₀ a ^ e) hui E h_mem_758 h_mem_1991 (hpos u h_mem_758 h_loc_4906)
    (fun O hO => (le_max_right _ _).trans (h_loc_24055 O hO).ge)
  have h2 := D.finite_conjugates_of_integral_tuple (fun a => u₀ a ^ e) u h_loc_16829 E h_mem_1991 h_mem_758 (hpos _ h_mem_1991 h_loc_17770)
    (fun O hO => (le_max_right _ _).trans (h_loc_24055 O hO).le)
  have ten_101 := D.relfinrank_adjoin_powers u₀ h_loc_14276 he
  have h_le_3549 : IntermediateField.adjoin Ψ (Set.range fun a => u₀ a ^ e) ≤
      IntermediateField.adjoin Ψ (Set.range u₀) :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨a, rfl⟩; exact pow_mem (IntermediateField.subset_adjoin Ψ (Set.range u₀) ⟨a, rfl⟩ :
        u₀ a ∈ IntermediateField.adjoin Ψ (Set.range u₀)) e)
  have h_loc_10168 : IntermediateField.adjoin Ψ (Set.range u₀) ≤ E :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h_mem_1312)
  have h_loc_3154 := IntermediateField.relfinrank_mul_relfinrank h_le_3549 h_loc_10168
  have hconv : ∀ w : Fin m → Ω, (Ψ ⊔ adjoin k (Set.range w)).relfinrank (Ψ ⊔ S.exists_bounded_conjugate_fields y) =
      (IntermediateField.adjoin Ψ (Set.range w)).relfinrank E := by
    intro w
    rw [BigradedVariableIdeal.exists_bounded_conjugate_fields, ← IntermediateField.restrictScalars_adjoin_eq_sup,
      ← IntermediateField.restrictScalars_adjoin_eq_sup]
    rfl
  have con_105 : S.coefficient_bound_of_algebraic_independence Ψ y = (IntermediateField.adjoin Ψ (Set.range u₀)).relfinrank E := by
    unfold BigradedVariableIdeal.coefficient_bound_of_algebraic_independence
    apply IsGreatest.csSup_eq
    refine ⟨⟨m, u₀, hm, h_arg_6937, (hconv u₀).symm⟩, ?_⟩
    rintro N ⟨m', u', hm', hu', rfl⟩
    obtain rfl : m' = m := by exact_mod_cast hm'.symm.trans hm
    rw [hconv]
    exact D.finite_conjugates_of_integral_tuple u₀ u' h_loc_14276 E h_mem_1312 (fun a => h_mem_1879 _ (hu' a)) (hpos u₀ h_mem_1312 h_arg_14650)
      (fun O hO => (Finset.sup_le fun a _ => h_loc_9093 O (h_loc_852 O hO) _ (hu' a)).trans (h_arg_14650 O hO))
  refine ⟨?_, ?_⟩
  · rw [con_105]; exact hpos u₀ h_mem_1312 h_arg_14650
  · rw [hconv, con_105, le_antisymm h2 h1, ← h_loc_3154, ten_101]
theorem exists_nat_trdeg_range (Ψ : IntermediateField k Ω) (y : S.ι → Ω) : ∃ m : ℕ, trdeg_of_independent_coordinate_polynomials Ψ (Set.range y) = m := by
  classical
  have : Algebra.EssFiniteType Ψ (adjoin Ψ (Set.range y)) :=
    IntermediateField.essFiniteType_iff.mpr ⟨(Set.range y).toFinset, by simp⟩
  exact Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 _ _)

theorem coordinate_integral_over_base_projection (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) (i : S.ι) :
    IsIntegral (adjoin Ψ (Set.range fun j => y (.inl j))) (y i) := by
  set E₀ := adjoin Ψ (Set.range fun j => y (.inl j))
  have hmem : ∀ j, y (.inl j) ∈ E₀ := fun j => subset_adjoin _ _ ⟨j, rfl⟩
  rcases i with i | j
  · exact isIntegral_algebraMap (R := E₀) (A := Ω) (x := ⟨_, hmem i⟩)
  · obtain ⟨χ, hχ, hI⟩ := S.integral j
    have h1 := RingHom.mem_ker.mp (h hI)
    let φ : MvPolynomial (Fin S.n) k →+* E₀ :=
      eval₂Hom ((algebraMap Ψ E₀).comp (algebraMap k Ψ)) fun j => ⟨_, hmem j⟩
    refine ⟨χ.map φ, hχ.map φ, ?_⟩
    have hφ : (algebraMap E₀ Ω).comp φ =
        (aeval y).toRingHom.comp (rename Sum.inl : _ →ₐ[k] S.R).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
      · simp only [φ, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, rename_C, aeval_C]
        rw [← IsScalarTower.algebraMap_apply Ψ E₀ Ω, ← IsScalarTower.algebraMap_apply k Ψ Ω]
      · simp [φ]
    have hy : y (.inr j) = (aeval y : S.R →ₐ[k] Ω).toRingHom (X (.inr j)) := by simp
    rw [Polynomial.eval₂_map, hφ, hy, ← Polynomial.hom_eval₂]
    exact h1

theorem trdeg_eq_projection (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) :
    trdeg_of_independent_coordinate_polynomials Ψ (Set.range y) = trdeg_of_independent_coordinate_polynomials Ψ (Set.range fun i => y (.inl i)) := by
  set E₀ := adjoin Ψ (Set.range fun j => y (.inl j))
  set E' : IntermediateField E₀ Ω := adjoin E₀ (Set.range y)
  have hE : E'.restrictScalars Ψ = adjoin Ψ (Set.range y) := by
    rw [adjoin_adjoin_left]
    congr 1
    exact Set.union_eq_right.mpr (Set.range_comp_subset_range Sum.inl y)
  have : Algebra.IsAlgebraic E₀ E' := by
    refine isAlgebraic_adjoin fun x hx => ?_
    obtain ⟨i, rfl⟩ := hx
    exact S.coordinate_integral_over_base_projection Ψ h i
  have : FaithfulSMul Ψ E₀ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap Ψ E₀).injective
  have : FaithfulSMul E₀ E' :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap E₀ E').injective
  have h0 := trdeg_add_eq Ψ E₀ (A := E')
  rw [trdeg_eq_zero (R := E₀) (A := E'), add_zero] at h0
  unfold trdeg_of_independent_coordinate_polynomials
  rw [← hE]
  exact h0.symm

theorem valuation_le_max_of_integral (Ψ : IntermediateField k Ω) (y : S.ι → Ω) (O : ValuationSubring Ω)
    (hO : Over Ψ O) {x : Ω} (hx : x ∈ Submodule.span k (Set.range fun i => y (.inl i))) :
    O.valuation x ≤ max 1 (sup_coordinate_valuation O fun i => y (.inl i)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact le_max_of_le_right
      (Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ i))
  | zero => simp
  | add x z _ _ hx hz => exact (Valuation.map_add _ _ _).trans (max_le hx hz)
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    have hc : O.valuation (algebraMap k Ω c) ≤ 1 := by
      rw [O.valuation_le_one_iff, IsScalarTower.algebraMap_apply k Ψ Ω]
      exact hO _
    exact (mul_le_of_le_one_left' hc).trans hx

theorem coefficient_bound_pos (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) : 0 < S.coefficient_bound_of_algebraic_independence Ψ y := by
  obtain ⟨m, hm⟩ := S.exists_nat_trdeg_range Ψ y
  obtain ⟨u, hu, wed_100⟩ := ValuedFieldExtensions_6.D.exists_span_family_controlling_valuations Ψ (fun i : Fin S.n => y (.inl i))
    ((S.trdeg_eq_projection Ψ h).symm.trans hm)
  refine (S.valuation_control_of_series_evaluation Ψ h hm u (fun a => ?_) 1 one_pos (fun O hO => ?_)).1
  · refine Submodule.span_le (p := (S.exists_bounded_conjugate_fields y).toSubalgebra.toSubmodule).mpr ?_ (hu a)
    rintro _ ⟨i, rfl⟩
    exact subset_adjoin _ _ ⟨_, rfl⟩
  · rw [pow_one]
    apply le_antisymm
    · exact max_le le_sup_left (Finset.sup_le fun a _ => S.valuation_le_max_of_integral Ψ y O hO (hu a))
    · exact max_le le_sup_left (wed_100 O hO)
theorem trdeg_le_of_surjective_base {R R' A A' : Type} [Field R] [Field R'] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R' A'] (f : R →+* R') (g : A →+* A') (hf : Function.Surjective f)
    (hg : Function.Injective g) (h : ∀ r, algebraMap R' A' (f r) = g (algebraMap R A r)) :
    Algebra.trdeg R A ≤ Algebra.trdeg R' A' := by
  rw [Algebra.trdeg]
  exact ciSup_le' fun i ↦
    (i.2.ringHom_of_comp_eq f g hf hg (RingHom.ext fun r ↦ h r)).cardinalMk_le_trdeg
theorem trdeg_le_of_injective_base {R R' A A' : Type} [Field R] [Field R'] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R' A'] (f : R →+* R') (g : A →+* A') (hf : Function.Injective f)
    (hg : Function.Surjective g) (h : ∀ r, algebraMap R' A' (f r) = g (algebraMap R A r)) :
    Algebra.trdeg R' A' ≤ Algebra.trdeg R A := by
  rw [Algebra.trdeg]
  refine ciSup_le' fun i ↦ ?_
  have hx : AlgebraicIndependent R (fun a : i.1 ↦ Function.invFun g (a : A')) := by
    refine AlgebraicIndependent.of_ringHom_of_comp_eq f g ?_ hf (RingHom.ext fun r ↦ h r)
    convert i.2 using 1
    funext a
    exact Function.invFun_eq (hg a)
  exact hx.cardinalMk_le_trdeg
theorem map_restrict_scalars_adjoin {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω')
    (Ψ : IntermediateField k Ω) (s : Set Ω) :
    ((adjoin Ψ s).restrictScalars k).map φ = (adjoin (Ψ.map φ) (φ '' s)).restrictScalars k := by
  rw [restrictScalars_adjoin, restrictScalars_adjoin, adjoin_map, Set.image_union, coe_map]
theorem trdeg_image_map {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω')
    (Ψ : IntermediateField k Ω) (s : Set Ω) : trdeg_of_independent_coordinate_polynomials (Ψ.map φ) (φ '' s) = trdeg_of_independent_coordinate_polynomials Ψ s := by
  have hinj : Function.Injective φ := (φ : Ω →+* Ω').injective
  have hmem : ∀ x : Ω, x ∈ adjoin Ψ s → φ x ∈ adjoin (Ψ.map φ) (φ '' s) := fun x hx ↦ by
    have : φ x ∈ ((adjoin Ψ s).restrictScalars k).map φ :=
      (IntermediateField.mem_map _).mpr ⟨x, hx, rfl⟩
    rwa [map_restrict_scalars_adjoin] at this
  let f : Ψ →+* Ψ.map φ :=
    { toFun := fun r ↦ ⟨φ r, (IntermediateField.mem_map _).mpr ⟨r, r.2, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := fun a b ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b ↦ by ext; simp }
  let g : adjoin Ψ s →+* adjoin (Ψ.map φ) (φ '' s) :=
    { toFun := fun x ↦ ⟨φ x, hmem x x.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b ↦ by ext; simp }
  have hf : Function.Injective f := fun a b hab ↦ Subtype.ext (hinj (congrArg Subtype.val hab))
  have hf' : Function.Surjective f := fun b ↦ by
    obtain ⟨x, hx, hxb⟩ := (IntermediateField.mem_map _).mp b.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxb⟩
  have hg : Function.Injective g := fun a b hab ↦ Subtype.ext (hinj (congrArg Subtype.val hab))
  have hg' : Function.Surjective g := fun b ↦ by
    have hb : (b : Ω') ∈ ((adjoin Ψ s).restrictScalars k).map φ := by
      rw [map_restrict_scalars_adjoin]; exact b.2
    obtain ⟨x, hx, hxb⟩ := (IntermediateField.mem_map _).mp hb
    exact ⟨⟨x, hx⟩, Subtype.ext hxb⟩
  have h : ∀ r, algebraMap (Ψ.map φ) (adjoin (Ψ.map φ) (φ '' s)) (f r) =
      g (algebraMap Ψ (adjoin Ψ s) r) := fun r ↦ Subtype.ext rfl
  exact le_antisymm (trdeg_le_of_injective_base f g hf hg' h) (trdeg_le_of_surjective_base f g hf' hg h)
theorem coefficient_bound_map_1 {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω') (Ψ : IntermediateField k Ω) (y : S.ι → Ω) :
    S.coefficient_bound_of_algebraic_independence (Ψ.map φ) (φ ∘ y) = S.coefficient_bound_of_algebraic_independence Ψ y := by
  have h_mem_2210 : S.exists_bounded_conjugate_fields (φ ∘ y) = (S.exists_bounded_conjugate_fields y).map φ := by
    unfold BigradedVariableIdeal.exists_bounded_conjugate_fields; rw [adjoin_map, Set.range_comp]
  have hsup : ∀ {m : ℕ} (v : Fin m → Ω),
      Ψ.map φ ⊔ adjoin k (Set.range (φ ∘ v)) = (Ψ ⊔ adjoin k (Set.range v)).map φ := by
    intro m v; rw [IntermediateField.map_sup, adjoin_map, Set.range_comp]
  have trace_bound_of_entry_bounds : trdeg_of_independent_coordinate_polynomials (Ψ.map φ) (Set.range (φ ∘ y)) = trdeg_of_independent_coordinate_polynomials Ψ (Set.range y) := by
    rw [Set.range_comp]; exact trdeg_image_map φ Ψ _
  have hlo_136 : Submodule.span k (Set.range fun i ↦ (φ ∘ y) (.inl i)) =
      (Submodule.span k (Set.range fun i ↦ y (.inl i))).map φ.toLinearMap := by
    rw [← Submodule.span_image]
    congr 1
    ext x
    simp
  unfold BigradedVariableIdeal.coefficient_bound_of_algebraic_independence
  congr 1
  ext N
  constructor
  · rintro ⟨m, u, hm, hu, rfl⟩
    have hex : ∀ a, ∃ v, v ∈ Submodule.span k (Set.range fun i ↦ y (.inl i)) ∧
        φ.toLinearMap v = u a := fun a ↦ by
      have := hu a
      rw [hlo_136] at this
      exact Submodule.mem_map.mp this
    choose v wed_100 hvu using hex
    obtain rfl : u = φ ∘ v := funext fun a ↦ by simpa using (hvu a).symm
    refine ⟨m, v, by rw [← trace_bound_of_entry_bounds]; exact hm, wed_100, ?_⟩
    rw [hsup, h_mem_2210, ← IntermediateField.map_sup, relfinrank_map_map]
  · rintro ⟨m, v, hm, wed_100, rfl⟩
    refine ⟨m, φ ∘ v, trace_bound_of_entry_bounds.trans hm, fun a ↦ ?_, ?_⟩
    · rw [hlo_136]; exact Submodule.mem_map_of_mem (wed_100 a)
    · rw [hsup, h_mem_2210, ← IntermediateField.map_sup, relfinrank_map_map]
theorem exists_coordinate_field_embedding {Ω' : Type} [Field Ω'] [Algebra k Ω'] {y : S.ι → Ω} {y' : S.ι → Ω'}
    (h : eval_eq_zero_of_mapped_theta_vanishing k y = eval_eq_zero_of_mapped_theta_vanishing k y') : ∃ φ : IntermediateField.adjoin k (Set.range y) →ₐ[k] Ω',
      ∀ i, φ ⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ = y' i := by
  classical
  let f := (aeval y : S.R →ₐ[k] Ω).rangeRestrict
  have hf : Function.Surjective f := AlgHom.rangeRestrict_surjective _
  let e := Ideal.quotientKerAlgEquivOfSurjective hf
  have exists_det_difference_representation : RingHom.ker f = eval_eq_zero_of_mapped_theta_vanishing k y := AlgHom.ker_rangeRestrict _
  let g₀ : S.R ⧸ RingHom.ker f →ₐ[k] Ω' := Ideal.Quotient.liftₐ (RingHom.ker f) (aeval y') (by
    intro a ha
    rw [exists_det_difference_representation, h] at ha
    exact RingHom.mem_ker.mp ha)
  have hg₀ : Function.Injective g₀ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem, exists_det_difference_representation, h]
    simp only [g₀, Ideal.Quotient.liftₐ_apply] at hq
    exact RingHom.mem_ker.mpr hq
  have heq := Algebra.adjoin_range_eq_range_aeval k y
  let g : Algebra.adjoin k (Set.range y) →ₐ[k] Ω' :=
    (g₀.comp e.symm.toAlgHom).comp (Subalgebra.equivOfEq _ _ heq).toAlgHom
  have hg : Function.Injective g :=
    hg₀.comp (e.symm.injective.comp (Subalgebra.equivOfEq _ _ heq).injective)
  open IntermediateField.algebraAdjoinAdjoin in
  refine ⟨IsFractionRing.liftAlgHom (K := IntermediateField.adjoin k (Set.range y)) hg, fun i => ?_⟩
  have hmem : y i ∈ Algebra.adjoin k (Set.range y) := Algebra.subset_adjoin ⟨i, rfl⟩
  have hx : (⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ :
      IntermediateField.adjoin k (Set.range y)) =
      algebraMap (Algebra.adjoin k (Set.range y)) (IntermediateField.adjoin k (Set.range y))
        ⟨y i, hmem⟩ := rfl
  rw [hx, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  have he : e.symm (Subalgebra.equivOfEq _ _ heq ⟨y i, hmem⟩) = Ideal.Quotient.mk _ (X i) := by
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    simp [e, f]
  show g₀ (e.symm (Subalgebra.equivOfEq _ _ heq ⟨y i, hmem⟩)) = y' i
  rw [he]
  exact (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _ _)
theorem coefficient_bound_eq_of_relations_eq {Ω' : Type} [Field Ω'] [Algebra k Ω'] {y : S.ι → Ω} {y' : S.ι → Ω'} (h : eval_eq_zero_of_mapped_theta_vanishing k y = eval_eq_zero_of_mapped_theta_vanishing k y') :
    S.coefficient_bound_of_algebraic_independence ⊥ y = S.coefficient_bound_of_algebraic_independence ⊥ y' := by
  obtain ⟨φ, hφ⟩ := S.exists_coordinate_field_embedding h
  let L := IntermediateField.adjoin k (Set.range y)
  let y₀ : S.ι → L := fun i => ⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have h1 := S.coefficient_bound_map_1 L.val ⊥ y₀
  have h2 := S.coefficient_bound_map_1 φ ⊥ y₀
  rw [IntermediateField.map_bot] at h1 h2
  have e1 : (L.val ∘ y₀) = y := rfl
  have e2 : (φ ∘ y₀) = y' := funext hφ
  rw [e1] at h1
  rw [e2] at h2
  exact h1.trans h2.symm
theorem valuation_le_max_of_mem_span (O : ValuationSubring Ω) (hO : Over k O) {ι : Type} [Fintype ι] (t : ι → Ω)
    {x : Ω} (hx : x ∈ Submodule.span k (Set.range t)) : O.valuation x ≤ max 1 (sup_coordinate_valuation O t) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i))
  | zero => rw [map_zero]; exact zero_le
  | add x y _ _ hx hy => exact (Valuation.map_add _ _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hO c⟩)).trans hx

theorem mem_adjoin_of_base_extension (Ψ : IntermediateField k Ω) {s : Set Ω} {x : Ω} (hx : x ∈ adjoin k s) :
    x ∈ adjoin Ψ s :=
  (adjoin_le_iff.mpr (subset_adjoin Ψ s) : adjoin k s ≤ (adjoin Ψ s).restrictScalars k) hx

theorem integral_adjoin_of_subset (Ψ : IntermediateField k Ω) {A : Subalgebra k Ω} {s : Set Ω}
    (hA : ∀ a ∈ A, a ∈ adjoin Ψ s) {x : Ω} (hx : IsIntegral A x) : IsIntegral (adjoin Ψ s) x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let φ : A →+* adjoin Ψ s :=
    { toFun := fun a => ⟨a, hA a a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨p.map φ, hp.map φ, ?_⟩
  have e : (algebraMap (adjoin Ψ s) Ω).comp φ = algebraMap A Ω := RingHom.ext fun _ => rfl
  rw [Polynomial.eval₂_map, e]
  exact hpx

theorem height_eq_of_mutually_integral (Ψ : IntermediateField k Ω) {s t : Set Ω} (h₁ : s ⊆ adjoin Ψ t)
    (h₂ : ∀ x ∈ t, IsIntegral (adjoin Ψ s) x) : trdeg_of_independent_coordinate_polynomials Ψ s = trdeg_of_independent_coordinate_polynomials Ψ t := by
  show Algebra.trdeg Ψ (adjoin Ψ s) = Algebra.trdeg Ψ (adjoin Ψ t)
  have hle : adjoin Ψ s ≤ adjoin Ψ t := adjoin_le_iff.mpr h₁
  let _ : Algebra (adjoin Ψ s) (adjoin Ψ t) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower Ψ (adjoin Ψ s) (adjoin Ψ t) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (adjoin Ψ s) (adjoin Ψ t) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hc : adjoin Ψ t ≤ (algebraicClosure (adjoin Ψ s) Ω).restrictScalars Ψ :=
    adjoin_le_iff.mpr fun x hx => mem_algebraicClosure_iff.mpr (h₂ x hx).isAlgebraic
  have : Algebra.IsAlgebraic (adjoin Ψ s) (adjoin Ψ t) := by
    constructor
    intro z
    rw [← isAlgebraic_algebraMap_iff (FaithfulSMul.algebraMap_injective (adjoin Ψ t) Ω)]
    exact mem_algebraicClosure_iff.mp (hc z.2)
  have : FaithfulSMul Ψ (adjoin Ψ s) :=
    (faithfulSMul_iff_algebraMap_injective (R := Ψ) (A := adjoin Ψ s)).mpr
      (algebraMap Ψ (adjoin Ψ s)).injective
  have : FaithfulSMul (adjoin Ψ s) (adjoin Ψ t) :=
    (faithfulSMul_iff_algebraMap_injective (R := adjoin Ψ s) (A := adjoin Ψ t)).mpr
      (algebraMap (adjoin Ψ s) (adjoin Ψ t)).injective
  have h0 : Algebra.trdeg (adjoin Ψ s) (adjoin Ψ t) = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq Ψ (adjoin Ψ s) (A := adjoin Ψ t), h0, add_zero]

theorem right_coordinate_integral {z : S.ι → Ω} (hz : S.power_series_evaluation_condition z) (j : Fin S.M) :
    IsIntegral (Algebra.adjoin k (Set.range fun i => z (.inl i))) (z (.inr j)) := by
  obtain ⟨χ, hχ, hI⟩ := S.integral j
  let φ : MvPolynomial (Fin S.n) k →ₐ[k] Algebra.adjoin k (Set.range fun i => z (.inl i)) :=
    aeval fun i => ⟨z (.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨χ.map φ.toRingHom, hχ.map _, ?_⟩
  have h0 : (aeval z : S.R →ₐ[k] Ω).toRingHom
      (χ.eval₂ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom (X (Sum.inr j))) = 0 :=
    RingHom.mem_ker.mp (hz hI)
  rw [Polynomial.hom_eval₂] at h0
  rw [Polynomial.eval₂_map]
  convert h0 using 2
  · refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_) <;> simp [φ]
  · simp

theorem coefficient_bound_map (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) {m : ℕ} (hm : trdeg_of_independent_coordinate_polynomials Ψ (Set.range y) = m) :
    (Ψ ⊔ S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y)).relfinrank (Ψ ⊔ S.exists_bounded_conjugate_fields y) * S.coefficient_bound_of_algebraic_independence Ψ (S.cont_diff_at_complex_linear_apply y) = S.d ^ m * S.coefficient_bound_of_algebraic_independence Ψ y := by
  have hz : S.power_series_evaluation_condition (S.cont_diff_at_complex_linear_apply y) := BigradedVariableIdeal.power_series_evaluation_condition.cont_diff_at_complex_linear_apply h
  have h_mem_2210 : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y) ≤ S.exists_bounded_conjugate_fields y := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    refine algebra_adjoin_le_adjoin k _ ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨S.F i, rfl⟩
  have hm1 : trdeg_of_independent_coordinate_polynomials Ψ (Set.range (S.cont_diff_at_complex_linear_apply y)) = m := by
    refine (height_eq_of_mutually_integral Ψ ?_ ?_).trans hm
    · rintro _ ⟨i, rfl⟩
      exact mem_adjoin_of_base_extension Ψ (h_mem_2210 (subset_adjoin k _ ⟨i, rfl⟩))
    · rintro _ ⟨i, rfl⟩
      exact integral_adjoin_of_subset Ψ (fun a ha => mem_adjoin_of_base_extension Ψ (algebra_adjoin_le_adjoin k _ ha))
        (S.coordinate_algebraic_over_generated_algebra h i)
  have par_101 : trdeg_of_independent_coordinate_polynomials Ψ (Set.range fun i => S.cont_diff_at_complex_linear_apply y (.inl i)) = m := by
    refine (height_eq_of_mutually_integral Ψ ?_ ?_).trans hm1
    · rintro _ ⟨i, rfl⟩
      exact subset_adjoin Ψ _ ⟨.inl i, rfl⟩
    · rintro _ ⟨j, rfl⟩
      cases j with
      | inl i =>
        have hmem : S.cont_diff_at_complex_linear_apply y (.inl i) ∈ adjoin Ψ (Set.range fun i => S.cont_diff_at_complex_linear_apply y (.inl i)) :=
          subset_adjoin Ψ _ ⟨i, rfl⟩
        exact isIntegral_algebraMap (A := Ω)
          (x := (⟨_, hmem⟩ : adjoin Ψ (Set.range fun i => S.cont_diff_at_complex_linear_apply y (.inl i))))
      | inr j =>
        exact integral_adjoin_of_subset Ψ (fun a ha => mem_adjoin_of_base_extension Ψ (algebra_adjoin_le_adjoin k _ ha))
          (S.right_coordinate_integral hz j)
  obtain ⟨u, hu, wed_100⟩ := ValuedFieldExtensions_6.D.exists_span_family_controlling_valuations Ψ (fun i => S.cont_diff_at_complex_linear_apply y (.inl i)) par_101
  have hv' : ∀ O : ValuationSubring Ω, Over Ψ O →
      max 1 (sup_coordinate_valuation O u) = max 1 (sup_coordinate_valuation O fun i => S.cont_diff_at_complex_linear_apply y (.inl i)) := by
    intro O hO
    have h_loc_852 : Over k O := fun c => by
      have := hO (algebraMap k Ψ c)
      rwa [← IsScalarTower.algebraMap_apply] at this
    refine le_antisymm (max_le (le_max_left _ _) ?_) (max_le (le_max_left _ _) (wed_100 O hO))
    exact Finset.sup_le (f := fun a => O.valuation (u a)) fun a _ => valuation_le_max_of_mem_span O h_loc_852 _ (hu a)
  have hu1 : ∀ a, u a ∈ S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y) := by
    intro a
    have hs : Submodule.span k (Set.range fun i => S.cont_diff_at_complex_linear_apply y (.inl i)) ≤
        (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y)).toSubalgebra.toSubmodule := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact subset_adjoin k _ ⟨.inl i, rfl⟩
    exact hs (hu a)
  obtain ⟨-, h1⟩ := S.valuation_control_of_series_evaluation Ψ hz hm1 u hu1 1 one_pos fun O hO => by rw [pow_one]; exact hv' O hO
  obtain ⟨-, h2⟩ := S.valuation_control_of_series_evaluation Ψ h hm u (fun a => h_mem_2210 (hu1 a)) S.d (by have := S.two_le; omega)
    fun O hO => by
      have h_loc_852 : Over k O := fun c => by
        have := hO (algebraMap k Ψ c)
        rwa [← IsScalarTower.algebraMap_apply] at this
      rw [hv' O hO]
      exact S.pole Ω y O h_loc_852 h
  rw [one_pow, one_mul] at h1
  have h_le_3549 : Ψ ⊔ adjoin k (Set.range u) ≤ Ψ ⊔ S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y) :=
    sup_le_sup_left (adjoin_le_iff.mpr (Set.range_subset_iff.mpr hu1)) _
  have h_loc_10168 : Ψ ⊔ S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y) ≤ Ψ ⊔ S.exists_bounded_conjugate_fields y := sup_le_sup_left h_mem_2210 _
  rw [← h1, ← h2, ← IntermediateField.relfinrank_mul_relfinrank h_le_3549 h_loc_10168]
  exact mul_comm _ _
theorem relative_adjoin_bound (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) {m : ℕ} (hm : trdeg_of_independent_coordinate_polynomials Ψ (Set.range y) = m)
    (u : Fin m → Ω) (hu : ∀ a, u a ∈ Submodule.span k (Set.range fun i => y (.inl i))) :
    (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.exists_bounded_conjugate_fields y) ≤ S.coefficient_bound_of_algebraic_independence Ψ y := by
  have hpos := S.coefficient_bound_pos Ψ h
  by_cases hb : BddAbove {N | ∃ (m : ℕ) (u : Fin m → Ω), trdeg_of_independent_coordinate_polynomials Ψ (Set.range y) = m ∧
      (∀ a, u a ∈ Submodule.span k (Set.range fun i => y (.inl i))) ∧
        N = (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.exists_bounded_conjugate_fields y)}
  · exact le_csSup hb ⟨m, u, hm, hu, rfl⟩
  · exfalso
    have h0 : S.coefficient_bound_of_algebraic_independence Ψ y = 0 := Nat.sSup_of_not_bddAbove hb
    omega
theorem trdeg_bot_eq (s : Set Ω) : trdeg_of_independent_coordinate_polynomials (⊥ : IntermediateField k Ω) s = trdeg_of_independent_coordinate_polynomials k s := by
  unfold trdeg_of_independent_coordinate_polynomials
  have : FaithfulSMul (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (algebraMap (⊥ : IntermediateField k Ω)
        (adjoin (⊥ : IntermediateField k Ω) s)).injective
  have : FaithfulSMul k (⊥ : IntermediateField k Ω) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (algebraMap k (⊥ : IntermediateField k Ω)).injective
  have h1 := trdeg_add_eq k (⊥ : IntermediateField k Ω)
    (A := adjoin (⊥ : IntermediateField k Ω) s)
  rw [trdeg_eq_zero, zero_add] at h1
  rw [h1]
  have h2 : (adjoin (⊥ : IntermediateField k Ω) s).restrictScalars k = adjoin k s := by
    rw [restrictScalars_adjoin]
    refine le_antisymm (adjoin_le_iff.2 (Set.union_subset ?_ (subset_adjoin k s)))
      (adjoin.mono _ _ _ Set.subset_union_right)
    exact fun x hx => (bot_le : ⊥ ≤ adjoin k s) hx
  exact (equivOfEq h2).trdeg_eq
theorem relative_rank_eq_degree_pow {y : S.ι → Ω} (h : S.GeneralPosition_1 y) : (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y)).relfinrank (S.exists_bounded_conjugate_fields y) = S.d ^ S.n := by
  have h_mem_1067 : S.power_series_evaluation_condition y := h.ge
  have hm : trdeg_of_independent_coordinate_polynomials (⊥ : IntermediateField k Ω) (Set.range y) = S.n := by
    rw [trdeg_bot_eq]; exact (S.general_position_iff h_mem_1067).1 h
  have key := S.coefficient_bound_map ⊥ h_mem_1067 hm
  have hg : S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply y) := (S.general_position_transform_iff h_mem_1067).2 h
  have con_105 : S.coefficient_bound_of_algebraic_independence ⊥ (S.cont_diff_at_complex_linear_apply y) = S.coefficient_bound_of_algebraic_independence ⊥ y := S.coefficient_bound_eq_of_relations_eq (hg.trans h.symm)
  have hpos := S.coefficient_bound_pos ⊥ h_mem_1067
  simp only [bot_sup_eq] at key
  rw [con_105] at key
  exact Nat.eq_of_mul_eq_mul_right hpos key
theorem image_field_le_source (z : S.ι → Ω) : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply z) ≤ S.exists_bounded_conjugate_fields z := by
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨i, rfl⟩
  show aeval z (S.F i) ∈ adjoin k (Set.range z)
  have : aeval z (S.F i) ∈ Algebra.adjoin k (Set.range z) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨S.F i, rfl⟩
  exact algebra_adjoin_le_adjoin k _ this

theorem iterate_image_field_le (z : S.ι → Ω) (l : ℕ) : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] z) ≤ S.exists_bounded_conjugate_fields z := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.image_field_le_source _).trans ih

theorem evaluation_condition_iterate_2 {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) (l : ℕ) : S.power_series_evaluation_condition (S.cont_diff_at_complex_linear_apply^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact ih.cont_diff_at_complex_linear_apply

theorem trdeg_image_over_intermediate (Ψ : IntermediateField k Ω) {z : S.ι → Ω} (h : S.power_series_evaluation_condition z) :
    trdeg_of_independent_coordinate_polynomials Ψ (Set.range (S.cont_diff_at_complex_linear_apply z)) = trdeg_of_independent_coordinate_polynomials Ψ (Set.range z) := by
  set A := adjoin Ψ (Set.range (S.cont_diff_at_complex_linear_apply z)) with hA
  set B := adjoin Ψ (Set.range z) with hB
  have hAB : A ≤ B := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    have h1 := S.image_field_le_source z (subset_adjoin k _ ⟨i, rfl⟩)
    have h2 : S.exists_bounded_conjugate_fields z ≤ B.restrictScalars k :=
      adjoin_le_iff.mpr (fun x hx => subset_adjoin Ψ _ hx)
    exact h2 h1
  have hle : Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply z)) ≤ (A.restrictScalars k).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact subset_adjoin Ψ _ ⟨i, rfl⟩)
  let φ : Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply z)) →+* A :=
    { toFun := fun r => ⟨r.1, hle r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hint : ∀ x ∈ Set.range z, IsIntegral A x := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, hp, hpx⟩ := S.coordinate_algebraic_over_generated_algebra h i
    refine ⟨p.map φ, hp.map φ, ?_⟩
    have hφ : (algebraMap A Ω).comp φ = algebraMap (Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply z))) Ω :=
      RingHom.ext fun _ => rfl
    rw [Polynomial.eval₂_map, hφ]
    exact hpx
  let C := adjoin A (Set.range z)
  have hC : Algebra.IsAlgebraic A C := isAlgebraic_adjoin hint
  have hBC : B ≤ C.restrictScalars Ψ := adjoin_le_iff.mpr (fun x hx => subset_adjoin A _ hx)
  let B' := extendScalars hAB
  have halg : Algebra.IsAlgebraic A B' := by
    refine ⟨fun x => ?_⟩
    have hx : IsAlgebraic A (⟨x.1, hBC x.2⟩ : C) := Algebra.IsAlgebraic.isAlgebraic _
    have hx' : IsAlgebraic A (x.1 : Ω) :=
      (IntermediateField.isAlgebraic_iff (x := (⟨x.1, hBC x.2⟩ : C))).mp hx
    exact IntermediateField.isAlgebraic_iff.mpr hx'
  have : FaithfulSMul Ψ A :=
    (faithfulSMul_iff_algebraMap_injective Ψ A).mpr (algebraMap Ψ A).injective
  have : FaithfulSMul A B' :=
    (faithfulSMul_iff_algebraMap_injective A B').mpr (algebraMap A B').injective
  have h_le_3987 := trdeg_add_eq (A := B') Ψ A
  have h0 : Algebra.trdeg A B' = 0 := trdeg_eq_zero_iff.mpr halg
  rw [h0, add_zero] at h_le_3987
  let e : B' ≃ₐ[Ψ] B :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl,
      commutes' := fun _ => rfl }
  show Algebra.trdeg Ψ A = Algebra.trdeg Ψ B
  rw [h_le_3987]
  exact e.trdeg_eq

theorem trdeg_iterate_over_intermediate (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) (l : ℕ) :
    trdeg_of_independent_coordinate_polynomials Ψ (Set.range (S.cont_diff_at_complex_linear_apply^[l] y)) = trdeg_of_independent_coordinate_polynomials Ψ (Set.range y) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', S.trdeg_image_over_intermediate Ψ (S.evaluation_condition_iterate_2 h l), ih]


theorem iterate_degree_eq_pow (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) {m : ℕ} (hm : trdeg_of_independent_coordinate_polynomials Ψ (Set.range y) = m) (l : ℕ) :
    (Ψ ⊔ S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y)).relfinrank (Ψ ⊔ S.exists_bounded_conjugate_fields y) * S.coefficient_bound_of_algebraic_independence Ψ (S.cont_diff_at_complex_linear_apply^[l] y) = S.d ^ (l * m) * S.coefficient_bound_of_algebraic_independence Ψ y := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h_mem_1067 := S.evaluation_condition_iterate_2 h l
    have key := S.coefficient_bound_map Ψ h_mem_1067 ((S.trdeg_iterate_over_intermediate Ψ h l).trans hm)
    have diagonal_exponent_le_add_one : Ψ ⊔ S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply (S.cont_diff_at_complex_linear_apply^[l] y)) ≤ Ψ ⊔ S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y) :=
      sup_le_sup_left (S.image_field_le_source _) Ψ
    have term_le_of_neg_translate : Ψ ⊔ S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y) ≤ Ψ ⊔ S.exists_bounded_conjugate_fields y :=
      sup_le_sup_left (S.iterate_image_field_le y l) Ψ
    rw [Function.iterate_succ_apply', ← relfinrank_mul_relfinrank diagonal_exponent_le_add_one term_le_of_neg_translate]
    calc _ = ((Ψ ⊔ S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply (S.cont_diff_at_complex_linear_apply^[l] y))).relfinrank (Ψ ⊔ S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y)) *
          S.coefficient_bound_of_algebraic_independence Ψ (S.cont_diff_at_complex_linear_apply (S.cont_diff_at_complex_linear_apply^[l] y))) * (Ψ ⊔ S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y)).relfinrank (Ψ ⊔ S.exists_bounded_conjugate_fields y) := by
          ring
      _ = S.d ^ m * ((Ψ ⊔ S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y)).relfinrank (Ψ ⊔ S.exists_bounded_conjugate_fields y) *
          S.coefficient_bound_of_algebraic_independence Ψ (S.cont_diff_at_complex_linear_apply^[l] y)) := by rw [key]; ring
      _ = _ := by rw [ih]; ring
theorem evaluation_condition_of_general_position {w : S.ι → Ω} (h : S.GeneralPosition_1 w) : S.power_series_evaluation_condition w := by
  have h' : eval_eq_zero_of_mapped_theta_vanishing k w = S.I := h
  show S.I ≤ eval_eq_zero_of_mapped_theta_vanishing k w
  rw [h']

theorem general_position_iterate_1 (l : ℕ) {y : S.ι → Ω} (h : S.GeneralPosition_1 y) : S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.general_position_transform_iff (S.evaluation_condition_of_general_position ih)).mpr ih

theorem coordinate_field_map_le (w : S.ι → Ω) : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply w) ≤ S.exists_bounded_conjugate_fields w := by
  unfold BigradedVariableIdeal.exists_bounded_conjugate_fields
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨j, rfl⟩
  have hj : S.cont_diff_at_complex_linear_apply w j ∈ Algebra.adjoin k (Set.range w) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨S.F j, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin k _ hj

theorem iterate_field_le_of_point (l : ℕ) (w : S.ι → Ω) : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] w) ≤ S.exists_bounded_conjugate_fields w := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.coordinate_field_map_le _).trans ih

theorem relfinrank_iterate_eq_pow (l : ℕ) {y : S.ι → Ω} (h : S.GeneralPosition_1 y) :
    (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y)).relfinrank (S.exists_bounded_conjugate_fields y) = S.d ^ (l * S.n) := by
  induction l with
  | zero => simp [IntermediateField.relfinrank_self]
  | succ l ih =>
    rw [Function.iterate_succ_apply', ← IntermediateField.relfinrank_mul_relfinrank
      (S.coordinate_field_map_le _) (S.iterate_field_le_of_point l y), ih,
      S.relative_rank_eq_degree_pow (S.general_position_iterate_1 l h)]
    ring

theorem coordinate_mem_of_iterate_adjoin (l : ℕ) (y : S.ι → Ω) (h : S.power_series_evaluation_condition y) (O : ValuationSubring Ω)
    (hO : ∀ a ∈ Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply^[l] y)), a ∈ O) (i : S.ι) : y i ∈ O := by
  induction l generalizing y i with
  | zero => exact hO _ (Algebra.subset_adjoin ⟨i, rfl⟩)
  | succ l ih =>
    have h1 : ∀ j, S.cont_diff_at_complex_linear_apply y j ∈ O := fun j => ih (S.cont_diff_at_complex_linear_apply y) h.cont_diff_at_complex_linear_apply hO j
    have h2 : ∀ a ∈ Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply y)), a ∈ O := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact h1 j
      | algebraMap c =>
        exact hO _ (Subalgebra.algebraMap_mem _ c)
      | add x x' _ _ hx hx' => exact O.add_mem _ _ hx hx'
      | mul x x' _ _ hx hx' => exact O.mul_mem _ _ hx hx'
    exact (D.is_integral_iff_polynomial_expansion _ _).mp (S.coordinate_algebraic_over_generated_algebra h i) O h2

theorem coordinate_integral_over_iterate (l : ℕ) {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) (i : S.ι) :
    IsIntegral (Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply^[l] y))) (y i) :=
  (D.is_integral_iff_polynomial_expansion _ _).mpr fun O hO => S.coordinate_mem_of_iterate_adjoin l y h O hO i

theorem integrally_closed_of_general_position_1 {w : S.ι → Ω} (h : S.GeneralPosition_1 w) :
    IsIntegrallyClosed (Algebra.adjoin k (Set.range w)) := by
  have h' : eval_eq_zero_of_mapped_theta_vanishing k w = S.I := h
  have hk : S.I = RingHom.ker (aeval w : S.R →ₐ[k] Ω).rangeRestrict := by
    rw [AlgHom.ker_rangeRestrict]
    exact h'.symm
  let e1 : (S.R ⧸ S.I) ≃ₐ[k] (aeval w : S.R →ₐ[k] Ω).range :=
    (Ideal.quotientEquivAlgOfEq k hk).trans
      (Ideal.quotientKerAlgEquivOfSurjective (aeval w : S.R →ₐ[k] Ω).rangeRestrict_surjective)
  let e2 : Algebra.adjoin k (Set.range w) ≃ₐ[k] (aeval w : S.R →ₐ[k] Ω).range :=
    Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval k w)
  have := S.normal
  exact IsIntegrallyClosed.of_equiv (e1.trans e2.symm).toRingEquiv

theorem integral_adjoin_transfer_1 (l : ℕ) (z : S.ι → Ω) : {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[l] y = z}.ncard ≤ S.d ^ (l * S.n) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp only [Function.iterate_zero, id_eq, zero_mul, pow_zero]
    calc _ ≤ ({z} : Set (S.ι → Ω)).ncard :=
          Set.ncard_le_ncard (fun y hy => hy.2) (Set.finite_singleton z)
      _ = 1 := Set.ncard_singleton z
  obtain ⟨G, hG, -⟩ := S.exists_iterated_polynomial_lift l hl
  obtain ⟨Ω₀, _, _, y₀, hy₀, -⟩ := S.exists_witt_coefficients_of_support_bound
  have hu : (fun a => aeval y₀ (G a)) = S.cont_diff_at_complex_linear_apply^[l] y₀ := hG Ω₀ y₀
  have hn : IsIntegrallyClosed (Algebra.adjoin k (Set.range fun a => aeval y₀ (G a))) := by
    rw [hu]
    exact S.integrally_closed_of_general_position_1 (S.general_position_iterate_1 l hy₀)
  have hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y₀ (G a))) (y₀ i) := by
    rw [hu]
    exact S.coordinate_integral_over_iterate l (S.evaluation_condition_of_general_position hy₀)
  have key := D.integral_adjoin_transfer_1 y₀ G hn hi Ω z
  have h_loc_4613 : {y' : S.ι → Ω | eval_eq_zero_of_mapped_theta_vanishing k y₀ ≤ eval_eq_zero_of_mapped_theta_vanishing k y' ∧ ∀ a, aeval y' (G a) = z a} =
      {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[l] y = z} := by
    ext y'
    have h0 : eval_eq_zero_of_mapped_theta_vanishing k y₀ = S.I := hy₀
    simp only [Set.mem_ofPred_eq]
    rw [h0, ← hG Ω y', funext_iff]
    exact Iff.rfl
  have hr : (adjoin k (Set.range (S.cont_diff_at_complex_linear_apply^[l] y₀))).relfinrank (adjoin k (Set.range y₀)) =
      S.d ^ (l * S.n) := S.relfinrank_iterate_eq_pow l hy₀
  rw [h_loc_4613, hu, hr] at key
  have hfin := Set.finite_of_encard_le_coe key
  rw [← hfin.cast_ncard_eq] at key
  exact_mod_cast key
theorem exists_iterate_polynomial_family (u : ℕ) : ∃ G : S.ι → S.R, ∀ (K : Type) [Field K] [Algebra k K]
    (y : S.ι → K) (i : S.ι), aeval y (G i) = S.cont_diff_at_complex_linear_apply^[u] y i := by
  induction u with
  | zero => exact ⟨X, fun K _ _ y i => by simp⟩
  | succ u ih =>
    obtain ⟨G, hG⟩ := ih
    refine ⟨fun i => bind₁ G (S.F i), fun K _ _ y i => ?_⟩
    rw [Function.iterate_succ_apply', aeval_bind₁]
    have h_loc_24996 : (fun j => aeval y (G j)) = S.cont_diff_at_complex_linear_apply^[u] y := funext (hG K y)
    rw [h_loc_24996]
    rfl

theorem point_condition_iterate {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) (l : ℕ) : S.power_series_evaluation_condition (S.cont_diff_at_complex_linear_apply^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact ih.cont_diff_at_complex_linear_apply

theorem field_image_le (z : S.ι → Ω) : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply z) ≤ S.exists_bounded_conjugate_fields z := by
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨i, rfl⟩
  show aeval z (S.F i) ∈ adjoin k (Set.range z)
  have : aeval z (S.F i) ∈ Algebra.adjoin k (Set.range z) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨S.F i, rfl⟩
  exact algebra_adjoin_le_adjoin k _ this

theorem field_iterate_le (z : S.ι → Ω) (l : ℕ) : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] z) ≤ S.exists_bounded_conjugate_fields z := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.field_image_le _).trans ih

theorem max_sup_valuation_iterate {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) (O : ValuationSubring Ω) (hO : Over k O)
    (u : ℕ) : max 1 (sup_coordinate_valuation O fun i => S.cont_diff_at_complex_linear_apply^[u] y (.inl i)) =
      max 1 (sup_coordinate_valuation O fun i => y (.inl i)) ^ (S.d ^ u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Function.iterate_succ_apply']
    have key := S.pole Ω (S.cont_diff_at_complex_linear_apply^[u] y) O hO (S.point_condition_iterate h u)
    have h_loc_24996 : (fun i => S.cont_diff_at_complex_linear_apply (S.cont_diff_at_complex_linear_apply^[u] y) (.inl i)) =
        fun i => aeval (S.cont_diff_at_complex_linear_apply^[u] y) (S.F (.inl i)) := rfl
    rw [h_loc_24996, key, ih, ← pow_mul, pow_succ]

theorem valuation_span_le_2 (t : Fin S.n → Ω) (O : ValuationSubring Ω) (hO : Over k O) {x : Ω}
    (hx : x ∈ Submodule.span k (Set.range t)) : O.valuation x ≤ max 1 (sup_coordinate_valuation O t) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i))
  | zero => simp
  | add x z _ _ hx hz => exact (Valuation.map_add _ _ _).trans (max_le hx hz)
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    have hc : O.valuation (algebraMap k Ω c) ≤ 1 := by
      rw [O.valuation_le_one_iff]; exact hO c
    exact (mul_le_of_le_one_left' hc).trans hx

theorem over_bot_of_over (O : ValuationSubring Ω) (hO : Over k O) :
    Over (⊥ : IntermediateField k Ω) O := by
  intro c
  obtain ⟨c', hc'⟩ := IntermediateField.mem_bot.mp c.2
  show (c : Ω) ∈ O
  rw [← hc']
  exact hO c'

theorem over_of_over_bot (O : ValuationSubring Ω)
    (hO : Over (⊥ : IntermediateField k Ω) O) : Over k O := fun c =>
  hO ⟨algebraMap k Ω c, IntermediateField.algebraMap_mem _ c⟩

theorem coordinate_mem_of_valuation_identity (y : S.ι → Ω) (O : ValuationSubring Ω) {α : Type} [Fintype α]
    (a : α → Ω) (ha : ∀ i, a i ∈ O) {e : ℕ} (he : 0 < e)
    (hrel : max 1 (sup_coordinate_valuation O a) = max 1 (sup_coordinate_valuation O fun i => y (.inl i)) ^ e) (j : Fin S.n) :
    y (.inl j) ∈ O := by
  have h1 : sup_coordinate_valuation O a ≤ 1 := Finset.sup_le fun i _ => (O.valuation_le_one_iff _).mpr (ha i)
  rw [max_eq_left h1] at hrel
  have h3 : max 1 (sup_coordinate_valuation O fun i => y (.inl i)) ≤ 1 := by
    by_contra hc
    push Not at hc
    have h4 := one_lt_pow' hc he.ne'
    rw [← hrel] at h4
    exact lt_irrefl _ h4
  rw [← O.valuation_le_one_iff]
  exact (Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ j)).trans
    ((le_max_right _ _).trans h3)

theorem coordinate_integral_over_projection {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) (i : S.ι) :
    IsIntegral (Algebra.adjoin k (Set.range fun j => y (.inl j))) (y i) := by
  set E₀ := Algebra.adjoin k (Set.range fun j => y (.inl j))
  have hmem : ∀ j, y (.inl j) ∈ E₀ := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  rcases i with i | j
  · exact isIntegral_algebraMap (R := E₀) (A := Ω) (x := ⟨_, hmem i⟩)
  · obtain ⟨χ, hχ, hI⟩ := S.integral j
    have h1 := RingHom.mem_ker.mp (h hI)
    let φ : MvPolynomial (Fin S.n) k →+* E₀ := eval₂Hom (algebraMap k E₀) fun j => ⟨_, hmem j⟩
    refine ⟨χ.map φ, hχ.map φ, ?_⟩
    have hφ : (algebraMap E₀ Ω).comp φ =
        (aeval y).toRingHom.comp (rename Sum.inl : _ →ₐ[k] S.R).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
      · simp only [φ, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, rename_C, aeval_C]
        rfl
      · simp [φ]
    have hy : y (.inr j) = (aeval y : S.R →ₐ[k] Ω).toRingHom (X (.inr j)) := by simp
    rw [Polynomial.eval₂_map, hφ, hy, ← Polynomial.hom_eval₂]
    exact h1

theorem integral_coordinates_of_valuation_test {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) {α : Type} (a : α → Ω)
    (ha : ∀ O : ValuationSubring Ω, Over k O → (∀ i, a i ∈ O) → ∀ j, y (.inl j) ∈ O) (i : S.ι) :
    IsIntegral (Algebra.adjoin k (Set.range a)) (y i) := by
  rw [ValuedFieldExtensions_6.D.is_integral_iff_polynomial_expansion]
  intro O hA
  have hO : Over k O := fun c => hA _ (Subalgebra.algebraMap_mem _ c)
  have hinl := ha O hO (fun i => hA _ (Algebra.subset_adjoin ⟨i, rfl⟩))
  have hE : ∀ x ∈ Algebra.adjoin k (Set.range fun j => y (.inl j)), x ∈ O := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hinl j
    | algebraMap c => exact hO c
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  exact (ValuedFieldExtensions_6.D.is_integral_iff_polynomial_expansion _ (y i)).mp (S.coordinate_integral_over_projection h i) O hE

omit [IsAlgClosed k] in
theorem height_bot_eq_base (s : Set Ω) : trdeg_of_independent_coordinate_polynomials (⊥ : IntermediateField k Ω) s = trdeg_of_independent_coordinate_polynomials k s := by
  unfold trdeg_of_independent_coordinate_polynomials
  have h0 : Algebra.trdeg k (⊥ : IntermediateField k Ω) = 0 := trdeg_eq_zero_iff.mpr inferInstance
  have : FaithfulSMul k (⊥ : IntermediateField k Ω) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap k (⊥ : IntermediateField k Ω)).injective
  have : FaithfulSMul (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s)).injective
  have h1 := trdeg_add_eq k (⊥ : IntermediateField k Ω) (A := adjoin (⊥ : IntermediateField k Ω) s)
  rw [h0, zero_add] at h1
  rw [h1]
  have h2 : (adjoin (⊥ : IntermediateField k Ω) s).restrictScalars k = adjoin k s := by
    rw [restrictScalars_adjoin_eq_sup, bot_sup_eq]
  rw [← h2]
  rfl

omit [IsAlgClosed k] in
theorem height_range_eq_of_integral (Ψ : IntermediateField k Ω) {α β : Type} (a : α → Ω) (b : β → Ω)
    (hab : ∀ i, a i ∈ adjoin Ψ (Set.range b))
    (hint : ∀ j, IsIntegral (Algebra.adjoin k (Set.range a)) (b j)) :
    trdeg_of_independent_coordinate_polynomials Ψ (Set.range a) = trdeg_of_independent_coordinate_polynomials Ψ (Set.range b) := by
  set A := adjoin Ψ (Set.range a) with hA
  set B := adjoin Ψ (Set.range b) with hB
  have hAB : A ≤ B := adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hab i)
  have hle : Algebra.adjoin k (Set.range a) ≤ (A.restrictScalars k).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact subset_adjoin Ψ _ ⟨i, rfl⟩)
  let φ : Algebra.adjoin k (Set.range a) →+* A :=
    { toFun := fun r => ⟨r.1, hle r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hint' : ∀ x ∈ Set.range b, IsIntegral A x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨p, hp, hpx⟩ := hint j
    refine ⟨p.map φ, hp.map φ, ?_⟩
    have hφ : (algebraMap A Ω).comp φ = algebraMap (Algebra.adjoin k (Set.range a)) Ω :=
      RingHom.ext fun _ => rfl
    rw [Polynomial.eval₂_map, hφ]
    exact hpx
  let C := adjoin A (Set.range b)
  have hC : Algebra.IsAlgebraic A C := isAlgebraic_adjoin hint'
  have hBC : B ≤ C.restrictScalars Ψ := adjoin_le_iff.mpr (fun x hx => subset_adjoin A _ hx)
  let B' := extendScalars hAB
  have halg : Algebra.IsAlgebraic A B' := by
    refine ⟨fun x => ?_⟩
    have hx : IsAlgebraic A (⟨x.1, hBC x.2⟩ : C) := Algebra.IsAlgebraic.isAlgebraic _
    have hx' : IsAlgebraic A (x.1 : Ω) :=
      (IntermediateField.isAlgebraic_iff (x := (⟨x.1, hBC x.2⟩ : C))).mp hx
    exact IntermediateField.isAlgebraic_iff.mpr hx'
  have : FaithfulSMul Ψ A :=
    (faithfulSMul_iff_algebraMap_injective Ψ A).mpr (algebraMap Ψ A).injective
  have : FaithfulSMul A B' :=
    (faithfulSMul_iff_algebraMap_injective A B').mpr (algebraMap A B').injective
  have h_le_3987 := trdeg_add_eq (A := B') Ψ A
  have h0 : Algebra.trdeg A B' = 0 := trdeg_eq_zero_iff.mpr halg
  rw [h0, add_zero] at h_le_3987
  let e : B' ≃ₐ[Ψ] B :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl,
      commutes' := fun _ => rfl }
  show Algebra.trdeg Ψ A = Algebra.trdeg Ψ B
  rw [h_le_3987]
  exact e.trdeg_eq

omit [IsAlgClosed k] in
theorem algebraic_independent_of_full_trdeg {m : ℕ} (w : Fin m → Ω) (hw : trdeg_of_independent_coordinate_polynomials k (Set.range w) = m) :
    AlgebraicIndependent k w := by
  set F := adjoin k (Set.range w)
  let x : Fin m → F := fun a => ⟨w a, subset_adjoin k _ ⟨a, rfl⟩⟩
  have htop : ∀ e : F, e ∈ adjoin k (Set.range x) := by
    intro e
    have hm : (e : Ω) ∈ (adjoin k (Set.range x)).map F.val := by
      rw [adjoin_map, ← Set.range_comp]
      exact e.2
    obtain ⟨e', lie_bracket_eq_zero_of_ne, hee'⟩ := hm
    have : e' = e := Subtype.val_injective hee'
    exact this ▸ lie_bracket_eq_zero_of_ne
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact ⟨fun e => isAlgebraic_algebraMap (⟨e, htop e⟩ : adjoin k (Set.range x))⟩
  have : FaithfulSMul k F :=
    (faithfulSMul_iff_algebraMap_injective k F).mpr (algebraMap k F).injective
  have hle : Cardinal.mk (Fin m) ≤ Algebra.trdeg k F := by
    rw [Cardinal.mk_fin]
    exact (show Algebra.trdeg k F = m from hw).ge
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x hle
  exact hb.1.map' (f := F.val) Subtype.val_injective

theorem iterated_fiber_card_bound {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) {m : ℕ} (hm : Algebra.trdeg k (S.R ⧸ D) = m) :
    ∃ C : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (u : ℕ) (z : S.ι → Ω),
      {y | D ≤ eval_eq_zero_of_mapped_theta_vanishing k y ∧ S.cont_diff_at_complex_linear_apply^[u] y = z}.ncard ≤ C * S.d ^ (u * m) := by
  classical
  obtain ⟨K, _, _, _, y₀, hy₀⟩ := ValuedFieldExtensions_6.D.exi_109 h
  have h_mem_1067 : S.power_series_evaluation_condition y₀ := by unfold power_series_evaluation_condition; rw [hy₀]; exact h'
  refine ⟨S.coefficient_bound_of_algebraic_independence ⊥ y₀, fun Ω' _ _ u z => ?_⟩
  have hm0 : trdeg_of_independent_coordinate_polynomials (⊥ : IntermediateField k K) (Set.range y₀) = m := by
    rw [height_bot_eq_base, ValuedFieldExtensions_6.D.symplectic_transform_formula, hy₀, hm]
  have hd : 0 < S.d ^ u := pow_pos (by have := S.two_le; omega) u
  have h_mem_2210 : ∀ x ∈ S.exists_bounded_conjugate_fields y₀, x ∈ adjoin (⊥ : IntermediateField k K) (Set.range y₀) := by
    intro x hx
    have hle : S.exists_bounded_conjugate_fields y₀ ≤ (adjoin (⊥ : IntermediateField k K) (Set.range y₀)).restrictScalars k :=
      adjoin_le_iff.mpr (fun x hx => subset_adjoin (⊥ : IntermediateField k K) _ hx)
    exact hle hx
  set t : Fin S.n → K := fun i => S.cont_diff_at_complex_linear_apply^[u] y₀ (.inl i) with ht
  have h_loc_8941 : ∀ i, t i ∈ S.exists_bounded_conjugate_fields y₀ := fun i =>
    S.field_iterate_le y₀ u (subset_adjoin k _ ⟨.inl i, rfl⟩)
  have h_loc_23654 : ∀ O : ValuationSubring K, Over k O →
      max 1 (sup_coordinate_valuation O t) = max 1 (sup_coordinate_valuation O fun i => y₀ (.inl i)) ^ (S.d ^ u) :=
    fun O hO => S.max_sup_valuation_iterate h_mem_1067 O hO u
  have h_loc_5470 : ∀ j, IsIntegral (Algebra.adjoin k (Set.range t)) (y₀ j) :=
    S.integral_coordinates_of_valuation_test h_mem_1067 t
      (fun O hO h_loc_12522 => S.coordinate_mem_of_valuation_identity y₀ O t h_loc_12522 hd (h_loc_23654 O hO))
  have trace_bound_of_entry_bounds : trdeg_of_independent_coordinate_polynomials (⊥ : IntermediateField k K) (Set.range t) = m :=
    (height_range_eq_of_integral ⊥ t y₀ (fun i => h_mem_2210 _ (h_loc_8941 i)) h_loc_5470).trans hm0
  obtain ⟨w, h_loc_22753, hwv⟩ := ValuedFieldExtensions_6.D.exists_span_family_controlling_valuations (⊥ : IntermediateField k K) t trace_bound_of_entry_bounds
  have h_mem_1069 : ∀ a, w a ∈ S.exists_bounded_conjugate_fields y₀ := fun a =>
    (Submodule.span_le (p := (S.exists_bounded_conjugate_fields y₀).toSubalgebra.toSubmodule)).mpr
      (by rintro _ ⟨i, rfl⟩; exact h_loc_8941 i) (h_loc_22753 a)
  have hrel : ∀ O : ValuationSubring K, Over k O →
      max 1 (sup_coordinate_valuation O w) = max 1 (sup_coordinate_valuation O fun i => y₀ (.inl i)) ^ (S.d ^ u) := by
    intro O hO
    rw [← h_loc_23654 O hO]
    apply le_antisymm
    · exact max_le le_sup_left
        (Finset.sup_le fun a _ => S.valuation_span_le_2 t O hO (h_loc_22753 a))
    · exact max_le le_sup_left (hwv O (over_bot_of_over O hO))
  have h_loc_14257 : ∀ j, IsIntegral (Algebra.adjoin k (Set.range w)) (y₀ j) :=
    S.integral_coordinates_of_valuation_test h_mem_1067 w
      (fun O hO h_loc_12522 => S.coordinate_mem_of_valuation_identity y₀ O w h_loc_12522 hd (hrel O hO))
  have h_loc_3660 : trdeg_of_independent_coordinate_polynomials k (Set.range w) = m := by
    rw [← height_bot_eq_base]
    exact (height_range_eq_of_integral ⊥ w y₀ (fun a => h_mem_2210 _ (h_mem_1069 a)) h_loc_14257).trans hm0
  have hind := algebraic_independent_of_full_trdeg w h_loc_3660
  obtain ⟨-, exists_weighted_homogeneous_monic_relation⟩ := S.valuation_control_of_series_evaluation ⊥ h_mem_1067 hm0 w h_mem_1069 (S.d ^ u) hd
    (fun O hO => hrel O (over_of_over_bot O hO))
  rw [bot_sup_eq, bot_sup_eq] at exists_weighted_homogeneous_monic_relation
  obtain ⟨G, hG⟩ := S.exists_iterate_polynomial_family u
  choose c hc using fun a => (Submodule.mem_span_range_iff_exists_fun k).mp (h_loc_22753 a)
  let P : Fin m → S.R := fun a => ∑ i, c a i • G (.inl i)
  have hP : ∀ (K' : Type) [Field K'] [Algebra k K'] (y : S.ι → K') (a : Fin m),
      aeval y (P a) = ∑ i, c a i • S.cont_diff_at_complex_linear_apply^[u] y (.inl i) := by
    intro K' _ _ y a
    simp [P, map_sum, map_smul, hG]
  have h_loc_2631 : (fun a => aeval y₀ (P a)) = w := funext fun a => by rw [hP]; exact hc a
  have hn : IsIntegrallyClosed (Algebra.adjoin k (Set.range fun a => aeval y₀ (P a))) := by
    rw [h_loc_2631]
    exact IsIntegrallyClosed.of_equiv hind.aevalEquiv.toRingEquiv
  have hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y₀ (P a))) (y₀ i) := by
    rw [h_loc_2631]; exact h_loc_14257
  have hcard := ValuedFieldExtensions_6.D.integral_adjoin_transfer_1 y₀ P hn hi Ω' (fun a => ∑ i, c a i • z (.inl i))
  rw [h_loc_2631] at hcard
  have hsub : {y | D ≤ eval_eq_zero_of_mapped_theta_vanishing k y ∧ S.cont_diff_at_complex_linear_apply^[u] y = z} ⊆
      {y' : S.ι → Ω' | eval_eq_zero_of_mapped_theta_vanishing k y₀ ≤ eval_eq_zero_of_mapped_theta_vanishing k y' ∧ ∀ a, aeval y' (P a) = ∑ i, c a i • z (.inl i)} := by
    rintro y ⟨hy1, hy2⟩
    refine ⟨by rw [hy₀]; exact hy1, fun a => ?_⟩
    rw [hP, hy2]
  have hfin := (Set.encard_le_encard hsub).trans hcard
  have com_102 : (adjoin k (Set.range w)).relfinrank (adjoin k (Set.range y₀)) =
      S.coefficient_bound_of_algebraic_independence ⊥ y₀ * S.d ^ (u * m) := by
    rw [show adjoin k (Set.range y₀) = S.exists_bounded_conjugate_fields y₀ from rfl, exists_weighted_homogeneous_monic_relation, pow_mul]
    ring
  rw [com_102] at hfin
  rw [Set.ncard_def]
  exact ENat.toNat_le_of_le_natCast hfin
def complex_polynomial_ideal_degree_condition (g : S.R) (H : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (O : ValuationSubring Ω),
  Over k O → S.power_series_evaluation_condition y → O.valuation (aeval y g) ≤ max 1 (sup_coordinate_valuation O fun i => y (.inl i)) ^ H
theorem valuation_root_le_of_coeff_bounds {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (p : Polynomial K) (hp : p.Monic) {x : K} (hx : p.eval x = 0) {C : Γ}
    (hC : 1 ≤ C) (h : ∀ i < p.natDegree, v (p.coeff i) ≤ C ^ (p.natDegree - i)) : v x ≤ C := by
  by_contra hlt
  rw [not_le] at hlt
  have hx0 : v x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hC.trans hlt.le))
  have hsum : v (∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i) < v (x ^ p.natDegree) := by
    apply Valuation.map_sum_lt _ (by rw [map_pow]; exact pow_ne_zero _ hx0)
    intro i hi
    have hi' : i < p.natDegree := Finset.mem_range.mp hi
    have hpos : p.natDegree - i ≠ 0 := by omega
    rw [map_mul, map_pow, map_pow]
    calc v (p.coeff i) * v x ^ i ≤ C ^ (p.natDegree - i) * v x ^ i :=
          mul_le_mul' (h i hi') le_rfl
      _ < v x ^ (p.natDegree - i) * v x ^ i :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt zero_le hpos)
            (pow_pos (zero_lt_iff.mpr hx0) _)
      _ = v x ^ p.natDegree := by rw [← pow_add]; congr 1; omega
  have heq : p.eval x = x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul,
      add_comm]
  have := Valuation.map_add_eq_of_lt_left v hsum
  rw [← heq, hx, map_zero, map_pow] at this
  exact pow_ne_zero _ hx0 this.symm

theorem valuation_aeval_le_pow_total_degree_2 {L σ : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (w : σ → L) {B : O.ValueGroup} (hB : 1 ≤ B) (hw : ∀ s, O.valuation (w s) ≤ B)
    (P : MvPolynomial σ k) : O.valuation (aeval w P) ≤ B ^ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  apply Valuation.map_sum_le
  intro d hd
  rw [map_mul, map_prod]
  calc O.valuation (algebraMap k L (P.coeff d)) * ∏ i ∈ d.support, O.valuation (w i ^ d i)
        ≤ 1 * ∏ i ∈ d.support, B ^ d i := by
          apply mul_le_mul' ((O.valuation_le_one_iff _).mpr (hO _))
          apply Finset.prod_le_prod'
          intro i _
          rw [map_pow]
          exact pow_le_pow_left' (hw i) _
    _ = B ^ (d.sum fun _ e => e) := by rw [one_mul, Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ B ^ P.totalDegree := pow_le_pow_right' hB (le_totalDegree hd)

theorem exists_ideal_degree_witness (g : S.R) : ∃ H, S.complex_polynomial_ideal_degree_condition g H := by
  choose χ h_monic_49 hχ using S.integral
  let T : Fin S.M → ℕ := fun j =>
    (Finset.range ((χ j).natDegree + 1)).sup fun i => ((χ j).coeff i).totalDegree
  refine ⟨(1 + ∑ j, T j) * g.totalDegree, ?_⟩
  intro Ω _ _ y O hO hy
  have hB : (1 : O.ValueGroup) ≤ max 1 (sup_coordinate_valuation O fun i => y (.inl i)) := le_max_left _ _
  set B := max 1 (sup_coordinate_valuation O fun i => y (.inl i)) with h_arg_4920
  have hl : ∀ i, O.valuation (y (.inl i)) ≤ B := fun i =>
    le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ i))
  have hr : ∀ j, O.valuation (y (.inr j)) ≤ B ^ T j := by
    intro j
    have hm := (h_monic_49 j).map (aeval fun i => y (.inl i) : MvPolynomial (Fin S.n) k →ₐ[k] Ω).toRingHom
    apply valuation_root_le_of_coeff_bounds O.valuation _ hm _ (one_le_pow₀ hB)
    · intro i hi
      rw [(h_monic_49 j).natDegree_map] at hi ⊢
      rw [Polynomial.coeff_map]
      have hT : ((χ j).coeff i).totalDegree ≤ T j :=
        Finset.le_sup (f := fun i => ((χ j).coeff i).totalDegree) (Finset.mem_range.mpr (by omega))
      calc _ ≤ B ^ ((χ j).coeff i).totalDegree :=
            valuation_aeval_le_pow_total_degree_2 O hO _ hB (fun i => hl i) _
        _ ≤ B ^ T j := pow_le_pow_right' hB hT
        _ = (B ^ T j) ^ 1 := (pow_one _).symm
        _ ≤ (B ^ T j) ^ ((χ j).natDegree - i) :=
            pow_le_pow_right' (one_le_pow₀ hB) (by omega)
    · have h0 := hy (hχ j)
      rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker] at h0
      have h1 : (aeval y : S.R →ₐ[k] Ω).toRingHom
          (Polynomial.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j)) (χ j)) = 0 := h0
      rw [Polynomial.hom_eval₂] at h1
      rw [Polynomial.eval_map]
      convert h1 using 2
      all_goals first | (ext <;> simp) | simp
  have szp_100 : ∀ s, O.valuation (y s) ≤ B ^ (1 + ∑ j, T j) := by
    rintro (i | j)
    · exact (hl i).trans (by
        simpa using pow_le_pow_right' hB (Nat.le_add_right 1 (∑ j, T j)))
    · refine (hr j).trans (pow_le_pow_right' hB ?_)
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Nat.le_add_left _ _)
  calc O.valuation (aeval y g) ≤ (B ^ (1 + ∑ j, T j)) ^ g.totalDegree :=
        valuation_aeval_le_pow_total_degree_2 O hO y (one_le_pow₀ hB) szp_100 g
    _ = B ^ ((1 + ∑ j, T j) * g.totalDegree) := (pow_mul _ _ _).symm
theorem finrank_span_aeval_le (hS : S.SublatticeShiftAndTailConditions) (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.GeneralPosition_1 y) {m : ℕ} (hm : trdeg_of_independent_coordinate_polynomials Ψ (Set.range y) = m) : ∃ C : ℕ,
    ∀ H, Module.rank Ψ (Submodule.span Ψ {a | ∃ g, S.complex_polynomial_ideal_degree_condition g H ∧ a = aeval y g}) ≤ (C * (H + 1) ^ m : ℕ) :=
  by exact D.finrank_span_aeval_le S hS S.exists_ideal_degree_witness Ψ h hm

theorem interpolant_prime_and_trdeg {D : Ideal S.R} (hD : S.is_metric_interpolant D) : D.IsPrime ∧ S.I ≤ D ∧ 0 < S.n ∧
    Algebra.trdeg k (S.R ⧸ D) = ((S.n - 1 : ℕ) : Cardinal) := by
  obtain ⟨h1, h2, h⟩ := hD
  have hlt : Algebra.trdeg k (S.R ⧸ D) < Cardinal.aleph0 :=
    lt_of_le_of_lt le_self_add (by rw [h]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.1 hlt
  rw [ha] at h ⊢
  have e : a + 1 = S.n := by exact_mod_cast h
  refine ⟨h1, h2, by omega, ?_⟩
  congr 1
  omega
theorem fiber_zero_count_bound {g : S.R} (hg : g ∉ S.I) : ∃ C : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (u : ℕ) (z : S.ι → Ω),
    {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[u] y = z ∧ aeval y g = 0}.ncard * S.d ^ u ≤ C * S.d ^ (u * S.n) := by
  classical
  have hT := S.finite_interpolants_containing_element hg
  have hex : ∀ D ∈ {D | S.is_metric_interpolant D ∧ g ∈ D}, ∃ C : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
      (u : ℕ) (z : S.ι → Ω),
        {y | D ≤ eval_eq_zero_of_mapped_theta_vanishing k y ∧ S.cont_diff_at_complex_linear_apply^[u] y = z}.ncard ≤ C * S.d ^ (u * (S.n - 1)) :=
    fun D hD => S.iterated_fiber_card_bound (S.interpolant_prime_and_trdeg hD.1).1
      (S.interpolant_prime_and_trdeg hD.1).2.1 (S.interpolant_prime_and_trdeg hD.1).2.2.2
  choose! C hC using hex
  refine ⟨∑ D ∈ hT.toFinset, C D, fun Ω _ _ u z => ?_⟩
  have key : ∀ y : S.ι → Ω, S.power_series_evaluation_condition y → aeval y g = 0 →
      ∃ D, S.is_metric_interpolant D ∧ g ∈ D ∧ D ≤ eval_eq_zero_of_mapped_theta_vanishing k y := by
    intro y hy hy0
    have hP : (eval_eq_zero_of_mapped_theta_vanishing k y).IsPrime := RingHom.ker_isPrime (aeval y : S.R →ₐ[k] Ω)
    have hgy : g ∈ eval_eq_zero_of_mapped_theta_vanishing k y := RingHom.mem_ker.2 hy0
    exact S.exists_factor_of_residue_zero hP hy hg hgy
  rcases Nat.eq_zero_or_pos S.n with hn | hn
  · have h0 : {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[u] y = z ∧ aeval y g = 0} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hy, -, hy0⟩
      obtain ⟨D, hD, -, -⟩ := key y hy hy0
      have := (S.interpolant_prime_and_trdeg hD).2.2.1
      omega
    rw [h0, Set.ncard_empty, zero_mul]
    exact Nat.zero_le _
  · have hsub : {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[u] y = z ∧ aeval y g = 0} ⊆
        ⋃ D ∈ hT.toFinset, {y | D ≤ eval_eq_zero_of_mapped_theta_vanishing k y ∧ S.cont_diff_at_complex_linear_apply^[u] y = z} := by
      rintro y ⟨hy, hyz, hy0⟩
      obtain ⟨D, hD, h_mem_12, hlo_117⟩ := key y hy hy0
      exact Set.mem_iUnion₂.2 ⟨D, hT.mem_toFinset.2 ⟨hD, h_mem_12⟩, hlo_117, hyz⟩
    have hfin : (⋃ D ∈ hT.toFinset, {y | D ≤ eval_eq_zero_of_mapped_theta_vanishing k y ∧ S.cont_diff_at_complex_linear_apply^[u] y = z}).Finite := by
      refine (S.exists_finite_field_parameters u z).subset fun y hy => ?_
      obtain ⟨D, hD, hlo_117, hyz⟩ := Set.mem_iUnion₂.1 hy
      exact ⟨le_trans (S.interpolant_prime_and_trdeg (hT.mem_toFinset.1 hD).1).2.1 hlo_117, hyz⟩
    have hle : {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[u] y = z ∧ aeval y g = 0}.ncard ≤
        (∑ D ∈ hT.toFinset, C D) * S.d ^ (u * (S.n - 1)) :=
      calc _ ≤ (⋃ D ∈ hT.toFinset, {y | D ≤ eval_eq_zero_of_mapped_theta_vanishing k y ∧ S.cont_diff_at_complex_linear_apply^[u] y = z}).ncard :=
            Set.ncard_le_ncard hsub hfin
        _ ≤ ∑ D ∈ hT.toFinset, {y | D ≤ eval_eq_zero_of_mapped_theta_vanishing k y ∧ S.cont_diff_at_complex_linear_apply^[u] y = z}.ncard :=
            hT.toFinset.set_ncard_biUnion_le _
        _ ≤ ∑ D ∈ hT.toFinset, C D * S.d ^ (u * (S.n - 1)) :=
            Finset.sum_le_sum fun D hD => hC D (hT.mem_toFinset.1 hD) Ω u z
        _ = _ := (Finset.sum_mul _ _ _).symm
    have e : u * (S.n - 1) + u = u * S.n := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hn]
    calc _ ≤ (∑ D ∈ hT.toFinset, C D) * S.d ^ (u * (S.n - 1)) * S.d ^ u :=
          Nat.mul_le_mul_right _ hle
      _ = _ := by rw [mul_assoc, ← pow_add, e]

variable (hS : S.SublatticeShiftAndTailConditions)
omit [IsAlgClosed k] in
theorem eval_coordinate_polynomial (w : S.ι → Ω) (Q : Polynomial S.R) (i : S.ι) :
    aeval w (Q.eval₂ (bind₁ S.F).toRingHom (X i)) =
      Q.eval₂ (aeval (S.cont_diff_at_complex_linear_apply w) : S.R →ₐ[k] Ω).toRingHom (w i) := by
  have hc : (aeval w : S.R →ₐ[k] Ω).toRingHom.comp (bind₁ S.F).toRingHom =
      (aeval (S.cont_diff_at_complex_linear_apply w) : S.R →ₐ[k] Ω).toRingHom := by
    have : (aeval w : S.R →ₐ[k] Ω).comp (bind₁ S.F) = aeval (S.cont_diff_at_complex_linear_apply w) :=
      MvPolynomial.algHom_ext fun j => by simp [cont_diff_at_complex_linear_apply]
    rw [← this]; rfl
  have key := Polynomial.hom_eval₂ Q (bind₁ S.F).toRingHom (aeval w : S.R →ₐ[k] Ω).toRingHom (X i)
  rw [hc] at key
  have hx : (aeval w : S.R →ₐ[k] Ω).toRingHom (X i) = w i := aeval_X _ _
  rw [hx] at key
  exact key

theorem exists_monic_coordinate_relation_2 (i : S.ι) : ∃ Q : Polynomial S.R, Q.Monic ∧ Q.natDegree ≤ S.d ^ S.n ∧
    Q.eval₂ (bind₁ S.F).toRingHom (X i) ∈ S.I := by
  obtain ⟨Ω₀, _, _, y₀, hg, htop⟩ := S.exists_witt_coefficients_of_support_bound
  have h_mem_1067 : S.power_series_evaluation_condition y₀ := by unfold power_series_evaluation_condition; rw [hg]
  have hga : S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply y₀) := (S.general_position_transform_iff h_mem_1067).2 hg
  let f : S.R →ₐ[k] Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply y₀)) :=
    aeval fun j => ⟨S.cont_diff_at_complex_linear_apply y₀ j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hcomp : (Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply y₀))).val.comp f = aeval (S.cont_diff_at_complex_linear_apply y₀) :=
    MvPolynomial.algHom_ext fun j => by simp [f]
  have hf : ∀ r, (f r : Ω₀) = aeval (S.cont_diff_at_complex_linear_apply y₀) r := fun r =>
    congrArg (fun g : S.R →ₐ[k] Ω₀ => g r) hcomp
  have hsurj : Function.Surjective f := by
    rintro ⟨b, hb⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hb
    obtain ⟨r, hr⟩ := hb
    exact ⟨r, Subtype.ext ((hf r).trans hr)⟩
  have exists_det_difference_representation : RingHom.ker f = S.I := by
    ext r
    rw [RingHom.mem_ker, ← hga, eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, ← hf]
    constructor
    · intro h0; rw [h0]; rfl
    · intro h0; exact Subtype.ext h0
  have : IsIntegrallyClosed (S.R ⧸ S.I) := S.normal
  have : IsIntegrallyClosed (Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply y₀))) := IsIntegrallyClosed.of_equiv
    ((Ideal.quotEquivOfEq exists_det_difference_representation.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj).toRingEquiv)
  have hint : IsIntegral (Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply y₀))) (y₀ i) := S.coordinate_algebraic_over_generated_algebra h_mem_1067 i
  have hfin : Module.finrank (adjoin k (Set.range (S.cont_diff_at_complex_linear_apply y₀))) Ω₀ = S.d ^ S.n := by
    rw [← relfinrank_top_right, ← htop]; exact S.relative_rank_eq_degree_pow hg
  have : FiniteDimensional (adjoin k (Set.range (S.cont_diff_at_complex_linear_apply y₀))) Ω₀ :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact pow_pos (by have := S.two_le; omega) _)
  have exists_weighted_homogeneous_monic_relation : (minpoly (Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply y₀))) (y₀ i)).natDegree ≤ S.d ^ S.n := by
    open IntermediateField.algebraAdjoinAdjoin in
    have stable_subspace_of_commuting_span := minpoly.isIntegrallyClosed_eq_field_fractions'
      (adjoin k (Set.range (S.cont_diff_at_complex_linear_apply y₀))) hint
    have h1 := minpoly.natDegree_le (A := adjoin k (Set.range (S.cont_diff_at_complex_linear_apply y₀))) (y₀ i)
    rw [stable_subspace_of_commuting_span, (minpoly.monic hint).natDegree_map] at h1
    exact h1.trans hfin.le
  obtain ⟨Q, hQ, h_loc_7783, h_monic_31⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := f.toRingHom) hsurj _) (minpoly.monic hint)
  refine ⟨Q, h_monic_31, h_loc_7783 ▸ exists_weighted_homogeneous_monic_relation, ?_⟩
  rw [← hg, eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, eval_coordinate_polynomial]
  have hc : (aeval (S.cont_diff_at_complex_linear_apply y₀) : S.R →ₐ[k] Ω₀).toRingHom =
      (algebraMap (Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply y₀))) Ω₀).comp f.toRingHom :=
    RingHom.ext fun r => (hf r).symm
  rw [hc, ← Polynomial.eval₂_map, hQ, ← Polynomial.aeval_def, minpoly.aeval]

theorem minpoly_degree_coordinate_bound {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) (i : S.ι) :
    IsIntegral (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y)) (y i) ∧
      (minpoly (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y)) (y i)).natDegree ≤ S.d ^ S.n := by
  obtain ⟨Q, h_monic_31, h_loc_7783, hQ⟩ := S.exists_monic_coordinate_relation_2 i
  let g : S.R →ₐ[k] S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y) := aeval fun j => ⟨S.cont_diff_at_complex_linear_apply y j, subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hc : (aeval (S.cont_diff_at_complex_linear_apply y) : S.R →ₐ[k] Ω).toRingHom =
      (algebraMap (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y)) Ω).comp g.toRingHom := by
    have : (IsScalarTower.toAlgHom k (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y)) Ω).comp g = aeval (S.cont_diff_at_complex_linear_apply y) :=
      MvPolynomial.algHom_ext fun j => by simp [g]
    rw [← this]; rfl
  have h0 : Polynomial.aeval (y i) (Q.map g.toRingHom) = 0 := by
    have h1 := h hQ
    rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, eval_coordinate_polynomial, hc, ← Polynomial.eval₂_map] at h1
    rw [Polynomial.aeval_def]; exact h1
  have h_monic_17 : (Q.map g.toRingHom).Monic := h_monic_31.map _
  refine ⟨⟨_, h_monic_17, by rwa [Polynomial.aeval_def] at h0⟩, ?_⟩
  have h2 := Polynomial.natDegree_le_natDegree (minpoly.min (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y)) (y i) h_monic_17 h0)
  rw [h_monic_31.natDegree_map] at h2
  exact h2.trans h_loc_7783

theorem degree_pow_lt_char_of_bounded_sum (hS : S.SublatticeShiftAndTailConditions) (p : ℕ) (hp : p.Prime) (hpk : (p : k) = 0) : S.d ^ S.n < p := by
  obtain ⟨Ω₀, _, _, y₀, hg, htop⟩ := S.exists_witt_coefficients_of_support_bound
  have hT := hS p hp hpk Ω₀ y₀ hg
  have hint : ∀ x ∈ Set.range (fun j => y₀ (.inr j)),
      IsIntegral (adjoin k (Set.range fun i => y₀ (.inl i))) x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨χ, hχ, h_mem_743⟩ := S.integral j
    let g : MvPolynomial (Fin S.n) k →ₐ[k] adjoin k (Set.range fun i => y₀ (.inl i)) :=
      aeval fun i => ⟨y₀ (.inl i), subset_adjoin _ _ ⟨i, rfl⟩⟩
    have hc : (aeval y₀ : S.R →ₐ[k] Ω₀).toRingHom.comp (rename Sum.inl : _ →ₐ[k] S.R).toRingHom =
        (algebraMap (adjoin k (Set.range fun i => y₀ (.inl i))) Ω₀).comp g.toRingHom := by
      have : (IsScalarTower.toAlgHom k (adjoin k (Set.range fun i => y₀ (.inl i))) Ω₀).comp g =
          (aeval y₀ : S.R →ₐ[k] Ω₀).comp (rename Sum.inl) :=
        MvPolynomial.algHom_ext fun i => by simp [g]
      exact RingHom.ext fun r => (DFunLike.congr_fun this r).symm
    have h0 : χ.eval₂ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom (X (Sum.inr j)) ∈ eval_eq_zero_of_mapped_theta_vanishing k y₀ := by
      rw [hg]; exact h_mem_743
    rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker] at h0
    have key := Polynomial.hom_eval₂ χ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom
      (aeval y₀ : S.R →ₐ[k] Ω₀).toRingHom (X (Sum.inr j))
    have hx : (aeval y₀ : S.R →ₐ[k] Ω₀).toRingHom (X (Sum.inr j)) = y₀ (.inr j) := aeval_X _ _
    rw [hc, hx] at key
    refine ⟨χ.map g.toRingHom, hχ.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← key]
    exact h0
  have hfd : FiniteDimensional (adjoin k (Set.range fun i => y₀ (.inl i)))
      (adjoin (adjoin k (Set.range fun i => y₀ (.inl i))) (Set.range fun j => y₀ (.inr j))) :=
    finiteDimensional_adjoin hint
  have h_loc_18597 : adjoin (adjoin k (Set.range fun i => y₀ (.inl i)))
      (Set.range fun j => y₀ (.inr j)) = ⊤ := by
    rw [eq_top_iff]
    have hle : S.exists_bounded_conjugate_fields y₀ ≤ (adjoin (adjoin k (Set.range fun i => y₀ (.inl i)))
        (Set.range fun j => y₀ (.inr j))).restrictScalars k := by
      rw [exists_bounded_conjugate_fields, adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      rcases j with i | j
      · exact IntermediateField.algebraMap_mem _
          (⟨y₀ (.inl i), subset_adjoin _ _ ⟨i, rfl⟩⟩ : adjoin k (Set.range fun i => y₀ (.inl i)))
      · rw [SetLike.mem_coe, mem_restrictScalars]; exact subset_adjoin _ _ ⟨j, rfl⟩
    intro x _
    have hx : x ∈ S.exists_bounded_conjugate_fields y₀ := by rw [htop]; trivial
    exact hle hx
  have hpos := Module.finrank_pos (R := adjoin k (Set.range fun i => y₀ (.inl i)))
    (M := adjoin (adjoin k (Set.range fun i => y₀ (.inl i))) (Set.range fun j => y₀ (.inr j)))
  rw [h_loc_18597, IntermediateField.finrank_top', ← relfinrank_top_right, ← htop] at hpos
  calc S.d ^ S.n ≤ (adjoin k (Set.range fun i => y₀ (.inl i))).relfinrank (S.exists_bounded_conjugate_fields y₀) * S.d ^ S.n :=
        Nat.le_mul_of_pos_left _ hpos
    _ < p := hT

theorem coordinate_separable_over_image (hS : S.SublatticeShiftAndTailConditions) {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) (i : S.ι) :
    IsSeparable (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y)) (y i) := by
  obtain ⟨hint, exists_weighted_homogeneous_monic_relation⟩ := S.minpoly_degree_coordinate_bound h i
  have hirr := minpoly.irreducible hint
  have hpos := minpoly.natDegree_pos hint
  have h_loc_22619 : (((minpoly (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y)) (y i)).natDegree : ℕ) : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y)) ≠ 0 := by
    intro h0
    have hdvd := (ringChar.spec (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y)) _).1 h0
    have hcp : CharP (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y)) (ringChar (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y))) := ringChar.charP _
    rcases CharP.char_is_prime_or_zero (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y)) (ringChar (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y))) with hp | hp
    · have hpk : ((ringChar (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y)) : ℕ) : k) = 0 := by
        apply (algebraMap k (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y))).injective
        rw [map_natCast, map_zero]; exact ringChar.Nat.cast_ringChar
      have h3 := S.degree_pow_lt_char_of_bounded_sum hS _ hp hpk
      have h4 := Nat.le_of_dvd hpos hdvd
      omega
    · rw [hp, zero_dvd_iff] at hdvd; omega
  unfold IsSeparable
  rw [Polynomial.separable_iff_derivative_ne_zero hirr]
  intro hd
  have h5 := congrArg (fun q => q.coeff ((minpoly (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y)) (y i)).natDegree - 1)) hd
  simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h5
  rw [← Nat.cast_succ, Nat.sub_add_cancel hpos, (minpoly.monic hint).coeff_natDegree, one_mul,
    Nat.succ_eq_add_one, Nat.sub_add_cancel hpos] at h5
  exact h_loc_22619 h5

omit [IsAlgClosed k] in
theorem separable_trans_intermediate {K : Type} [Field K] [Algebra K Ω] (A : IntermediateField k Ω)
    (hA : ∀ a ∈ A, IsSeparable K a) {x : Ω} (hx : IsSeparable A x) : IsSeparable K x := by
  let φ : A →+* separableClosure K Ω := (algebraMap A Ω).codRestrict (separableClosure K Ω)
    (fun a => mem_separableClosure_iff.2 (hA a a.2))
  have h0 : Polynomial.aeval x ((minpoly A x).map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap (separableClosure K Ω) Ω).comp φ = algebraMap A Ω :=
      RingHom.ext fun _ => rfl
    rw [hc, ← Polynomial.aeval_def, minpoly.aeval]
  have hE : IsSeparable (separableClosure K Ω) x :=
    (Polynomial.Separable.map hx (f := φ)).of_dvd (minpoly.dvd _ x h0)
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable K hE

include hS
theorem minpoly_coordinate_degree_le {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) (l : ℕ) (i) : IsSeparable (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y)) (y i) ∧
    (minpoly (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y)) (y i)).natDegree ≤ S.d ^ S.n := by
  refine ⟨?_, (S.minpoly_degree_coordinate_bound h i).2⟩
  induction l generalizing y i with
  | zero =>
    show IsSeparable (S.exists_bounded_conjugate_fields y) (y i)
    exact isSeparable_algebraMap (⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : S.exists_bounded_conjugate_fields y)
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    refine separable_trans_intermediate (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y)) (fun a ha => ?_) (S.coordinate_separable_over_image hS h i)
    have hle : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y) ≤
        (separableClosure (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] (S.cont_diff_at_complex_linear_apply y))) Ω).restrictScalars k := by
      rw [exists_bounded_conjugate_fields, adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact mem_separableClosure_iff.2 (ih h.cont_diff_at_complex_linear_apply j)
    exact mem_separableClosure_iff.1 (hle ha)
omit [IsAlgClosed k] hS in
theorem iterate_comp_algebra_hom {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω') (y : S.ι → Ω) (l : ℕ) :
    S.cont_diff_at_complex_linear_apply^[l] (φ ∘ y) = φ ∘ S.cont_diff_at_complex_linear_apply^[l] y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext i
    exact DFunLike.congr_fun (MvPolynomial.comp_aeval y φ).symm (S.F i)

omit [IsAlgClosed k] hS in
theorem iterate_field_inclusion (y : S.ι → Ω) (l : ℕ) : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y) ≤ S.exists_bounded_conjugate_fields y := by
  induction l generalizing y with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    refine (ih (S.cont_diff_at_complex_linear_apply y)).trans ?_
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hm : S.cont_diff_at_complex_linear_apply y i ∈ Algebra.adjoin k (Set.range y) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨S.F i, rfl⟩
    exact IntermediateField.algebra_adjoin_le_adjoin k _ hm

theorem iterate_relative_rank_bound [IsAlgClosed Ω] {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) (l : ℕ) :
    {y' | eval_eq_zero_of_mapped_theta_vanishing k y' = eval_eq_zero_of_mapped_theta_vanishing k y ∧ S.cont_diff_at_complex_linear_apply^[l] y' = S.cont_diff_at_complex_linear_apply^[l] y}.ncard = (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y)).relfinrank (S.exists_bounded_conjugate_fields y) := by
  classical
  have hK := S.iterate_field_inclusion y l
  set K := S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y) with h_loc_10744
  have hsep : ∀ i, IsSeparable K (y i) := fun i => (S.minpoly_coordinate_degree_le hS h l i).1
  have key := ValuedFieldExtensions_6.D.iterate_relative_rank_bound (k := K) (Ω := Ω) y hsep
  have h_loc_4613 : {y' | eval_eq_zero_of_mapped_theta_vanishing k y' = eval_eq_zero_of_mapped_theta_vanishing k y ∧ S.cont_diff_at_complex_linear_apply^[l] y' = S.cont_diff_at_complex_linear_apply^[l] y} =
      {y' | ∃ τ : Ω ≃ₐ[K] Ω, y' = τ ∘ y} := by
    ext y'
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨τ, hτ⟩ := ValuedFieldExtensions_6.D.algebraic_adjoin_of_dimension_gap h1.symm
      have e : (⇑(τ : Ω →ₐ[k] Ω) ∘ y) = y' := hτ
      have h3 := S.iterate_comp_algebra_hom (τ : Ω →ₐ[k] Ω) y l
      rw [e, h2] at h3
      have hz : ∀ i, τ (S.cont_diff_at_complex_linear_apply^[l] y i) = S.cont_diff_at_complex_linear_apply^[l] y i := fun i => (congrFun h3 i).symm
      let M : IntermediateField k Ω :=
        (AlgHom.equalizer (τ : Ω →ₐ[k] Ω) (AlgHom.id k Ω)).toIntermediateField
          (fun x hx => by
            have hx' : τ x = x := hx
            show τ x⁻¹ = x⁻¹
            rw [map_inv₀, hx'])
      have hKM : K ≤ M := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro _ ⟨i, rfl⟩
        exact hz i
      refine ⟨{ τ with commutes' := fun c => hKM c.2 }, ?_⟩
      rw [← hτ]
      rfl
    · rintro ⟨τ, rfl⟩
      let h_loc_16988 : Ω →ₐ[k] Ω := ((τ.restrictScalars k : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω)
      have ev : ∀ P : S.R, aeval (⇑h_loc_16988 ∘ y) P = h_loc_16988 (aeval y P) := fun P =>
        DFunLike.congr_fun (MvPolynomial.comp_aeval y h_loc_16988).symm P
      refine ⟨?_, ?_⟩
      · ext P
        change aeval (⇑h_loc_16988 ∘ y) P = 0 ↔ aeval y P = 0
        rw [ev]
        exact map_eq_zero_iff h_loc_16988 (RingHom.injective (h_loc_16988 : Ω →+* Ω))
      · change S.cont_diff_at_complex_linear_apply^[l] (⇑h_loc_16988 ∘ y) = S.cont_diff_at_complex_linear_apply^[l] y
        rw [S.iterate_comp_algebra_hom h_loc_16988 y l]
        funext i
        exact τ.commutes ⟨S.cont_diff_at_complex_linear_apply^[l] y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  rw [h_loc_4613, key, IntermediateField.relfinrank_eq_finrank_of_le hK,
    ← IntermediateField.extendScalars_adjoin (S := Set.range y) hK]
  rfl
theorem degree_pow_lt_prime (p : ℕ) (hp : p.Prime) (h0 : (p : k) = 0) : S.d ^ S.n < p := by
  obtain ⟨Ω', _, _, y, hy, -⟩ := S.exists_witt_coefficients_of_support_bound
  have ht := hS p hp h0 Ω' y hy
  set A := adjoin k (Set.range fun i => y (.inl i)) with hA
  have hle : A ≤ S.exists_bounded_conjugate_fields y :=
    adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact subset_adjoin _ _ ⟨_, rfl⟩)
  have heq : extendScalars hle = adjoin A (Set.range fun j => y (.inr j)) := by
    apply restrictScalars_injective k
    rw [extendScalars_restrictScalars, adjoin_adjoin_left, BigradedVariableIdeal.exists_bounded_conjugate_fields]
    congr 1
    ext x
    simp [Sum.exists]
  have hint : ∀ x ∈ Set.range (fun j => y (.inr j)), IsIntegral A x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨χ, hχ, hmem⟩ := S.integral j
    rw [← hy] at hmem
    let φ : MvPolynomial (Fin S.n) k →+* A :=
      (aeval fun i => (⟨y (.inl i), subset_adjoin _ _ ⟨i, rfl⟩⟩ : A)).toRingHom
    refine ⟨χ.map φ, hχ.map φ, ?_⟩
    have h1 : (aeval y : S.R →ₐ[k] Ω').toRingHom
        (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 :=
      RingHom.mem_ker.1 hmem
    rw [Polynomial.hom_eval₂] at h1
    rw [Polynomial.eval₂_map]
    convert h1 using 2
    · apply MvPolynomial.ringHom_ext
      · intro r
        simp [φ]
      · intro i
        simp [φ]
    · simp
  have : FiniteDimensional A (extendScalars hle) := by
    rw [heq]
    exact finiteDimensional_adjoin hint
  have hpos : 0 < A.relfinrank (S.exists_bounded_conjugate_fields y) := by
    rw [relfinrank_eq_finrank_of_le hle]
    exact Module.finrank_pos
  calc S.d ^ S.n ≤ A.relfinrank (S.exists_bounded_conjugate_fields y) * S.d ^ S.n := Nat.le_mul_of_pos_left _ hpos
    _ < p := ht

theorem minpoly_nat_degree_le_of_extension {K : IntermediateField k Ω} (E : IntermediateField k Ω)
    (G : IntermediateField K Ω) (hle : ∀ a ∈ E, a ∈ G) {x : Ω} (hx : IsIntegral E x) :
    (minpoly G x).natDegree ≤ (minpoly E x).natDegree := by
  let f : E →+* G :=
    { toFun := fun a => ⟨a, hle a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hm := minpoly.monic hx
  have hf : (algebraMap G Ω).comp f = algebraMap E Ω := RingHom.ext fun _ => rfl
  have hq : Polynomial.aeval x ((minpoly E x).map f) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hf]
    exact minpoly.aeval E x
  have h_loc_22605 : IsIntegral G x := ⟨_, hm.map f, hq⟩
  calc (minpoly G x).natDegree ≤ ((minpoly E x).map f).natDegree :=
        Polynomial.Monic.natDegree_le_of_dvd (minpoly.monic h_loc_22605) (hm.map f).ne_zero
          (minpoly.dvd G x hq)
    _ = (minpoly E x).natDegree := hm.natDegree_map f

theorem iterate_map_embedding (σ : Ω →ₐ[k] Ω) (y : S.ι → Ω) (j : ℕ) :
    S.cont_diff_at_complex_linear_apply^[j] (fun a => σ (y a)) = fun a => σ (S.cont_diff_at_complex_linear_apply^[j] y a) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext a
    show aeval (fun b => σ (S.cont_diff_at_complex_linear_apply^[j] y b)) (S.F a) = σ (aeval (S.cont_diff_at_complex_linear_apply^[j] y) (S.F a))
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem exists_preimage_with_coordinate [IsAlgClosed Ω] (j : ℕ) {z w : S.ι → Ω} (hw : S.power_series_evaluation_condition w)
    (hwz : S.cont_diff_at_complex_linear_apply^[j] w = z) (i : S.ι) {x : Ω}
    (hx : Polynomial.aeval x (minpoly (S.exists_bounded_conjugate_fields z) (w i)) = 0) :
    ∃ w', S.power_series_evaluation_condition w' ∧ S.cont_diff_at_complex_linear_apply^[j] w' = z ∧ w' i = x := by
  have hsep := (S.minpoly_coordinate_degree_le hS hw j i).1
  rw [hwz] at hsep
  have hint := hsep.isIntegral
  have stable_subspace_of_commuting_span : minpoly (S.exists_bounded_conjugate_fields z) x = minpoly (S.exists_bounded_conjugate_fields z) (w i) :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hx (minpoly.monic hint)).symm
  have key : ∀ (a : Ω) (P : MvPolynomial Unit (S.exists_bounded_conjugate_fields z)), aeval (fun _ => a) P =
      Polynomial.aeval a (aeval (fun _ => (Polynomial.X : Polynomial (S.exists_bounded_conjugate_fields z))) P) := by
    intro a P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp
  have hidl : eval_eq_zero_of_mapped_theta_vanishing (S.exists_bounded_conjugate_fields z) (fun _ : Unit => w i) = eval_eq_zero_of_mapped_theta_vanishing (S.exists_bounded_conjugate_fields z) (fun _ : Unit => x) := by
    ext P
    simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker]
    rw [key, key, ← minpoly.dvd_iff, ← minpoly.dvd_iff, stable_subspace_of_commuting_span]
  obtain ⟨τ, hτ⟩ := ValuedFieldExtensions_6.D.algebraic_adjoin_of_dimension_gap hidl
  let σ : Ω →ₐ[k] Ω := τ.toAlgHom.restrictScalars k
  refine ⟨fun a => σ (w a), ?_, ?_, congrFun hτ ()⟩
  · intro P hP
    have h1 : aeval w P = 0 := RingHom.mem_ker.1 (hw hP)
    show aeval (fun a => σ (w a)) P = 0
    rw [← MvPolynomial.comp_aeval, AlgHom.comp_apply, h1, map_zero]
  · rw [S.iterate_map_embedding hS σ w j, hwz]
    funext a
    exact τ.commutes ⟨z a, subset_adjoin _ _ ⟨a, rfl⟩⟩

theorem exists_galois_field_of_preimages [IsAlgClosed Ω] {z : S.ι → Ω} (j : ℕ) :
    ∃ G : IntermediateField (S.exists_bounded_conjugate_fields z) Ω, FiniteDimensional (S.exists_bounded_conjugate_fields z) G ∧
      IsGalois (S.exists_bounded_conjugate_fields z) G ∧ ((Module.finrank (S.exists_bounded_conjugate_fields z) G : ℕ) : S.exists_bounded_conjugate_fields z) ≠ 0 ∧
        ∀ w, S.power_series_evaluation_condition w → S.cont_diff_at_complex_linear_apply^[j] w = z → ∀ i, w i ∈ G := by
  induction j with
  | zero =>
    refine ⟨⊥, inferInstance, inferInstance, by simp, ?_⟩
    intro w _ hwz i
    have h_loc_13792 : w = z := hwz
    exact IntermediateField.mem_bot.2
      ⟨⟨w i, by rw [h_loc_13792]; exact subset_adjoin _ _ ⟨i, rfl⟩⟩, rfl⟩
  | succ j ih =>
    obtain ⟨G, hfin, h_loc_19729, exists_weighted_homogeneous_monic_relation, hmem⟩ := ih
    have := hfin
    have := h_loc_19729
    have hT := S.exists_finite_field_parameters (j + 1) z
    set s : Set Ω := ⋃ w ∈ {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j + 1] y = z}, Set.range w with hs
    have finite_place_sum_of_projective_image : s.Finite := hT.biUnion fun w _ => Set.finite_range w
    have eval2_smul_of_is_homogeneous : ∀ x, x ∈ s ↔ ∃ w, (S.power_series_evaluation_condition w ∧ S.cont_diff_at_complex_linear_apply^[j + 1] w = z) ∧ ∃ i, w i = x := by
      intro x
      simp [hs]
    have hsep : ∀ x ∈ s, IsSeparable (S.exists_bounded_conjugate_fields z) x := by
      intro x hx
      obtain ⟨w, ⟨hw, hwz⟩, i, rfl⟩ := (eval2_smul_of_is_homogeneous x).1 hx
      have := (S.minpoly_coordinate_degree_le hS hw (j + 1) i).1
      rwa [hwz] at this
    set P : Polynomial (S.exists_bounded_conjugate_fields z) := ∏ x ∈ finite_place_sum_of_projective_image.toFinset, minpoly (S.exists_bounded_conjugate_fields z) x with h_loc_20177
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun x hx =>
      minpoly.ne_zero (hsep x (finite_place_sum_of_projective_image.mem_toFinset.1 hx)).isIntegral
    set H := adjoin (S.exists_bounded_conjugate_fields z) (P.rootSet Ω) with hH
    have : Polynomial.IsSplittingField (S.exists_bounded_conjugate_fields z) H P :=
      adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
    have : FiniteDimensional (S.exists_bounded_conjugate_fields z) H := Polynomial.IsSplittingField.finiteDimensional H P
    have scaled_root_bound : ∀ y ∈ P.rootSet Ω, ∃ x ∈ s, Polynomial.aeval y (minpoly (S.exists_bounded_conjugate_fields z) x) = 0 := by
      intro y hy
      rw [Polynomial.mem_rootSet, h_loc_20177, map_prod] at hy
      obtain ⟨x, hx, h⟩ := Finset.prod_eq_zero_iff.1 hy.2
      exact ⟨x, finite_place_sum_of_projective_image.mem_toFinset.1 hx, h⟩
    have : Algebra.IsSeparable (S.exists_bounded_conjugate_fields z) H :=
      (isSeparable_adjoin_iff_isSeparable (S.exists_bounded_conjugate_fields z) _).2 fun y hy => by
        obtain ⟨x, hx, hyx⟩ := scaled_root_bound y hy
        have hi := (hsep x hx).isIntegral
        have : minpoly (S.exists_bounded_conjugate_fields z) y = minpoly (S.exists_bounded_conjugate_fields z) x :=
          (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) hyx (minpoly.monic hi)).symm
        unfold IsSeparable
        rw [this]
        exact hsep x hx
    have : Normal (S.exists_bounded_conjugate_fields z) H := Normal.of_isSplittingField P
    have : IsGalois (S.exists_bounded_conjugate_fields z) H := ⟨⟩
    have h_loc_24358 : ∀ p : ℕ, p.Prime → (p : S.exists_bounded_conjugate_fields z) = 0 → ∀ x ∈ P.rootSet Ω,
        (minpoly G x).natDegree < p := by
      intro p hp hp0 y hy
      have hpk : (p : k) = 0 := by
        apply (algebraMap k (S.exists_bounded_conjugate_fields z)).injective
        rw [map_natCast, hp0, map_zero]
      obtain ⟨x, hx, hyx⟩ := scaled_root_bound y hy
      obtain ⟨w, ⟨hw, hwz⟩, i, rfl⟩ := (eval2_smul_of_is_homogeneous x).1 hx
      obtain ⟨w', hw', h_loc_13792, rfl⟩ := S.exists_preimage_with_coordinate hS (j + 1) hw hwz i hyx
      have happ : S.power_series_evaluation_condition (S.cont_diff_at_complex_linear_apply w') := hw'.cont_diff_at_complex_linear_apply
      have hE : ∀ a ∈ S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply w'), a ∈ G := by
        intro a ha
        refine (adjoin_le_iff.2 ?_ : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply w') ≤ G.restrictScalars k) ha
        rintro _ ⟨b, rfl⟩
        exact hmem _ happ (by rw [← Function.iterate_succ_apply]; exact h_loc_13792) b
      have hs1 := S.minpoly_coordinate_degree_le hS hw' 1 i
      have hint : IsIntegral (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply w')) (w' i) := hs1.1.isIntegral
      calc (minpoly G (w' i)).natDegree
          ≤ (minpoly (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply w')) (w' i)).natDegree := S.minpoly_nat_degree_le_of_extension hS _ G hE hint
        _ ≤ S.d ^ S.n := hs1.2
        _ < p := S.degree_pow_lt_prime hS p hp hpk
    refine ⟨G ⊔ H, inferInstance, inferInstance,
      ValuedFieldExtensions_6.D.galois_finrank_cast_ne_zero G (G ⊔ H) (P.rootSet Ω) rfl exists_weighted_homogeneous_monic_relation h_loc_24358, ?_⟩
    intro w hw hwz i
    apply (le_sup_right : H ≤ G ⊔ H)
    apply subset_adjoin
    rw [Polynomial.mem_rootSet]
    refine ⟨hP0, ?_⟩
    rw [h_loc_20177, map_prod]
    exact Finset.prod_eq_zero (finite_place_sum_of_projective_image.mem_toFinset.2 ((eval2_smul_of_is_homogeneous _).2 ⟨w, ⟨hw, hwz⟩, i, rfl⟩))
      (minpoly.aeval _ _)


theorem exists_galois_extension_of_solution [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.power_series_evaluation_condition z) : ∃ (M : IntermediateField k Ω) (h : S.exists_bounded_conjugate_fields z ≤ M),
    IsGalois (S.exists_bounded_conjugate_fields z) (extendScalars h) ∧ (((S.exists_bounded_conjugate_fields z).relfinrank M : ℕ) : k) ≠ 0 ∧
      ∀ w, S.power_series_evaluation_condition w → S.cont_diff_at_complex_linear_apply^[l] w = z → S.exists_bounded_conjugate_fields w ≤ M := by
  obtain ⟨G, hfin, h_loc_19729, exists_weighted_homogeneous_monic_relation, hmem⟩ := S.exists_galois_field_of_preimages hS (z := z) l
  have h : S.exists_bounded_conjugate_fields z ≤ G.restrictScalars k := fun a ha => G.algebraMap_mem ⟨a, ha⟩
  have he : extendScalars h = G :=
    restrictScalars_injective k (extendScalars_restrictScalars h)
  refine ⟨G.restrictScalars k, h, by rw [he]; exact h_loc_19729, ?_, ?_⟩
  · rw [relfinrank_eq_finrank_of_le h, he]
    intro h0
    apply exists_weighted_homogeneous_monic_relation
    rw [← map_natCast (algebraMap k (S.exists_bounded_conjugate_fields z)), h0, map_zero]
  · intro w hw hwz
    exact adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hmem w hw hwz i)
theorem coordinate_field_map_le_1 (y : S.ι → Ω) : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y) ≤ S.exists_bounded_conjugate_fields y := by
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨i, rfl⟩
  have hm : aeval y (S.F i) ∈ Algebra.adjoin k (Set.range y) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨S.F i, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin k _ hm
theorem iterate_general_position_iff (l : ℕ) {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) :
    S.power_series_evaluation_condition (S.cont_diff_at_complex_linear_apply^[l] y) ∧ (S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply^[l] y) ↔ S.GeneralPosition_1 y) := by
  induction l generalizing y with
  | zero => exact ⟨h, Iff.rfl⟩
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2⟩ := ih h.cont_diff_at_complex_linear_apply
    exact ⟨h1, h2.trans (S.general_position_transform_iff h)⟩
theorem iterate_relative_degree (l : ℕ) {y : S.ι → Ω} (h : S.GeneralPosition_1 y) :
    S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y) ≤ S.exists_bounded_conjugate_fields y ∧
      (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y)).relfinrank (S.exists_bounded_conjugate_fields y) = S.d ^ (l * S.n) := by
  induction l generalizing y with
  | zero => simp [IntermediateField.relfinrank_self]
  | succ l ih =>
    have hon : S.power_series_evaluation_condition y := le_of_eq (show eval_eq_zero_of_mapped_theta_vanishing k y = S.I from h).symm
    have hg : S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply y) := (S.general_position_transform_iff hon).mpr h
    obtain ⟨h1, h2⟩ := ih hg
    have h3 := S.coordinate_field_map_le_1 hS y
    rw [Function.iterate_succ_apply]
    refine ⟨h1.trans h3, ?_⟩
    rw [← IntermediateField.relfinrank_mul_relfinrank h1 h3, h2, S.relative_rank_eq_degree_pow h]
    ring
theorem exists_iterate_preimage [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.power_series_evaluation_condition z) :
    ∃ y, S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[l] y = z := by
  induction l generalizing z with
  | zero => exact ⟨z, hz, rfl⟩
  | succ l ih =>
    obtain ⟨w, hw, rfl⟩ := S.exists_theta_mem_mul_with_smul_identity hz
    obtain ⟨y, hy, rfl⟩ := ih hw
    exact ⟨y, hy, Function.iterate_succ_apply' _ _ _⟩
theorem ncard_iterate_fiber [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.GeneralPosition_1 z) :
    {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[l] y = z}.ncard = S.d ^ (l * S.n) := by
  obtain ⟨y, hy, rfl⟩ := S.exists_iterate_preimage hS l (le_of_eq (show eval_eq_zero_of_mapped_theta_vanishing k z = S.I from hz).symm)
  have hg : S.GeneralPosition_1 y := (S.iterate_general_position_iff hS l hy).2.mp hz
  have h_loc_4613 : {y' | S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = S.cont_diff_at_complex_linear_apply^[l] y} =
      {y' | eval_eq_zero_of_mapped_theta_vanishing k y' = eval_eq_zero_of_mapped_theta_vanishing k y ∧ S.cont_diff_at_complex_linear_apply^[l] y' = S.cont_diff_at_complex_linear_apply^[l] y} := by
    ext y'
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      have hz' : S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply^[l] y') := by rw [h2]; exact hz
      have hg' : S.GeneralPosition_1 y' := (S.iterate_general_position_iff hS l h1).2.mp hz'
      exact (show eval_eq_zero_of_mapped_theta_vanishing k y' = S.I from hg').trans (show eval_eq_zero_of_mapped_theta_vanishing k y = S.I from hg).symm
    · rintro ⟨h1, h2⟩
      exact ⟨le_of_eq (h1.trans (show eval_eq_zero_of_mapped_theta_vanishing k y = S.I from hg)).symm, h2⟩
  rw [h_loc_4613, S.iterate_relative_rank_bound hS hy l, (S.iterate_relative_degree hS l hg).2]
omit hS in
theorem valuation_lt_one_iff_inv_not_mem_or_zero {K : Type} [Field K] (O : ValuationSubring K) (a : K) :
    O.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ O := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have ha' : a⁻¹ ≠ 0 := inv_ne_zero ha
    simp only [ha, false_or]
    rw [← O.valuation_le_one_iff a⁻¹, not_le, O.valuation.one_lt_val_iff ha', inv_inv]
omit hS in
theorem valuation_map_lt_one_iff_1 {K L : Type} [Field K] [Field L] (f : K →+* L) {O₁ : ValuationSubring K}
    {O₂ : ValuationSubring L} (hO : O₂.comap f = O₁) (a : K) :
    O₂.valuation (f a) < 1 ↔ O₁.valuation a < 1 := by
  have hm : ∀ b, f b ∈ O₂ ↔ b ∈ O₁ := fun b => by rw [← hO]; rfl
  rw [valuation_lt_one_iff_inv_not_mem_or_zero, valuation_lt_one_iff_inv_not_mem_or_zero, ← map_inv₀, hm, map_eq_zero_iff f f.injective]
omit hS in
theorem aeval_comp_alg_hom_2 {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) (y : S.ι → Ω₁) (P : S.R) : aeval (f ∘ y) P = f (aeval y P) := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
omit hS in
theorem annihilator_comp_algebra_map {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) (y : S.ι → Ω₁) : eval_eq_zero_of_mapped_theta_vanishing k (f ∘ y) = eval_eq_zero_of_mapped_theta_vanishing k y := by
  ext P
  simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker]
  rw [S.aeval_comp_alg_hom_2 f y P]
  exact map_eq_zero_iff f f.toRingHom.injective
omit hS in
theorem iterate_comp_alg_hom_1 {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) (l : ℕ) (y : S.ι → Ω₁) : S.cont_diff_at_complex_linear_apply^[l] (f ∘ y) = f ∘ S.cont_diff_at_complex_linear_apply^[l] y := by
  have h1 : ∀ y : S.ι → Ω₁, S.cont_diff_at_complex_linear_apply (f ∘ y) = f ∘ S.cont_diff_at_complex_linear_apply y := fun y => by
    funext i; exact S.aeval_comp_alg_hom_2 f y (S.F i)
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1, ih]
omit hS in
theorem valuation_relation_map {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) {O₁ : ValuationSubring Ω₁} {O₂ : ValuationSubring Ω₂}
    (hO : O₂.comap f.toRingHom = O₁) {y : S.ι → Ω₁} {D : Ideal S.R} (h : valuation_relation_condition O₁ y D) :
    valuation_relation_condition O₂ (f ∘ y) D := by
  have hm : ∀ b, f b ∈ O₂ ↔ b ∈ O₁ := fun b => by rw [← hO]; rfl
  refine ⟨fun c => ?_, fun i => (hm _).2 (h.2.1 i), fun P => ?_⟩
  · rw [← f.commutes]; exact (hm _).2 (h.1 c)
  · rw [h.2.2 P, S.aeval_comp_alg_hom_2 f y P]
    exact (valuation_map_lt_one_iff_1 f.toRingHom hO _).symm
omit hS in
theorem general_position_iterate (l : ℕ) {y : S.ι → Ω} (hy : S.GeneralPosition_1 y) : S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply^[l] y) := by
  induction l generalizing y with
  | zero => exact hy
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    exact ih ((S.general_position_transform_iff hy.ge).2 hy)
theorem iterated_valuation_relation_map {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [IsAlgClosed Ω₁] [Field Ω₂]
    [Algebra k Ω₂] [IsAlgClosed Ω₂] (f : Ω₁ →ₐ[k] Ω₂) {O₁ : ValuationSubring Ω₁}
    {O₂ : ValuationSubring Ω₂} (hO : O₂.comap f.toRingHom = O₁) (l : ℕ) {y : S.ι → Ω₁}
    (hy : S.GeneralPosition_1 y) : (S.mab_100 O₂ l (f ∘ y)).ncard = (S.mab_100 O₁ l y).ncard := by
  have hinj : Function.Injective fun y' : S.ι → Ω₁ => (f ∘ y' : S.ι → Ω₂) :=
    fun a b hab => funext fun i => f.toRingHom.injective (congrFun hab i)
  have hz : S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply^[l] y) := S.general_position_iterate l hy
  have hz' : S.GeneralPosition_1 (f ∘ S.cont_diff_at_complex_linear_apply^[l] y) := (S.annihilator_comp_algebra_map f _).trans hz
  have c₁ := S.ncard_iterate_fiber hS l hz
  have c₂ := S.ncard_iterate_fiber hS l hz'
  have hsub : (fun y' : S.ι → Ω₁ => (f ∘ y' : S.ι → Ω₂)) ''
      {y' | S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = S.cont_diff_at_complex_linear_apply^[l] y} ⊆
        {y' | S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = f ∘ S.cont_diff_at_complex_linear_apply^[l] y} := by
    rintro _ ⟨y', ⟨h1, h2⟩, rfl⟩
    exact ⟨by unfold power_series_evaluation_condition; rw [S.annihilator_comp_algebra_map]; exact h1, by rw [S.iterate_comp_alg_hom_1, h2]⟩
  have h_loc_17712 := S.exists_finite_field_parameters l (f ∘ S.cont_diff_at_complex_linear_apply^[l] y)
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [Set.ncard_image_of_injective _ hinj, c₁, c₂]) h_loc_17712
  have h_loc_19040 : S.mab_100 O₂ l (f ∘ y) =
      (fun y' : S.ι → Ω₁ => (f ∘ y' : S.ι → Ω₂)) '' S.mab_100 O₁ l y := by
    ext w
    constructor
    · rintro ⟨tez_100, twm_100, analytic_tensor_entry⟩
      have : w ∈ {y' | S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = f ∘ S.cont_diff_at_complex_linear_apply^[l] y} :=
        ⟨tez_100, by rw [twm_100, S.iterate_comp_alg_hom_1]⟩
      rw [← heq] at this
      obtain ⟨y', ⟨h1, h2⟩, rfl⟩ := this
      refine ⟨y', ⟨h1, h2, fun i => ?_⟩, rfl⟩
      have := analytic_tensor_entry i
      simp only [Function.comp_apply] at this
      rw [← map_sub] at this
      exact (valuation_map_lt_one_iff_1 f.toRingHom hO _).1 this
    · rintro ⟨y', ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨by unfold power_series_evaluation_condition; rw [S.annihilator_comp_algebra_map]; exact h1,
        by rw [S.iterate_comp_alg_hom_1, S.iterate_comp_alg_hom_1, h2], fun i => ?_⟩
      simp only [Function.comp_apply]
      rw [← map_sub]
      exact (valuation_map_lt_one_iff_1 f.toRingHom hO _).2 (h3 i)
  rw [h_loc_19040, Set.ncard_image_of_injective _ hinj]
omit hS in
theorem aeval_mem_subalgebra {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] (T : Subalgebra k Ω₁)
    (w : S.ι → Ω₁) (hw : ∀ i, w i ∈ T) (P : S.R) : aeval w P ∈ T := by
  induction P using MvPolynomial.induction_on
  next c => simp
  next p q hp hq => simpa using T.add_mem hp hq
  next p i hp => simpa using T.mul_mem hp (hw i)
omit hS in
theorem iterate_coordinate_mem_subalgebra {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] (T : Subalgebra k Ω₁) (l : ℕ)
    (w : S.ι → Ω₁) (hw : ∀ i, w i ∈ T) (i : S.ι) : S.cont_diff_at_complex_linear_apply^[l] w i ∈ T := by
  induction l generalizing w with
  | zero => exact hw i
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ fun j => S.aeval_mem_subalgebra T w hw (S.F j)
omit hS in
theorem mem_of_iterate_mem {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] (O : ValuationSubring Ω₁)
    (hO : Over k O) (l : ℕ) {w : S.ι → Ω₁} (hw : S.power_series_evaluation_condition w) (h : ∀ i, S.cont_diff_at_complex_linear_apply^[l] w i ∈ O) (i : S.ι) :
    w i ∈ O := by
  let T : Subalgebra k Ω₁ := { O.toSubring with algebraMap_mem' := hO }
  induction l generalizing w i with
  | zero => exact h i
  | succ l ih =>
    have h1 : ∀ j, S.cont_diff_at_complex_linear_apply w j ∈ O := fun j =>
      ih (w := S.cont_diff_at_complex_linear_apply w) (i := j) hw.cont_diff_at_complex_linear_apply (by simpa [Function.iterate_succ_apply] using h)
    refine (ValuedFieldExtensions_6.D.is_integral_iff_polynomial_expansion _ _).1 (S.coordinate_algebraic_over_generated_algebra hw i) O fun a ha => ?_
    have hle : Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply w)) ≤ T :=
      Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact h1 j)
    exact hle ha
theorem valuation_fiber_card_bound {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] [IsAlgClosed Ω₁] (l : ℕ)
    {y : S.ι → Ω₁} (hy : S.GeneralPosition_1 y) {D : Ideal S.R} {O O' : ValuationSubring Ω₁} (hO : valuation_relation_condition O y D)
    (h_loc_12522 : valuation_relation_condition O' y D) : (S.mab_100 O' l y).ncard ≤ (S.mab_100 O l y).ncard := by
  classical
  let FinitelyGeneratedRelAlgClosedBase : Subalgebra k Ω₁ := (aeval y : S.R →ₐ[k] Ω₁).range
  let R : Subring Ω₁ := FinitelyGeneratedRelAlgClosedBase.toSubring
  have hyR : ∀ i, y i ∈ FinitelyGeneratedRelAlgClosedBase := fun i => ⟨X i, by simp⟩
  have : IsIntegrallyClosed R := by
    have := S.normal
    have e : (S.R ⧸ S.I) ≃+* (aeval y : S.R →ₐ[k] Ω₁).toRingHom.range :=
      (Ideal.quotEquivOfEq (show S.I = RingHom.ker (aeval y : S.R →ₐ[k] Ω₁) from hy.symm)).trans
        (RingHom.quotientKerEquivRange _)
    have := IsIntegrallyClosed.of_equiv e
    exact this
  have h_loc_7541 : ∀ (V : ValuationSubring Ω₁), valuation_relation_condition V y D → ∀ b ∈ FinitelyGeneratedRelAlgClosedBase, b ∈ V := by
    intro V hV b hb
    obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hb
    exact S.aeval_mem_subalgebra ({ V.toSubring with algebraMap_mem' := hV.1 } : Subalgebra k Ω₁)
      y hV.2.1 P
  let A := integralClosure R Ω₁
  have h_loc_752 : ∀ (V : ValuationSubring Ω₁), valuation_relation_condition V y D → ∀ a : A, (a : Ω₁) ∈ V := by
    intro V hV a
    exact (ValuedFieldExtensions_6.D.is_integral_iff_polynomial_expansion FinitelyGeneratedRelAlgClosedBase a).1 a.2 V (h_loc_7541 V hV)
  obtain ⟨K, _, _, ρ, -, -, h_lt_505, h_subset_79⟩ := ValuedFieldExtensions_6.D.exists_surjective_residue_map_1 O hO.1
  have := h_subset_79 ‹_›
  obtain ⟨K', _, _, ρ', -, -, h_loc_12009, -⟩ := ValuedFieldExtensions_6.D.exists_surjective_residue_map_1 O' h_loc_12522.1
  let ι : A →+* O :=
    { toFun := fun a => ⟨a, h_loc_752 O hO a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ι' : A →+* O' :=
    { toFun := fun a => ⟨a, h_loc_752 O' h_loc_12522 a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ξ : A →+* K := ρ.comp ι
  let coordinate_values : A →+* K' := ρ'.comp ι'
  have hξ : ∀ a b : A, ξ a = ξ b ↔ O.valuation ((a : Ω₁) - b) < 1 := by
    intro a b
    rw [← sub_eq_zero, ← map_sub]
    exact h_lt_505 (ι (a - b))
  have h_loc_11991 : ∀ a b : A, coordinate_values a = coordinate_values b ↔ O'.valuation ((a : Ω₁) - b) < 1 := by
    intro a b
    rw [← sub_eq_zero, ← map_sub]
    exact h_loc_12009 (ι' (a - b))
  have exists_det_difference_representation : ∀ r : R, ξ (algebraMap R A r) = 0 ↔ coordinate_values (algebraMap R A r) = 0 := by
    intro r
    obtain ⟨P, hP⟩ := (AlgHom.mem_range _).1 r.2
    have e1 := h_lt_505 (ι (algebraMap R A r))
    have e2 := h_loc_12009 (ι' (algebraMap R A r))
    have c1 := (hO.2.2 P).symm
    have c2 := (h_loc_12522.2.2 P)
    rw [hP] at c1 c2
    exact e1.trans (c1.trans (c2.trans e2.symm))
  let Q' : Ideal A := RingHom.ker coordinate_values
  have hQ' : Q'.IsPrime := RingHom.ker_isPrime coordinate_values
  let p : Ideal R := Q'.comap (algebraMap R A)
  let h_loc_5710 : R →+* K := ξ.comp (algebraMap R A)
  have hp : ∀ r, r ∈ p ↔ h_loc_5710 r = 0 := fun r => by
    show coordinate_values (algebraMap R A r) = 0 ↔ _
    exact (exists_det_difference_representation r).symm
  let exists_theta_ne_zero : (R ⧸ p) →+* K := Ideal.Quotient.lift p h_loc_5710 fun r hr => (hp r).1 hr
  let : Algebra (R ⧸ p) K := exists_theta_ne_zero.toAlgebra
  have : FaithfulSMul (R ⧸ p) K := by
    rw [faithfulSMul_iff_algebraMap_injective]
    refine (injective_iff_map_eq_zero exists_theta_ne_zero).2 fun c hc => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hp r).2 hc)
  have : FaithfulSMul (R ⧸ p) (A ⧸ Q') :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Ideal.algebraMap_quotient_injective
  have : Algebra.IsIntegral (R ⧸ p) (A ⧸ Q') := Algebra.IsIntegral.quotient
  have : p.IsPrime := Ideal.IsPrime.comap _
  have : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
  have : IsDomain (A ⧸ Q') := Ideal.Quotient.isDomain Q'
  have : Module.IsTorsionFree (R ⧸ p) (A ⧸ Q') := FaithfulSMul.to_isTorsionFree (R ⧸ p) (A ⧸ Q')
  have : Module.IsTorsionFree (R ⧸ p) K := FaithfulSMul.to_isTorsionFree (R ⧸ p) K
  have : Algebra.IsAlgebraic (R ⧸ p) (A ⧸ Q') := Algebra.IsIntegral.isAlgebraic
  let θ := IsAlgClosed.lift (M := K) (R := R ⧸ p) (S := A ⧸ Q')
  let h_loc_14354 : A →+* K := θ.toRingHom.comp (Ideal.Quotient.mk Q')
  have h'' : ∀ r : R, ξ (algebraMap R A r) = h_loc_14354 (algebraMap R A r) := by
    intro r
    have := θ.commutes (Ideal.Quotient.mk p r)
    exact this.symm
  have heq : ∀ a b : A, coordinate_values a = coordinate_values b → h_loc_14354 a = h_loc_14354 b := by
    intro a b hab
    show θ (Ideal.Quotient.mk Q' a) = θ (Ideal.Quotient.mk Q' b)
    congr 1
    refine Ideal.Quotient.eq.2 ?_
    show coordinate_values (a - b) = 0
    rw [map_sub, hab, sub_self]
  obtain ⟨τ, hτ⟩ := ValuedFieldExtensions_6.D.exists_integral_closure_conjugacy R ξ h_loc_14354 h''
  let h_loc_16988 : Ω₁ →ₐ[k] Ω₁ := { τ.toRingHom with
    commutes' := fun c => τ.commutes (⟨algebraMap k Ω₁ c, FinitelyGeneratedRelAlgClosedBase.algebraMap_mem c⟩ : R) }
  have h_mem_354 : ∀ x ∈ FinitelyGeneratedRelAlgClosedBase, τ x = x := fun x hx => τ.commutes (⟨x, hx⟩ : R)
  have hyA : ∀ i, y i ∈ A := fun i => A.algebraMap_mem (⟨y i, hyR i⟩ : R)
  have hint : ∀ y' : S.ι → Ω₁, S.power_series_evaluation_condition y' → S.cont_diff_at_complex_linear_apply^[l] y' = S.cont_diff_at_complex_linear_apply^[l] y → ∀ i, y' i ∈ A := by
    intro y' hy' h i
    refine (ValuedFieldExtensions_6.D.is_integral_iff_polynomial_expansion FinitelyGeneratedRelAlgClosedBase (y' i)).2 fun V hV => ?_
    refine S.mem_of_iterate_mem V (fun c => hV _ (FinitelyGeneratedRelAlgClosedBase.algebraMap_mem c)) l hy' (fun j => ?_) i
    rw [h]
    exact hV _ (S.iterate_coordinate_mem_subalgebra FinitelyGeneratedRelAlgClosedBase l y hyR j)
  have hfin : (S.mab_100 O l y).Finite :=
    (S.exists_finite_field_parameters l (S.cont_diff_at_complex_linear_apply^[l] y)).subset fun y' hy' => by exact ⟨hy'.1, hy'.2.1⟩
  refine Set.ncard_le_ncard_of_injOn (fun y' => h_loc_16988 ∘ y') ?_ ?_ hfin
  · intro y' hy'
    obtain ⟨h_mem_1067, hap, wed_100⟩ := hy'
    have hA := hint y' h_mem_1067 hap
    refine ⟨?_, ?_, ?_⟩
    · show S.I ≤ eval_eq_zero_of_mapped_theta_vanishing k (h_loc_16988 ∘ y')
      rw [S.annihilator_comp_algebra_map h_loc_16988 y']
      exact h_mem_1067
    · show S.cont_diff_at_complex_linear_apply^[l] (h_loc_16988 ∘ y') = S.cont_diff_at_complex_linear_apply^[l] y
      rw [S.iterate_comp_alg_hom_1 h_loc_16988 l y', hap]
      funext i
      exact h_mem_354 _ (S.iterate_coordinate_mem_subalgebra FinitelyGeneratedRelAlgClosedBase l y hyR i)
    · intro i
      let a : A := ⟨y' i, hA i⟩
      let shi_101 : A := ⟨y i, hyA i⟩
      let extend_rational_matrix_algebra : A := ⟨τ (y' i), (hA i).map τ.toAlgHom⟩
      have e1 : coordinate_values a = coordinate_values shi_101 := (h_loc_11991 a shi_101).2 (wed_100 i)
      have e2 : h_loc_14354 a = h_loc_14354 shi_101 := heq a shi_101 e1
      have spe_100 : h_loc_14354 a = ξ extend_rational_matrix_algebra := hτ a extend_rational_matrix_algebra rfl
      have finite_prime_condition_of_max_valuation_diff : h_loc_14354 shi_101 = ξ shi_101 := hτ shi_101 shi_101 (h_mem_354 _ (hyR i)).symm
      exact (hξ extend_rational_matrix_algebra shi_101).1 (spe_100.symm.trans (e2.trans finite_prime_condition_of_max_valuation_diff))
  · intro a _ b _ hab
    funext i
    exact τ.injective (congrFun hab i)
omit hS in
theorem exists_common_extension_embedding (Ω₁ Ω₂ : Type) [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂] :
    ∃ (h_arg_3901 : Type) (_ : Field h_arg_3901) (_ : Algebra k h_arg_3901) (_ : IsAlgClosed h_arg_3901) (_ : Ω₁ →ₐ[k] h_arg_3901),
      Nonempty (Ω₂ →ₐ[k] h_arg_3901) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (TensorProduct k Ω₁ Ω₂)
  let _ : Field (TensorProduct k Ω₁ Ω₂ ⧸ M) := Ideal.Quotient.field M
  let q : TensorProduct k Ω₁ Ω₂ →ₐ[k] TensorProduct k Ω₁ Ω₂ ⧸ M := Ideal.Quotient.mkₐ k M
  let j := (IsScalarTower.toAlgHom k (TensorProduct k Ω₁ Ω₂ ⧸ M)
    (AlgebraicClosure (TensorProduct k Ω₁ Ω₂ ⧸ M))).comp q
  exact ⟨AlgebraicClosure (TensorProduct k Ω₁ Ω₂ ⧸ M), inferInstance, inferInstance, inferInstance,
    j.comp Algebra.TensorProduct.includeLeft, ⟨j.comp Algebra.TensorProduct.includeRight⟩⟩
omit hS in
theorem exists_valuation_subring_extension {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] (f : Ω₁ →+* Ω₂)
    (O : ValuationSubring Ω₁) : ∃ O₂ : ValuationSubring Ω₂, O₂.comap f = O := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (f.comp O.subtype)
  refine ⟨A, le_antisymm ?_ fun a ha => hA ⟨a, ha⟩⟩
  intro a ha
  rw [ValuationSubring.mem_comap] at ha
  by_contra hna
  have ha0 : a ≠ 0 := fun e => hna (e ▸ O.zero_mem)
  have hinv : a⁻¹ ∈ O := (O.mem_or_inv_mem a).resolve_left hna
  have hu : IsUnit ((f.comp O.subtype).codRestrict A.toSubring hA ⟨a⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one (b := ⟨f a, ha⟩) ?_
    apply Subtype.ext
    simp [ha0]
  obtain ⟨b, hb⟩ := (hloc.map_nonunit _ hu).exists_right_inv
  have hb' : a⁻¹ * (b : Ω₁) = 1 := congrArg Subtype.val hb
  rw [inv_mul_eq_one₀ ha0] at hb'
  exact hna (hb' ▸ b.2)
omit hS in
theorem exists_general_point_with_center {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) :
    ∃ (Ω₁ : Type) (_ : Field Ω₁) (_ : Algebra k Ω₁) (_ : IsAlgClosed Ω₁) (y : S.ι → Ω₁)
      (O : ValuationSubring Ω₁), S.GeneralPosition_1 y ∧ valuation_relation_condition O y D := by
  obtain ⟨K, _, _, hK, z, hz⟩ := ValuedFieldExtensions_6.D.exi_109 (k := k) S.prime
  obtain ⟨O, hO⟩ := ValuedFieldExtensions_6.D.exists_maximal_ideal_of_valuation z h (hz ▸ h')
  exact ⟨K, _, _, hK, z, O, hz, hO⟩
theorem local_condition_independent_of_realization (l : ℕ) {D : Ideal S.R} {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁]
    [IsAlgClosed Ω₁] [Field Ω₂] [Algebra k Ω₂] [IsAlgClosed Ω₂] {y₁ : S.ι → Ω₁} {y₂ : S.ι → Ω₂}
    {O₁ : ValuationSubring Ω₁} {O₂ : ValuationSubring Ω₂} (h₁ : S.GeneralPosition_1 y₁) (h₂ : S.GeneralPosition_1 y₂)
    (c₁ : valuation_relation_condition O₁ y₁ D) (c₂ : valuation_relation_condition O₂ y₂ D) :
    (S.mab_100 O₁ l y₁).ncard = (S.mab_100 O₂ l y₂).ncard := by
  obtain ⟨h_arg_3901, _, _, _, f₁, ⟨f₂⟩⟩ := exists_common_extension_embedding (k := k) Ω₁ Ω₂
  obtain ⟨P₁, hP₁⟩ := exists_valuation_subring_extension f₁.toRingHom O₁
  obtain ⟨P₂, hP₂⟩ := exists_valuation_subring_extension f₂.toRingHom O₂
  have g₁ : S.GeneralPosition_1 (f₁ ∘ y₁) := (S.annihilator_comp_algebra_map f₁ y₁).trans h₁
  have g₂ : S.GeneralPosition_1 (f₂ ∘ y₂) := (S.annihilator_comp_algebra_map f₂ y₂).trans h₂
  obtain ⟨τ, hτ⟩ := ValuedFieldExtensions_6.D.algebraic_adjoin_of_dimension_gap (g₁.trans g₂.symm)
  have e₁ := S.iterated_valuation_relation_map hS f₁ hP₁ l h₁
  have e₂ := S.iterated_valuation_relation_map hS f₂ hP₂ l h₂
  have hc : (P₁.comap τ.symm.toAlgHom.toRingHom).comap τ.toAlgHom.toRingHom = P₁ := by
    ext a; simp [ValuationSubring.mem_comap]
  have e₃ := S.iterated_valuation_relation_map hS τ.toAlgHom hc l g₁
  have d₁ := S.valuation_relation_map τ.toAlgHom hc (S.valuation_relation_map f₁ hP₁ c₁)
  have d₂ := S.valuation_relation_map f₂ hP₂ c₂
  have hτ' : (τ.toAlgHom : h_arg_3901 → h_arg_3901) ∘ (f₁ ∘ y₁) = f₂ ∘ y₂ := hτ
  rw [hτ'] at e₃ d₁
  rw [← e₁, ← e₂, ← e₃]
  exact le_antisymm (S.valuation_fiber_card_bound hS l g₂ d₂ d₁) (S.valuation_fiber_card_bound hS l g₂ d₁ d₂)
theorem exists_ratfunc_local_filtration (l : ℕ) {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) :
    ∃ e, 0 < e ∧ e ≤ S.d ^ (l * S.n) ∧ S.Loc l D e ∧ ∀ e', S.Loc l D e' → e' = e := by
  obtain ⟨Ω₀, _, _, _, y₀, h_loc_21430, hg₀, hc₀⟩ := S.exists_general_point_with_center h h'
  have hfin : (S.mab_100 h_loc_21430 l y₀).Finite :=
    (S.exists_finite_field_parameters l (S.cont_diff_at_complex_linear_apply^[l] y₀)).subset fun y' hy' => by exact ⟨hy'.1, hy'.2.1⟩
  have hmem : y₀ ∈ S.mab_100 h_loc_21430 l y₀ := ⟨hg₀.ge, rfl, fun i => by simp⟩
  refine ⟨(S.mab_100 h_loc_21430 l y₀).ncard, (Set.ncard_pos hfin).2 ⟨_, hmem⟩, ?_, ?_, ?_⟩
  · exact (Set.ncard_le_ncard (fun y' hy' => by exact ⟨hy'.1, hy'.2.1⟩) (S.exists_finite_field_parameters l _)).trans
      (S.integral_adjoin_transfer_1 l _)
  · intro Ω _ _ _ y O hy hO
    exact S.local_condition_independent_of_realization hS l hy hg₀ hO hc₀
  · intro e' lie_bracket_eq_zero_of_ne
    exact (lie_bracket_eq_zero_of_ne Ω₀ y₀ h_loc_21430 hg₀ hc₀).symm
omit hS in
theorem coeff_prod_linear_mem {T : Type} (B : Subring Ω) (s : Finset T) (f : T → Ω) (h : ∀ y ∈ s, f y ∈ B) (n : ℕ) :
    (∏ y ∈ s, (Polynomial.X - Polynomial.C (f y))).coeff n ∈ B := by
  have : ∏ y ∈ s, (Polynomial.X - Polynomial.C (f y)) ∈ Polynomial.lifts B.subtype := prod_mem fun y hy =>
    (Polynomial.mem_lifts _).2 ⟨Polynomial.X - Polynomial.C ⟨f y, h y hy⟩, by simp⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 this
  rw [← hq, Polynomial.coeff_map]; exact (q.coeff n).2

theorem map_fiber_polynomial_eq_prod [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.GeneralPosition_1 z) (θ : S.R) : ∃ χ : Polynomial S.R, χ.Monic ∧
    χ.natDegree = S.d ^ (l * S.n) ∧ χ.map (aeval z : S.R →ₐ[k] Ω).toRingHom =
      ∏ y ∈ (S.exists_finite_field_parameters l z).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ y ∈ (S.exists_finite_field_parameters l z).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) := ⟨_, rfl⟩
  have hT : ∀ {y}, y ∈ (S.exists_finite_field_parameters l z).toFinset ↔ S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[l] y = z := (S.exists_finite_field_parameters l z).mem_toFinset
  have hst : ∀ (τ : Ω ≃ₐ[S.exists_bounded_conjugate_fields z] Ω), ∀ y ∈ (S.exists_finite_field_parameters l z).toFinset, τ ∘ y ∈ (S.exists_finite_field_parameters l z).toFinset :=
    fun τ y hy => hT.2 ⟨(hT.1 hy).1.trans (spanning_family_vanishing_criterion.quadratic_annihilator_comp_alg_hom (τ.restrictScalars k).toAlgHom y).ge,
      (spanning_family_vanishing_criterion.iterate_comp_embedding_1 S (τ.restrictScalars k).toAlgHom y l).trans (by
        rw [(hT.1 hy).2]; exact funext fun i => τ.commutes (spanning_family_vanishing_criterion.exists_prime_le_of_derivative_det_not_mem k z i))⟩
  have hfix : ∀ (τ : Ω ≃ₐ[S.exists_bounded_conjugate_fields z] Ω) n, τ (p.coeff n) = p.coeff n := fun τ n => by
    have : p.map (τ : Ω →+* Ω) = p := by
      rw [hp, Polynomial.map_prod]
      refine Finset.prod_bij (fun y _ => τ ∘ y) (hst τ) (fun a _ b _ h => τ.injective.comp_left h)
        (fun b hb => ⟨τ.symm ∘ b, hst τ.symm b hb, funext fun i => τ.apply_symm_apply _⟩) fun a _ => ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact congrArg (fun c => Polynomial.X - Polynomial.C c) (spanning_family_vanishing_criterion.aeval_comp_alg_hom (τ.restrictScalars k).toAlgHom a θ).symm
    exact (Polynomial.coeff_map (τ : Ω →+* Ω) n).symm.trans (congrArg (·.coeff n) this)
  have hF : ∀ n, p.coeff n ∈ S.exists_bounded_conjugate_fields z := fun n => by
    have hs : p.coeff n ∈ separableClosure (S.exists_bounded_conjugate_fields z) Ω := by
      rw [hp]
      refine coeff_prod_linear_mem (separableClosure (S.exists_bounded_conjugate_fields z) Ω).toSubring _ _ (fun y hy => ?_) n
      have : aeval y θ ∈ Algebra.adjoin k (Set.range y) := by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨θ, rfl⟩
      refine Algebra.adjoin_le (S := ((separableClosure (S.exists_bounded_conjugate_fields z) Ω).restrictScalars k).toSubalgebra) ?_ this
      rintro _ ⟨i, rfl⟩
      have := (S.minpoly_coordinate_degree_le hS (hT.1 hy).1 l i).1
      rwa [(hT.1 hy).2] at this
    have h1 := D.iterate_relative_rank_bound (k := S.exists_bounded_conjugate_fields z) (fun _ : Unit => p.coeff n) fun _ => hs
    replace h1 := h1.symm.trans (Set.ncard_eq_one.2 ⟨fun _ => p.coeff n, Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, rfl⟩, by
      rintro _ ⟨τ, rfl⟩; exact funext fun _ => hfix τ n⟩⟩)
    have h2 : p.coeff n ∈ adjoin (S.exists_bounded_conjugate_fields z) (Set.range fun _ : Unit => p.coeff n) := subset_adjoin _ _ ⟨(), rfl⟩
    rw [finrank_eq_one_iff.1 h1] at h2
    obtain ⟨c, hc⟩ := mem_bot.1 h2
    exact hc ▸ c.2
  have hl : p ∈ Polynomial.lifts (aeval z : S.R →ₐ[k] Ω).toRingHom := (Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨P, hP⟩ := spanning_family_vanishing_criterion.exists_polynomial_of_integral (y := spanning_family_vanishing_criterion.exists_prime_le_of_derivative_det_not_mem k z) (a := ⟨p.coeff n, hF n⟩)
      (by rw [spanning_family_vanishing_criterion.annihilator_eq_of_overfield, hz]; exact S.normal) (spanning_family_vanishing_criterion.adjoin_descended_relation_eq_top z) ((D.is_integral_iff_polynomial_expansion _ _).2 fun O' h_loc_12522 => by
        obtain ⟨O, rfl, -⟩ := exists_valuation_extension_of_independent O' (Empty.elim : Empty → Ω) algebraicIndependent_empty_type
        have o : Over k O := fun c => h_loc_12522 _ (Subalgebra.algebraMap_mem _ c)
        change p.coeff n ∈ O.toSubring
        rw [hp]
        exact coeff_prod_linear_mem _ _ _ (fun y hy => spanning_family_vanishing_criterion.aeval_mem_of_integral_coeffs o (S.mem_subring_of_iterate l (hT.1 hy).1 O o (by
          rw [(hT.1 hy).2]; exact fun i => h_loc_12522 _ (Algebra.subset_adjoin ⟨i, rfl⟩))) θ) n)
    exact ⟨P, (spanning_family_vanishing_criterion.aeval_comp_alg_hom (adjoin k (Set.range z)).val (spanning_family_vanishing_criterion.exists_prime_le_of_derivative_det_not_mem k z) P).trans (congrArg Subtype.val hP)⟩
  obtain ⟨χ, h1, h2, h3⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl
    (hp ▸ Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _)
  refine ⟨χ, h3, ?_, h1.trans hp⟩
  rw [h2, hp, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _, ← S.ncard_iterate_fiber hS l hz,
    Set.ncard_eq_toFinset_card _ (S.exists_finite_field_parameters l z)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

theorem exists_monic_polynomial_on_iterated_fibers (l : ℕ) (θ : S.R) : ∃ χ : Polynomial S.R, χ.Monic ∧ χ.natDegree = S.d ^ (l * S.n) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (z : S.ι → Ω) (e : (S.ι → Ω) → ℕ), S.power_series_evaluation_condition z →
      (∀ y, S.power_series_evaluation_condition y → S.cont_diff_at_complex_linear_apply^[l] y = z → S.Loc l (eval_eq_zero_of_mapped_theta_vanishing k y) (e y)) → χ.map (aeval z : S.R →ₐ[k] Ω).toRingHom =
        ∏ y ∈ (S.exists_finite_field_parameters l z).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) ^ e y := by
  classical
  obtain ⟨L, _, _, _, z₀, hz₀⟩ := D.exi_109 S.prime
  obtain ⟨χ, h1, h2, h3⟩ := S.map_fiber_polynomial_eq_prod hS l hz₀ θ
  refine ⟨χ, h1, h2, fun Ω _ _ _ z e hz he => ?_⟩
  have hT : ∀ {y}, y ∈ (S.exists_finite_field_parameters l z₀).toFinset ↔ S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[l] y = z₀ := (S.exists_finite_field_parameters l z₀).mem_toFinset
  have hT' : ∀ {y}, y ∈ (S.exists_finite_field_parameters l z).toFinset ↔ S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[l] y = z := (S.exists_finite_field_parameters l z).mem_toFinset
  let f := (aeval z₀ : S.R →ₐ[k] L).toRingHom
  let ξ : f.range →+* Ω := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
    ⟨(aeval z : S.R →ₐ[k] Ω).toRingHom, fun P hP => hz (hz₀.le (congrArg Subtype.val hP))⟩
  have hξ : ∀ P, ξ (f.rangeRestrict P) = aeval z P := fun P => RingHom.liftOfRightInverse_comp_apply _ _ _ _ P
  obtain ⟨O, hle, ρ, r1, r2⟩ := exists_residue_map f.range ξ
  have o : Over k O := fun c => hle ⟨C c, aeval_C _ c⟩
  have hρ : ∀ c, ρ ⟨_, o c⟩ = algebraMap k Ω c := fun c => by
    have := (r1 (f.rangeRestrict (C c))).trans (hξ _)
    rw [aeval_C] at this
    rw [← this]; congr 1; exact Subtype.ext (aeval_C _ c).symm
  have h_mem_1145 : ∀ i, z₀ i ∈ O := fun i => hle ⟨X i, aeval_X _ i⟩
  let r : L → Ω := fun a => if h : a ∈ O then ρ ⟨a, h⟩ else 0
  have hr : ∀ {a} (h : a ∈ O), r a = ρ ⟨a, h⟩ := fun h => dif_pos h
  have exi_115 : ∀ {y : S.ι → L}, (∀ i, y i ∈ O) → ∀ P : S.R, aeval (r ∘ y) P = r (aeval y P) := fun {y} hy P => by
    rw [hr (spanning_family_vanishing_criterion.aeval_mem_of_integral_coeffs o hy P), polynomial_relation_over_subring O o ρ hρ y hy P _ _ rfl]
    congr 2; exact funext fun i => hr (hy i)
  have h_loc_20426 : r ∘ z₀ = z := funext fun i => by
    have := (r1 (f.rangeRestrict (X i))).trans (hξ _)
    rw [aeval_X] at this
    rw [← this, Function.comp, hr (h_mem_1145 i)]; congr 1; exact Subtype.ext (aeval_X _ i).symm
  have hO : ∀ {y}, y ∈ (S.exists_finite_field_parameters l z₀).toFinset → ∀ i, y i ∈ O := fun hy =>
    S.mem_subring_of_iterate l (hT.1 hy).1 O o ((hT.1 hy).2.symm ▸ h_mem_1145)
  have hc : ∀ {y : S.ι → L}, (∀ i, y i ∈ O) → valuation_relation_condition O y (eval_eq_zero_of_mapped_theta_vanishing k (r ∘ y)) := fun hy => ⟨o, hy, fun P => by
    change aeval _ P = 0 ↔ _
    rw [exi_115 hy, hr (spanning_family_vanishing_criterion.aeval_mem_of_integral_coeffs o hy P), r2]⟩
  obtain ⟨G, hG⟩ := spanning_family_vanishing_criterion.polynomial_pair_coefficient_bound S l
  have hm : ∀ y ∈ (S.exists_finite_field_parameters l z₀).toFinset, r ∘ y ∈ (S.exists_finite_field_parameters l z).toFinset := fun y hy => hT'.2
    ⟨fun P hP => ((hc (hO hy)).2.2 P).2 (by rw [show aeval y P = 0 from (hT.1 hy).1 hP, map_zero]; exact zero_lt_one), by
      rw [← hG, ← h_loc_20426, ← (hT.1 hy).2, ← hG]; exact funext fun i => exi_115 (hO hy) _⟩
  have h_loc_10644 : ∀ (θ : S.R) (χ : Polynomial S.R), χ.map f =
      ∏ y ∈ (S.exists_finite_field_parameters l z₀).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) →
      χ.map (aeval z : S.R →ₐ[k] Ω).toRingHom =
        ∏ y ∈ (S.exists_finite_field_parameters l z₀).toFinset, (Polynomial.X - Polynomial.C (aeval (r ∘ y) θ)) := fun θ χ h => by
    let g : S.R →+* O := f.codRestrict O fun P => spanning_family_vanishing_criterion.aeval_mem_of_integral_coeffs o h_mem_1145 P
    have e1 : χ.map g = ∏ y ∈ (S.exists_finite_field_parameters l z₀).toFinset.attach,
        (Polynomial.X - Polynomial.C (⟨aeval y.1 θ, spanning_family_vanishing_criterion.aeval_mem_of_integral_coeffs o (hO y.2) θ⟩ : O)) := by
      apply Polynomial.map_injective O.subtype O.subtype_injective
      rw [Polynomial.map_map, Polynomial.map_prod]
      refine h.trans ((Finset.prod_attach _ _).symm.trans (Finset.prod_congr rfl fun y _ => ?_))
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
    have e2 : (aeval z : S.R →ₐ[k] Ω).toRingHom = ρ.comp g :=
      RingHom.ext fun P => ((r1 (f.rangeRestrict P)).trans (hξ P)).symm
    rw [e2, ← Polynomial.map_map, e1, Polynomial.map_prod, ← Finset.prod_attach (S.exists_finite_field_parameters l z₀).toFinset]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, exi_115 (hO y.2), hr]
  have hsur : ∀ w ∈ (S.exists_finite_field_parameters l z).toFinset, ∃ y ∈ (S.exists_finite_field_parameters l z₀).toFinset, r ∘ y = w := fun w hw => by
    obtain ⟨c, hc⟩ := D.exists_index_of_distinct_coordinates (k := k) _ (S.exists_finite_field_parameters l z)
    obtain ⟨ψ, -, -, hψ⟩ := S.map_fiber_polynomial_eq_prod hS l hz₀ (∑ i, c i • X i)
    obtain ⟨y₁, a1, a2⟩ := S.exists_iterated_preimage l (y := z₀) hz₀.ge
    have key : ∀ (K : Type) [Field K] [Algebra k K] (y : S.ι → K), aeval y (ψ.eval₂ (aeval G : S.R →ₐ[k] S.R).toRingHom
        (∑ i, c i • X i)) = (ψ.map (aeval (S.cont_diff_at_complex_linear_apply^[l] y) : S.R →ₐ[k] K).toRingHom).eval (aeval y (∑ i, c i • X i : S.R)) := by
      intro K _ _ y
      refine (Polynomial.hom_eval₂ ψ _ (aeval y : S.R →ₐ[k] K).toRingHom _).trans ?_
      rw [Polynomial.eval_map, ← hG]
      congr 1
      exact RingHom.ext fun P => comp_aeval_apply G (aeval y) P
    have evr_100 : ψ.eval₂ (aeval G : S.R →ₐ[k] S.R).toRingHom (∑ i, c i • X i) ∈ S.I :=
      ((S.general_position_iterate_iff_3 l a1).1 (a2.symm ▸ hz₀)).le ((key L y₁).trans (by
        rw [a2, hψ, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (hT.2 ⟨a1, a2⟩) (by
          rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self])))
    have blm_100 := (key Ω w).symm.trans ((hT'.1 hw).1 evr_100)
    rw [(hT'.1 hw).2, h_loc_10644 _ ψ hψ, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at blm_100
    obtain ⟨y, hy, def_100⟩ := blm_100
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at def_100
    simp only [map_sum, map_smul, aeval_X] at def_100
    exact ⟨y, hy, hc (hT'.1 (hm y hy)) (hT'.1 hw) def_100.symm⟩
  rw [h_loc_10644 θ χ h3, ← Finset.prod_fiberwise_of_maps_to hm]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [Finset.prod_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2], Finset.prod_const]
  congr 1
  obtain ⟨y, hy, rfl⟩ := hsur w hw
  rw [← he _ (hT'.1 hw).1 (hT'.1 hw).2 L y O ((S.general_position_iterate_iff_3 l (hT.1 hy).1).1 ((hT.1 hy).2.symm ▸ hz₀)) (hc (hO hy)),
    ← Set.ncard_coe_finset]
  congr 1
  ext y'
  rw [Finset.mem_coe, Finset.mem_filter, mab_100, Set.mem_setOf_eq, (hT.1 hy).2, ← and_assoc, ← hT]
  refine and_congr_right fun hy' => funext_iff.trans (forall_congr' fun i => ?_)
  rw [Function.comp, Function.comp, hr (hO hy' i), hr (hO hy i), ← sub_eq_zero, ← map_sub, r2]; rfl

omit hS in
theorem root_multiplicity_prod_linear_powers {T K : Type} [Field K] [DecidableEq K] (s : Finset T) (f : T → K) (e : T → ℕ)
    (b : K) : (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a)) ^ e a).rootMultiplicity b =
      ∑ a ∈ s, if f a = b then e a else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.rootMultiplicity_mul, ih, Finset.sum_insert ha]
    · congr 1
      split_ifs with h
      · subst h; exact Polynomial.rootMultiplicity_X_sub_C_pow _ _
      · apply Polynomial.rootMultiplicity_eq_zero
        rw [Polynomial.IsRoot.def]
        simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact fun h' => h (sub_eq_zero.mp (pow_eq_zero_iff'.mp h').1).symm
    · exact mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
        (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))

omit hS in
theorem root_multiplicity_prod_le {T K : Type} [Field K] [DecidableEq K] (s : Finset T) (f : T → K)
    (e : T → ℕ) (Λ : ℕ) (hf : Set.InjOn f s) (he : ∀ a ∈ s, e a ≤ Λ) (b : K) :
    (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a)) ^ e a).rootMultiplicity b ≤ Λ := by
  rw [root_multiplicity_prod_linear_powers]
  by_cases hb : ∃ a ∈ s, f a = b
  · obtain ⟨a, ha, hab⟩ := hb
    rw [Finset.sum_eq_single a]
    · rw [if_pos hab]; exact he a ha
    · intro c hc hca
      rw [if_neg]
      intro hcb
      exact hca (hf hc ha (hcb.trans hab.symm))
    · intro h; exact absurd ha h
  · rw [Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro a ha; rw [if_neg]; exact fun h => hb ⟨a, ha, h⟩

omit hS in
theorem fiber_ncard_le_root_multiplicity {T K : Type} [Field K] [DecidableEq K] (s : Finset T) (f : T → K)
    (e : T → ℕ) (he : ∀ a ∈ s, 0 < e a) (b : K) (t : Set T)
    (ht : ∀ a ∈ t, a ∈ s ∧ f a = b) :
    t.ncard ≤ (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a)) ^ e a).rootMultiplicity b := by
  classical
  rw [root_multiplicity_prod_linear_powers, ← Finset.sum_filter]
  calc t.ncard ≤ (s.filter fun a => f a = b).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun a ha => by simpa using ht a ha) (Finset.finite_toSet _)
    _ = ∑ a ∈ s.filter (fun a => f a = b), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun a ha => he a (Finset.mem_filter.mp ha).1

omit hS in
theorem evaluation_ideal_is_prime_1 {T L : Type} [Field L] [Algebra k L] (y : T → L) : (eval_eq_zero_of_mapped_theta_vanishing k y).IsPrime :=
  RingHom.ker_isPrime _

omit hS in
theorem vanishing_ideal_iterate (l : ℕ) (y : S.ι → Ω) :
    eval_eq_zero_of_mapped_theta_vanishing k (S.cont_diff_at_complex_linear_apply^[l] y) = S.push^[l] (eval_eq_zero_of_mapped_theta_vanishing k y) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply' S.cont_diff_at_complex_linear_apply, Function.iterate_succ_apply' S.push, S.annihilation_of_stable_ideal, ih]

omit hS in
theorem iterate_preserves_point_condition (l : ℕ) {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) : S.power_series_evaluation_condition (S.cont_diff_at_complex_linear_apply^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih => rw [Function.iterate_succ_apply' S.cont_diff_at_complex_linear_apply]; exact ih.cont_diff_at_complex_linear_apply

omit hS in
theorem mem_iterate_push_iff (l : ℕ) (P : Ideal S.R) (ρ : S.R) :
    ρ ∈ S.push^[l] P ↔ (⇑(bind₁ S.F))^[l] ρ ∈ P := by
  induction l generalizing P with
  | zero => exact Iff.rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply S.push, ih, Function.iterate_succ_apply' (⇑(bind₁ S.F))]
    exact Iff.rfl

omit hS in
theorem aeval_iterate_bind (l : ℕ) (y : S.ι → Ω) (ρ : S.R) :
    aeval y ((⇑(bind₁ S.F))^[l] ρ) = aeval (S.cont_diff_at_complex_linear_apply^[l] y) ρ := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply' (⇑(bind₁ S.F)), aeval_bind₁]
    exact ih (S.cont_diff_at_complex_linear_apply y)

omit hS in
theorem iterate_comp_alg_hom {L : Type} [Field L] [Algebra k L] (φ : Ω →ₐ[k] L) (l : ℕ)
    (y : S.ι → Ω) : S.cont_diff_at_complex_linear_apply^[l] (φ ∘ y) = φ ∘ S.cont_diff_at_complex_linear_apply^[l] y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    have h1 : S.cont_diff_at_complex_linear_apply (φ ∘ y) = φ ∘ S.cont_diff_at_complex_linear_apply y := by
      funext i
      exact (MvPolynomial.comp_aeval_apply y φ (S.F i)).symm
    rw [Function.iterate_succ_apply, h1, ih]
    rfl

omit hS in
theorem evaluation_ideal_comp_embedding {L : Type} [Field L] [Algebra k L] (φ : Ω →ₐ[k] L)
    (y : S.ι → Ω) :
    eval_eq_zero_of_mapped_theta_vanishing k (φ ∘ y) = eval_eq_zero_of_mapped_theta_vanishing k y := by
  ext P
  show aeval (fun i => φ (y i)) P = 0 ↔ aeval y P = 0
  rw [← MvPolynomial.comp_aeval_apply]
  exact map_eq_zero_iff φ (RingHom.injective φ.toRingHom)

omit hS in
theorem aeval_mem_valuation_subring_of_forall_mem_2 {T L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (y : T → L) (hy : ∀ i, y i ∈ O) (Q : MvPolynomial T k) :
    aeval y Q ∈ O := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hO a
  | add p q hp hq => rw [map_add]; exact O.add_mem _ _ hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hp (hy i)

omit hS in
theorem adjoin_subset_valuation_subring {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (s : Set L) (hs : s ⊆ O) : ∀ a ∈ Algebra.adjoin k s, a ∈ O := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hs hx
  | algebraMap r => exact hO r
  | add _ _ _ _ hx hy => exact O.add_mem _ _ hx hy
  | mul _ _ _ _ hx hy => exact O.mul_mem _ _ hx hy

omit hS in
theorem mem_valuation_subring_of_iterate {L : Type} [Field L] [Algebra k L] (A : ValuationSubring L)
    (hA : Over k A) (j : ℕ) (w : S.ι → L) (hw : S.power_series_evaluation_condition w) (h : ∀ i, S.cont_diff_at_complex_linear_apply^[j] w i ∈ A)
    (i : S.ι) : w i ∈ A := by
  induction j generalizing w i with
  | zero => exact h i
  | succ j ih =>
    have h1 : ∀ i, S.cont_diff_at_complex_linear_apply w i ∈ A := fun i => ih (S.cont_diff_at_complex_linear_apply w) hw.cont_diff_at_complex_linear_apply h i
    exact (ValuedFieldExtensions_6.D.is_integral_iff_polynomial_expansion _ (w i)).mp (S.coordinate_algebraic_over_generated_algebra hw i) A
      (adjoin_subset_valuation_subring A hA _ (by rintro _ ⟨i, rfl⟩; exact h1 i))

omit hS in
theorem valuation_sub_linear_combinations_lt_one {L : Type} [Field L] [Algebra k L] (A : ValuationSubring L) (hA : Over k A)
    (c : S.ι → k) (w u : S.ι → L) (h : ∀ i, A.valuation (w i - u i) < 1) :
    A.valuation (∑ i, c i • w i - ∑ i, c i • u i) < 1 := by
  rw [← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [← smul_sub, Algebra.smul_def, Valuation.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (A.valuation_le_one ⟨_, hA (c i)⟩)) (h i)

omit hS in
theorem exists_dominating_valuation_extension {K L : Type} [Field K] [Field L] [Algebra K L] (O : ValuationSubring K) :
    ∃ A : ValuationSubring L, (∀ x ∈ O, algebraMap K L x ∈ A) ∧
      ∀ x ∈ O, O.valuation x < 1 → A.valuation (algebraMap K L x) < 1 := by
  obtain ⟨A, hA, hloc⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap K L).comp O.subtype)
  refine ⟨A, fun x hx => hA ⟨x, hx⟩, fun x hx wed_100 => ?_⟩
  have h1 : ¬ IsUnit (⟨x, hx⟩ : O) := by
    rw [O.valuation_eq_one_iff]; exact ne_of_lt wed_100
  rcases A.valuation_lt_one_or_eq_one ⟨algebraMap K L x, hA ⟨x, hx⟩⟩ with h3 | h3
  · exact h3
  · exact absurd (hloc.map_nonunit _ ((A.valuation_eq_one_iff _).mpr h3)) h1

theorem exists_open_multiplicity_bound {l Λ : ℕ} {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) (hΛ : ∀ D' e, D'.IsPrime → S.I ≤ D' →
    S.push^[l] D' = D → S.Loc l D' e → e ≤ Λ) : ∃ ρ ∉ D, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω)
      (O : ValuationSubring Ω) (P), S.power_series_evaluation_condition y → valuation_relation_condition O y P → ρ ∉ S.push^[l] P → (S.mab_100 O l y).ncard ≤ Λ := by
  classical
  obtain ⟨K, _, _, _, z, hz⟩ := ValuedFieldExtensions_6.D.exi_109 h
  have hfin := S.exists_finite_field_parameters l z
  obtain ⟨c, hc⟩ := ValuedFieldExtensions_6.D.exists_index_of_distinct_coordinates (k := k) _ hfin
  obtain ⟨θ, h_loc_5400⟩ : ∃ θ : S.R, ∀ (L : Type) [Field L] [Algebra k L] (w : S.ι → L),
      aeval w θ = ∑ i, c i • w i :=
    ⟨∑ i, MvPolynomial.C (c i) * X i, fun L _ _ w => by simp [Algebra.smul_def]⟩
  obtain ⟨χ, h_monic_49, -, hχ⟩ := S.exists_monic_polynomial_on_iterated_fibers hS l θ
  have hE : ∀ (L : Type) [Field L] [Algebra k L] (w : S.ι → L), S.power_series_evaluation_condition w →
      ∃ e, S.Loc l (eval_eq_zero_of_mapped_theta_vanishing k w) e ∧ 0 < e := by
    intro L _ _ w hw
    obtain ⟨e, he, -, hl, -⟩ := S.exists_ratfunc_local_filtration hS l (evaluation_ideal_is_prime_1 w) hw
    exact ⟨e, hl, he⟩
  let E : (S.ι → K) → ℕ := fun w => if hw : S.power_series_evaluation_condition w then Classical.choose (hE K w hw) else 0
  have h_loc_1938 : ∀ w, S.power_series_evaluation_condition w → S.cont_diff_at_complex_linear_apply^[l] w = z → S.Loc l (eval_eq_zero_of_mapped_theta_vanishing k w) (E w) := by
    intro w hw _
    simp only [E, dif_pos hw]
    exact (Classical.choose_spec (hE K w hw)).1
  have h_loc_2080 : S.power_series_evaluation_condition z := by show S.I ≤ eval_eq_zero_of_mapped_theta_vanishing k z; rw [hz]; exact h'
  have h_loc_22417 := hχ K z E h_loc_2080 h_loc_1938
  obtain ⟨ρ, hρ, h_loc_17569⟩ := ValuedFieldExtensions_6.D.exists_open_root_multiplicity_bound (aeval z : S.R →ₐ[k] K).toRingHom χ h_monic_49 Λ (by
    intro a
    rw [h_loc_22417]
    refine root_multiplicity_prod_le _ _ _ Λ ?_ ?_ a
    · intro w hw w' hw' heq
      have hw1 := (S.exists_finite_field_parameters l z).mem_toFinset.mp hw
      have exists_norm_reduction := (S.exists_finite_field_parameters l z).mem_toFinset.mp hw'
      apply hc hw1 exists_norm_reduction
      have e1 := h_loc_5400 K w
      have e2 := h_loc_5400 K w'
      simp only at heq ⊢
      rw [← e1, ← e2]
      exact heq
    · intro w hw
      have hw := (S.exists_finite_field_parameters l z).mem_toFinset.mp hw
      exact hΛ _ _ (evaluation_ideal_is_prime_1 w) hw.1 (by rw [← vanishing_ideal_iterate, hw.2, hz])
        (h_loc_1938 w hw.1 hw.2))
  refine ⟨ρ, fun hmem => hρ ?_, ?_⟩
  · rw [← hz] at hmem
    simpa [eval_eq_zero_of_mapped_theta_vanishing] using hmem
  intro Ω' _ _ y O P hy hP h_loc_654
  obtain ⟨A, h_measurable_7, hAv⟩ := exists_dominating_valuation_extension (L := AlgebraicClosure Ω') O
  let ι' : Ω' →ₐ[k] AlgebraicClosure Ω' :=
    IsScalarTower.toAlgHom k Ω' (AlgebraicClosure Ω')
  have hι' : ∀ x, ι' x = algebraMap Ω' (AlgebraicClosure Ω') x := fun x => rfl
  have h_loc_852 : Over k O := hP.1
  have h_mem_1530 : ∀ i, y i ∈ O := hP.2.1
  have h_loc_2316 : Over k A := fun r => by
    have := h_measurable_7 _ (h_loc_852 r)
    rwa [← IsScalarTower.algebraMap_apply] at this
  have hyb : S.power_series_evaluation_condition (ι' ∘ y) := by
    show S.I ≤ eval_eq_zero_of_mapped_theta_vanishing k (ι' ∘ y)
    rw [evaluation_ideal_comp_embedding]
    exact hy
  have h_mem_885 : ∀ i, (ι' ∘ y) i ∈ A := fun i => h_measurable_7 _ (h_mem_1530 i)
  have h_loc_1403 : S.power_series_evaluation_condition (S.cont_diff_at_complex_linear_apply^[l] (ι' ∘ y)) := iterate_preserves_point_condition S l hyb
  have h_mem_2512 : ∀ i, S.cont_diff_at_complex_linear_apply^[l] (ι' ∘ y) i ∈ A := fun i => by
    have := aeval_mem_valuation_subring_of_forall_mem_2 A h_loc_2316 _ h_mem_885 ((⇑(bind₁ S.F))^[l] (X i))
    rwa [aeval_iterate_bind, aeval_X] at this
  have h_loc_10670 : ∀ w, S.power_series_evaluation_condition w → S.cont_diff_at_complex_linear_apply^[l] w = S.cont_diff_at_complex_linear_apply^[l] (ι' ∘ y) → ∀ i, w i ∈ A :=
    fun w hw exists_norm_reduction i => mem_valuation_subring_of_iterate S A h_loc_2316 l w hw (by rw [exists_norm_reduction]; exact h_mem_2512) i
  let E' : (S.ι → AlgebraicClosure Ω') → ℕ := fun w =>
    if hw : S.power_series_evaluation_condition w then Classical.choose (hE _ w hw) else 0
  have h_loc_20681 : ∀ w, S.power_series_evaluation_condition w → S.cont_diff_at_complex_linear_apply^[l] w = S.cont_diff_at_complex_linear_apply^[l] (ι' ∘ y) →
      S.Loc l (eval_eq_zero_of_mapped_theta_vanishing k w) (E' w) := by
    intro w hw _
    simp only [E', dif_pos hw]
    exact (Classical.choose_spec (hE _ w hw)).1
  have h_lt_230 : ∀ w, S.power_series_evaluation_condition w → 0 < E' w := by
    intro w hw
    simp only [E', dif_pos hw]
    exact (Classical.choose_spec (hE _ w hw)).2
  have h_loc_4290 := hχ (AlgebraicClosure Ω') (S.cont_diff_at_complex_linear_apply^[l] (ι' ∘ y)) E' h_loc_1403 h_loc_20681
  have h_iff_13 : ∀ Q : S.R, aeval (S.cont_diff_at_complex_linear_apply^[l] (ι' ∘ y)) Q ∈ A :=
    aeval_mem_valuation_subring_of_forall_mem_2 A h_loc_2316 _ h_mem_2512
  obtain ⟨K2, _, _, red, -, -, h_loc_10644, -⟩ := ValuedFieldExtensions_6.D.exists_surjective_residue_map_1 A h_loc_2316
  let ev : S.R →+* A :=
    { toFun := fun Q => ⟨aeval (S.cont_diff_at_complex_linear_apply^[l] (ι' ∘ y)) Q, h_iff_13 Q⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  let g : (S.ι → AlgebraicClosure Ω') → A := fun w =>
    if hw : aeval w θ ∈ A then ⟨aeval w θ, hw⟩ else 0
  have hg : ∀ w, (∀ i, w i ∈ A) → (g w : AlgebraicClosure Ω') = aeval w θ := by
    intro w hw
    simp only [g, dif_pos (aeval_mem_valuation_subring_of_forall_mem_2 A h_loc_2316 w hw θ)]
  have exi_115 : χ.map ev = ∏ w ∈ (S.exists_finite_field_parameters l (S.cont_diff_at_complex_linear_apply^[l] (ι' ∘ y))).toFinset,
      (Polynomial.X - Polynomial.C (g w)) ^ (E' w) := by
    apply Polynomial.map_injective A.subtype Subtype.val_injective
    rw [Polynomial.map_map, Polynomial.map_prod]
    have h1 : A.subtype.comp ev = (aeval (S.cont_diff_at_complex_linear_apply^[l] (ι' ∘ y)) : S.R →ₐ[k] _).toRingHom :=
      RingHom.ext fun Q => rfl
    rw [h1, h_loc_4290]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hw' := (S.exists_finite_field_parameters l _).mem_toFinset.mp hw
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      ValuationSubring.coe_subtype, hg w (h_loc_10670 w hw'.1 hw'.2)]
  have hx : aeval (S.cont_diff_at_complex_linear_apply^[l] (ι' ∘ y)) ρ = ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ)) := by
    rw [iterate_comp_alg_hom, aeval_iterate_bind]
    exact (MvPolynomial.comp_aeval_apply (S.cont_diff_at_complex_linear_apply^[l] y) ι' ρ).symm
  have h_ne_zero_776 : (red.comp ev) ρ ≠ 0 := by
    intro h0
    have hlt : A.valuation (aeval (S.cont_diff_at_complex_linear_apply^[l] (ι' ∘ y)) ρ) < 1 := (h_loc_10644 (ev ρ)).mp h0
    rw [hx] at hlt
    have hnot : ¬ O.valuation (aeval y ((⇑(bind₁ S.F))^[l] ρ)) < 1 := by
      rw [← hP.2.2]
      exact fun hm => h_loc_654 ((mem_iterate_push_iff S l P ρ).mpr hm)
    have h_loc_13692 := aeval_mem_valuation_subring_of_forall_mem_2 O h_loc_852 y h_mem_1530 ((⇑(bind₁ S.F))^[l] ρ)
    have hx1 : O.valuation (aeval y ((⇑(bind₁ S.F))^[l] ρ)) = 1 :=
      le_antisymm (O.valuation_le_one ⟨_, h_loc_13692⟩) (not_lt.mp hnot)
    have hx0 : aeval y ((⇑(bind₁ S.F))^[l] ρ) ≠ 0 := by
      intro h_loc_23187
      rw [h_loc_23187, Valuation.map_zero] at hx1
      exact zero_ne_one hx1
    have hxi : (aeval y ((⇑(bind₁ S.F))^[l] ρ))⁻¹ ∈ O :=
      O.mem_of_valuation_le_one _ (by rw [map_inv₀, hx1, inv_one])
    have h1 : A.valuation (ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ))⁻¹) ≤ 1 :=
      A.valuation_le_one ⟨_, h_measurable_7 _ hxi⟩
    have h2 : A.valuation (ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ)) *
        ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ))⁻¹) < 1 := by
      rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) hlt
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one, Valuation.map_one] at h2
    exact lt_irrefl _ h2
  have hbound := h_loc_17569 K2 (red.comp ev) h_ne_zero_776 (red (g (ι' ∘ y)))
  rw [← Polynomial.map_map, exi_115, Polynomial.map_prod] at hbound
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hbound
  refine le_trans ?_ hbound
  have hinj : Function.Injective (fun w : S.ι → Ω' => ι' ∘ w) := fun a b hab =>
    funext fun i => (ι' : Ω' →+* AlgebraicClosure Ω').injective (congrFun hab i)
  rw [← Set.ncard_image_of_injective _ hinj]
  refine fiber_ncard_le_root_multiplicity _ (fun w => red (g w)) E' (fun w hw => h_lt_230 w
    ((S.exists_finite_field_parameters l _).mem_toFinset.mp hw).1) _ _ ?_
  rintro _ ⟨y', ⟨h_loc_16614, h_arg_6639, h_arg_14060⟩, rfl⟩
  have h_mem_1067 : S.power_series_evaluation_condition (ι' ∘ y') := by
    show S.I ≤ eval_eq_zero_of_mapped_theta_vanishing k (ι' ∘ y')
    rw [evaluation_ideal_comp_embedding]
    exact h_loc_16614
  have happ : S.cont_diff_at_complex_linear_apply^[l] (ι' ∘ y') = S.cont_diff_at_complex_linear_apply^[l] (ι' ∘ y) := by
    rw [iterate_comp_alg_hom, iterate_comp_alg_hom, h_arg_6639]
  refine ⟨(S.exists_finite_field_parameters l _).mem_toFinset.mpr ⟨h_mem_1067, happ⟩, ?_⟩
  show red (g (ι' ∘ y')) = red (g (ι' ∘ y))
  rw [← sub_eq_zero, ← map_sub, h_loc_10644]
  have hc1 : ((g (ι' ∘ y') - g (ι' ∘ y) : A) : AlgebraicClosure Ω') =
      aeval (ι' ∘ y') θ - aeval (ι' ∘ y) θ := by
    rw [← hg _ (h_loc_10670 _ h_mem_1067 happ), ← hg _ h_mem_885]
    rfl
  rw [hc1, h_loc_5400, h_loc_5400]
  refine valuation_sub_linear_combinations_lt_one S A h_loc_2316 c _ _ fun i => ?_
  have h_loc_18471 := h_arg_14060 i
  have hmi : y' i - y i ∈ O := O.mem_of_valuation_le_one _ (le_of_lt h_loc_18471)
  have := hAv _ hmi h_loc_18471
  rwa [map_sub] at this
omit hS [IsAlgClosed k] in
theorem resultant_derivative_ne_zero_iff_separable {K : Type} [Field K] {f : Polynomial K} (hf : f.Monic) {N : ℕ}
    (hN : f.natDegree = N) :
    f.resultant (Polynomial.derivative f) N (N - 1) ≠ 0 ↔ f.Separable := by
  have hg : (Polynomial.derivative f).natDegree ≤ N - 1 :=
    hN ▸ Polynomial.natDegree_derivative_le f
  obtain ⟨j, hj⟩ : ∃ j, N - 1 = (Polynomial.derivative f).natDegree + j :=
    ⟨_, (Nat.add_sub_cancel' hg).symm⟩
  rw [hj, Polynomial.resultant_add_right_deg _ _ _ _ j le_rfl]
  have h1 : f.coeff N = 1 := hN ▸ hf.coeff_natDegree
  rw [h1, one_pow, one_mul, ← hN, ← isUnit_iff_ne_zero,
    Polynomial.isUnit_resultant_iff_isCoprime hf]
  rfl

omit hS [IsAlgClosed k] in
theorem valuation_subring_closed_aeval_1 {ι : Type} (O : ValuationSubring Ω) (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

theorem cardinality_and_separated_critical_values : ∃ Δ ∉ S.I, (∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (z : S.ι → Ω), S.power_series_evaluation_condition z →
    aeval z Δ ≠ 0 → {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply y = z}.ncard = S.d ^ S.n) ∧
    (∀ D : Ideal S.R, D.IsPrime → S.I ≤ D → S.SeparatedCriticalValues D → Δ ∈ S.push D) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (O : ValuationSubring Ω) (D) (E : IntermediateField k Ω)
      (v : Place_1 k E), O.comap (algebraMap E Ω) = place_valuation_subring v → S.GeneralPosition_1 y → valuation_relation_condition O y D → Δ ∉ S.push D → S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y) ≤ E → valuation_set_relation_1 O (E ⊔ S.exists_bounded_conjugate_fields y : IntermediateField k Ω) E := by
  classical
  obtain ⟨K0, _, _, _, frame_residual, hy0⟩ := ValuedFieldExtensions_6.D.exi_109 (k := k) S.prime
  have h_loc_24044 : S.power_series_evaluation_condition frame_residual := hy0.ge
  have hne_106 : S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply frame_residual) := (S.general_position_transform_iff h_loc_24044).2 hy0
  have h_loc_12523 := S.exists_finite_field_parameters 1 (S.cont_diff_at_complex_linear_apply frame_residual)
  obtain ⟨c, hc⟩ := ValuedFieldExtensions_6.D.exists_index_of_distinct_coordinates (k := k) _ h_loc_12523
  set θ : S.R := ∑ i, C (c i) * X i with h_arg_9025
  have hθ : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω'),
      aeval y θ = ∑ i, c i • y i := by
    intro Ω' _ _ y
    simp [h_arg_9025, Algebra.smul_def]
  obtain ⟨χ, h_monic_17, exists_weighted_homogeneous_monic_relation, height_bound_prod⟩ := S.exists_monic_polynomial_on_iterated_fibers hS 1 θ
  have h_le_2070 : χ.natDegree = S.d ^ S.n := by simpa using exists_weighted_homogeneous_monic_relation
  have lie_103 : 0 < S.d ^ S.n := pow_pos (by have := S.two_le; omega) _
  have hloc : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (_ : S.power_series_evaluation_condition y),
      ∃ e, 0 < e ∧ S.Loc 1 (eval_eq_zero_of_mapped_theta_vanishing k y) e := by
    intro Ω' _ _ y h
    have hp : (eval_eq_zero_of_mapped_theta_vanishing k y).IsPrime := RingHom.ker_isPrime _
    obtain ⟨e, he, -, hl, -⟩ := S.exists_ratfunc_local_filtration hS 1 hp h
    exact ⟨e, he, hl⟩
  have hP : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] [IsAlgClosed Ω'] (z : S.ι → Ω'), S.power_series_evaluation_condition z →
      ∃ e : (S.ι → Ω') → ℕ, (∀ y, S.power_series_evaluation_condition y → 0 < e y ∧ S.Loc 1 (eval_eq_zero_of_mapped_theta_vanishing k y) (e y)) ∧
        χ.map (aeval z).toRingHom = ∏ y ∈ (S.exists_finite_field_parameters 1 z).toFinset,
          (Polynomial.X - Polynomial.C (aeval y θ)) ^ e y := by
    intro Ω' _ _ _ z hz
    refine ⟨fun y => if h : S.power_series_evaluation_condition y then (hloc Ω' y h).choose else 0, fun y hy => ?_, ?_⟩
    · simp only [hy, ↓reduceDIte]; exact (hloc Ω' y hy).choose_spec
    · refine height_bound_prod Ω' z _ hz fun y hy _ => ?_
      simp only [hy, ↓reduceDIte]; exact (hloc Ω' y hy).choose_spec.2
  have hsep : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (z : S.ι → Ω'),
      aeval z (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1)) ≠ 0 ↔
        (χ.map (aeval z).toRingHom).Separable := by
    intro Ω' _ _ z
    rw [← resultant_derivative_ne_zero_iff_separable (h_monic_17.map _) ((h_monic_17.natDegree_map _).trans h_le_2070),
      Polynomial.derivative_map, Polynomial.resultant_map_map]
    rfl
  have hinj : ∀ a ∈ (S.exists_finite_field_parameters 1 (S.cont_diff_at_complex_linear_apply frame_residual)).toFinset,
      ∀ b ∈ (S.exists_finite_field_parameters 1 (S.cont_diff_at_complex_linear_apply frame_residual)).toFinset, aeval a θ = aeval b θ → a = b := by
    intro a ha b hb hab
    refine hc ((Set.Finite.mem_toFinset _).1 ha) ((Set.Finite.mem_toFinset _).1 hb) ?_
    simpa [hθ] using hab
  have hcard0 : (S.exists_finite_field_parameters 1 (S.cont_diff_at_complex_linear_apply frame_residual)).toFinset.card = S.d ^ S.n := by
    have := S.ncard_iterate_fiber hS 1 hne_106
    rw [Set.ncard_eq_toFinset_card _ (S.exists_finite_field_parameters 1 (S.cont_diff_at_complex_linear_apply frame_residual))] at this
    simpa using this
  refine ⟨χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1), ?_, ?_, ?_, ?_⟩
  · intro hmem
    have h_loc_14585 : S.power_series_evaluation_condition (S.cont_diff_at_complex_linear_apply frame_residual) := hne_106.ge
    obtain ⟨e, he, is_unit_of_matrix_base_change⟩ := hP K0 (S.cont_diff_at_complex_linear_apply frame_residual) h_loc_14585
    have h_mem_2308 : ∀ y ∈ (S.exists_finite_field_parameters 1 (S.cont_diff_at_complex_linear_apply frame_residual)).toFinset, S.power_series_evaluation_condition y :=
      fun y hy => ((Set.Finite.mem_toFinset _).1 hy).1
    have hsum : ∑ y ∈ (S.exists_finite_field_parameters 1 (S.cont_diff_at_complex_linear_apply frame_residual)).toFinset, e y = S.d ^ S.n := by
      have := congrArg Polynomial.natDegree is_unit_of_matrix_base_change
      rw [h_monic_17.natDegree_map, h_le_2070, Polynomial.natDegree_prod_of_monic _ _
        (fun y _ => (Polynomial.monic_X_sub_C _).pow _)] at this
      rw [Finset.sum_congr rfl fun y _ => by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]] at this
      exact this.symm
    have h1 : ∀ y ∈ (S.exists_finite_field_parameters 1 (S.cont_diff_at_complex_linear_apply frame_residual)).toFinset, e y = 1 := by
      have := (Finset.sum_eq_sum_iff_of_le (f := fun _ => 1) (g := e)
        (s := (S.exists_finite_field_parameters 1 (S.cont_diff_at_complex_linear_apply frame_residual)).toFinset)
        fun y hy => (he y (h_mem_2308 y hy)).1).1
          (by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard0, hsum])
      exact fun y hy => (this y hy).symm
    have commuting_matrix_polynomial_relation : (χ.map (aeval (S.cont_diff_at_complex_linear_apply frame_residual)).toRingHom).Separable := by
      rw [is_unit_of_matrix_base_change, Finset.prod_congr rfl fun y hy => by rw [h1 y hy, pow_one]]
      exact Polynomial.separable_prod_X_sub_C_iff'.2 hinj
    refine (hsep K0 (S.cont_diff_at_complex_linear_apply frame_residual)).2 commuting_matrix_polynomial_relation ?_
    exact (RingHom.mem_ker).1 (h_loc_14585 hmem)
  · intro Ω' _ _ _ z hz hΔ
    obtain ⟨e, he, is_unit_of_matrix_base_change⟩ := hP Ω' z hz
    have commuting_matrix_polynomial_relation := (hsep Ω' z).1 hΔ
    have hle := S.integral_adjoin_transfer_1 1 z
    rw [Set.ncard_eq_toFinset_card _ (S.exists_finite_field_parameters 1 z), one_mul] at hle
    show {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[1] y = z}.ncard = S.d ^ S.n
    rw [Set.ncard_eq_toFinset_card _ (S.exists_finite_field_parameters 1 z)]
    refine le_antisymm hle ?_
    have eq_zero_of_rat_mul_integral : χ.map (aeval z).toRingHom ≠ 0 := (h_monic_17.map _).ne_zero
    have hroots : (χ.map (aeval z).toRingHom).roots.toFinset ⊆
        (S.exists_finite_field_parameters 1 z).toFinset.image fun y => aeval y θ := by
      intro a ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots eq_zero_of_rat_mul_integral, Polynomial.IsRoot, is_unit_of_matrix_base_change,
        Polynomial.eval_prod, Finset.prod_eq_zero_iff] at ha
      obtain ⟨y, hy, hy0⟩ := ha
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hy0
      exact Finset.mem_image.2 ⟨y, hy, (sub_eq_zero.1 (pow_eq_zero_iff'.1 hy0).1).symm⟩
    calc S.d ^ S.n = (χ.map (aeval z).toRingHom).roots.card := by
          rw [IsAlgClosed.card_roots_eq_natDegree, h_monic_17.natDegree_map, h_le_2070]
      _ = (χ.map (aeval z).toRingHom).roots.toFinset.card :=
          (Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots commuting_matrix_polynomial_relation)).symm
      _ ≤ _ := Finset.card_le_card hroots
      _ ≤ _ := Finset.card_image_le
  · intro D hD hID automorphy_function_size
    by_contra hnot
    simp only [BigradedVariableIdeal.SeparatedCriticalValues] at automorphy_function_size
    apply automorphy_function_size
    obtain ⟨K1, _, _, _, w, hw⟩ := ValuedFieldExtensions_6.D.exi_109 (k := k) hD
    have h_loc_19088 : S.power_series_evaluation_condition w := by show S.I ≤ eval_eq_zero_of_mapped_theta_vanishing k w; rw [hw]; exact hID
    have h_loc_14585 : S.power_series_evaluation_condition (S.cont_diff_at_complex_linear_apply w) := h_loc_19088.cont_diff_at_complex_linear_apply
    obtain ⟨e, he, is_unit_of_matrix_base_change⟩ := hP K1 (S.cont_diff_at_complex_linear_apply w) h_loc_14585
    have h_loc_10125 : aeval (S.cont_diff_at_complex_linear_apply w) (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n)
        (S.d ^ S.n - 1)) ≠ 0 := by
      intro h0
      apply hnot
      show _ ∈ Ideal.comap _ D
      rw [Ideal.mem_comap, ← hw]
      show _ ∈ RingHom.ker _
      rw [RingHom.mem_ker, MvPolynomial.aeval_bind₁]
      exact h0
    have commuting_matrix_polynomial_relation := (hsep K1 (S.cont_diff_at_complex_linear_apply w)).1 h_loc_10125
    have h_mem_1069 : w ∈ (S.exists_finite_field_parameters 1 (S.cont_diff_at_complex_linear_apply w)).toFinset :=
      (Set.Finite.mem_toFinset _).2 ⟨h_loc_19088, rfl⟩
    have hdvd : (Polynomial.X - Polynomial.C (aeval w θ)) ^ e w ∣
        χ.map (aeval (S.cont_diff_at_complex_linear_apply w)).toRingHom := by
      rw [is_unit_of_matrix_base_change]; exact Finset.dvd_prod_of_mem _ h_mem_1069
    have hle : e w ≤ 1 := ((Polynomial.le_rootMultiplicity_iff (h_monic_17.map _).ne_zero).2 hdvd).trans
      (Polynomial.rootMultiplicity_le_one_of_separable commuting_matrix_polynomial_relation _)
    have h1 : e w = 1 := le_antisymm hle (he w h_loc_19088).1
    have := (he w h_loc_19088).2
    rwa [h1, hw] at this
  · intro Ω' _ _ y O D E v wed_100 hy h_mem_2130 hΔ hE
    let G : S.ι ⊕ Unit → S.R := Sum.elim S.F fun _ => θ
    have h_mem_620 : ∀ P : S.R, aeval frame_residual P ∈ S.exists_bounded_conjugate_fields frame_residual := fun P =>
      IntermediateField.algebra_adjoin_le_adjoin k _
        (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
    have h_loc_10063 : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply frame_residual) ≤ S.exists_bounded_conjugate_fields frame_residual := by
      rw [BigradedVariableIdeal.exists_bounded_conjugate_fields, IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩; exact h_mem_620 (S.F j)
    have hrank : Module.finrank (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply frame_residual)) (IntermediateField.extendScalars h_loc_10063) =
        S.d ^ S.n := by
      rw [← IntermediateField.relfinrank_eq_finrank_of_le h_loc_10063]; exact S.relative_rank_eq_degree_pow hy0
    have : FiniteDimensional (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply frame_residual)) (IntermediateField.extendScalars h_loc_10063) :=
      Module.finite_of_finrank_pos (hrank ▸ lie_103)
    have h_mem_1142 : aeval frame_residual θ ∈ IntermediateField.extendScalars h_loc_10063 :=
      (IntermediateField.mem_extendScalars h_loc_10063).2 (h_mem_620 θ)
    have hint : IsIntegral (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply frame_residual)) (aeval frame_residual θ) :=
      IntermediateField.isIntegral_iff.1
        (IsIntegral.of_finite (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply frame_residual)) (⟨_, h_mem_1142⟩ : IntermediateField.extendScalars h_loc_10063))
    have hroots : (S.exists_finite_field_parameters 1 (S.cont_diff_at_complex_linear_apply frame_residual)).toFinset.image (fun y => aeval y θ) ⊆
        ((minpoly (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply frame_residual)) (aeval frame_residual θ)).map
          (algebraMap (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply frame_residual)) K0)).roots.toFinset := by
      intro a ha
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨h_loc_24644, h_loc_18060⟩ := (Set.Finite.mem_toFinset _).1 hy'
      have happ : S.cont_diff_at_complex_linear_apply y' = S.cont_diff_at_complex_linear_apply frame_residual := h_loc_18060
      have hG' : S.GeneralPosition_1 y' := (S.general_position_transform_iff h_loc_24644).1 (happ ▸ hne_106)
      obtain ⟨τ, hτ⟩ := ValuedFieldExtensions_6.D.algebraic_adjoin_of_dimension_gap (hy0.trans hG'.symm)
      have h_loc_12494 : ∀ P : S.R, τ (aeval frame_residual P) = aeval y' P := by
        intro P
        rw [← hτ]
        induction P using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp => simp [hp]
      have hfix : ∀ x ∈ S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply frame_residual), τ x = x := by
        intro x hx
        simp only [BigradedVariableIdeal.exists_bounded_conjugate_fields] at hx
        induction hx using IntermediateField.adjoin_induction with
        | mem x hx =>
          obtain ⟨j, rfl⟩ := hx
          show τ (aeval frame_residual (S.F j)) = aeval frame_residual (S.F j)
          rw [h_loc_12494]; exact congrFun happ j
        | algebraMap x => exact τ.commutes x
        | add x y _ _ hx hy => rw [map_add, hx, hy]
        | inv x _ hx => rw [map_inv₀, hx]
        | mul x y _ _ hx hy => rw [map_mul, hx, hy]
      let h_loc_14616 : K0 →ₐ[S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply frame_residual)] K0 :=
        { τ.toAlgHom.toRingHom with commutes' := fun x => hfix x x.2 }
      have h_loc_17500 : h_loc_14616 (aeval frame_residual θ) = aeval y' θ := h_loc_12494 θ
      rw [Multiset.mem_toFinset,
        Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint)),
        Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, ← h_loc_17500,
        Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hA : IntermediateField.adjoin (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply frame_residual)) {aeval frame_residual θ} =
        IntermediateField.extendScalars h_loc_10063 := by
      refine IntermediateField.eq_of_le_of_finrank_le
        ((IntermediateField.adjoin_simple_le_iff).2 h_mem_1142) ?_
      rw [hrank, IntermediateField.adjoin.finrank hint]
      calc S.d ^ S.n
          = ((S.exists_finite_field_parameters 1 (S.cont_diff_at_complex_linear_apply frame_residual)).toFinset.image (fun y => aeval y θ)).card := by
            rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h), hcard0]
        _ ≤ _ := Finset.card_le_card hroots
        _ ≤ _ := Multiset.toFinset_card_le _
        _ ≤ _ := Polynomial.card_roots' _
        _ = _ := Polynomial.natDegree_map _
    have h_mem_1562 : ∀ i, frame_residual i ∈ IntermediateField.adjoin k (Set.range fun j => aeval frame_residual (G j)) := by
      intro i
      have h1 : frame_residual i ∈
          (IntermediateField.adjoin (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply frame_residual)) {aeval frame_residual θ}).restrictScalars k := by
        show frame_residual i ∈ IntermediateField.adjoin (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply frame_residual)) {aeval frame_residual θ}
        rw [hA, IntermediateField.mem_extendScalars]
        exact IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
      rw [IntermediateField.restrictScalars_adjoin] at h1
      refine (IntermediateField.adjoin_le_iff.2 ?_) h1
      rintro x (hx | hx)
      · have hL : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply frame_residual) ≤
            IntermediateField.adjoin k (Set.range fun j => aeval frame_residual (G j)) := by
          rw [BigradedVariableIdeal.exists_bounded_conjugate_fields, IntermediateField.adjoin_le_iff]
          rintro _ ⟨j, rfl⟩
          exact IntermediateField.subset_adjoin k _ ⟨Sum.inl j, rfl⟩
        exact hL hx
      · rw [Set.mem_singleton_iff] at hx; subst hx
        exact IntermediateField.subset_adjoin k _ ⟨Sum.inr (), rfl⟩
    have h_loc_17787 : ∀ P : S.R, P ∈ S.I ↔ aeval frame_residual P = 0 := fun P => by
      rw [← hy0]; exact RingHom.mem_ker
    have h_loc_22644 : ∀ P : S.R, P ∈ S.I ↔ aeval y P = 0 := fun P => by
      rw [← hy]; exact RingHom.mem_ker
    have hprim : ∀ i, ∃ P Q : MvPolynomial (S.ι ⊕ Unit) k, bind₁ G Q ∉ S.I ∧
        bind₁ G Q * X i - bind₁ G P ∈ S.I := by
      intro i
      obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.1 (h_mem_1562 i)
      rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
      obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hr
      obtain ⟨Q, rfl⟩ := (AlgHom.mem_range _).1 hs
      by_cases hQ : aeval (fun j => aeval frame_residual (G j)) Q = 0
      · refine ⟨0, 1, ?_, ?_⟩
        · rw [h_loc_17787]; simp
        · rw [h_loc_17787]; simp [hrs, hQ]
      · refine ⟨P, Q, ?_, ?_⟩
        · rw [h_loc_17787, MvPolynomial.aeval_bind₁]; exact hQ
        · rw [h_loc_17787, map_sub, map_mul, MvPolynomial.aeval_bind₁, MvPolynomial.aeval_bind₁,
            aeval_X, hrs]
          field_simp
          ring
    obtain ⟨hO, h_mem_1530, h_loc_19796⟩ := h_mem_2130
    have h_loc_21958 : ∀ P : S.R, aeval y P ∈ O := valuation_subring_closed_aeval_1 O hO h_mem_1530
    have exi_115 : ∀ (Ω'' : Type) [Field Ω''] [Algebra k Ω''] (y : S.ι → Ω'') (p : Polynomial S.R),
        p.eval₂ (aeval (S.cont_diff_at_complex_linear_apply y)).toRingHom (aeval y θ) =
          aeval y (p.eval₂ (bind₁ S.F).toRingHom θ) := by
      intro Ω'' _ _ y p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [Polynomial.eval₂_add, hp, hq, map_add]
      | monomial n a =>
        simp only [Polynomial.eval₂_monomial, map_mul, map_pow, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_bind₁]
        rfl
    have h_loc_24324 : χ.eval₂ (bind₁ S.F).toRingHom θ ∈ S.I := by
      rw [h_loc_17787, ← exi_115 K0 frame_residual χ]
      obtain ⟨e, he, is_unit_of_matrix_base_change⟩ := hP K0 (S.cont_diff_at_complex_linear_apply frame_residual) hne_106.ge
      rw [← Polynomial.eval_map, is_unit_of_matrix_base_change, Polynomial.eval_prod]
      exact Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 ⟨h_loc_24044, rfl⟩)
        (by rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_pow (he frame_residual h_loc_24044).1.ne'])
    have scaled_root_bound : χ.eval₂ (aeval (S.cont_diff_at_complex_linear_apply y)).toRingHom (aeval y θ) = 0 := by
      rw [exi_115]; exact (h_loc_22644 _).1 h_loc_24324
    obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
      (m := S.d ^ S.n) (n := S.d ^ S.n - 1) χ (Polynomial.derivative χ) h_le_2070.le
      ((Polynomial.natDegree_derivative_le χ).trans (by rw [h_le_2070])) (Or.inl lie_103.ne')
    have h2 := congrArg (Polynomial.eval₂ (aeval (S.cont_diff_at_complex_linear_apply y)).toRingHom (aeval y θ)) hpq
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      scaled_root_bound, zero_mul, zero_add] at h2
    have h_loc_17330 : O.valuation ((aeval (S.cont_diff_at_complex_linear_apply y)).toRingHom
        (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1))) = 1 := by
      have h3 : (aeval (S.cont_diff_at_complex_linear_apply y)).toRingHom
          (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1)) =
          aeval y (bind₁ S.F
            (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1))) := by
        rw [MvPolynomial.aeval_bind₁]; rfl
      rw [h3]
      refine le_antisymm ((O.valuation_le_one_iff _).2 (h_loc_21958 _)) ?_
      rw [← not_lt, ← h_loc_19796]
      exact hΔ
    have h_loc_15804 : O.valuation ((Polynomial.derivative χ).eval₂ (aeval (S.cont_diff_at_complex_linear_apply y)).toRingHom
        (aeval y θ)) = 1 := by
      have ha : (Polynomial.derivative χ).eval₂ (aeval (S.cont_diff_at_complex_linear_apply y)).toRingHom (aeval y θ) ∈ O := by
        rw [exi_115]; exact h_loc_21958 _
      have hb : q.eval₂ (aeval (S.cont_diff_at_complex_linear_apply y)).toRingHom (aeval y θ) ∈ O := by
        rw [exi_115]; exact h_loc_21958 _
      have hab := congrArg O.valuation h2
      rw [map_mul, h_loc_17330] at hab
      refine le_antisymm ((O.valuation_le_one_iff _).2 ha) ?_
      calc (1 : _) = _ := hab.symm
        _ ≤ _ := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hb)
    have hV := monic_root_valuation_control O E v wed_100 (χ.map (aeval (S.cont_diff_at_complex_linear_apply y)).toRingHom) (h_monic_17.map _)
      (fun i => ⟨?_, ?_⟩) (θ := aeval y θ) (by rw [Polynomial.eval_map]; exact scaled_root_bound)
      (by rw [Polynomial.derivative_map, Polynomial.eval_map]; exact h_loc_15804)
    rotate_left
    · rw [Polynomial.coeff_map]
      exact hE (IntermediateField.algebra_adjoin_le_adjoin k _
        (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩))
    · rw [Polynomial.coeff_map]
      have h3 : (aeval (S.cont_diff_at_complex_linear_apply y)).toRingHom (χ.coeff i) = aeval y (bind₁ S.F (χ.coeff i)) := by
        rw [MvPolynomial.aeval_bind₁]; rfl
      rw [h3]; exact h_loc_21958 _
    have hfy : S.exists_bounded_conjugate_fields y ≤ E ⊔ IntermediateField.adjoin k {aeval y θ} := by
      rw [BigradedVariableIdeal.exists_bounded_conjugate_fields, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      obtain ⟨P, Q, hQ, hPQ⟩ := hprim i
      have h_ne_zero_775 : aeval y (bind₁ G Q) ≠ 0 := fun h0 => hQ ((h_loc_22644 _).2 h0)
      have h_loc_18479 := (h_loc_22644 _).1 hPQ
      rw [map_sub, map_mul, aeval_X, sub_eq_zero] at h_loc_18479
      have h_iff_13 : ∀ R : MvPolynomial (S.ι ⊕ Unit) k,
          aeval y (bind₁ G R) ∈ E ⊔ IntermediateField.adjoin k {aeval y θ} := by
        intro R
        rw [MvPolynomial.aeval_bind₁]
        have hsub : Algebra.adjoin k (Set.range fun j => aeval y (G j)) ≤
            (E ⊔ IntermediateField.adjoin k {aeval y θ}).toSubalgebra := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨j, rfl⟩
          rcases j with j | u
          · exact (le_sup_left : E ≤ _) (hE (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩))
          · exact (le_sup_right : IntermediateField.adjoin k {aeval y θ} ≤ _)
              (IntermediateField.mem_adjoin_simple_self k _)
        exact hsub (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨R, rfl⟩)
      have : y i = aeval y (bind₁ G P) / aeval y (bind₁ G Q) := by
        rw [eq_div_iff h_ne_zero_775, mul_comm]; exact h_loc_18479
      rw [this]
      exact div_mem (h_iff_13 P) (h_iff_13 Q)
    intro a ha
    exact hV a (sup_le le_sup_left hfy ha)

theorem exists_nonvanishing_fiber_condition (l : ℕ) (θ : S.R) : ∃ g' : S.R, ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (z : S.ι → Ω), S.power_series_evaluation_condition z →
      (aeval z g' ≠ 0 ↔ ∀ y, S.power_series_evaluation_condition y → S.cont_diff_at_complex_linear_apply^[l] y = z → aeval y θ ≠ 0) := by
  classical
  obtain ⟨χ, -, -, hχ⟩ := S.exists_monic_polynomial_on_iterated_fibers hS l θ
  refine ⟨χ.coeff 0, fun Ω _ _ _ z hz => ?_⟩
  have hex : ∀ y : S.ι → Ω, S.power_series_evaluation_condition y → ∃ e, 0 < e ∧ e ≤ S.d ^ (l * S.n) ∧ S.Loc l (eval_eq_zero_of_mapped_theta_vanishing k y) e ∧
      ∀ e', S.Loc l (eval_eq_zero_of_mapped_theta_vanishing k y) e' → e' = e := fun y hy =>
    S.exists_ratfunc_local_filtration hS l (RingHom.ker_isPrime (aeval y : S.R →ₐ[k] Ω)) hy
  let e : (S.ι → Ω) → ℕ := fun y => if h : S.power_series_evaluation_condition y then Classical.choose (hex y h) else 0
  have he : ∀ y, S.power_series_evaluation_condition y → 0 < e y ∧ S.Loc l (eval_eq_zero_of_mapped_theta_vanishing k y) (e y) := by
    intro y hy
    simp only [e, dif_pos hy]
    exact ⟨(Classical.choose_spec (hex y hy)).1, (Classical.choose_spec (hex y hy)).2.2.1⟩
  have h1 := hχ Ω z e hz fun y hy _ => (he y hy).2
  have h2 : aeval z (χ.coeff 0) = ∏ y ∈ (S.exists_finite_field_parameters l z).toFinset, (0 - aeval y θ) ^ e y := by
    have h3 := congrArg (fun p => Polynomial.coeff p 0) h1
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h3
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h3
    exact h3
  rw [h2, Finset.prod_ne_zero_iff]
  constructor
  · intro h y hy hyz h0
    have hm : y ∈ (S.exists_finite_field_parameters l z).toFinset := by simp [hy, hyz]
    exact h y hm (by rw [h0, sub_zero, zero_pow (he y hy).1.ne'])
  · intro h y hm
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hm
    exact pow_ne_zero _ (by rw [zero_sub, neg_ne_zero]; exact h y hm.1 hm.2)

theorem general_position_iterate_iff_1 {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) (l : ℕ) :
    S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply^[l] y) ↔ S.GeneralPosition_1 y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, ih h.cont_diff_at_complex_linear_apply, S.general_position_transform_iff h]

theorem iterated_fiber_degree_count [IsAlgClosed Ω] {Δ : S.R} (h_loc_12449 : ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (z : S.ι → Ω), S.power_series_evaluation_condition z → aeval z Δ ≠ 0 →
      {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply y = z}.ncard = S.d ^ S.n)
    (z : S.ι → Ω) (j : ℕ) :
    S.d ^ S.n * {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j] y = z ∧ aeval y Δ ≠ 0}.ncard ≤
      {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j + 1] y = z}.ncard := by
  classical
  have hT : {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j] y = z ∧ aeval y Δ ≠ 0}.Finite :=
    (S.exists_finite_field_parameters j z).subset fun y hy => ⟨hy.1, hy.2.1⟩
  rw [Set.ncard_eq_toFinset_card _ hT, Set.ncard_eq_toFinset_card _ (S.exists_finite_field_parameters (j + 1) z)]
  have hcard : ∀ w ∈ hT.toFinset, ((S.exists_finite_field_parameters 1 w).toFinset).card = S.d ^ S.n := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    rw [← Set.ncard_eq_toFinset_card _ (S.exists_finite_field_parameters 1 w)]
    exact h_loc_12449 Ω w hw.1 hw.2.2
  calc S.d ^ S.n * hT.toFinset.card
      = ∑ w ∈ hT.toFinset, ((S.exists_finite_field_parameters 1 w).toFinset).card := by
        rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (hT.toFinset.biUnion fun w => (S.exists_finite_field_parameters 1 w).toFinset).card := by
        rw [Finset.card_biUnion]
        intro w _ w' _ eva_108
        rw [Function.onFun, Finset.disjoint_left]
        intro y hy hy'
        simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hy hy'
        exact eva_108 (hy.2.symm.trans hy'.2)
    _ ≤ _ := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hy ⊢
        obtain ⟨w, hw, hy1, hy2⟩ := hy
        refine ⟨hy1, ?_⟩
        rw [Function.iterate_one] at hy2
        rw [Function.iterate_succ_apply, hy2]
        exact hw.2.1

theorem vanishing_fiber_card_bound (P : S.R) (z : S.ι → Ω) (j : ℕ) :
    {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j] y = z}.ncard =
    {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j] y = z ∧ aeval y P ≠ 0}.ncard +
      {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j] y = z ∧ aeval y P = 0}.ncard := by
  have hd : Disjoint {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j] y = z ∧ aeval y P ≠ 0}
      {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j] y = z ∧ aeval y P = 0} := by
    rw [Set.disjoint_left]
    intro y h1 h2
    exact h1.2.2 h2.2.2
  rw [← Set.ncard_union_eq hd ((S.exists_finite_field_parameters j z).subset fun y hy => ⟨hy.1, hy.2.1⟩)
    ((S.exists_finite_field_parameters j z).subset fun y hy => ⟨hy.1, hy.2.1⟩)]
  congr 1
  ext y
  simp only [Set.mem_union, Set.mem_setOf_eq]
  by_cases h : aeval y P = 0 <;> simp [h]

theorem exists_iterate_preimage_nonvanishing {g : S.R} (hg : g ∉ S.I) : ∃ g' ∉ S.I, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (z : S.ι → Ω) (i : ℕ), S.power_series_evaluation_condition z → aeval z g' ≠ 0 →
      S.d ^ (i * S.n) ≤ 2 * {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[i] y = z ∧ aeval y g ≠ 0}.ncard := by
  classical
  obtain ⟨Δ, hΔ, h_loc_12449, -, -⟩ := S.cardinality_and_separated_critical_values hS
  obtain ⟨C1, integral_finset⟩ := S.fiber_zero_count_bound hΔ
  obtain ⟨card_common_zeros_le_of_not_dvd, finite_group_eq⟩ := S.fiber_zero_count_bound hg
  have hθ : Δ * g ∉ S.I := fun h => (S.prime.mem_or_mem h).elim hΔ hg
  choose G hG using fun l => S.exists_nonvanishing_fiber_condition hS l (Δ * g)
  set m := 2 * C1 + card_common_zeros_le_of_not_dvd + 1 with hm
  refine ⟨∏ l ∈ Finset.range m, G l, ?_, ?_⟩
  · intro hI
    obtain ⟨h_le_1061, _, _, frame_residual, hy0, -⟩ := S.exists_witt_coefficients_of_support_bound
    let z : S.ι → AlgebraicClosure h_le_1061 := algebraMap h_le_1061 (AlgebraicClosure h_le_1061) ∘ frame_residual
    have hz : eval_eq_zero_of_mapped_theta_vanishing k z = S.I := by
      have h_loc_1219 : eval_eq_zero_of_mapped_theta_vanishing k frame_residual = S.I := hy0
      rw [← h_loc_1219]
      ext P
      simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, z]
      exact (MvPolynomial.aeval_algebraMap_eq_zero_iff_of_injective (R := k) (A := h_le_1061)
        (B := AlgebraicClosure h_le_1061) (h := (algebraMap h_le_1061 (AlgebraicClosure h_le_1061)).injective))
    have h0 : aeval z (∏ l ∈ Finset.range m, G l) = 0 := by
      have : (∏ l ∈ Finset.range m, G l) ∈ eval_eq_zero_of_mapped_theta_vanishing k z := by rw [hz]; exact hI
      exact RingHom.mem_ker.mp this
    rw [map_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨l, -, hl⟩ := h0
    refine ((hG l (AlgebraicClosure h_le_1061) z hz.ge).mpr fun y hy hyz => ?_) hl
    have hgy : eval_eq_zero_of_mapped_theta_vanishing k y = S.I := (S.general_position_iterate_iff_1 hS hy l).mp (by rw [hyz]; exact hz)
    intro h
    have hmem : Δ * g ∈ eval_eq_zero_of_mapped_theta_vanishing k y := RingHom.mem_ker.mpr h
    rw [hgy] at hmem
    exact hθ hmem
  · intro Ω _ _ _ z i hz hg'
    rw [map_prod, Finset.prod_ne_zero_iff] at hg'
    have h_loc_18716 : ∀ j < m, ∀ y, S.power_series_evaluation_condition y → S.cont_diff_at_complex_linear_apply^[j] y = z → aeval y Δ ≠ 0 ∧ aeval y g ≠ 0 := by
      intro j hj y hy hyz
      have := (hG j Ω z hz).mp (hg' j (Finset.mem_range.mpr hj)) y hy hyz
      rw [map_mul] at this
      exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
    have szp_100 : ∀ (P : S.R) j, (∀ y, S.power_series_evaluation_condition y → S.cont_diff_at_complex_linear_apply^[j] y = z → aeval y P ≠ 0) →
        {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j] y = z ∧ aeval y P ≠ 0} = {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j] y = z} := by
      intro P j h
      ext y
      exact ⟨fun h' => ⟨h'.1, h'.2.1⟩, fun h' => ⟨h'.1, h'.2, h y h'.1 h'.2⟩⟩
    have has_deriv_at_linear_mul_difference : (2 : ℝ) ≤ S.d := by exact_mod_cast S.two_le
    have has_matrix_derivative_at_ratio : (0 : ℝ) < S.d := by linarith
    set r : ℝ := (S.d : ℝ)⁻¹ with hr
    have hr0 : 0 ≤ r := inv_nonneg.mpr has_matrix_derivative_at_ratio.le
    have h_le_4404 : 2 * r ≤ 1 := by
      rw [hr, ← div_eq_mul_inv, div_le_one has_matrix_derivative_at_ratio]
      exact has_deriv_at_linear_mul_difference
    have h_le_7967 : ∀ j : ℕ, (S.d : ℝ) ^ j * r ^ j = 1 := fun j => by
      rw [← mul_pow, hr, mul_inv_cancel₀ has_matrix_derivative_at_ratio.ne', one_pow]
    have hX : ∀ j : ℕ, (S.d : ℝ) ^ ((j + 1) * S.n) = (S.d : ℝ) ^ S.n * (S.d : ℝ) ^ (j * S.n) := by
      intro j
      rw [add_mul, one_mul, pow_add, mul_comm]
    have h_loc_9509 : ∀ (P : S.R) (C : ℕ),
        (∀ (u : ℕ), {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[u] y = z ∧ aeval y P = 0}.ncard * S.d ^ u ≤
          C * S.d ^ (u * S.n)) → ∀ j : ℕ,
        ({y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j] y = z ∧ aeval y P = 0}.ncard : ℝ) ≤
          C * (S.d : ℝ) ^ (j * S.n) * r ^ j := by
      intro P C hC j
      have h1 : ({y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j] y = z ∧ aeval y P = 0}.ncard : ℝ) * (S.d : ℝ) ^ j ≤
          C * (S.d : ℝ) ^ (j * S.n) := by exact_mod_cast hC j
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 j)
      rw [mul_assoc, h_le_7967, mul_one] at h2
      exact h2
    have hb1 := h_loc_9509 Δ C1 fun u => integral_finset Ω u z
    have hb2 := h_loc_9509 g card_common_zeros_le_of_not_dvd fun u => finite_group_eq Ω u z
    have exists_square_parameter_configuration : ∀ j : ℕ, (S.d : ℝ) ^ S.n * ({y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j] y = z}.ncard -
        {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j] y = z ∧ aeval y Δ = 0}.ncard : ℝ) ≤
          {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j + 1] y = z}.ncard := by
      intro j
      have h1 := S.iterated_fiber_degree_count hS h_loc_12449 z j
      have h2 := S.vanishing_fiber_card_bound hS Δ z j
      have h3 : (S.d : ℝ) ^ S.n * ({y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j] y = z ∧ aeval y Δ ≠ 0}.ncard : ℝ) ≤
          {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j + 1] y = z}.ncard := by exact_mod_cast h1
      have h4 : ({y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j] y = z}.ncard : ℝ) =
          {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j] y = z ∧ aeval y Δ ≠ 0}.ncard +
            {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j] y = z ∧ aeval y Δ = 0}.ncard := by exact_mod_cast h2
      rw [h4, add_sub_cancel_right]
      exact h3
    have hei_109 : ∀ j ≤ m, S.d ^ (j * S.n) ≤ {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j] y = z}.ncard := by
      intro j
      induction j with
      | zero =>
        intro _
        have : {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[0] y = z} = {z} := by
          ext y
          simp only [Function.iterate_zero, id, Set.mem_setOf_eq, Set.mem_singleton_iff]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hz, h⟩⟩
        rw [this, Set.ncard_singleton, zero_mul, pow_zero]
      | succ j ih =>
        intro hj
        have h1 := S.iterated_fiber_degree_count hS h_loc_12449 z j
        rw [szp_100 Δ j fun y hy hyz => (h_loc_18716 j (by omega) y hy hyz).1] at h1
        calc S.d ^ ((j + 1) * S.n) = S.d ^ S.n * S.d ^ (j * S.n) := by
              rw [add_mul, one_mul, pow_add, mul_comm]
          _ ≤ S.d ^ S.n * {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[j] y = z}.ncard :=
              Nat.mul_le_mul_left _ (ih (by omega))
          _ ≤ _ := h1
    have h_loc_13721 : ∀ t : ℕ,
        (S.d : ℝ) ^ ((m + t) * S.n) * (1 - 2 * C1 * r ^ m + 2 * C1 * r ^ (m + t)) ≤
        {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[m + t] y = z}.ncard := by
      intro t
      induction t with
      | zero =>
        have := hei_109 m le_rfl
        rw [add_zero]
        have h' : ((S.d ^ (m * S.n) : ℕ) : ℝ) ≤ {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[m] y = z}.ncard := by
          exact_mod_cast this
        push_cast at h'
        linarith
      | succ t ih =>
        have hs := exists_square_parameter_configuration (m + t)
        have hb := hb1 (m + t)
        rw [← add_assoc, hX, pow_succ r (m + t)]
        have h_exists_127 : (0 : ℝ) ≤ (S.d : ℝ) ^ S.n := pow_nonneg has_matrix_derivative_at_ratio.le _
        have h_loc_22134 : (0 : ℝ) ≤ (S.d : ℝ) ^ ((m + t) * S.n) := pow_nonneg has_matrix_derivative_at_ratio.le _
        have e1 := mul_le_mul_of_nonneg_left ih h_exists_127
        have e2 := mul_le_mul_of_nonneg_left hb h_exists_127
        have spe_100 := mul_le_mul_of_nonneg_left h_le_4404
          (mul_nonneg (mul_nonneg (mul_nonneg h_exists_127 h_loc_22134) (Nat.cast_nonneg C1))
            (pow_nonneg hr0 (m + t)))
        nlinarith [e1, e2, spe_100, hs]
    have h_loc_3471 : (S.d : ℝ) ^ (i * S.n) ≤
        2 * {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[i] y = z ∧ aeval y g ≠ 0}.ncard := by
      have commuting_matrix_polynomial_relation : ({y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[i] y = z}.ncard : ℝ) =
          {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[i] y = z ∧ aeval y g ≠ 0}.ncard +
            {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[i] y = z ∧ aeval y g = 0}.ncard := by
        exact_mod_cast S.vanishing_fiber_card_bound hS g z i
      have h_loc_22134 : (0 : ℝ) ≤ (S.d : ℝ) ^ (i * S.n) := pow_nonneg has_matrix_derivative_at_ratio.le _
      rcases lt_or_ge i m with hi | hi
      · rw [szp_100 g i fun y hy hyz => (h_loc_18716 i hi y hy hyz).2]
        have : ((S.d ^ (i * S.n) : ℕ) : ℝ) ≤ {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[i] y = z}.ncard := by
          exact_mod_cast hei_109 i hi.le
        push_cast at this
        linarith
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
        have h1 := h_loc_13721 t
        have h2 := hb2 (m + t)
        have hrm : r ^ (m + t) ≤ r ^ m := pow_le_pow_of_le_one hr0 (by linarith) (by omega)
        have h_le_1309 : 0 ≤ r ^ (m + t) := pow_nonneg hr0 _
        have hK : (2 * (2 * C1 + card_common_zeros_le_of_not_dvd) : ℝ) ≤ (S.d : ℝ) ^ m := by
          have h_loc_6888 : (2 : ℝ) ^ m ≤ (S.d : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) has_deriv_at_linear_mul_difference m
          have hlt : (2 * C1 + card_common_zeros_le_of_not_dvd : ℕ) < 2 ^ (2 * C1 + card_common_zeros_le_of_not_dvd) := Nat.lt_two_pow_self
          have hlt' : ((2 * C1 + card_common_zeros_le_of_not_dvd : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * C1 + card_common_zeros_le_of_not_dvd) := by exact_mod_cast hlt
          have : (2 : ℝ) ^ m = 2 * 2 ^ (2 * C1 + card_common_zeros_le_of_not_dvd) := by rw [hm, pow_succ, mul_comm]
          push_cast at hlt'
          nlinarith
        have hKr := mul_le_mul_of_nonneg_right hK (pow_nonneg hr0 m)
        rw [h_le_7967] at hKr
        have f1 := mul_le_mul_of_nonneg_left hrm (mul_nonneg (Nat.cast_nonneg card_common_zeros_le_of_not_dvd) h_loc_22134)
        have f2 := mul_le_mul_of_nonneg_left hKr h_loc_22134
        have map_ring_bifiltration_exp_mul_exp := mul_nonneg (mul_nonneg h_loc_22134 (Nat.cast_nonneg C1)) h_le_1309
        nlinarith [f1, f2, map_ring_bifiltration_exp_mul_exp, h1, h2, commuting_matrix_polynomial_relation]
    exact_mod_cast h_loc_3471
theorem aeval_mem_valuation_subring_of_forall_mem_1 {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω} (hy : ∀ i, y i ∈ O)
    (P : S.R) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

theorem valuation_sub_lt_one_trans {O : ValuationSubring Ω} {a b c : Ω} (h₁ : O.valuation (a - b) < 1)
    (h₂ : O.valuation (c - b) < 1) : O.valuation (a - c) < 1 := by
  have : a - c = (a - b) - (c - b) := by ring
  rw [this]
  exact Valuation.map_sub_lt _ h₁ h₂

theorem valuation_aeval_sub_lt_one_1 {O : ValuationSubring Ω} (hO : Over k O) {y y' : S.ι → Ω}
    (hy : ∀ i, y i ∈ O) (hc : ∀ i, O.valuation (y' i - y i) < 1) (P : S.R) :
    O.valuation (aeval y' P - aeval y P) < 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have : aeval y' (p + q) - aeval y (p + q) =
        (aeval y' p - aeval y p) + (aeval y' q - aeval y q) := by
      simp only [map_add]; ring
    rw [this]
    exact Valuation.map_add_lt _ hp hq
  | mul_X p i hp =>
    have hy' : O.valuation (y' i) ≤ 1 := by
      have : y' i = (y' i - y i) + y i := by ring
      rw [this]
      exact (O.valuation_le_one_iff _).2 (add_mem (O.mem_of_valuation_le_one _ (hc i).le) (hy i))
    have hp1 : O.valuation (aeval y p) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (S.aeval_mem_valuation_subring_of_forall_mem_1 hS hO hy p)
    have : aeval y' (p * X i) - aeval y (p * X i) =
        (aeval y' p - aeval y p) * y' i + aeval y p * (y' i - y i) := by
      simp only [map_mul, aeval_X]; ring
    rw [this]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hy') hp
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hp1) (hc i)

theorem center_of_coordinate_congruence {O : ValuationSubring Ω} {y y' : S.ι → Ω} {D : Ideal S.R} (h : valuation_relation_condition O y D)
    (hc : ∀ i, O.valuation (y' i - y i) < 1) : valuation_relation_condition O y' D := by
  obtain ⟨hO, hy, hD⟩ := h
  refine ⟨hO, fun i => ?_, fun P => ?_⟩
  · have : y' i = (y' i - y i) + y i := by ring
    rw [this]
    exact add_mem (O.mem_of_valuation_le_one _ (hc i).le) (hy i)
  · have hd := S.valuation_aeval_sub_lt_one_1 hS hO hy hc P
    rw [hD P]
    constructor
    · intro h1
      have : aeval y' P = (aeval y' P - aeval y P) + aeval y P := by ring
      rw [this]
      exact Valuation.map_add_lt _ hd h1
    · intro h1
      have : aeval y P = aeval y' P - (aeval y' P - aeval y P) := by ring
      rw [this]
      exact Valuation.map_sub_lt _ h1 hd

theorem center_push {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : valuation_relation_condition O y D) :
    valuation_relation_condition O (S.cont_diff_at_complex_linear_apply y) (S.push D) := by
  obtain ⟨hO, hy, hD⟩ := h
  refine ⟨hO, fun i => S.aeval_mem_valuation_subring_of_forall_mem_1 hS hO hy (S.F i), fun P => ?_⟩
  rw [push, Ideal.mem_comap, hD, aeval_bind₁]
  rfl

theorem valuation_relation_iterate_push {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : valuation_relation_condition O y D)
    (n : ℕ) : valuation_relation_condition O (S.cont_diff_at_complex_linear_apply^[n] y) (S.push^[n] D) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact S.center_push hS ih

theorem iterate_preserves_coordinate_congruence {O : ValuationSubring Ω} {y y' : S.ι → Ω} {D : Ideal S.R} (h : valuation_relation_condition O y D)
    (hc : ∀ i, O.valuation (y' i - y i) < 1) (n : ℕ) :
    ∀ i, O.valuation (S.cont_diff_at_complex_linear_apply^[n] y' i - S.cont_diff_at_complex_linear_apply^[n] y i) < 1 := by
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨hO, hy, -⟩ := S.valuation_relation_iterate_push hS h n
    exact S.valuation_aeval_sub_lt_one_1 hS hO hy ih (S.F i)

theorem evaluation_condition_iterate {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) (n : ℕ) : S.power_series_evaluation_condition (S.cont_diff_at_complex_linear_apply^[n] y) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.cont_diff_at_complex_linear_apply

theorem general_position_iterate_iff {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) (n : ℕ) : S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply^[n] y) ↔ S.GeneralPosition_1 y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', S.general_position_transform_iff (S.evaluation_condition_iterate hS h n), ih]

theorem local_degree_add {l l' e e' : ℕ} {D : Ideal S.R} (h : S.Loc l D e) (h' : S.Loc l' (S.push^[l] D) e') :
    S.Loc (l + l') D (e * e') := by
  intro Ω _ _ _ y O hy hc
  have h_loc_8275 : S.power_series_evaluation_condition y := hy.ge
  have h_loc_14746 : S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply^[l] y) := (S.general_position_iterate_iff hS h_loc_8275 l).2 hy
  have bounded_integral_weighted_coeff : valuation_relation_condition O (S.cont_diff_at_complex_linear_apply^[l] y) (S.push^[l] D) := S.valuation_relation_iterate_push hS hc l
  have hB := h' Ω (S.cont_diff_at_complex_linear_apply^[l] y) O h_loc_14746 bounded_integral_weighted_coeff
  obtain ⟨hO, h_mem_1530, hD⟩ := hc
  have h_finite_10 : (S.mab_100 O (l + l') y).Finite := by
    refine (S.exists_finite_field_parameters (l + l') (S.cont_diff_at_complex_linear_apply^[l + l'] y)).subset fun y' hy' => ?_
    simp only [mab_100, Set.mem_ofPred_eq] at hy' ⊢
    exact ⟨hy'.1, hy'.2.1⟩
  have h_finite_41 : (S.mab_100 O l' (S.cont_diff_at_complex_linear_apply^[l] y)).Finite := by
    refine (S.exists_finite_field_parameters l' (S.cont_diff_at_complex_linear_apply^[l'] (S.cont_diff_at_complex_linear_apply^[l] y))).subset fun y' hy' => ?_
    simp only [mab_100, Set.mem_ofPred_eq] at hy' ⊢
    exact ⟨hy'.1, hy'.2.1⟩
  have h_loc_11490 : ∀ x : S.ι → Ω, S.cont_diff_at_complex_linear_apply^[l + l'] x = S.cont_diff_at_complex_linear_apply^[l'] (S.cont_diff_at_complex_linear_apply^[l] x) := fun x => by
    rw [add_comm, Function.iterate_add_apply]
  classical
  rw [Set.ncard_eq_toFinset_card _ h_finite_10,
    Finset.card_eq_sum_card_fiberwise (f := S.cont_diff_at_complex_linear_apply^[l]) (t := h_finite_41.toFinset)]
  · rw [Finset.sum_const_nat (m := e), ← Set.ncard_eq_toFinset_card _ h_finite_41, hB, mul_comm]
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    simp only [mab_100, Set.mem_ofPred_eq] at hw
    obtain ⟨hw1, exists_norm_reduction, h_le_4175⟩ := hw
    have h_loc_21277 : S.GeneralPosition_1 w := by
      rw [← S.general_position_iterate_iff hS hw1 l', exists_norm_reduction]
      exact (S.general_position_iterate_iff hS (S.evaluation_condition_iterate hS h_loc_8275 l) l').2 h_loc_14746
    obtain ⟨y'', h_arg_7889, h_arg_12695, h_arg_3025⟩ := S.valuation_bound_of_iterated_coordinates l h_loc_21277 O hO y h_mem_1530
      (fun P hP => by
        have : aeval y P = 0 := by
          have hP' : P ∈ eval_eq_zero_of_mapped_theta_vanishing k y := hy.ge hP
          exact hP'
        rw [this, map_zero]; exact zero_lt_one)
      (fun i => by rw [Valuation.map_sub_swap]; exact h_le_4175 i)
    have h_loc_14259 : S.GeneralPosition_1 y'' := (S.general_position_iterate_iff hS h_arg_7889 l).1 (h_arg_12695 ▸ h_loc_21277)
    have h_loc_3556 : valuation_relation_condition O y'' D := S.center_of_coordinate_congruence hS ⟨hO, h_mem_1530, hD⟩ h_arg_3025
    have hL := h Ω y'' O h_loc_14259 h_loc_3556
    rw [← hL, ← Set.ncard_coe_finset]
    congr 1
    ext y'
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, mab_100, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, -, h3⟩, h4⟩
      exact ⟨h1, h4.trans h_arg_12695.symm, fun i => S.valuation_sub_lt_one_trans hS (h3 i) (h_arg_3025 i)⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, ?_, fun i => ?_⟩, h2.trans h_arg_12695⟩
      · rw [h_loc_11490, h_loc_11490, h2, h_arg_12695, exists_norm_reduction]
      · have : y' i - y i = (y' i - y'' i) + (y'' i - y i) := by ring
        rw [this]
        exact Valuation.map_add_lt _ (h3 i) (h_arg_3025 i)
  · intro y' hy'
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hy' ⊢
    simp only [mab_100, Set.mem_ofPred_eq] at hy' ⊢
    obtain ⟨h1, h2, h3⟩ := hy'
    refine ⟨S.evaluation_condition_iterate hS h1 l, ?_, S.iterate_preserves_coordinate_congruence hS ⟨hO, h_mem_1530, hD⟩ h3 l⟩
    rw [← h_loc_11490, ← h_loc_11490, h2]
omit hS in
theorem valuation_lt_one_iff_zero_or_inv_not_mem {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [← A.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hx), inv_inv]
    simp [hx]

omit hS in
theorem exists_valuation_subring_refinement (O : ValuationSubring Ω) {K : Type} [Field K] (ρ : O →+* K)
    (hρ : ∀ a : O, ρ a = 0 ↔ O.valuation (a : Ω) < 1) (PolynomialBranchConditions : ValuationSubring K) :
    ∃ O' : ValuationSubring Ω, O' ≤ O ∧ ∀ a : O, ((a : Ω) ∈ O' ↔ ρ a ∈ PolynomialBranchConditions) := by
  have hmem : ∀ a : O, ((a : Ω) ∈ (PolynomialBranchConditions.toSubring.comap ρ).map O.subtype ↔ ρ a ∈ PolynomialBranchConditions) := by
    intro a
    constructor
    · rintro ⟨b, hb, hba⟩
      have : b = a := Subtype.ext hba
      subst this
      exact hb
    · intro ha
      exact ⟨a, ha, rfl⟩
  have house_zero_2 : ∀ a : O, (a : Ω)⁻¹ ∉ O → ρ a = 0 := fun a ha =>
    (hρ a).2 ((valuation_lt_one_iff_zero_or_inv_not_mem O a).2 (Or.inr ha))
  refine ⟨{ toSubring := (PolynomialBranchConditions.toSubring.comap ρ).map O.subtype, mem_or_inv_mem' := ?_ }, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ O
    · by_cases hx' : x⁻¹ ∈ O
      · by_cases h0 : x = 0
        · left
          subst h0
          exact (PolynomialBranchConditions.toSubring.comap ρ).map O.subtype |>.zero_mem
        · rcases PolynomialBranchConditions.mem_or_inv_mem (ρ ⟨x, hx⟩) with h | h
          · left
            exact (hmem ⟨x, hx⟩).2 h
          · right
            refine (hmem ⟨x⁻¹, hx'⟩).2 ?_
            have hm : ρ ⟨x, hx⟩ * ρ ⟨x⁻¹, hx'⟩ = 1 := by
              rw [← map_mul, ← map_one ρ]
              congr 1
              exact Subtype.ext (mul_inv_cancel₀ h0)
            rwa [eq_inv_of_mul_eq_one_right hm]
      · left
        refine (hmem ⟨x, hx⟩).2 ?_
        rw [house_zero_2 ⟨x, hx⟩ hx']
        exact PolynomialBranchConditions.zero_mem
    · right
      have hx' : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
      refine (hmem ⟨x⁻¹, hx'⟩).2 ?_
      rw [house_zero_2 ⟨x⁻¹, hx'⟩ (by simpa using hx)]
      exact PolynomialBranchConditions.zero_mem
  · rintro x ⟨b, -, rfl⟩
    exact b.2
  · exact hmem

omit hS in
theorem refined_valuation_criterion (O O' : ValuationSubring Ω) {K : Type} [Field K] (ρ : O →+* K)
    (hρ : ∀ a : O, ρ a = 0 ↔ O.valuation (a : Ω) < 1) (PolynomialBranchConditions : ValuationSubring K) (hle : O' ≤ O)
    (hmem : ∀ a : O, ((a : Ω) ∈ O' ↔ ρ a ∈ PolynomialBranchConditions)) (a : O) :
    O'.valuation (a : Ω) < 1 ↔ PolynomialBranchConditions.valuation (ρ a) < 1 := by
  rw [valuation_lt_one_iff_zero_or_inv_not_mem, valuation_lt_one_iff_zero_or_inv_not_mem]
  by_cases hb : (a : Ω)⁻¹ ∈ O
  · by_cases h0 : (a : Ω) = 0
    · have : a = 0 := Subtype.ext h0
      simp [this]
    · have hm : ρ a * ρ ⟨_, hb⟩ = 1 := by
        rw [← map_mul, ← map_one ρ]
        congr 1
        exact Subtype.ext (mul_inv_cancel₀ h0)
      have eva_108 : ρ a ≠ 0 := left_ne_zero_of_mul_eq_one hm
      rw [← eq_inv_of_mul_eq_one_right hm, ← hmem ⟨_, hb⟩]
      simp [h0, eva_108]
  · have h1 : ρ a = 0 := (hρ a).2 ((valuation_lt_one_iff_zero_or_inv_not_mem O a).2 (Or.inr hb))
    simp only [h1, true_or, iff_true]
    exact Or.inr fun h => hb (hle h)


theorem local_exponent_mono {l e e' : ℕ} {D D' : Ideal S.R} (hD : D.IsPrime) (hD' : D'.IsPrime) (hI : S.I ≤ D) (hle : D ≤ D')
    (h : S.Loc l D e) (h' : S.Loc l D' e') : e ≤ e' := by
  obtain ⟨Ω, _, _, _, y, hy⟩ := ValuedFieldExtensions_6.D.exi_109 (k := k) S.prime
  have hgen : S.GeneralPosition_1 y := hy
  obtain ⟨O, hO⟩ := ValuedFieldExtensions_6.D.exists_maximal_ideal_of_valuation y hD (hy ▸ hI)
  obtain ⟨K, _, _, ρ, -, hc, hz, hac⟩ := ValuedFieldExtensions_6.D.exists_surjective_residue_map_1 O hO.1
  have : IsAlgClosed K := hac ‹_›
  let c : k →+* O := (algebraMap k Ω).codRestrict O hO.1
  let ψ : S.R →+* O := MvPolynomial.eval₂Hom c fun i => ⟨y i, hO.2.1 i⟩
  let yb : S.ι → K := fun i => ρ ⟨y i, hO.2.1 i⟩
  have hψ : ∀ P : S.R, ((ψ P : O) : Ω) = aeval y P := by
    intro P
    have : O.subtype.comp ψ = (aeval y : S.R →ₐ[k] Ω).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, ψ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C]
        rfl
      · intro i
        simp only [RingHom.comp_apply, ψ, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X]
        rfl
    exact congrArg (fun f : S.R →+* Ω => f P) this
  have h_loc_24607 : ∀ P : S.R, ρ (ψ P) = aeval yb P := by
    intro P
    have : ρ.comp ψ = (aeval yb : S.R →ₐ[k] K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, ψ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C]
        exact hc r
      · intro i
        simp [ψ, yb]
    exact congrArg (fun f : S.R →+* K => f P) this
  have hyb : eval_eq_zero_of_mapped_theta_vanishing k yb = D := by
    ext P
    simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker]
    rw [← h_loc_24607, hz, hψ]
    exact ((hO.2.2 P)).symm
  obtain ⟨PolynomialBranchConditions, h_loc_10103⟩ := ValuedFieldExtensions_6.D.exists_maximal_ideal_of_valuation yb hD' (hyb ▸ hle)
  obtain ⟨O', h_arg_9838, h_arg_13843⟩ := exists_valuation_subring_refinement O ρ hz PolynomialBranchConditions
  have h_loc_12522 : valuation_relation_condition O' y D' := by
    refine ⟨fun r => (h_arg_13843 ⟨_, hO.1 r⟩).2 ?_, fun i => (h_arg_13843 ⟨_, hO.2.1 i⟩).2 (h_loc_10103.2.1 i), ?_⟩
    · have := hc r
      rw [this]
      exact h_loc_10103.1 r
    · intro P
      rw [← hψ, refined_valuation_criterion O O' ρ hz PolynomialBranchConditions h_arg_9838 h_arg_13843, h_loc_24607]
      exact h_loc_10103.2.2 P
  rw [← h Ω y O hgen hO, ← h' Ω y O' hgen h_loc_12522]
  refine Set.ncard_le_ncard ?_ ((S.exists_finite_field_parameters l (S.cont_diff_at_complex_linear_apply^[l] y)).subset ?_)
  · rintro y' ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i => ?_⟩
    have h4 := (valuation_lt_one_iff_zero_or_inv_not_mem O _).1 (h3 i)
    exact (valuation_lt_one_iff_zero_or_inv_not_mem O' _).2 (h4.imp id fun h hm => h (h_arg_9838 hm))
  · rintro y' ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
theorem iterate_fiber_cardinality_bound [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.power_series_evaluation_condition z) : ∃ y e, S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[l] y = z ∧
    S.Loc l (eval_eq_zero_of_mapped_theta_vanishing k y) e ∧ S.d ^ (l * S.n) ≤ e * {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[l] y = z}.ncard := by
  classical
  set s := (S.exists_finite_field_parameters l z).toFinset with hs
  let specialize_coefficients : (S.ι → Ω) → ℕ := fun y => if h : S.power_series_evaluation_condition y then
    Classical.choose (S.exists_ratfunc_local_filtration hS l (RingHom.ker_isPrime _) h) else 0
  have h_loc_17223 : ∀ y, S.power_series_evaluation_condition y → S.Loc l (eval_eq_zero_of_mapped_theta_vanishing k y) (specialize_coefficients y) := by
    intro y hy
    have := Classical.choose_spec (S.exists_ratfunc_local_filtration hS l (RingHom.ker_isPrime _) hy)
    simp only [specialize_coefficients, hy, ↓reduceDIte]
    exact this.2.2.1
  obtain ⟨χ, h_monic_49, h_loc_9567, hχ⟩ := S.exists_monic_polynomial_on_iterated_fibers hS l 0
  have is_unit_of_matrix_base_change := hχ Ω z specialize_coefficients hz (fun y hy _ => h_loc_17223 y hy)
  have hsum : ∑ y ∈ s, specialize_coefficients y = S.d ^ (l * S.n) := by
    have h1 := congrArg Polynomial.natDegree is_unit_of_matrix_base_change
    rw [h_monic_49.natDegree_map, h_loc_9567] at h1
    simp only [map_zero, sub_zero, Finset.prod_pow_eq_pow_sum,
      Polynomial.natDegree_X_pow] at h1
    rw [← hs] at h1
    exact h1.symm
  have hpos : 0 < S.d ^ (l * S.n) := pow_pos (by have := S.two_le; omega) _
  have eva_108 : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    rw [h, Finset.sum_empty] at hsum
    omega
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image s specialize_coefficients eva_108
  have hy' : S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[l] y = z := by simpa [hs] using hy
  refine ⟨y, specialize_coefficients y, hy'.1, hy'.2, h_loc_17223 y hy'.1, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ (S.exists_finite_field_parameters l z), ← hs, ← hsum, mul_comm]
  calc ∑ y ∈ s, specialize_coefficients y ≤ ∑ _y ∈ s, specialize_coefficients y := Finset.sum_le_sum hmax
    _ = s.card * specialize_coefficients y := by rw [Finset.sum_const, smul_eq_mul]
omit hS in
theorem iterate_preserves_general_position {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) (l : ℕ) : S.power_series_evaluation_condition (S.cont_diff_at_complex_linear_apply^[l] y) ∧ (S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply^[l] y) ↔ S.GeneralPosition_1 y) := by
  induction l with
  | zero => exact ⟨h, Iff.rfl⟩
  | succ l ih => rw [Function.iterate_succ_apply']; exact ⟨ih.1.cont_diff_at_complex_linear_apply, (S.general_position_transform_iff ih.1).trans ih.2⟩
theorem loc_stable_under_specialization {l e : ℕ} {D : Ideal S.R} (hD : D.IsPrime) (hI : S.I ≤ D) (h : S.Loc l D e) :
    ∃ ρ ∉ D, ∀ D' : Ideal S.R, D'.IsPrime → D ≤ D' → ρ ∉ D' → S.Loc l D' e := by
  classical
  obtain ⟨K, _, _, _, z₀, rfl⟩ := ValuedFieldExtensions_6.D.exi_109 hD
  obtain ⟨c, hc⟩ := ValuedFieldExtensions_6.D.exists_index_of_distinct_coordinates (k := k) _ (S.exists_finite_field_parameters l (S.cont_diff_at_complex_linear_apply^[l] z₀))
  obtain ⟨χ, -, -, hχ⟩ := S.exists_monic_polynomial_on_iterated_fibers hS l (∑ i, C (c i) * X i)
  obtain ⟨G, hG⟩ := spanning_family_vanishing_criterion.polynomial_pair_coefficient_bound S l
  have hθ : ∀ y : S.ι → K, aeval y (∑ i, C (c i) * X i : S.R) = ∑ i, c i • y i := fun y => by simp [Algebra.smul_def]
  generalize (∑ i, C (c i) * X i : S.R) = θ at hχ hθ
  have key : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : S.ι → Ω) (e' : ℕ), S.power_series_evaluation_condition y →
      S.Loc l (eval_eq_zero_of_mapped_theta_vanishing k y) e' → ∃ ν : Polynomial Ω, aeval y (((χ.map (aeval G : S.R →ₐ[k] S.R).toRingHom).comp
        (Polynomial.X + Polynomial.C θ)).coeff e) = (Polynomial.X ^ e' * ν).coeff e ∧
        ((∀ y', S.power_series_evaluation_condition y' → S.cont_diff_at_complex_linear_apply^[l] y' = S.cont_diff_at_complex_linear_apply^[l] y → aeval y θ = aeval y' θ → y' = y) → ν.coeff 0 ≠ 0) := by
    intro Ω _ _ _ y e' hy h'
    choose! e₁ he₁ using fun (y' : S.ι → Ω) (h : S.power_series_evaluation_condition y') => S.exists_ratfunc_local_filtration hS l (D := eval_eq_zero_of_mapped_theta_vanishing k y') (RingHom.ker_isPrime _) h
    obtain rfl := (he₁ y hy).2.2.2 e' h'
    have h1 := hχ Ω _ e₁ (S.iterate_preserves_general_position hy l).1 fun y' h _ => (he₁ y' h).2.2.1
    have h2 : (aeval y : S.R →ₐ[k] Ω).toRingHom.comp (aeval G : S.R →ₐ[k] S.R).toRingHom =
        (aeval (S.cont_diff_at_complex_linear_apply^[l] y) : S.R →ₐ[k] Ω).toRingHom := RingHom.ext fun P => by
      rw [← hG Ω y]
      exact comp_aeval_apply (f := G) (aeval y : S.R →ₐ[k] Ω) P
    refine ⟨∏ y' ∈ (S.exists_finite_field_parameters l (S.cont_diff_at_complex_linear_apply^[l] y)).toFinset.erase y,
      ((Polynomial.X - Polynomial.C (aeval y' θ)) ^ e₁ y').comp (Polynomial.X + Polynomial.C (aeval y θ)), ?_, fun hs => ?_⟩
    · refine (Polynomial.coeff_map (aeval y : S.R →ₐ[k] Ω).toRingHom e).symm.trans (congrArg (fun p : Polynomial Ω => p.coeff e) ?_)
      have h3 : (Polynomial.X + Polynomial.C θ).map (aeval y : S.R →ₐ[k] Ω).toRingHom =
          Polynomial.X + Polynomial.C (aeval y θ) := by rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]; rfl
      rw [Polynomial.map_comp, Polynomial.map_map, h2, h1, h3, Polynomial.prod_comp,
        ← Finset.mul_prod_erase _ _ (((S.exists_finite_field_parameters l (S.cont_diff_at_complex_linear_apply^[l] y)).mem_toFinset (a := y)).2 ⟨hy, rfl⟩),
        Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun y' hy' e => ?_
      obtain ⟨a1, a2⟩ := Finset.mem_erase.1 hy'
      obtain ⟨a3, le_one_sub_inv_mul⟩ := (Set.Finite.mem_toFinset _).1 a2
      rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, zero_add] at e
      exact a1 (hs y' a3 le_one_sub_inv_mul (sub_eq_zero.1 (pow_eq_zero_iff'.1 e).1))
  refine ⟨((χ.map (aeval G : S.R →ₐ[k] S.R).toRingHom).comp (Polynomial.X + Polynomial.C θ)).coeff e, fun hm => ?_,
    fun D' hD' hle hρ => ?_⟩
  · obtain ⟨ν, n1, power_growth_estimate_of_le_pow⟩ := key K z₀ e hI h
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at n1
    exact power_growth_estimate_of_le_pow (fun y' a b c => hc ⟨a, b⟩ ⟨hI, rfl⟩ ((hθ y').symm.trans (c.symm.trans (hθ z₀)))) (n1.symm.trans hm)
  · obtain ⟨K', _, _, _, z, rfl⟩ := ValuedFieldExtensions_6.D.exi_109 hD'
    obtain ⟨e', -, -, lie_bracket_eq_zero_of_ne, -⟩ := S.exists_ratfunc_local_filtration hS l hD' (hI.trans hle)
    obtain ⟨ν, n1, -⟩ := key K' z e' (hI.trans hle) lie_bracket_eq_zero_of_ne
    rw [le_antisymm (S.local_exponent_mono hS hD hD' hI hle h lie_bracket_eq_zero_of_ne) (not_lt.1 fun hlt => hρ (n1.trans ?_))]
    · exact lie_bracket_eq_zero_of_ne
    · rw [Polynomial.coeff_X_pow_mul', ite_eq_right hlt.not_ge]

omit hS in
theorem exists_place_and_fraction_presentation {y : S.ι → Ω} (hy : S.GeneralPosition_1 y) (ht : S.exists_bounded_conjugate_fields y = ⊤) {D} (hD : S.is_metric_interpolant D) {O : ValuationSubring Ω}
    (hc : valuation_relation_condition O y D) : (∃ w : Place_1 k Ω, place_valuation_subring w = O) ∧ ∀ a, a ∈ O ↔ ∃ P Q : S.R, Q ∉ D ∧ a = aeval y P / aeval y Q := by
  refine spanning_family_vanishing_criterion.height_one_valuation_relation (by rw [show eval_eq_zero_of_mapped_theta_vanishing k y = S.I from hy]; exact S.normal) ht hc (hD.2.2.trans ?_)
  rw [← (S.general_position_iff hy.ge).1 hy, trdeg_of_independent_coordinate_polynomials, show adjoin k (Set.range y) = ⊤ from ht]
  exact topEquiv.trdeg_eq
omit hS [IsAlgClosed k] in
theorem conjugate_fields_comp {E : Type} [Field E] [Algebra k E] (φ : E →ₐ[k] Ω) (y : S.ι → E) : S.exists_bounded_conjugate_fields (φ ∘ y) = (S.exists_bounded_conjugate_fields y).map φ := by
  rw [exists_bounded_conjugate_fields, exists_bounded_conjugate_fields, adjoin_map, Set.range_comp]
omit hS in
theorem metric_interpolant_iterate_push {D} (hD : S.is_metric_interpolant D) (l : ℕ) : S.is_metric_interpolant (S.push^[l] D) := by
  induction l with
  | zero => exact hD
  | succ l ih => rw [Function.iterate_succ_apply']; exact (S.push_preserves_metric_interpolation ih.1 ih.2.1).2 ih
theorem separable_over_iterated_coordinate_field {y : S.ι → Ω} (hy : S.power_series_evaluation_condition y) (ht : S.exists_bounded_conjugate_fields y = ⊤) (l : ℕ) :
    FiniteDimensional (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y)) Ω ∧ Algebra.IsSeparable (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y)) Ω := by
  have h1 : ∀ a ∈ Set.range y, IsSeparable (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y)) a := by
    rintro _ ⟨i, rfl⟩; exact (S.minpoly_coordinate_degree_le hS hy l i).1
  have h2 : adjoin (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y)) (Set.range y) = ⊤ := adjoin_eq_top_of_adjoin_eq_top k ht
  have h3 := finiteDimensional_adjoin fun a ha => (h1 a ha).isIntegral
  rw [h2] at h3
  exact ⟨topEquiv.toLinearEquiv.finiteDimensional, ⟨fun a => mem_separableClosure_iff.1
    ((h2.ge.trans (adjoin_le_iff.2 fun a ha => mem_separableClosure_iff.2 (h1 a ha))) (mem_top (x := a)))⟩⟩
theorem loc_of_residue_map [IsAlgClosed Ω] {l e : ℕ} {y : S.ι → Ω} (hy : S.GeneralPosition_1 y) {D} (hI : S.I ≤ D) {O : ValuationSubring Ω}
    (hc : valuation_relation_condition O y D) (h : S.Loc l D e) {K : Type} [Field K] [Algebra k K] [IsAlgClosed K] {r : Ω → K}
    (hr : spanning_family_vanishing_criterion.IsValuationRingSpecialization k O r) (hs : ∀ b, ∃ a ∈ O, r a = b) : 0 < (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] (r ∘ y))).relfinrank (S.exists_bounded_conjugate_fields (r ∘ y)) ∧
    {y' | S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = S.cont_diff_at_complex_linear_apply^[l] y ∧ valuation_relation_condition O y' D}.ncard =
      e * (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] (r ∘ y))).relfinrank (S.exists_bounded_conjugate_fields (r ∘ y)) := by
  have h0 := hr.coordinate_polynomial_base_change hc
  have hY : {b | eval_eq_zero_of_mapped_theta_vanishing k b = eval_eq_zero_of_mapped_theta_vanishing k (r ∘ y) ∧ S.cont_diff_at_complex_linear_apply^[l] b = S.cont_diff_at_complex_linear_apply^[l] (r ∘ y)}.Finite :=
    (S.exists_finite_field_parameters l _).subset fun b hb => ⟨hI.trans (hb.1.trans h0).ge, hb.2⟩
  have hg := (S.iterate_preserves_general_position hy.ge l).2.2 hy
  rw [← S.iterate_relative_rank_bound hS (hI.trans h0.ge) l]
  refine ⟨(Set.ncard_pos hY).2 ⟨_, rfl, rfl⟩, spanning_family_vanishing_criterion.ncard_eq_mul_of_constant_fiber ((S.exists_finite_field_parameters l _).subset fun b hb => ⟨hb.1, hb.2.1⟩) hY
    (fun y' => r ∘ y') (fun y' hy' => ⟨(hr.coordinate_polynomial_base_change hy'.2.2).trans h0.symm, ?_⟩) e fun b hb => ?_⟩
  · rw [(hr.cont_diff_at_complex_linear_apply hc.1 S hy'.2.2.2.1 l).1, (hr.cont_diff_at_complex_linear_apply hc.1 S hc.2.1 l).1, hy'.2.1]
  choose ζ map_zeta_ratio_inv_action determinant_product_equations_of_fintype using fun i => hs (b i)
  obtain rfl : r ∘ ζ = b := funext determinant_product_equations_of_fintype
  have mab_100 : ∀ {a b : S.ι → Ω}, (∀ i, b i ∈ O) → (∀ i, O.valuation (a i - b i) < 1) → (∀ i, a i ∈ O) ∧ r ∘ a = r ∘ b :=
    fun {a b} hb hab => by
      have ha : ∀ i, a i ∈ O := fun i => by simpa using add_mem ((O.valuation_le_one_iff _).1 (hab i).le) (hb i)
      exact ⟨ha, funext fun i => (hr.normalized_polynomial_eq_iff (ha i) (hb i)).2 (hab i)⟩
  obtain ⟨y', a1, a2, a3⟩ := S.valuation_bound_of_iterated_coordinates l hg O hc.1 ζ map_zeta_ratio_inv_action
    (fun P hP => ((hr.exists_maximal_ideal_of_valuation hc.1 map_zeta_ratio_inv_action).2.2 P).1 ((hb.1.trans h0).ge (hI hP))) fun i =>
      (hr.normalized_polynomial_eq_iff ((hr.cont_diff_at_complex_linear_apply hc.1 S map_zeta_ratio_inv_action l).2 i) ((hr.cont_diff_at_complex_linear_apply hc.1 S hc.2.1 l).2 i)).1
        (congrFun ((hr.cont_diff_at_complex_linear_apply hc.1 S map_zeta_ratio_inv_action l).1.symm.trans (hb.2.trans (hr.cont_diff_at_complex_linear_apply hc.1 S hc.2.1 l).1)) i)
  obtain ⟨le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := mab_100 map_zeta_ratio_inv_action a3
  have exists_maximal_ideal_of_valuation : ∀ {a : S.ι → Ω}, (∀ i, a i ∈ O) → r ∘ a = r ∘ ζ → valuation_relation_condition O a D := fun {a} ha e => by
    have := hr.exists_maximal_ideal_of_valuation hc.1 ha
    rwa [e, hb.1, h0] at this
  refine Eq.trans (congrArg Set.ncard ?_) (h Ω y' O ((S.iterate_preserves_general_position a1 l).2.1 (by rw [a2]; exact hg)) (exists_maximal_ideal_of_valuation le_one_sub_inv_mul iterate_two_pow_le_ack))
  refine Set.ext fun a => ⟨fun ha => ⟨ha.1.1, ha.1.2.1.trans a2.symm, fun i => ?_⟩, fun ha => ?_⟩
  · exact (hr.normalized_polynomial_eq_iff (ha.1.2.2.2.1 i) (le_one_sub_inv_mul i)).1 (congrFun (ha.2.trans iterate_two_pow_le_ack.symm) i)
  · obtain ⟨evr_100, blm_100⟩ := mab_100 le_one_sub_inv_mul ha.2.2
    exact ⟨⟨ha.1, ha.2.1.trans a2, exists_maximal_ideal_of_valuation evr_100 (blm_100.trans iterate_two_pow_le_ack)⟩, blm_100.trans iterate_two_pow_le_ack⟩
theorem loc_of_compatible_field_maps {l e e₀ : ℕ} {y : S.ι → Ω} (hy : S.GeneralPosition_1 y) (ht : S.exists_bounded_conjugate_fields y = ⊤) {D} (hD : S.is_metric_interpolant D) {w : Place_1 k Ω}
    (hc : valuation_relation_condition (place_valuation_subring w) y D) (h : S.Loc l D e) {v : Place_1 k (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y))}
    (hl : compatible_field_maps (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y)).val w v e₀) : e₀ = e := by
  classical
  obtain ⟨_, _⟩ := S.separable_over_iterated_coordinate_field hS hy.ge ht l
  have hvw : (place_valuation_subring w).comap (algebraMap (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y)) Ω) = place_valuation_subring v := by
    ext a
    refine (w.domain_zero_iff_valuation_le_one (u := (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y)).val a)).symm.trans (Iff.trans ?_ v.domain_zero_iff_valuation_le_one)
    rw [w.order_condition_iff_div_uniformizer, v.order_condition_iff_div_uniformizer, map_eq_zero, hl.2]
    exact or_congr_right (mul_nonneg_iff_of_pos_left (by exact_mod_cast hl.1))
  have h_le_1258 : valuation_relation_condition (place_valuation_subring v) (spanning_family_vanishing_criterion.exists_prime_le_of_derivative_det_not_mem k (S.cont_diff_at_complex_linear_apply^[l] y)) (S.push^[l] D) := by
    rw [← hvw]
    exact (spanning_family_vanishing_criterion.valuation_relation_comap_iff (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y)).val (spanning_family_vanishing_criterion.exists_prime_le_of_derivative_det_not_mem k (S.cont_diff_at_complex_linear_apply^[l] y)) _).2 (spanning_family_vanishing_criterion.iterate_preserves_interpolation S hc l)
  have valuation_bound_weighted_family := (spanning_family_vanishing_criterion.valuation_subring_specialization v).top (spanning_family_vanishing_criterion.exists_preimage_of_integral v) h_le_1258 (S.exists_place_and_fraction_presentation ((spanning_family_vanishing_criterion.annihilator_eq_of_overfield _).trans ((S.iterate_preserves_general_position hy.ge l).2.2 hy)) (spanning_family_vanishing_criterion.adjoin_descended_relation_eq_top (S.cont_diff_at_complex_linear_apply^[l] y))
    (S.metric_interpolant_iterate_push hD l) h_le_1258).2
  have lw := (S.exists_place_and_fraction_presentation hy ht hD hc).2
  have exists_ring_maps_with_nilpotent_images := (spanning_family_vanishing_criterion.valuation_subring_specialization w).top (spanning_family_vanishing_criterion.exists_preimage_of_integral w) hc lw
  obtain ⟨ψ, hψ⟩ := residue_transport _ hl
  obtain ⟨O, hO, -⟩ := exists_valuation_extension_of_independent (L := AlgebraicClosure Ω) (place_valuation_subring w) (Empty.elim : Empty → AlgebraicClosure Ω)
    (algebraicIndependent_empty_type_iff.2 (algebraMap Ω (AlgebraicClosure Ω)).injective)
  let ι₀ := IsScalarTower.toAlgHom k Ω (AlgebraicClosure Ω)
  have h_loc_12522 : O.comap (ι₀ : Ω →+* AlgebraicClosure Ω) = place_valuation_subring w := hO
  have hc' : valuation_relation_condition O (ι₀ ∘ y) D := (spanning_family_vanishing_criterion.valuation_relation_comap_iff ι₀ y D).1 (by rw [h_loc_12522]; exact hc)
  obtain ⟨K, _, _, ρ, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ := ValuedFieldExtensions_6.D.exists_surjective_residue_map_1 O hc'.1
  have := mul_pow_add_sq_le inferInstance
  obtain ⟨r, hr⟩ : ∃ r : AlgebraicClosure Ω → K, ∀ a (ha : a ∈ O), r a = ρ ⟨a, ha⟩ :=
    ⟨fun a => if h : a ∈ O then ρ ⟨a, h⟩ else 0, fun a ha => dite_eq_left ha⟩
  have hm : ∀ a : place_valuation_subring w, ((ι₀ : Ω →+* AlgebraicClosure Ω).comp (place_valuation_subring w).subtype) a ∈ O := fun a => h_loc_12522.ge a.2
  obtain ⟨j, hj⟩ : ∃ j : BasedComparisonFamily w →ₐ[k] K, j ∘ dist_le_of_rare_residue_error w ∘ y = r ∘ ι₀ ∘ y := by
    let j₀ : BasedComparisonFamily w →+* K := Ideal.Quotient.lift (IsLocalRing.maximalIdeal (place_valuation_subring w)) (ρ.comp (RingHom.codRestrict _ O hm))
      fun a ha => (add_le_mul_add_div _).2 ((spanning_family_vanishing_criterion.valuation_comap_lt_one_iff_map_lt_one (ι₀ : Ω →+* AlgebraicClosure Ω) (a : Ω)).1 (by
        rw [h_loc_12522]; exact ((place_valuation_subring w).valuation_lt_one_iff a).1 ha))
    have degree_budget : ∀ a (ha : a ∈ place_valuation_subring w), j₀ (IsLocalRing.residue (place_valuation_subring w) ⟨a, ha⟩) = r (ι₀ a) := fun a ha =>
      (hr (ι₀ a) (hm ⟨a, ha⟩)).symm
    refine ⟨⟨j₀, fun c => (degree_budget _ (algebra_map_mem_of_abs_le_one w c)).trans ?_⟩, funext fun i => ?_⟩
    · rw [ι₀.commutes, hr _ (hc'.1 c), r2]
    · have e : dist_le_of_rare_residue_error w (y i) = IsLocalRing.residue (place_valuation_subring w) ⟨y i, hc.2.1 i⟩ := dite_eq_left (hc.2.1 i)
      exact (congrArg j₀ e).trans (degree_budget _ _)
  obtain ⟨c1, c2⟩ := S.loc_of_residue_map hS ((spanning_family_vanishing_criterion.quadratic_annihilator_comp_alg_hom ι₀ y).trans hy) hD.2.1 hc' h (spanning_family_vanishing_criterion.specialization_of_residue_map hc'.1 ρ r2 add_le_mul_add_div hr)
    fun b => by obtain ⟨a, rfl⟩ := r1 b; exact ⟨a, a.2, hr a a.2⟩
  have curve_point_vanishing_of_fiber_hypotheses : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] (dist_le_of_rare_residue_error w ∘ y)) = ψ.fieldRange := by
    rw [((spanning_family_vanishing_criterion.valuation_subring_specialization w).cont_diff_at_complex_linear_apply hc.1 S hc.2.1 l).1, show dist_le_of_rare_residue_error w ∘ S.cont_diff_at_complex_linear_apply^[l] y = ψ ∘ dist_le_of_rare_residue_error v ∘ spanning_family_vanishing_criterion.exists_prime_le_of_derivative_det_not_mem k (S.cont_diff_at_complex_linear_apply^[l] y) from
      funext fun i => (hψ (spanning_family_vanishing_criterion.exists_prime_le_of_derivative_det_not_mem k (S.cont_diff_at_complex_linear_apply^[l] y) i)).symm, S.conjugate_fields_comp, AlgHom.fieldRange_eq_map]
    exact congrArg (IntermediateField.map ψ) valuation_bound_weighted_family
  rw [← hj, spanning_family_vanishing_criterion.iterate_comp_embedding_1 S j, S.conjugate_fields_comp j, S.conjugate_fields_comp j, relfinrank_map_map, curve_point_vanishing_of_fiber_hypotheses, show S.exists_bounded_conjugate_fields (dist_le_of_rare_residue_error w ∘ y) = ⊤ from exists_ring_maps_with_nilpotent_images,
    relfinrank_top_right] at c1 c2
  have integer_ring_criterion_of_saturation := ValuedFieldExtensions_6.D.separable_place_extension O v (by
    rw [IsScalarTower.algebraMap_eq _ Ω (AlgebraicClosure Ω), ← ValuationSubring.comap_comap, hO, hvw]) w e₀ hl ψ hψ
  refine Nat.eq_of_mul_eq_mul_right c1 (integer_ring_criterion_of_saturation.symm.trans (Eq.trans ?_ c2))
  refine Set.ncard_congr (fun σ _ => σ.restrictScalars k ∘ y) (fun σ hσ => ⟨((spanning_family_vanishing_criterion.quadratic_annihilator_comp_alg_hom _ y).trans hy).ge, ?_, ?_⟩)
    (fun σ σ' _ _ e => AlgHom.ext fun a => spanning_family_vanishing_criterion.app_eq_of_eq_on_unit (σ.restrictScalars k) (σ'.restrictScalars k) e a (ht.ge mem_top))
    fun y' hy' => ?_
  · rw [spanning_family_vanishing_criterion.iterate_comp_embedding_1, spanning_family_vanishing_criterion.iterate_comp_embedding_1]
    exact funext fun i => (σ.commutes (spanning_family_vanishing_criterion.exists_prime_le_of_derivative_det_not_mem k (S.cont_diff_at_complex_linear_apply^[l] y) i)).trans (IsScalarTower.algebraMap_apply _ Ω _ _)
  · have e : O.comap (σ.restrictScalars k : Ω →+* AlgebraicClosure Ω) = place_valuation_subring w := hσ
    exact (spanning_family_vanishing_criterion.valuation_relation_comap_iff _ y D).1 (by rw [e]; exact hc)
  · have symmetric_shear_conjugation : S.GeneralPosition_1 (ι₀ ∘ y) := (spanning_family_vanishing_criterion.quadratic_annihilator_comp_alg_hom ι₀ y).trans hy
    have g1 : S.GeneralPosition_1 y' := (S.iterate_preserves_general_position hy'.1 l).2.1 (by rw [hy'.2.1]; exact (S.iterate_preserves_general_position symmetric_shear_conjugation.ge l).2.2 symmetric_shear_conjugation)
    obtain ⟨τ, hτ⟩ := ValuedFieldExtensions_6.D.algebraic_adjoin_of_dimension_gap (k := k) (symmetric_shear_conjugation.trans g1.symm)
    obtain ⟨φ, hφ⟩ : ∃ φ : Ω →ₐ[k] AlgebraicClosure Ω, φ ∘ y = y' := ⟨τ.toAlgHom.comp ι₀, hτ⟩
    have g2 : φ ∘ S.cont_diff_at_complex_linear_apply^[l] y = ι₀ ∘ S.cont_diff_at_complex_linear_apply^[l] y := by rw [← spanning_family_vanishing_criterion.iterate_comp_embedding_1, ← spanning_family_vanishing_criterion.iterate_comp_embedding_1, hφ, hy'.2.1]
    refine ⟨⟨(φ : Ω →+* AlgebraicClosure Ω), fun a => (spanning_family_vanishing_criterion.app_eq_of_eq_on_unit φ ι₀ g2 a a.2).trans
      (IsScalarTower.algebraMap_apply _ Ω _ a).symm⟩, ?_, hφ⟩
    have lift_compatibility_of_intertwining := (S.exists_place_and_fraction_presentation hy ht hD ((spanning_family_vanishing_criterion.valuation_relation_comap_iff φ y D).2 (by rw [hφ]; exact hy'.2.2))).2
    exact SetLike.ext fun a => (lift_compatibility_of_intertwining a).trans (lw a).symm
theorem exists_cofinal_valuation_element {l e : ℕ} {y : S.ι → Ω} (hy : S.GeneralPosition_1 y) {O : ValuationSubring Ω} {D} (hD : S.is_metric_interpolant D) (hc : valuation_relation_condition O y D)
    (h : S.Loc l D e) : ∃ u ∈ S.exists_bounded_conjugate_fields y, O.valuation u < 1 ∧ u ≠ 0 ∧
      (∀ a ∈ S.exists_bounded_conjugate_fields y, a ≠ 0 → ∃ n : ℤ, O.valuation a = O.valuation u ^ n) ∧
      (∀ a ∈ S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y), a ≠ 0 → ∃ n : ℤ, O.valuation a = O.valuation u ^ (e * n)) ∧
      ∃ a ∈ S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y), O.valuation a = O.valuation u ^ e := by
  obtain ⟨L, _, _, φ, y, rfl, ht⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (φ : L →ₐ[k] Ω) (y' : S.ι → L),
      y = φ ∘ y' ∧ S.exists_bounded_conjugate_fields y' = ⊤ := ⟨adjoin k (Set.range y), _, _, (adjoin k (Set.range y)).val, spanning_family_vanishing_criterion.exists_prime_le_of_derivative_det_not_mem k y, rfl, spanning_family_vanishing_criterion.adjoin_descended_relation_eq_top y⟩
  replace hy : S.GeneralPosition_1 y := (spanning_family_vanishing_criterion.quadratic_annihilator_comp_alg_hom φ y).symm.trans hy
  replace hc := (spanning_family_vanishing_criterion.valuation_relation_comap_iff φ y D).2 hc
  obtain ⟨w, hw⟩ := (S.exists_place_and_fraction_presentation hy ht hD hc).1
  have := (S.separable_over_iterated_coordinate_field hS hy.ge ht l).1
  obtain ⟨⟨v, e₀⟩, hl, -⟩ := exists_uniform_section_delta (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y)).val (by
    rw [exi_111, fieldRange_val]; exact Module.finrank_pos) w
  obtain rfl : e₀ = e := S.loc_of_compatible_field_maps hS hy ht hD (by rw [hw]; exact hc) h hl
  have le : ∀ a b, w.val a ≤ w.val b → O.valuation (φ a) ≤ O.valuation (φ b) := fun a b hab =>
    (spanning_family_vanishing_criterion.residue_finrank_bound_of_degree (φ : L →+* Ω) a b).1 (by rw [← hw]; exact (w.val.isEquiv_valuation_valuationSubring a b).1 hab)
  have key : ∀ a, a ≠ 0 → O.valuation (φ a) = O.valuation (φ w.eventually_norm_sub_fderiv_le_second_variable) ^ w.valuation_pow_degree_le_of_total_degree_le a := fun a ha => by
    have e : w.val a = w.val (w.eventually_norm_sub_fderiv_le_second_variable ^ w.valuation_pow_degree_le_of_total_degree_le a) := by
      rw [w.transfer_of_surjective_reindexing ha, w.transfer_of_surjective_reindexing (zpow_ne_zero _ w.valuation_gap_ne_zero), w.valuation_exponent_zpow_1, w.uniformizer_order, mul_one]
    rw [← map_zpow₀, ← map_zpow₀]
    exact le_antisymm (le _ _ e.le) (le _ _ e.ge)
  rw [spanning_family_vanishing_criterion.iterate_comp_embedding_1, S.conjugate_fields_comp, S.conjugate_fields_comp, ht]
  refine ⟨φ w.eventually_norm_sub_fderiv_le_second_variable, ⟨_, mem_top, rfl⟩, (spanning_family_vanishing_criterion.valuation_comap_lt_one_iff_map_lt_one (φ : L →+* Ω) _).1 (by
    rw [← hw]; exact (spanning_family_vanishing_criterion.valuation_subring_valuation_lt_one_iff w).2 (w.order_sub_const_iff.1 w.valuation_gap_value.le)), (map_ne_zero φ).2 w.valuation_gap_ne_zero, ?_, ?_,
    φ v.eventually_norm_sub_fderiv_le_second_variable, ⟨_, v.eventually_norm_sub_fderiv_le_second_variable.2, rfl⟩, ?_⟩
  · rintro _ ⟨a, -, rfl⟩ ha
    exact ⟨_, key a ((map_ne_zero φ).1 ha)⟩
  · rintro _ ⟨a, ha', rfl⟩ ha
    exact ⟨v.valuation_pow_degree_le_of_total_degree_le ⟨a, ha'⟩, (key a ((map_ne_zero φ).1 ha)).trans (congrArg _ (hl.2 ⟨a, ha'⟩))⟩
  · have e1 : w.valuation_pow_degree_le_of_total_degree_le v.eventually_norm_sub_fderiv_le_second_variable = e₀ * v.valuation_pow_degree_le_of_total_degree_le v.eventually_norm_sub_fderiv_le_second_variable := hl.2 v.eventually_norm_sub_fderiv_le_second_variable
    rw [key _ fun e => v.valuation_gap_ne_zero (Subtype.ext e), e1, v.uniformizer_order, mul_one, zpow_natCast]

theorem finite_separated_interpolants : {D | S.is_metric_interpolant D ∧ S.SeparatedCriticalValues D}.Finite := by
  obtain ⟨Δ, hΔ, -, automorphy_function_size, -⟩ := S.cardinality_and_separated_critical_values hS
  obtain ⟨Ω', _, _, y, hy, -⟩ := S.exists_witt_coefficients_of_support_bound
  have h_loc_12400 : S.push S.I = S.I := by
    have h1 := S.annihilation_of_stable_ideal y
    have h2 : S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply y) := (S.general_position_transform_iff hy.ge).2 hy
    rw [hy] at h1
    rw [← h1]
    exact h2
  have hg : bind₁ S.F Δ ∉ S.I := by
    intro h
    have h' : Δ ∈ S.push S.I := Ideal.mem_comap.2 h
    rw [h_loc_12400] at h'
    exact hΔ h'
  refine (S.finite_interpolants_containing_element hg).subset ?_
  rintro D ⟨hD, hc⟩
  exact ⟨hD, Ideal.mem_comap.1 (automorphy_function_size D hD.1 hD.2.1 hc)⟩
omit hS in
theorem iterate_push_preserves_interpolant {D : Ideal S.R} (h : S.is_metric_interpolant D) (j : ℕ) : S.is_metric_interpolant (S.push^[j] D) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (S.push_preserves_metric_interpolation ih.1 ih.2.1).2 ih

omit hS in
theorem exists_prime_push_preimage {D : Ideal S.R} (h : S.is_metric_interpolant D) : ∃ D', S.is_metric_interpolant D' ∧ S.push D' = D := by
  obtain ⟨K, _, _, _, z, hz⟩ := ValuedFieldExtensions_6.D.exi_109 (k := k) h.1
  have h_loc_2080 : S.power_series_evaluation_condition z := by unfold power_series_evaluation_condition; rw [hz]; exact h.2.1
  obtain ⟨y, hy, rfl⟩ := S.exists_theta_mem_mul_with_smul_identity h_loc_2080
  have hp : (eval_eq_zero_of_mapped_theta_vanishing k y).IsPrime := by unfold eval_eq_zero_of_mapped_theta_vanishing; exact RingHom.ker_isPrime _
  refine ⟨eval_eq_zero_of_mapped_theta_vanishing k y, ?_, ?_⟩
  · exact (S.push_preserves_metric_interpolation hp hy).1 (by rw [← S.annihilation_of_stable_ideal y, hz]; exact h)
  · rw [← S.annihilation_of_stable_ideal y, hz]

omit hS in
theorem embedded_point_iff_unique_periodic_preimage {D : Ideal S.R} (h : S.is_metric_interpolant D) :
    S.embedded_point_condition D ↔ ∃ π, 0 < π ∧ ∀ D', S.is_metric_interpolant D' → (S.push^[π] D' = D ↔ D' = D) := by
  constructor
  · intro hE
    set B : Set (Ideal S.R) := {D' | S.is_metric_interpolant D' ∧ ∃ j, S.push^[j] D' = D} with hB
    have hfin : B.Finite := hE
    have : Finite B := hfin.to_subtype
    have hpre : ∀ x : B, ∃ y : B, S.push y.1 = x.1 := by
      rintro ⟨x, hx, j, hj⟩
      obtain ⟨y, hy, hyx⟩ := S.exists_prime_push_preimage hx
      exact ⟨⟨y, hy, j + 1, by rw [Function.iterate_succ_apply, hyx, hj]⟩, hyx⟩
    choose g hg using hpre
    have ginj : Function.Injective g := fun a b hab => Subtype.ext (by rw [← hg a, ← hg b, hab])
    have h_loc_5219 := Finite.injective_iff_surjective.1 ginj
    have hclosed : ∀ x : B, S.push x.1 ∈ B := by
      intro x
      obtain ⟨y, rfl⟩ := h_loc_5219 x
      rw [hg]
      exact y.2
    obtain ⟨f, hf⟩ : ∃ f : B → B, ∀ x, (f x).1 = S.push x.1 :=
      ⟨fun x => ⟨_, hclosed x⟩, fun _ => rfl⟩
    have finj : Function.Injective f := by
      intro a b hab
      obtain ⟨a', rfl⟩ := h_loc_5219 a
      obtain ⟨b', rfl⟩ := h_loc_5219 b
      have h1 := congrArg Subtype.val hab
      rw [hf, hf, hg, hg] at h1
      rw [Subtype.ext h1]
    have h_loc_11047 := Finite.injective_iff_surjective.1 finj
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm B, ⇑σ = f := ⟨Equiv.ofBijective f ⟨finj, h_loc_11047⟩, rfl⟩
    have com_102 : ∀ n (x : B), ((f^[n]) x).1 = S.push^[n] x.1 := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih]
    have key : ∀ x : B, S.push^[orderOf σ] x.1 = x.1 := by
      intro x
      rw [← com_102, ← hσ, Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
      rfl
    refine ⟨orderOf σ, orderOf_pos σ, fun D' hD' => ⟨fun h' => ?_, fun h' => ?_⟩⟩
    · have h2 : S.push^[orderOf σ] D' = D' := key ⟨D', hD', _, h'⟩
      exact h2.symm.trans h'
    · rw [h']
      exact key ⟨D, h, 0, rfl⟩
  · rintro ⟨π, hπ, hD⟩
    have hper : Function.IsPeriodicPt S.push π D := (hD D h).2 rfl
    have h1 : ∀ q D', S.is_metric_interpolant D' → S.push^[q * π] D' = D → D' = D := by
      intro q
      induction q with
      | zero => intro D' _ h'; simpa using h'
      | succ q ih =>
        intro D' hD' h'
        have h3 : S.push^[q * π] (S.push^[π] D') = D := by
          rw [← Function.iterate_add_apply]
          rw [show (q + 1) * π = q * π + π by ring] at h'
          exact h'
        exact (hD D' hD').1 (ih _ (S.iterate_push_preserves_interpolant hD' π) h3)
    have h2 : ∀ r D', S.is_metric_interpolant D' → ∃ D'', S.is_metric_interpolant D'' ∧ S.push^[r] D'' = D' := by
      intro r
      induction r with
      | zero => intro D' hD'; exact ⟨D', hD', rfl⟩
      | succ r ih =>
        intro D' hD'
        obtain ⟨E, hE, hle_121⟩ := ih D' hD'
        obtain ⟨F, hF, rfl⟩ := S.exists_prime_push_preimage hE
        exact ⟨F, hF, by rw [Function.iterate_succ_apply]; exact hle_121⟩
    apply Set.Finite.subset (Set.finite_range (fun r : Fin π => S.push^[r] D))
    rintro D' ⟨hD', j, hj⟩
    obtain ⟨E, hE, hle_121⟩ := h2 (j * π - j) D' hD'
    have h_le_535 : j ≤ j * π := Nat.le_mul_of_pos_right _ hπ
    have h4 : S.push^[j * π] E = D := by
      rw [show j * π = j + (j * π - j) by omega, Function.iterate_add_apply, hle_121, hj]
    have h_le_1681 : E = D := h1 j E hE h4
    refine ⟨⟨(j * π - j) % π, Nat.mod_lt _ hπ⟩, ?_⟩
    show S.push^[(j * π - j) % π] D = D'
    rw [hper.iterate_mod_apply, ← h_le_1681, hle_121]
omit [IsAlgClosed k] hS in
theorem trdeg_over_bot (s : Set Ω) : trdeg_of_independent_coordinate_polynomials (⊥ : IntermediateField k Ω) s = trdeg_of_independent_coordinate_polynomials k s := by
  unfold trdeg_of_independent_coordinate_polynomials
  have h0 : Algebra.trdeg k (⊥ : IntermediateField k Ω) = 0 := by
    rw [trdeg_eq_zero_iff]; infer_instance
  have : FaithfulSMul (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have h1 := trdeg_add_eq k (⊥ : IntermediateField k Ω) (A := adjoin (⊥ : IntermediateField k Ω) s)
  rw [h0, zero_add] at h1
  rw [h1]
  have h2 : (adjoin (⊥ : IntermediateField k Ω) s).restrictScalars k = adjoin k s := by
    rw [restrictScalars_adjoin]
    refine le_antisymm (adjoin_le_iff.mpr (Set.union_subset ?_ (subset_adjoin k s)))
      (adjoin.mono _ _ _ Set.subset_union_right)
    intro x hx
    exact (bot_le : (⊥ : IntermediateField k Ω) ≤ adjoin k s) hx
  rw [← h2]
  rfl



omit hS in
theorem annihilator_iterate_eq_push (l : ℕ) (y : S.ι → Ω) :
    eval_eq_zero_of_mapped_theta_vanishing k (S.cont_diff_at_complex_linear_apply^[l] y) = S.push^[l] (eval_eq_zero_of_mapped_theta_vanishing k y) := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, ih, S.annihilation_of_stable_ideal, Function.iterate_succ_apply]

omit hS [IsAlgClosed k] in
theorem iterate_comp_embedding_2 {Ω' : Type} [Field Ω'] [Algebra k Ω'] (τ : Ω →ₐ[k] Ω') (l : ℕ)
    (y : S.ι → Ω) : S.cont_diff_at_complex_linear_apply^[l] (τ ∘ y) = τ ∘ S.cont_diff_at_complex_linear_apply^[l] y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext i
    show aeval (τ ∘ y) (S.F i) = τ (aeval y (S.F i))
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl

omit hS [IsAlgClosed k] in
theorem vanishing_ideal_comp_embedding {ι Ω' : Type} [Field Ω'] [Algebra k Ω'] (τ : Ω →ₐ[k] Ω')
    (y : ι → Ω) : eval_eq_zero_of_mapped_theta_vanishing k (τ ∘ y) = eval_eq_zero_of_mapped_theta_vanishing k y := by
  ext P
  simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker]
  rw [show aeval (⇑τ ∘ y) P = τ (aeval y P) by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl]
  exact map_eq_zero_iff τ τ.toRingHom.injective

omit hS in
theorem exists_periodic_ideal_preimage [IsAlgClosed Ω] {D : Ideal S.R} {π : ℕ} (hπ : S.push^[π] D = D)
    {z : S.ι → Ω} (hz : eval_eq_zero_of_mapped_theta_vanishing k z = D) : ∃ y, eval_eq_zero_of_mapped_theta_vanishing k y = D ∧ S.cont_diff_at_complex_linear_apply^[π] y = z := by
  obtain ⟨τ, hτ⟩ := ValuedFieldExtensions_6.D.algebraic_adjoin_of_dimension_gap (y := S.cont_diff_at_complex_linear_apply^[π] z) (y' := z)
    (by rw [S.annihilator_iterate_eq_push, hz, hπ])
  refine ⟨(τ : Ω →ₐ[k] Ω) ∘ z, ?_, ?_⟩
  · rw [vanishing_ideal_comp_embedding, hz]
  · rw [S.iterate_comp_embedding_2]
    exact hτ

theorem periodic_fiber_ncard_mul_degree [IsAlgClosed Ω] {D : Ideal S.R} (h : S.is_metric_interpolant D) {π : ℕ}
    (hπ : S.push^[π] D = D) {z : S.ι → Ω} (hz : eval_eq_zero_of_mapped_theta_vanishing k z = D) :
    {y | eval_eq_zero_of_mapped_theta_vanishing k y = D ∧ S.cont_diff_at_complex_linear_apply^[π] y = z}.ncard * S.d ^ π = S.d ^ (π * S.n) := by
  obtain ⟨frame_residual, h_arg_5254, h_arg_5616⟩ := S.exists_periodic_ideal_preimage hπ hz
  have h_mem_1067 : S.power_series_evaluation_condition frame_residual := by
    show S.I ≤ eval_eq_zero_of_mapped_theta_vanishing k frame_residual
    rw [h_arg_5254]; exact h.2.1
  have hc := S.iterate_relative_rank_bound hS h_mem_1067 π
  rw [h_arg_5254, h_arg_5616] at hc
  rw [hc]
  have hlt : Algebra.trdeg k (S.R ⧸ D) < Cardinal.aleph0 :=
    lt_of_le_of_lt le_self_add (by rw [h.2.2]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt
  have hmn : m + 1 = S.n := by
    have := h.2.2
    rw [hm] at this
    exact_mod_cast this
  have trace_bound_of_entry_bounds : trdeg_of_independent_coordinate_polynomials (⊥ : IntermediateField k Ω) (Set.range frame_residual) = (m : Cardinal) := by
    rw [trdeg_over_bot, ValuedFieldExtensions_6.D.symplectic_transform_formula, h_arg_5254, hm]
  have exists_strip_exp_power := S.iterate_degree_eq_pow ⊥ h_mem_1067 trace_bound_of_entry_bounds π
  rw [h_arg_5616, bot_sup_eq, bot_sup_eq] at exists_strip_exp_power
  have con_105 : S.coefficient_bound_of_algebraic_independence ⊥ z = S.coefficient_bound_of_algebraic_independence ⊥ frame_residual := S.coefficient_bound_eq_of_relations_eq (hz.trans h_arg_5254.symm)
  rw [con_105] at exists_strip_exp_power
  have hr := Nat.eq_of_mul_eq_mul_right (S.coefficient_bound_pos ⊥ h_mem_1067) exists_strip_exp_power
  rw [hr, ← pow_add, ← hmn]
  ring_nf


omit hS [IsAlgClosed k] in
theorem aeval_mem_coordinate_field (x : S.ι → Ω) (P : S.R) : aeval x P ∈ S.exists_bounded_conjugate_fields x := by
  apply IntermediateField.algebra_adjoin_le_adjoin k (Set.range x)
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨P, rfl⟩

omit hS [IsAlgClosed k] in
theorem iterate_coordinate_field_le (l : ℕ) (y : S.ι → Ω) : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y) ≤ S.exists_bounded_conjugate_fields y := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    refine le_trans ?_ ih
    rw [exists_bounded_conjugate_fields, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact aeval_mem_coordinate_field S _ _

omit hS in
theorem iterate_point_condition {y : S.ι → Ω} (hy : S.power_series_evaluation_condition y) (l : ℕ) : S.power_series_evaluation_condition (S.cont_diff_at_complex_linear_apply^[l] y) := by
  induction l with
  | zero => exact hy
  | succ l ih => rw [Function.iterate_succ_apply']; exact ih.cont_diff_at_complex_linear_apply

omit hS in
theorem iterate_general_position {y : S.ι → Ω} (hy : S.GeneralPosition_1 y) (l : ℕ) : S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply^[l] y) := by
  induction l with
  | zero => exact hy
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.general_position_transform_iff (iterate_point_condition S (le_of_eq hy.symm) l)).2 ih

omit hS in
theorem trdeg_coordinate_ring_1 : Algebra.trdeg k (S.R ⧸ S.I) = S.n := by
  obtain ⟨Ω', _, _, y, hy, -⟩ := S.exists_witt_coefficients_of_support_bound
  rw [← hy, ← ValuedFieldExtensions_6.D.symplectic_transform_formula]
  exact (S.general_position_iff (le_of_eq hy.symm)).1 hy

omit hS in
theorem interpolant_of_iterate_vanishing_ideal {y : S.ι → Ω} (hy : S.power_series_evaluation_condition y) {D : Ideal S.R} (h : S.is_metric_interpolant D) {l : ℕ}
    (hl : eval_eq_zero_of_mapped_theta_vanishing k (S.cont_diff_at_complex_linear_apply^[l] y) = D) : S.is_metric_interpolant (eval_eq_zero_of_mapped_theta_vanishing k y) := by
  refine ⟨by unfold eval_eq_zero_of_mapped_theta_vanishing; exact RingHom.ker_isPrime _, hy, ?_⟩
  have hD := h.2.2
  rw [← hl, ← ValuedFieldExtensions_6.D.symplectic_transform_formula] at hD
  rw [← ValuedFieldExtensions_6.D.symplectic_transform_formula]
  have h1 : trdeg_of_independent_coordinate_polynomials k (Set.range (S.cont_diff_at_complex_linear_apply^[l] y)) ≤ trdeg_of_independent_coordinate_polynomials k (Set.range y) :=
    trdeg_le_of_injective (IntermediateField.inclusion (iterate_coordinate_field_le S l y))
      (IntermediateField.inclusion_injective _)
  have h2 : trdeg_of_independent_coordinate_polynomials k (Set.range y) ≤ S.n := by
    rw [ValuedFieldExtensions_6.D.symplectic_transform_formula, ← trdeg_coordinate_ring_1 S]
    refine trdeg_le_of_surjective (Ideal.Quotient.factorₐ k hy) ?_
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ p, rfl⟩
  have h3 : trdeg_of_independent_coordinate_polynomials k (Set.range y) ≠ S.n := by
    intro he
    have hg := iterate_general_position S ((S.general_position_iff hy).2 he) l
    rw [ValuedFieldExtensions_6.D.symplectic_transform_formula, hg, trdeg_coordinate_ring_1 S] at hD
    norm_cast at hD
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, trdeg_of_independent_coordinate_polynomials k (Set.range y) = m :=
    Cardinal.lt_aleph0.1 (lt_of_le_of_lt h2 (Cardinal.natCast_lt_aleph0))
  obtain ⟨j, hj⟩ : ∃ j : ℕ, trdeg_of_independent_coordinate_polynomials k (Set.range (S.cont_diff_at_complex_linear_apply^[l] y)) = j :=
    Cardinal.lt_aleph0.1 (lt_of_le_of_lt (h1.trans h2) (Cardinal.natCast_lt_aleph0))
  rw [hm] at h1 h2 h3 ⊢
  rw [hj] at h1 hD
  norm_cast at h1 h2 h3 hD ⊢
  omega

theorem exists_positive_local_degree [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.power_series_evaluation_condition z) :
    ∃ f : (S.ι → Ω) → ℕ, ∑ y ∈ (S.exists_finite_field_parameters l z).toFinset, f y = S.d ^ (l * S.n) ∧
      ∀ y, S.power_series_evaluation_condition y → 0 < f y ∧ ∀ e', S.Loc l (eval_eq_zero_of_mapped_theta_vanishing k y) e' → e' = f y := by
  classical
  have hp : ∀ y : S.ι → Ω, (eval_eq_zero_of_mapped_theta_vanishing k y).IsPrime := fun y => RingHom.ker_isPrime _
  let f : (S.ι → Ω) → ℕ := fun y =>
    if hy : S.power_series_evaluation_condition y then (S.exists_ratfunc_local_filtration hS l (hp y) hy).choose else 0
  have hf : ∀ y (hy : S.power_series_evaluation_condition y), f y = (S.exists_ratfunc_local_filtration hS l (hp y) hy).choose := fun y hy => dif_pos hy
  obtain ⟨χ, hm, hd, hχ⟩ := S.exists_monic_polynomial_on_iterated_fibers hS l 0
  have hc := hχ Ω z f hz fun y hy _ => by
    rw [hf y hy]; exact (S.exists_ratfunc_local_filtration hS l (hp y) hy).choose_spec.2.2.1
  refine ⟨f, ?_, fun y hy => ?_⟩
  · have h2 := congrArg Polynomial.natDegree hc
    rw [hm.natDegree_map, hd, Polynomial.natDegree_prod_of_monic] at h2
    · rw [h2]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [(Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    · intro y _
      exact (Polynomial.monic_X_sub_C _).pow _
  · rw [hf y hy]
    exact ⟨(S.exists_ratfunc_local_filtration hS l (hp y) hy).choose_spec.1,
      (S.exists_ratfunc_local_filtration hS l (hp y) hy).choose_spec.2.2.2⟩

theorem exists_ramification_degree_decomposition [IsAlgClosed Ω] {D : Ideal S.R} (h : S.is_metric_interpolant D) {π e : ℕ}
    (hπ : S.push^[π] D = D) (he : S.Loc π D e) {z : S.ι → Ω} (hz : eval_eq_zero_of_mapped_theta_vanishing k z = D) :
    ∃ c r : ℕ, 0 < c ∧ c * S.d ^ π = S.d ^ (π * S.n) ∧ e * c + r = S.d ^ (π * S.n) ∧
      (r = 0 ↔ ∀ y, S.power_series_evaluation_condition y → S.cont_diff_at_complex_linear_apply^[π] y = z → eval_eq_zero_of_mapped_theta_vanishing k y = D) := by
  classical
  have h_mem_1067 : S.power_series_evaluation_condition z := show S.I ≤ eval_eq_zero_of_mapped_theta_vanishing k z by rw [hz]; exact h.2.1
  obtain ⟨f, hsum, hf⟩ := S.exists_positive_local_degree hS π h_mem_1067
  have hcard := S.periodic_fiber_ncard_mul_degree hS h hπ hz
  set T := (S.exists_finite_field_parameters π z).toFinset
  have hT : ∀ y, y ∈ T ↔ S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[π] y = z := fun y => Set.Finite.mem_toFinset _
  have h_loc_2669 : ((T.filter fun y => eval_eq_zero_of_mapped_theta_vanishing k y = D : Finset _) : Set (S.ι → Ω)) =
      {y | eval_eq_zero_of_mapped_theta_vanishing k y = D ∧ S.cont_diff_at_complex_linear_apply^[π] y = z} := by
    ext y
    simp only [Finset.coe_filter, hT, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨⟨show S.I ≤ eval_eq_zero_of_mapped_theta_vanishing k y by rw [h3]; exact h.2.1, h2⟩, h3⟩
  have hpos : 0 < S.d ^ (π * S.n) := pow_pos (by have := S.two_le; omega) _
  refine ⟨(T.filter fun y => eval_eq_zero_of_mapped_theta_vanishing k y = D).card, ∑ y ∈ T.filter (fun y => ¬ eval_eq_zero_of_mapped_theta_vanishing k y = D), f y,
    ?_, ?_, ?_, ?_⟩
  · rw [← Set.ncard_coe_finset, h_loc_2669]
    rcases Nat.eq_zero_or_pos {y | eval_eq_zero_of_mapped_theta_vanishing k y = D ∧ S.cont_diff_at_complex_linear_apply^[π] y = z}.ncard with h0 | h0
    · rw [h0, zero_mul] at hcard; omega
    · exact h0
  · rw [← Set.ncard_coe_finset, h_loc_2669, hcard]
  · rw [← hsum, ← Finset.sum_filter_add_sum_filter_not T (fun y => eval_eq_zero_of_mapped_theta_vanishing k y = D)]
    congr 1
    rw [Finset.card_eq_sum_ones, Finset.mul_sum, mul_one]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_filter, hT] at hy
    exact (hf y hy.1.1).2 e (hy.2 ▸ he)
  · rw [Finset.sum_eq_zero_iff]
    constructor
    · intro h0 y hy hyz
      by_contra eva_108
      have := h0 y (by rw [Finset.mem_filter, hT]; exact ⟨⟨hy, hyz⟩, eva_108⟩)
      have := (hf y hy).1
      omega
    · intro szp_100 y hy
      rw [Finset.mem_filter, hT] at hy
      exact absurd (szp_100 y hy.1.1 hy.1.2) hy.2

theorem multiplicity_bound_and_equality {D : Ideal S.R} (h : S.is_metric_interpolant D) {π e : ℕ} (hπ : S.push^[π] D = D) (he : S.Loc π D e) :
    e ≤ S.d ^ π ∧ (e = S.d ^ π ↔ ∀ D', S.is_metric_interpolant D' → S.push^[π] D' = D → D' = D) := by
  obtain ⟨K, _, _, _, z, hz⟩ := ValuedFieldExtensions_6.D.exi_109 (k := k) h.1
  obtain ⟨c, r, hc, hcd, hs, hr⟩ := S.exists_ramification_degree_decomposition hS h hπ he hz
  refine ⟨?_, ⟨fun hed D' hD' h_loc_12400 => ?_, fun szp_100 => ?_⟩⟩
  · refine Nat.le_of_mul_le_mul_right ?_ hc
    rw [mul_comm (S.d ^ π), hcd, ← hs]
    exact Nat.le_add_right _ _
  · by_contra eva_108
    obtain ⟨K', _, _, _, w, hw⟩ := ValuedFieldExtensions_6.D.exi_109 (k := k) hD'.1
    have hz' : eval_eq_zero_of_mapped_theta_vanishing k (S.cont_diff_at_complex_linear_apply^[π] w) = D := by rw [S.annihilator_iterate_eq_push, hw, h_loc_12400]
    obtain ⟨c', r', hc', h_le_2114, hs', hr'⟩ := S.exists_ramification_degree_decomposition hS h hπ he hz'
    have hr0 : r' ≠ 0 := fun h0 => eva_108 (hw ▸ hr'.1 h0 w
      (show S.I ≤ eval_eq_zero_of_mapped_theta_vanishing k w by rw [hw]; exact hD'.2.1) rfl)
    rw [hed] at hs'
    rw [mul_comm] at h_le_2114
    omega
  · have : r = 0 := hr.2 fun y hy hyz => by
      have hl : eval_eq_zero_of_mapped_theta_vanishing k (S.cont_diff_at_complex_linear_apply^[π] y) = D := by rw [hyz, hz]
      exact szp_100 _ (S.interpolant_of_iterate_vanishing_ideal hy h hl) (by rw [← S.annihilator_iterate_eq_push, hl])
    rw [this, add_zero, ← hcd] at hs
    exact Nat.eq_of_mul_eq_mul_right hc (hs.trans (mul_comm _ _))
theorem loc_one_of_no_critical_values {D : Ideal S.R} (l : ℕ) (hc : ∀ j ≤ l, ¬ S.SeparatedCriticalValues (S.push^[j] D)) :
    S.Loc (l + 1) D 1 := by
  induction l with
  | zero => simpa [SeparatedCriticalValues] using hc 0 le_rfl
  | succ l ih =>
    have h1 := ih (fun j hj => hc j (by omega))
    have h2 : S.Loc 1 (S.push^[l + 1] D) 1 := by
      have := hc (l + 1) le_rfl
      simpa [SeparatedCriticalValues] using this
    simpa using S.local_degree_add hS h1 h2

omit hS in
theorem push_iterate_interpolant {D : Ideal S.R} (hD : S.is_metric_interpolant D) (j : ℕ) : S.is_metric_interpolant (S.push^[j] D) := by
  induction j with
  | zero => simpa using hD
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, -⟩ := id ih
    exact (S.push_preserves_metric_interpolation h1 h2).2 ih

theorem exists_period_with_critical_value {D : Ideal S.R} (hD : S.is_metric_interpolant D) (hE : S.embedded_point_condition D) :
    ∃ π, 0 < π ∧ S.push^[π] D = D ∧ ∃ j < π, S.SeparatedCriticalValues (S.push^[j] D) := by
  obtain ⟨π, hπ, h⟩ := (S.embedded_point_iff_unique_periodic_preimage hD).1 hE
  have hper : S.push^[π] D = D := (h D hD).2 rfl
  refine ⟨π, hπ, hper, ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨hP, hI, -⟩ := id hD
  obtain ⟨e, -, -, hl, hu⟩ := S.exists_ratfunc_local_filtration hS π hP hI
  have h_loc_12449 := (S.multiplicity_bound_and_equality hS hD hper hl).2.2 (fun D' hD' h' => (h D' hD').1 h')
  have h1 : S.Loc π D 1 := by
    obtain ⟨l, rfl⟩ : ∃ l, π = l + 1 := ⟨π - 1, by omega⟩
    exact S.loc_one_of_no_critical_values hS l (fun j hj => hno j (by omega))
  have he := hu 1 h1
  subst he
  have hd : 1 < S.d ^ π := Nat.one_lt_pow (by omega) (by have := S.two_le; omega)
  rw [← h_loc_12449] at hd
  exact lt_irrefl 1 hd

theorem finite_embedded_interpolants : {D | S.is_metric_interpolant D ∧ S.embedded_point_condition D}.Finite := by
  refine ((S.finite_separated_interpolants hS).biUnion fun c _ =>
    (Set.finite_Iio (Function.minimalPeriod S.push c)).image fun i => S.push^[i] c).subset ?_
  rintro D ⟨hD, hE⟩
  obtain ⟨π, hπ, hper, j, hj, hc⟩ := S.exists_period_with_critical_value hS hD hE
  have hcp : Function.IsPeriodicPt S.push π (S.push^[j] D) := by
    show S.push^[π] (S.push^[j] D) = S.push^[j] D
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  have hmp := hcp.minimalPeriod_pos hπ
  refine Set.mem_biUnion (x := S.push^[j] D) ⟨S.push_iterate_interpolant hD j, hc⟩
    ⟨(π - j) % Function.minimalPeriod S.push (S.push^[j] D), Nat.mod_lt _ hmp, ?_⟩
  show S.push^[(π - j) % Function.minimalPeriod S.push (S.push^[j] D)] (S.push^[j] D) = D
  rw [Function.iterate_mod_minimalPeriod_eq, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hj.le, hper]
theorem embedded_point_push_iff {D : Ideal S.R} (h : S.is_metric_interpolant D) : S.embedded_point_condition (S.push D) ↔ S.embedded_point_condition D := by
  constructor
  · intro hE
    refine hE.subset ?_
    rintro D' ⟨hD', j, hj⟩
    exact ⟨hD', j + 1, by rw [Function.iterate_succ_apply', hj]⟩
  · intro hE
    obtain ⟨π, hπ, H⟩ := (S.embedded_point_iff_unique_periodic_preimage h).1 hE
    have hper : S.push^[π] D = D := (H D h).2 rfl
    refine hE.subset ?_
    rintro D' ⟨hD', j, hj⟩
    refine ⟨hD', (π - 1) + j, ?_⟩
    have hπ' : π - 1 + 1 = π := Nat.sub_add_cancel hπ
    rw [Function.iterate_add_apply, hj, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, hπ', hper]
omit hS in
theorem interpolant_push_iterate {D : Ideal S.R} (h : S.is_metric_interpolant D) (j : ℕ) : S.is_metric_interpolant (S.push^[j] D) := by
  induction j with
  | zero => simpa only [Function.iterate_zero, id] using h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (S.push_preserves_metric_interpolation ih.1 ih.2.1).2 ih
theorem not_embedded_of_critical_image_condition {D : Ideal S.R} (h : S.is_metric_interpolant D) (hf : S.IndependentTriple (S.push '' {c | S.is_metric_interpolant c ∧ S.SeparatedCriticalValues c}) D) :
    ¬ S.embedded_point_condition D := by
  intro hE
  obtain ⟨π, hπ, hu⟩ := (S.embedded_point_iff_unique_periodic_preimage h).1 hE
  have hfix : S.push^[π] D = D := (hu D h).2 rfl
  have hnc : ∀ j, j < π → S.Loc 1 (S.push^[j] D) 1 := by
    intro j hj
    by_contra hc
    apply hf (π - j - 1) (S.push (S.push^[j] D)) ⟨_, ⟨S.interpolant_push_iterate h j, hc⟩, rfl⟩
    rw [← Function.iterate_succ_apply' S.push j D, ← Function.iterate_add_apply]
    rw [show π - j - 1 + (j + 1) = π by omega, hfix]
  have hloc : ∀ m, 1 ≤ m → m ≤ π → S.Loc m D 1 := by
    intro m h1 hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · have h0 := hnc 0 (by omega)
        simpa only [Function.iterate_zero, id] using h0
      · have h2 := S.local_degree_add hS (ih hm0 (by omega)) (hnc m (by omega))
        rwa [one_mul] at h2
  have h1 : 1 = S.d ^ π :=
    (S.multiplicity_bound_and_equality hS h hfix (hloc π hπ le_rfl)).2.2 (fun D' hD' hp => (hu D' hD').1 hp)
  have h2 : 1 < S.d ^ π := Nat.one_lt_pow (by omega) (by have := S.two_le; omega)
  omega
omit hS in
theorem exists_prime_below_of_integral_1 {A B : Type*} [CommRing A] [CommRing B] [IsDomain A]
    [IsIntegrallyClosed A] [IsDomain B] (f : A →+* B) (hf : Function.Injective f)
    (hi : f.IsIntegral) {p : Ideal A} [p.IsPrime]
    (Q : Ideal B) [Q.IsPrime] (hle : p ≤ Q.comap f) : ∃ P ≤ Q, P.IsPrime ∧ P.comap f = p := by
  let _ := f.toAlgebra
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hf
  have : Algebra.IsIntegral A B := ⟨hi⟩
  obtain ⟨P, hPQ, hP, hlo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := Q.under A) Q hle
  exact ⟨P, hPQ, hP, hlo.over.symm⟩

omit hS in
theorem push_defining_ideal : S.push S.I = S.I := by
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.exists_witt_coefficients_of_support_bound
  have h_mem_1067 : S.power_series_evaluation_condition y := hy.ge
  have h := (S.general_position_transform_iff h_mem_1067).mpr hy
  unfold GeneralPosition_1 at h
  rwa [S.annihilation_of_stable_ideal, hy] at h

omit hS in
theorem quotient_map_injective (φ : S.R ⧸ S.I →ₐ[k] S.R ⧸ S.I)
    (hφ : ∀ a, φ (Ideal.Quotient.mk S.I a) = Ideal.Quotient.mk S.I (bind₁ S.F a)) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [hφ, Ideal.Quotient.eq_zero_iff_mem] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have h : a ∈ S.push S.I := hx
  rwa [S.push_defining_ideal] at h

omit hS in
theorem quotient_map_integral (φ : S.R ⧸ S.I →ₐ[k] S.R ⧸ S.I)
    (hφ : ∀ a, φ (Ideal.Quotient.mk S.I a) = Ideal.Quotient.mk S.I (bind₁ S.F a)) :
    φ.toRingHom.IsIntegral := by
  have := S.prime
  let ι : (S.R ⧸ S.I) →ₐ[k] FractionRing (S.R ⧸ S.I) :=
    IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
  have hι : Function.Injective ι := IsFractionRing.injective (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
  let y : S.ι → FractionRing (S.R ⧸ S.I) := fun i => ι (Ideal.Quotient.mk S.I (X i))
  have hy : ∀ P : S.R, aeval y P = ι (Ideal.Quotient.mk S.I P) := by
    intro P
    have h : aeval y = ι.comp (Ideal.Quotient.mkₐ k S.I) :=
      MvPolynomial.algHom_ext (fun i => by simp [y])
    rw [h]
    rfl
  have h_mem_1067 : S.power_series_evaluation_condition y := fun P hP => by
    show P ∈ RingHom.ker (aeval y : S.R →ₐ[k] FractionRing (S.R ⧸ S.I))
    rw [RingHom.mem_ker, hy, Ideal.Quotient.eq_zero_iff_mem.mpr hP, map_zero]
  have hX : ∀ i, φ.toRingHom.IsIntegralElem (Ideal.Quotient.mk S.I (X i)) := by
    intro i
    obtain ⟨p, projection_intertwines_matrix, hp⟩ := S.coordinate_algebraic_over_generated_algebra h_mem_1067 i
    let g : (S.R ⧸ S.I) →ₐ[k] FractionRing (S.R ⧸ S.I) := ι.comp φ
    have hT : Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply y)) ≤ g.range := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨Ideal.Quotient.mk S.I (X j), ?_⟩
      show ι (φ _) = aeval y (S.F j)
      rw [hφ, bind₁_X_right, hy]
    have hlift :
        p.map (algebraMap (Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply y))) (FractionRing (S.R ⧸ S.I)))
        ∈ Polynomial.lifts g.toRingHom := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      obtain ⟨b, hb⟩ := hT (p.coeff n).2
      exact ⟨b, hb⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (projection_intertwines_matrix.map _)
    refine ⟨q, hqm, hι ?_⟩
    rw [map_zero]
    show ι.toRingHom (Polynomial.eval₂ φ.toRingHom (Ideal.Quotient.mk S.I (X i)) q) = 0
    rw [Polynomial.hom_eval₂]
    show Polynomial.eval₂ g.toRingHom (y i) q = 0
    rw [← Polynomial.eval_map, hq, Polynomial.eval_map]
    exact hp
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction a using MvPolynomial.induction_on with
  | C c =>
    have h : Ideal.Quotient.mk S.I (C c) = φ.toRingHom (Ideal.Quotient.mk S.I (C c)) := by
      show _ = φ _
      rw [hφ, bind₁_C_right]
    rw [h]
    exact φ.toRingHom.isIntegralElem_map
  | add p q hp hq =>
    rw [map_add]
    exact RingHom.IsIntegralElem.add _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact RingHom.IsIntegralElem.mul _ hp (hX i)

theorem exists_embedded_interpolant_below {P : Ideal S.R} (hP : P.IsPrime) (hI : S.I ≤ P) {D} (h : S.is_metric_interpolant D) (he : S.embedded_point_condition D) (hle : D ≤ S.push P) :
    ∃ D', S.is_metric_interpolant D' ∧ S.embedded_point_condition D' ∧ D' ≤ P := by
  have := S.prime
  have := S.normal
  have := hP
  let φ : (S.R ⧸ S.I) →ₐ[k] (S.R ⧸ S.I) :=
    Ideal.Quotient.liftₐ S.I ((Ideal.Quotient.mkₐ k S.I).comp (bind₁ S.F))
      (fun a ha => by
        show Ideal.Quotient.mk S.I (bind₁ S.F a) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (S.maps a ha))
  have hφ : ∀ a, φ (Ideal.Quotient.mk S.I a) = Ideal.Quotient.mk S.I (bind₁ S.F a) := fun a => rfl
  have hinj := S.quotient_map_injective φ hφ
  have hint := S.quotient_map_integral φ hφ
  have : (P.map (Ideal.Quotient.mk S.I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have : (D.map (Ideal.Quotient.mk S.I)).IsPrime := by
    have := h.1
    exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact h.2.1)
  have hle' :
      D.map (Ideal.Quotient.mk S.I) ≤ (P.map (Ideal.Quotient.mk S.I)).comap φ.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_comap]
    show φ (Ideal.Quotient.mk S.I a) ∈ _
    rw [hφ]
    exact Ideal.mem_map_of_mem _ (hle ha)
  obtain ⟨Q, hQP, hQ, group_admissibility⟩ := exists_prime_below_of_integral_1 φ.toRingHom hinj hint _ hle'
  have := hQ
  have h_loc_12400 : S.push (Q.comap (Ideal.Quotient.mk S.I)) = D := by
    ext a
    show Ideal.Quotient.mk S.I (bind₁ S.F a) ∈ Q ↔ a ∈ D
    rw [← hφ]
    show Ideal.Quotient.mk S.I a ∈ Q.comap φ.toRingHom ↔ a ∈ D
    rw [group_admissibility, Ideal.mem_quotient_iff_mem h.2.1]
  have hIQ : S.I ≤ Q.comap (Ideal.Quotient.mk S.I) := fun a ha => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact Q.zero_mem
  have hDiv : S.is_metric_interpolant (Q.comap (Ideal.Quotient.mk S.I)) :=
    (S.push_preserves_metric_interpolation (Ideal.comap_isPrime _ Q) hIQ).mp (h_loc_12400 ▸ h)
  refine ⟨_, hDiv, (S.embedded_point_push_iff hS hDiv).mp (h_loc_12400 ▸ he), fun a ha => ?_⟩
  exact (Ideal.mem_quotient_iff_mem hI).mp (hQP ha)
omit hS in
theorem weighted_orbit_bound {α : Type} (p : α → α) (K : Finset α) (φ : α → ℕ) (w : α → ℝ) (B Q : ℕ)
    (lam : ℝ)
    (hB : 1 ≤ B) (homogeneous_pred : 1 ≤ lam) (O : α → Prop) (hO : ∀ y, O y → O (p y)) (hw : ∀ y, 1 ≤ w y)
    (h_ne_zero_686 : ∀ y, O y → φ y ≤ B) (h_loc_7227 : ∀ y, O y → y ∉ K → φ y = 1)
    (hφw : ∀ y, O y → y ∈ K → Function.minimalPeriod p y = 0 → (φ y : ℝ) ≤ w y)
    (hQ : ∀ y ∈ K, Function.minimalPeriod p y ≤ Q)
    (hper : ∀ y, O y → y ∈ K → 0 < Function.minimalPeriod p y →
      ((∏ t ∈ Finset.range (Function.minimalPeriod p y), φ (p^[t] y) : ℕ) : ℝ) ≤
        lam ^ Function.minimalPeriod p y) (i : ℕ) :
    ∀ y, O y → ((∏ t ∈ Finset.range i, φ (p^[t] y) : ℕ) : ℝ) ≤
      (∏ t ∈ Finset.range i, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ i := by
  have hB' : (1 : ℝ) ≤ (B : ℝ) ^ Q := one_le_pow₀ (by exact_mod_cast hB)
  have hW : ∀ (j : ℕ) (z : α), 1 ≤ ∏ t ∈ Finset.range j, w (p^[t] z) := by
    intro j z
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.prod_range_succ]; exact one_le_mul_of_one_le_of_one_le ih (hw _)
  have h_loc_24304 : ∀ (t : ℕ) (z : α), O z → O (p^[t] z) := by
    intro t
    induction t with
    | zero => intro z hz; simpa using hz
    | succ t ih => intro z hz; rw [Function.iterate_succ_apply']; exact hO _ (ih z hz)
  have key : ∀ (a W polynomial_differentiation_condition_1 : ℝ) (m n : ℕ), a ≤ W * (B : ℝ) ^ Q * lam ^ m → 0 ≤ W → W ≤ polynomial_differentiation_condition_1 → m ≤ n →
      a ≤ polynomial_differentiation_condition_1 * (B : ℝ) ^ Q * lam ^ n := by
    intro a W polynomial_differentiation_condition_1 m n ha h_ne_zero_699 h_loc_295 hmn
    refine ha.trans ?_
    have h1 : lam ^ m ≤ lam ^ n := pow_le_pow_right₀ homogeneous_pred hmn
    have h2 : (0 : ℝ) ≤ (B : ℝ) ^ Q := by positivity
    have h3 : (0 : ℝ) ≤ lam ^ m := by positivity
    calc W * (B : ℝ) ^ Q * lam ^ m ≤ polynomial_differentiation_condition_1 * (B : ℝ) ^ Q * lam ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_loc_295 h2) h3
      _ ≤ polynomial_differentiation_condition_1 * (B : ℝ) ^ Q * lam ^ n := mul_le_mul_of_nonneg_left h1 (mul_nonneg (h_ne_zero_699.trans h_loc_295) h2)
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro y hy
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa using hB'
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hs : ∀ t, p^[t + 1] y = p^[t] (p y) := fun t => by
    rw [Function.iterate_add_apply, Function.iterate_one]
  by_cases hK : y ∈ K
  · by_cases hm : Function.minimalPeriod p y = 0
    · rw [Finset.prod_range_succ', Finset.prod_range_succ']
      simp only [hs, Function.iterate_zero_apply]
      push_cast
      have h1 := ih j (by omega) (p y) (hO y hy)
      have h2 := hφw y hy hK hm
      have h0 : (0 : ℝ) ≤ (∏ t ∈ Finset.range j, w (p^[t] (p y))) * (B : ℝ) ^ Q * lam ^ j := by
        have := hW j (p y); positivity
      push_cast at h1
      have h3 : (∏ t ∈ Finset.range j, (φ (p^[t] (p y)) : ℝ)) * (φ y : ℝ) ≤
          ((∏ t ∈ Finset.range j, w (p^[t] (p y))) * w y) * (B : ℝ) ^ Q * lam ^ j := by
        calc (∏ t ∈ Finset.range j, (φ (p^[t] (p y)) : ℝ)) * (φ y : ℝ)
            ≤ ((∏ t ∈ Finset.range j, w (p^[t] (p y))) * (B : ℝ) ^ Q * lam ^ j) * w y :=
              mul_le_mul h1 h2 (Nat.cast_nonneg _) h0
          _ = ((∏ t ∈ Finset.range j, w (p^[t] (p y))) * w y) * (B : ℝ) ^ Q * lam ^ j := by ring
      exact key _ _ _ j (j + 1) h3 (by have := hW j (p y); have := hw y; positivity) le_rfl
        (by omega)
    · have hπ : 0 < Function.minimalPeriod p y := Nat.pos_of_ne_zero hm
      set π := Function.minimalPeriod p y with h_arg_5047
      have hfix : p^[π] y = y := (Function.isPeriodicPt_minimalPeriod p y).eq
      by_cases hle : π ≤ j + 1
      · obtain ⟨r, hr⟩ : ∃ r, j + 1 = π + r := ⟨j + 1 - π, by omega⟩
        have hshift : ∀ t, p^[π + t] y = p^[t] y := fun t => by
          rw [add_comm, Function.iterate_add_apply, hfix]
        rw [hr, Finset.prod_range_add, Finset.prod_range_add]
        simp only [hshift]
        push_cast
        have h1 := hper y hy hK hπ
        have h2 := ih r (by omega) y hy
        push_cast at h1 h2
        have hr0 : (0 : ℝ) ≤ ∏ t ∈ Finset.range r, (φ (p^[t] y) : ℝ) := by positivity
        have hWr := hW r y
        have h_loc_3508 := hW π y
        have h3 : (∏ t ∈ Finset.range π, (φ (p^[t] y) : ℝ)) *
            ∏ t ∈ Finset.range r, (φ (p^[t] y) : ℝ) ≤
            (∏ t ∈ Finset.range r, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ (π + r) := by
          calc (∏ t ∈ Finset.range π, (φ (p^[t] y) : ℝ)) * ∏ t ∈ Finset.range r, (φ (p^[t] y) : ℝ)
              ≤ lam ^ π * ((∏ t ∈ Finset.range r, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ r) :=
                mul_le_mul h1 h2 hr0 (by positivity)
            _ = (∏ t ∈ Finset.range r, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ (π + r) := by ring
        exact key _ _ _ (π + r) (π + r) h3 (by positivity)
          (le_mul_of_one_le_left (by positivity) h_loc_3508) le_rfl
      · have hbound : (∏ t ∈ Finset.range (j + 1), φ (p^[t] y)) ≤ B ^ Q := by
          refine (Finset.prod_le_pow_card _ _ B (fun t _ => h_ne_zero_686 _ (h_loc_24304 t y hy))).trans ?_
          rw [Finset.card_range]
          exact Nat.pow_le_pow_right hB (by have := hQ y hK; omega)
        have h1 : ((∏ t ∈ Finset.range (j + 1), φ (p^[t] y) : ℕ) : ℝ) ≤
            1 * (B : ℝ) ^ Q * lam ^ 0 := by
          simp only [one_mul, pow_zero, mul_one]; exact_mod_cast hbound
        exact key _ _ _ 0 (j + 1) h1 zero_le_one (hW _ _) (Nat.zero_le _)
  · rw [Finset.prod_range_succ', Finset.prod_range_succ']
    simp only [hs, Function.iterate_zero_apply, h_loc_7227 y hy hK, mul_one]
    have h1 := ih j (by omega) (p y) (hO y hy)
    have hW' := hW j (p y)
    exact key _ _ _ j (j + 1) h1 (by positivity) (le_mul_of_one_le_right (by positivity) (hw y))
      (by omega)
theorem local_multiplicity_exponential_bound : ∃ C lam : ℝ, 0 < lam ∧ lam < S.d ∧ ∀ (i e : ℕ) (D), S.is_metric_interpolant D → ¬ S.embedded_point_condition D → S.Loc i D e →
    (e : ℝ) ≤ C * lam ^ i := by
  classical
  have hd : (2 : ℝ) ≤ S.d := by exact_mod_cast S.two_le
  have hex : ∀ D, ∃ e, S.is_metric_interpolant D → 0 < e ∧ e ≤ S.d ^ S.n ∧ S.Loc 1 D e := by
    intro D
    by_cases hD : S.is_metric_interpolant D
    · obtain ⟨e, he0, hed, h_le_2620, -⟩ := S.exists_ratfunc_local_filtration hS 1 hD.1 hD.2.1
      exact ⟨e, fun _ => ⟨he0, by simpa using hed, h_le_2620⟩⟩
    · exact ⟨1, fun h => absurd h hD⟩
  choose φ hφ using hex
  have huniq : ∀ (l : ℕ) (D) (e e' : ℕ), S.is_metric_interpolant D → S.Loc l D e → S.Loc l D e' → e = e' := by
    intro l D e e' hD he lie_bracket_eq_zero_of_ne
    obtain ⟨e0, -, -, -, h0⟩ := S.exists_ratfunc_local_filtration hS l hD.1 hD.2.1
    rw [h0 e he, h0 e' lie_bracket_eq_zero_of_ne]
  have hDiv : ∀ (t : ℕ) (D), S.is_metric_interpolant D → S.is_metric_interpolant (S.push^[t] D) := by
    intro t
    induction t with
    | zero => intro D hD; simpa using hD
    | succ t ih =>
      intro D hD
      rw [Function.iterate_succ_apply']
      exact (S.push_preserves_metric_interpolation (ih D hD).1 (ih D hD).2.1).2 (ih D hD)
  have h_loc_10158 : ∀ (t : ℕ) (D), ¬ S.embedded_point_condition D → ¬ S.embedded_point_condition (S.push^[t] D) := by
    intro t D hD hE
    apply hD
    refine Set.Finite.subset hE ?_
    rintro D' ⟨hD', j, hj⟩
    exact ⟨hD', t + j, by rw [Function.iterate_add_apply, hj]⟩
  have h_loc_24741 : ∀ D, S.Loc 0 D 1 := by
    intro D Ω _ _ _ y O hy _
    have : S.mab_100 O 0 y = {y} := by
      ext y'
      simp only [mab_100, Function.iterate_zero_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, h, -⟩; exact h
      · rintro rfl; exact ⟨hy.ge, rfl, fun i => by simp⟩
    rw [this, Set.ncard_singleton]
  have height_bound_prod : ∀ (i : ℕ) (D), S.is_metric_interpolant D → S.Loc i D (∏ t ∈ Finset.range i, φ (S.push^[t] D)) := by
    intro i
    induction i with
    | zero => intro D _; simpa using h_loc_24741 D
    | succ i ih =>
      intro D hD
      rw [Finset.prod_range_succ]
      exact S.local_degree_add hS (ih D hD) ((hφ _ (hDiv i D hD)).2.2)
  set K := (S.finite_separated_interpolants hS).toFinset with h_loc_10744
  have h_iff_23 : ∀ D, D ∈ K ↔ S.is_metric_interpolant D ∧ S.SeparatedCriticalValues D := fun D => by
    rw [h_loc_10744, Set.Finite.mem_toFinset]; exact Iff.rfl
  set Q := ∑ c ∈ K, Function.minimalPeriod S.push c with h_loc_22225
  have hQ : ∀ c ∈ K, Function.minimalPeriod S.push c ≤ Q := fun c hc =>
    Finset.single_le_sum (f := fun c => Function.minimalPeriod S.push c) (fun _ _ => Nat.zero_le _)
      hc
  set B := S.d ^ S.n with h_arg_4920
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by have := S.two_le; omega)
  set ε : ℝ := 1 / (((Q : ℝ) + 1) * (S.d : ℝ) ^ Q) with h_arg_3884
  have hε0 : 0 < ε := by positivity
  have congruent_one_pow : ε ≤ 1 := by
    rw [h_arg_3884, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (S.d : ℝ) ^ Q := one_le_pow₀ (by linarith)
    nlinarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  set lam : ℝ := S.d - ε with h_arg_12279
  have h_le_5226 : 1 ≤ lam := by rw [h_arg_12279]; linarith
  have h_lt_94 : lam < S.d := by rw [h_arg_12279]; linarith
  have h_loc_14735 : ∀ π : ℕ, π ≤ Q → (S.d : ℝ) ^ π - 1 ≤ lam ^ π := by
    intro π h_mem_2293
    have has_matrix_derivative_at_ratio : (0 : ℝ) < S.d := by linarith
    have ha : (-2 : ℝ) ≤ -ε / S.d := by
      rw [le_div_iff₀ has_matrix_derivative_at_ratio]; nlinarith
    have hb := one_add_mul_le_pow ha π
    have hl : lam = S.d * (1 + -ε / S.d) := by
      rw [h_arg_12279]; field_simp; ring
    have ten_101 : (S.d : ℝ) ^ π ≤ (S.d : ℝ) ^ Q := pow_le_pow_right₀ (by linarith) h_mem_2293
    have h_loc_21278 : (π : ℝ) * (S.d : ℝ) ^ π ≤ ((Q : ℝ) + 1) * (S.d : ℝ) ^ Q :=
      mul_le_mul (by exact_mod_cast (by omega : π ≤ Q + 1)) ten_101 (by positivity) (by positivity)
    have h_loc_18716 : (π : ℝ) * ε * (S.d : ℝ) ^ π ≤ 1 := by
      rw [h_arg_3884]
      have hden : (0 : ℝ) < ((Q : ℝ) + 1) * (S.d : ℝ) ^ Q := by positivity
      rw [show (π : ℝ) * (1 / (((Q : ℝ) + 1) * (S.d : ℝ) ^ Q)) * (S.d : ℝ) ^ π =
        (π : ℝ) * (S.d : ℝ) ^ π / (((Q : ℝ) + 1) * (S.d : ℝ) ^ Q) by ring]
      rw [div_le_one hden]; exact h_loc_21278
    have factorial_smul_divided_power : (0 : ℝ) ≤ (S.d : ℝ) ^ π := by positivity
    have e1 : lam ^ π = (S.d : ℝ) ^ π * (1 + -ε / S.d) ^ π := by rw [hl, mul_pow]
    have e2 : (S.d : ℝ) ^ π * (1 + π * (-ε / S.d)) =
        (S.d : ℝ) ^ π - π * ε * (S.d : ℝ) ^ π / S.d := by
      field_simp
      ring
    have spe_100 : (π : ℝ) * ε * (S.d : ℝ) ^ π / S.d ≤ 1 := by
      rw [div_le_one has_matrix_derivative_at_ratio]; linarith
    calc (S.d : ℝ) ^ π - 1 ≤ (S.d : ℝ) ^ π - π * ε * (S.d : ℝ) ^ π / S.d := by linarith
      _ = (S.d : ℝ) ^ π * (1 + π * (-ε / S.d)) := e2.symm
      _ ≤ (S.d : ℝ) ^ π * (1 + -ε / S.d) ^ π := mul_le_mul_of_nonneg_left hb factorial_smul_divided_power
      _ = lam ^ π := e1.symm
  refine ⟨(B : ℝ) ^ K.card * (B : ℝ) ^ Q, lam, by linarith, h_lt_94, ?_⟩
  intro i e D hD hE he
  have heq : e = ∏ t ∈ Finset.range i, φ (S.push^[t] D) := huniq i D _ _ hD he (height_bound_prod i D hD)
  let O : Ideal S.R → Prop := fun y => S.is_metric_interpolant y ∧ ¬ S.embedded_point_condition y
  have hO : ∀ y, O y → O (S.push y) := fun y hy => by
    refine ⟨?_, ?_⟩
    · simpa using hDiv 1 y hy.1
    · simpa using h_loc_10158 1 y hy.2
  let w : Ideal S.R → ℝ := fun y =>
    if y ∈ K ∧ Function.minimalPeriod S.push y = 0 then (B : ℝ) else 1
  have hw : ∀ y, 1 ≤ w y := fun y => by
    simp only [w]; split_ifs
    · exact_mod_cast hB
    · exact le_rfl
  have h_ne_zero_686 : ∀ y, O y → φ y ≤ B := fun y hy => (hφ y hy.1).2.1
  have h_loc_7227 : ∀ y, O y → y ∉ K → φ y = 1 := fun y hy hlo_123 => by
    have hnc : ¬ S.SeparatedCriticalValues y := fun hc => hlo_123 ((h_iff_23 y).2 ⟨hy.1, hc⟩)
    have h1 : S.Loc 1 y 1 := by simpa [SeparatedCriticalValues] using hnc
    exact huniq 1 y _ _ hy.1 (hφ y hy.1).2.2 h1
  have hφw : ∀ y, O y → y ∈ K → Function.minimalPeriod S.push y = 0 → (φ y : ℝ) ≤ w y := by
    intro y hy hlo_123 hm
    have hwy : w y = B := by simp [w, hlo_123, hm]
    rw [hwy]
    exact_mod_cast h_ne_zero_686 y hy
  have hper : ∀ y, O y → y ∈ K → 0 < Function.minimalPeriod S.push y →
      ((∏ t ∈ Finset.range (Function.minimalPeriod S.push y), φ (S.push^[t] y) : ℕ) : ℝ) ≤
        lam ^ Function.minimalPeriod S.push y := by
    intro y hy hlo_123 hπ
    set π := Function.minimalPeriod S.push y
    have hfix : S.push^[π] y = y := (Function.isPeriodicPt_minimalPeriod S.push y).eq
    have hl := height_bound_prod π y hy.1
    obtain ⟨hle, hiff⟩ := S.multiplicity_bound_and_equality hS hy.1 hfix hl
    have eva_108 : (∏ t ∈ Finset.range π, φ (S.push^[t] y)) ≠ S.d ^ π := by
      intro h
      apply hy.2
      refine (S.embedded_point_iff_unique_periodic_preimage hy.1).2 ⟨π, hπ, fun D' hD' => ⟨hiff.1 h D' hD', fun h' => h' ▸ hfix⟩⟩
    have hlt : (∏ t ∈ Finset.range π, φ (S.push^[t] y)) + 1 ≤ S.d ^ π := by
      have := lt_of_le_of_ne hle eva_108; omega
    have hlt' : ((∏ t ∈ Finset.range π, φ (S.push^[t] y) : ℕ) : ℝ) + 1 ≤ (S.d : ℝ) ^ π := by
      exact_mod_cast hlt
    have := h_loc_14735 π (hQ y hlo_123)
    linarith
  have h_loc_3471 :=
    weighted_orbit_bound S.push K φ w B Q lam hB h_le_5226 O hO hw h_ne_zero_686 h_loc_7227 hφw hQ hper i D ⟨hD, hE⟩
  have h_le_5096 : (∏ t ∈ Finset.range i, w (S.push^[t] D)) ≤ (B : ℝ) ^ K.card := by
    have hsplit : (∏ t ∈ Finset.range i, w (S.push^[t] D)) = (B : ℝ) ^ ((Finset.range i).filter
        (fun t => S.push^[t] D ∈ K ∧ Function.minimalPeriod S.push (S.push^[t] D) = 0)).card := by
      simp only [w]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [hsplit]
    refine pow_le_pow_right₀ (by exact_mod_cast hB) ?_
    refine Finset.card_le_card_of_injOn (fun t => S.push^[t] D) ?_ ?_
    · intro t ht
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht
      exact ht.2.1
    · intro t ht t' ht' h_loc_16547
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht ht'
      simp only at h_loc_16547
      by_contra eva_108
      rcases lt_or_gt_of_ne eva_108 with hlt | hlt
      · have hp : Function.IsPeriodicPt S.push (t' - t) (S.push^[t] D) := by
          show S.push^[t' - t] (S.push^[t] D) = S.push^[t] D
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, h_loc_16547]
        exact absurd ht.2.2 (Nat.pos_iff_ne_zero.1 (hp.minimalPeriod_pos (by omega)))
      · have hp : Function.IsPeriodicPt S.push (t - t') (S.push^[t'] D) := by
          show S.push^[t - t'] (S.push^[t'] D) = S.push^[t'] D
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, h_loc_16547]
        exact absurd ht'.2.2 (Nat.pos_iff_ne_zero.1 (hp.minimalPeriod_pos (by omega)))
  rw [heq]
  refine h_loc_3471.trans ?_
  have h0 : (0 : ℝ) ≤ (B : ℝ) ^ Q * lam ^ i := by positivity
  calc (∏ t ∈ Finset.range i, w (S.push^[t] D)) * (B : ℝ) ^ Q * lam ^ i
      = (∏ t ∈ Finset.range i, w (S.push^[t] D)) * ((B : ℝ) ^ Q * lam ^ i) := by ring
    _ ≤ (B : ℝ) ^ K.card * ((B : ℝ) ^ Q * lam ^ i) := mul_le_mul_of_nonneg_right h_le_5096 h0
    _ = (B : ℝ) ^ K.card * (B : ℝ) ^ Q * lam ^ i := by ring
theorem exists_preimage_with_valuation_relation {D} (h : S.is_metric_interpolant D) : ∃ c : ℕ, ∀ (l e : ℕ) (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (y : S.ι → Ω) (O : ValuationSubring Ω), S.GeneralPosition_1 y → S.Loc l D e →
      {y' | S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = y ∧ valuation_relation_condition O y' D}.ncard * S.d ^ l ≤ c * e * S.d ^ (l * S.n) := by
  classical
  obtain ⟨h_loc_6066, hID, trace_bound_of_entry_bounds⟩ := h
  obtain ⟨m, hm, hmn⟩ : ∃ m : ℕ, Algebra.trdeg k (S.R ⧸ D) = m ∧ m + 1 = S.n := by
    have hlt : Algebra.trdeg k (S.R ⧸ D) < Cardinal.aleph0 := by
      by_contra hc'
      have hc := not_lt.1 hc'
      rw [Cardinal.add_one_of_aleph0_le hc] at trace_bound_of_entry_bounds
      exact absurd (trace_bound_of_entry_bounds ▸ hc) (not_le.2 (Cardinal.natCast_lt_aleph0 (n := S.n)))
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hlt
    refine ⟨m, hm, ?_⟩
    rw [hm] at trace_bound_of_entry_bounds
    exact_mod_cast trace_bound_of_entry_bounds
  obtain ⟨C, hC⟩ := S.iterated_fiber_card_bound h_loc_6066 hID hm
  refine ⟨C, fun l e Ω _ _ _ y O hy hl => ?_⟩
  have ten_101 : S.d ^ (l * S.n) = S.d ^ (l * m) * S.d ^ l := by
    rw [← hmn, mul_add, mul_one, pow_add]
  rw [ten_101]
  set T := {y' | S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = y ∧ valuation_relation_condition O y' D} with hT
  rcases T.eq_empty_or_nonempty with adj_101 | ⟨frame_residual, hy0⟩
  · rw [adj_101]; simp
  have hO : Over k O := hy0.2.2.1
  let φ : k →+* O := (algebraMap k Ω).codRestrict O hO
  let res : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  let _ : Algebra k (IsLocalRing.ResidueField O) := (res.comp φ).toAlgebra
  let h_loc_13127 : (S.ι → O) → (S.ι → O) := fun w i => eval₂ φ w (S.F i)
  have hsub : ∀ (w : S.ι → O) (P : S.R),
      ((eval₂ φ w P : O) : Ω) = aeval (fun i => (w i : Ω)) P := by
    intro w P
    have := MvPolynomial.eval₂_comp_left O.subtype φ w P
    rw [ValuationSubring.subtype_apply] at this
    rw [this, aeval_def]
    rfl
  have hres : ∀ (w : S.ι → O) (P : S.R),
      res (eval₂ φ w P) = aeval (fun i => res (w i)) P := by
    intro w P
    rw [MvPolynomial.eval₂_comp_left, aeval_def]
    rfl
  have h_loc_23563 : ∀ (j : ℕ) (w : S.ι → O),
      S.cont_diff_at_complex_linear_apply^[j] (fun i => (w i : Ω)) = fun i => ((h_loc_13127^[j] w i : O) : Ω) := by
    intro j
    induction j with
    | zero => intro w; rfl
    | succ j ih =>
      intro w
      have step : S.cont_diff_at_complex_linear_apply (fun i => (w i : Ω)) = fun i => ((h_loc_13127 w i : O) : Ω) :=
        funext fun i => (hsub w (S.F i)).symm
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step, ih]
  have h_loc_7317 : ∀ (j : ℕ) (w : S.ι → O),
      S.cont_diff_at_complex_linear_apply^[j] (fun i => res (w i)) = fun i => res (h_loc_13127^[j] w i) := by
    intro j
    induction j with
    | zero => intro w; rfl
    | succ j ih =>
      intro w
      have step : S.cont_diff_at_complex_linear_apply (fun i => res (w i)) = fun i => res (h_loc_13127 w i) :=
        funext fun i => (hres w (S.F i)).symm
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step, ih]
  let lift : (S.ι → Ω) → (S.ι → O) := fun x i =>
    if hx : x i ∈ O then ⟨x i, hx⟩ else 0
  have hlift : ∀ x : S.ι → Ω, (∀ i, x i ∈ O) → (fun i => (lift x i : Ω)) = x := by
    intro x hx
    funext i
    simp [lift, hx i]
  have h_mem_1530 : ∀ y' ∈ T, ∀ i, y i ∈ O ∧ h_loc_13127^[l] (lift y') i = lift y i := by
    intro y' hy' i
    have h1 := h_loc_23563 l (lift y')
    rw [hlift y' hy'.2.2.2.1, hy'.2.1] at h1
    have h2 : y i = ((h_loc_13127^[l] (lift y') i : O) : Ω) := congrFun h1 i
    have hyi : y i ∈ O := h2 ▸ (h_loc_13127^[l] (lift y') i).2
    refine ⟨hyi, Subtype.ext ?_⟩
    rw [← h2]
    simp [lift, hyi]
  let red : (S.ι → Ω) → (S.ι → IsLocalRing.ResidueField O) := fun x i => res (lift x i)
  let z := red y
  let W := {w : S.ι → IsLocalRing.ResidueField O | D ≤ eval_eq_zero_of_mapped_theta_vanishing k w ∧ S.cont_diff_at_complex_linear_apply^[l] w = z}
  have hW : ∀ y' ∈ T, red y' ∈ W := by
    intro y' hy'
    refine ⟨fun P hP => ?_, ?_⟩
    · show P ∈ RingHom.ker _
      rw [RingHom.mem_ker]
      have wed_100 := (hy'.2.2.2.2 P).1 hP
      have e1 := hsub (lift y') P
      rw [hlift y' hy'.2.2.2.1] at e1
      rw [← e1] at wed_100
      have hm' := (ValuationSubring.valuation_lt_one_iff O _).2 wed_100
      show aeval (fun i => res (lift y' i)) P = 0
      rw [← hres]
      exact (Ideal.Quotient.eq_zero_iff_mem).2 hm'
    · show S.cont_diff_at_complex_linear_apply^[l] (fun i => res (lift y' i)) = fun i => res (lift y i)
      rw [h_loc_7317]
      funext i
      rw [(h_mem_1530 y' hy' i).2]
  have hTfin : T.Finite := (S.exists_finite_field_parameters l y).subset fun y' hy' => ⟨hy'.1, hy'.2.1⟩
  have h_finite_114 : W.Finite := (S.exists_finite_field_parameters l z).subset fun w hw => ⟨le_trans hID hw.1, hw.2⟩
  have hgen : ∀ (j : ℕ) (x : S.ι → Ω), S.power_series_evaluation_condition x → S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply^[j] x) → S.GeneralPosition_1 x := by
    intro j
    induction j with
    | zero => intro x _ hx; exact hx
    | succ j ih =>
      intro x hx hg
      rw [Function.iterate_succ_apply] at hg
      exact (S.general_position_transform_iff hx).1 (ih _ hx.cont_diff_at_complex_linear_apply hg)
  have hlo_133 : ∀ y' ∈ hTfin.toFinset,
      (hTfin.toFinset.filter fun a => red a = red y').card ≤ e := by
    intro y' hy'
    rw [Set.Finite.mem_toFinset] at hy'
    have h_loc_19040 : (S.mab_100 O l y').ncard = e :=
      hl Ω y' O (hgen l y' hy'.1 (by rw [hy'.2.1]; exact hy)) hy'.2.2
    have h_finite_83 : (S.mab_100 O l y').Finite :=
      (S.exists_finite_field_parameters l (S.cont_diff_at_complex_linear_apply^[l] y')).subset fun x hx => ⟨hx.1, hx.2.1⟩
    rw [← h_loc_19040, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun a ha => ?_) h_finite_83
    rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset] at ha
    obtain ⟨ha, hra⟩ := ha
    refine ⟨ha.1, by rw [ha.2.1, hy'.2.1], fun i => ?_⟩
    have hri : res (lift a i) = res (lift y' i) := congrFun hra i
    have h_le_8669 := Ideal.Quotient.eq.1 hri
    have := (ValuationSubring.valuation_lt_one_iff O _).1 h_le_8669
    have complex_linear_part_basis : ((lift a i : O) : Ω) = a i := congrFun (hlift a ha.2.2.2.1) i
    have specialize_coefficients : ((lift y' i : O) : Ω) = y' i := congrFun (hlift y' hy'.2.2.2.1) i
    simpa [complex_linear_part_basis, specialize_coefficients] using this
  have h_loc_2541 : ((hTfin.toFinset.image red : Finset _) : Set _) ⊆ W := by
    intro w hw
    rw [Finset.coe_image, Set.Finite.coe_toFinset] at hw
    obtain ⟨y', hy', rfl⟩ := hw
    exact hW y' hy'
  have hcard : T.ncard ≤ e * (C * S.d ^ (l * m)) := by
    rw [Set.ncard_eq_toFinset_card T hTfin]
    refine (Finset.card_le_mul_card_image (f := red) _ e fun b hb => ?_).trans
      (Nat.mul_le_mul_left e ?_)
    · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hb
      exact hlo_133 y' hy'
    · calc (hTfin.toFinset.image red).card
          = (↑(hTfin.toFinset.image red) : Set (S.ι → IsLocalRing.ResidueField O)).ncard :=
            (Set.ncard_coe_finset _).symm
        _ ≤ W.ncard := Set.ncard_le_ncard h_loc_2541 h_finite_114
        _ ≤ C * S.d ^ (l * m) := hC _ l z
  calc T.ncard * S.d ^ l ≤ e * (C * S.d ^ (l * m)) * S.d ^ l := Nat.mul_le_mul_right _ hcard
    _ = C * e * (S.d ^ (l * m) * S.d ^ l) := by ring
omit hS in
theorem polynomial_value_mem_valuation_ring {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω} (hy : ∀ i, y i ∈ O) (P : S.R) :
    aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

omit hS in
theorem valuation_relation_push {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : valuation_relation_condition O y D) :
    valuation_relation_condition O (S.cont_diff_at_complex_linear_apply y) (S.push D) := by
  obtain ⟨hO, hy, hD⟩ := h
  refine ⟨hO, fun i => S.polynomial_value_mem_valuation_ring hO hy _, fun P => ?_⟩
  rw [push, Ideal.mem_comap, hD, aeval_bind₁]
  rfl

omit hS in
theorem valuation_relation_iterate_1 {O : ValuationSubring Ω} (l : ℕ) : ∀ {y : S.ι → Ω} {D : Ideal S.R}, valuation_relation_condition O y D →
    valuation_relation_condition O (S.cont_diff_at_complex_linear_apply^[l] y) (S.push^[l] D) := by
  induction l with
  | zero => intro y D h; simpa using h
  | succ l ih =>
    intro y D h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (S.valuation_relation_push h)

omit hS in
theorem center_unique {O : ValuationSubring Ω} {y : S.ι → Ω} {D D' : Ideal S.R} (h : valuation_relation_condition O y D)
    (h' : valuation_relation_condition O y D') : D = D' := by
  ext P
  rw [h.2.2, h'.2.2]

omit hS in
theorem center_prime_and_contains_ideal {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (hon : S.power_series_evaluation_condition y)
    (h : valuation_relation_condition O y D) : D.IsPrime ∧ S.I ≤ D := by
  obtain ⟨hO, hy, hD⟩ := h
  have hle : ∀ P : S.R, O.valuation (aeval y P) ≤ 1 := fun P =>
    (O.valuation_le_one_iff _).2 (S.polynomial_value_mem_valuation_ring hO hy P)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, hD]
    simp
  · intro a b hab
    rw [hD, map_mul, Valuation.map_mul] at hab
    rw [hD, hD]
    by_contra hc
    push_neg at hc
    have ha : O.valuation (aeval y a) = 1 := le_antisymm (hle a) hc.1
    have hb : O.valuation (aeval y b) = 1 := le_antisymm (hle b) hc.2
    rw [ha, hb, one_mul] at hab
    exact lt_irrefl _ hab
  · intro P hP
    have h0 : aeval y P = 0 := RingHom.mem_ker.1 (hon hP)
    rw [hD, h0]
    simp

omit hS in
theorem push_prime_over_ideal {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) :
    (S.push D).IsPrime ∧ S.I ≤ S.push D :=
  ⟨Ideal.IsPrime.comap _, fun P hP => h' (S.maps P hP)⟩

omit hS in
theorem interpolant_iterate_push_iff_2 (l : ℕ) : ∀ {D : Ideal S.R}, D.IsPrime → S.I ≤ D →
    (S.is_metric_interpolant (S.push^[l] D) ↔ S.is_metric_interpolant D) := by
  induction l with
  | zero => intro D _ _; rfl
  | succ l ih =>
    intro D h h'
    obtain ⟨h1, h2⟩ := S.push_prime_over_ideal h h'
    rw [Function.iterate_succ_apply, ih h1 h2, S.push_preserves_metric_interpolation h h']

theorem embedded_iterate_push_iff (l : ℕ) : ∀ {D : Ideal S.R}, S.is_metric_interpolant D → (S.embedded_point_condition (S.push^[l] D) ↔ S.embedded_point_condition D) := by
  induction l with
  | zero => intro D _; rfl
  | succ l ih =>
    intro D h
    have hp : S.is_metric_interpolant (S.push D) := (S.push_preserves_metric_interpolation h.1 h.2.1).2 h
    rw [Function.iterate_succ_apply, ih hp, S.embedded_point_push_iff hS h]

omit hS in
theorem finite_orbit_between (c D : Ideal S.R) :
    {D' | ∃ j, S.push^[j] c = D' ∧ ∃ m, S.push^[m] D' = D}.Finite := by
  classical
  by_cases hT : ∃ t, S.push^[t] c = D
  swap
  · convert Set.finite_empty
    ext D'
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨j, rfl, m, hm⟩
    exact hT ⟨m + j, by rw [Function.iterate_add_apply]; exact hm⟩
  have exc_101 : S.push^[Nat.find hT] c = D := Nat.find_spec hT
  by_cases hP : ∃ π, 0 < π ∧ S.push^[π] D = D
  · obtain ⟨π, hπ, h_mem_1559⟩ := hP
    have hper : Function.IsPeriodicPt S.push π D := h_mem_1559
    refine (((Set.finite_Iic (Nat.find hT)).image fun j => S.push^[j] c).union
      ((Set.finite_Iio π).image fun i => S.push^[i] D)).subset ?_
    rintro D' ⟨j, rfl, m, hm⟩
    by_cases hj : j ≤ Nat.find hT
    · exact Or.inl ⟨j, hj, rfl⟩
    · right
      refine ⟨(j - Nat.find hT) % π, Nat.mod_lt _ hπ, ?_⟩
      calc S.push^[(j - Nat.find hT) % π] D = S.push^[j - Nat.find hT] D := hper.iterate_mod_apply _
        _ = S.push^[j - Nat.find hT] (S.push^[Nat.find hT] c) := by rw [exc_101]
        _ = S.push^[j] c := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  · push_neg at hP
    refine ((Set.finite_Iic (Nat.find hT)).image fun j => S.push^[j] c).subset ?_
    rintro D' ⟨j, rfl, m, hm⟩
    refine ⟨j, ?_, rfl⟩
    rw [← Function.iterate_add_apply] at hm
    have hle : Nat.find hT ≤ m + j := Nat.find_min' hT hm
    by_contra hj
    simp only [Set.mem_Iic, not_le] at hj
    apply hP (m + j - Nat.find hT) (by omega)
    calc S.push^[m + j - Nat.find hT] D = S.push^[m + j - Nat.find hT] (S.push^[Nat.find hT] c) := by
          rw [exc_101]
      _ = S.push^[m + j] c := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
      _ = D := hm

omit hS in
theorem ncard_biunion_finset_le {α β : Type} (s : Finset β) (T : β → Set α) :
    (⋃ b ∈ s, T b).ncard ≤ ∑ b ∈ s, (T b).ncard := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

theorem eventual_fiber_count_bound [IsAlgClosed Ω] {y : S.ι → Ω} (hy : S.GeneralPosition_1 y) (O : ValuationSubring Ω) {D} (hD : S.is_metric_interpolant D) (hc : valuation_relation_condition O y D)
    (he : ¬ S.embedded_point_condition D) (C : Set (Ideal S.R)) (hC : C.Finite) (N : ℕ) : ∃ l₀, ∀ l ≥ l₀,
    N * {y' | S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = y ∧ ∃ D', valuation_relation_condition O y' D' ∧ ¬ S.IndependentTriple C D'}.ncard < S.d ^ (l * S.n) := by
  classical
  obtain ⟨Cb, lam, h_le_6593, h_lt_94, hb⟩ := S.local_multiplicity_exponential_bound hS
  set Φ : Set (Ideal S.R) := {D' | D'.IsPrime ∧ S.I ≤ D' ∧ (∃ c ∈ C, ∃ j, S.push^[j] c = D') ∧
    ∃ m, S.push^[m] D' = D} with h_arg_2180
  have hΦ : Φ.Finite := by
    refine (hC.biUnion fun c _ => S.finite_orbit_between c D).subset ?_
    rintro D' ⟨-, -, ⟨c, hc, j, hj⟩, m, hm⟩
    exact Set.mem_biUnion hc ⟨j, hj, m, hm⟩
  have height_ratio_le : ∀ D' ∈ Φ, S.is_metric_interpolant D' ∧ ¬ S.embedded_point_condition D' := by
    rintro D' ⟨hp, hI, -, m, hm⟩
    have h1 : S.is_metric_interpolant D' := (S.interpolant_iterate_push_iff_2 m hp hI).1 (by rw [hm]; exact hD)
    refine ⟨h1, fun h2 => he ?_⟩
    have h3 := (S.embedded_iterate_push_iff hS m h1).2 h2
    rwa [hm] at h3
  let cf : Ideal S.R → ℕ := fun D' => if h : S.is_metric_interpolant D' then Classical.choose (S.exists_preimage_with_valuation_relation hS h) else 0
  have has_matrix_derivative_at_ratio : (0 : ℝ) < S.d := by
    have := S.two_le
    exact_mod_cast (show 0 < S.d by omega)
  set M0 : ℝ := max Cb 0 with first_period_eq
  set r : ℝ := lam / S.d with hr
  have hr0 : 0 ≤ r := div_nonneg h_le_6593.le has_matrix_derivative_at_ratio.le
  have hr1 : r < 1 := (div_lt_one has_matrix_derivative_at_ratio).2 h_lt_94
  set K : ℝ := N * ((∑ D' ∈ hΦ.toFinset, cf D' : ℕ) : ℝ) * M0 with hK
  have hlim : Tendsto (fun l : ℕ => K * r ^ l) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul K
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds one_pos))
  refine ⟨l₀, fun l hl => ?_⟩
  let T : Ideal S.R → Set (S.ι → Ω) := fun D' => {y' | S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = y ∧ valuation_relation_condition O y' D'}
  have hsub : {y' | S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = y ∧ ∃ D', valuation_relation_condition O y' D' ∧ ¬ S.IndependentTriple C D'} ⊆
      ⋃ D' ∈ hΦ.toFinset, T D' := by
    rintro y' ⟨hon, happ, D', hc', hf⟩
    have hpr := S.center_prime_and_contains_ideal hon hc'
    have h_loc_12400 : S.push^[l] D' = D := by
      have h4 := S.valuation_relation_iterate_1 l hc'
      rw [happ] at h4
      exact S.center_unique h4 hc
    simp only [IndependentTriple] at hf
    push_neg at hf
    obtain ⟨j, c, h_loc_19548, hj⟩ := hf
    exact Set.mem_iUnion₂.2 ⟨D', hΦ.mem_toFinset.2 ⟨hpr.1, hpr.2, ⟨c, h_loc_19548, j, hj⟩, l, h_loc_12400⟩,
      ⟨hon, happ, hc'⟩⟩
  have hfin : (⋃ D' ∈ hΦ.toFinset, T D').Finite :=
    (S.exists_finite_field_parameters l y).subset (Set.iUnion₂_subset fun D' _ y' hy' => ⟨hy'.1, hy'.2.1⟩)
  have h_loc_18314 : {y' | S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = y ∧ ∃ D', valuation_relation_condition O y' D' ∧ ¬ S.IndependentTriple C D'}.ncard ≤
      ∑ D' ∈ hΦ.toFinset, (T D').ncard :=
    (Set.ncard_le_ncard hsub hfin).trans (ncard_biunion_finset_le _ _)
  have hper : ∀ D' ∈ hΦ.toFinset,
      ((T D').ncard : ℝ) ≤ cf D' * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n) := by
    intro D' hD'
    obtain ⟨h_loc_17015, eva_108⟩ := height_ratio_le D' (hΦ.mem_toFinset.1 hD')
    obtain ⟨e, -, -, hloc, -⟩ := S.exists_ratfunc_local_filtration hS l h_loc_17015.1 h_loc_17015.2.1
    have h_loc_15740 : cf D' = Classical.choose (S.exists_preimage_with_valuation_relation hS h_loc_17015) := dif_pos h_loc_17015
    have h1 := Classical.choose_spec (S.exists_preimage_with_valuation_relation hS h_loc_17015) l e Ω y O hy hloc
    rw [← h_loc_15740] at h1
    have h_loc_21736 : ((T D').ncard : ℝ) * (S.d : ℝ) ^ l ≤ cf D' * e * (S.d : ℝ) ^ (l * S.n) := by
      exact_mod_cast h1
    have h2 : (e : ℝ) ≤ M0 * lam ^ l :=
      (hb l e D' h_loc_17015 eva_108 hloc).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg h_le_6593.le _))
    have hdl : (0 : ℝ) < (S.d : ℝ) ^ l := pow_pos has_matrix_derivative_at_ratio _
    have h_loc_14562 : r ^ l * (S.d : ℝ) ^ l = lam ^ l := by
      rw [← mul_pow, hr, div_mul_cancel₀ _ has_matrix_derivative_at_ratio.ne']
    have key : (cf D' : ℝ) * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n) * (S.d : ℝ) ^ l =
        cf D' * (M0 * lam ^ l) * (S.d : ℝ) ^ (l * S.n) := by
      linear_combination ((cf D' : ℝ) * M0 * (S.d : ℝ) ^ (l * S.n)) * h_loc_14562
    refine le_of_mul_le_mul_right ?_ hdl
    rw [key]
    refine h_loc_21736.trans ?_
    have hM : (0 : ℝ) ≤ M0 := le_max_right _ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
      (pow_nonneg has_matrix_derivative_at_ratio.le _)
  have hsum : (N : ℝ) * ({y' | S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = y ∧ ∃ D', valuation_relation_condition O y' D' ∧ ¬ S.IndependentTriple C D'}.ncard : ℝ) ≤
      K * r ^ l * (S.d : ℝ) ^ (l * S.n) := by
    have hs : ∑ D' ∈ hΦ.toFinset, ((cf D' : ℝ) * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n)) =
        (∑ D' ∈ hΦ.toFinset, (cf D' : ℝ)) * (M0 * r ^ l * (S.d : ℝ) ^ (l * S.n)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    calc (N : ℝ) * ({y' | S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = y ∧ ∃ D', valuation_relation_condition O y' D' ∧ ¬ S.IndependentTriple C D'}.ncard : ℝ)
        ≤ N * ∑ D' ∈ hΦ.toFinset, ((T D').ncard : ℝ) := by
          gcongr
          exact_mod_cast h_loc_18314
      _ ≤ N * ∑ D' ∈ hΦ.toFinset, ((cf D' : ℝ) * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n)) := by
          gcongr with D' hD'
          exact hper D' hD'
      _ = K * r ^ l * (S.d : ℝ) ^ (l * S.n) := by
          rw [hs, hK]
          push_cast
          ring
  have hX : (0 : ℝ) < (S.d : ℝ) ^ (l * S.n) := pow_pos has_matrix_derivative_at_ratio _
  have hlt : K * r ^ l < 1 := hl₀ l hl
  have h_le_4222 := hsum.trans_lt (mul_lt_of_lt_one_left hX hlt)
  exact_mod_cast h_le_4222
omit hS [IsAlgClosed k] in
theorem valuation_subring_closed_aeval {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (h : ∀ i, y i ∈ O) (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa [map_add] using add_mem hp hq
  | mul_X p i hp => simpa [map_mul] using mul_mem hp (h i)

omit hS [IsAlgClosed k] in
theorem exists_valuation_center {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (h : ∀ i, y i ∈ O) : ∃ P : Ideal (MvPolynomial ι k), valuation_relation_condition O y P := by
  refine ⟨{ carrier := {P | O.valuation (aeval y P) < 1}
            zero_mem' := by simp
            add_mem' := fun {a b} ha hb => ?_
            smul_mem' := fun c a ha => ?_ }, hO, h, fun P => Iff.rfl⟩
  · show O.valuation (aeval y (a + b)) < 1
    rw [map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)
  · show O.valuation (aeval y (c * a)) < 1
    rw [map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (valuation_subring_closed_aeval hO h c))) ha

omit hS [IsAlgClosed k] in
theorem valuation_center_prime {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {P : Ideal (MvPolynomial ι k)} (hc : valuation_relation_condition O y P) : P.IsPrime := by
  refine ⟨fun h1 => ?_, fun {a b} hab => ?_⟩
  · have := (hc.2.2 1).1 (by rw [h1]; exact Submodule.mem_top)
    simp at this
  · rw [hc.2.2, map_mul, Valuation.map_mul] at hab
    rw [hc.2.2, hc.2.2]
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    have ha := le_antisymm ((O.valuation_le_one_iff _).2 (valuation_subring_closed_aeval hc.1 hc.2.1 a)) hn.1
    have hb := le_antisymm ((O.valuation_le_one_iff _).2 (valuation_subring_closed_aeval hc.1 hc.2.1 b)) hn.2
    rw [ha, hb, one_mul] at hab
    exact lt_irrefl _ hab

omit hS [IsAlgClosed k] in
theorem valuation_center_unique {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {P P' : Ideal (MvPolynomial ι k)} (hc : valuation_relation_condition O y P) (hc' : valuation_relation_condition O y P') : P = P' :=
  Ideal.ext fun Q => (hc.2.2 Q).trans (hc'.2.2 Q).symm

omit hS [IsAlgClosed k] in
theorem valuation_center_push {O : ValuationSubring Ω} {y : S.ι → Ω} {P : Ideal S.R}
    (hc : valuation_relation_condition O y P) : valuation_relation_condition O (S.cont_diff_at_complex_linear_apply y) (S.push P) := by
  refine ⟨hc.1, fun i => valuation_subring_closed_aeval hc.1 hc.2.1 (S.F i), fun Q => ?_⟩
  show Q ∈ P.comap (bind₁ S.F) ↔ _
  rw [Ideal.mem_comap, hc.2.2, MvPolynomial.aeval_bind₁]
  rfl

omit hS in
theorem mem_of_image_coordinates_mem {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω}
    (hy : S.power_series_evaluation_condition y) (h : ∀ i, S.cont_diff_at_complex_linear_apply y i ∈ O) (i : S.ι) : y i ∈ O := by
  refine (ValuedFieldExtensions_6.D.is_integral_iff_polynomial_expansion _ _).1 (S.coordinate_algebraic_over_generated_algebra hy i) O fun a ha => ?_
  rw [Algebra.adjoin_range_eq_range_aeval] at ha
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 ha
  exact valuation_subring_closed_aeval hO h P

omit hS in
theorem general_position_stable_under_iterate {y : S.ι → Ω} (hy : S.GeneralPosition_1 y) (l : ℕ) : S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply^[l] y) := by
  induction l with
  | zero => exact hy
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.general_position_transform_iff (le_of_eq (Eq.symm ih))).2 ih

theorem valuation_relation_of_independent_iterate {y : S.ι → Ω} (hy : S.GeneralPosition_1 y) {O : ValuationSubring Ω} (l : ℕ) :
    ∀ {D}, S.is_metric_interpolant D → valuation_relation_condition O (S.cont_diff_at_complex_linear_apply^[l] y) D → S.IndependentTriple (S.push '' {c | S.is_metric_interpolant c ∧ S.SeparatedCriticalValues c}) D →
      valuation_set_relation_1 O (S.exists_bounded_conjugate_fields y) (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y)) := by
  induction l with
  | zero => intro D _ _ _ a ha; exact ⟨a, ha, rfl⟩
  | succ l ih =>
    intro D hD hc hf
    have hz : S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply^[l] y) := S.general_position_stable_under_iterate hy l
    rw [Function.iterate_succ_apply'] at hc ⊢
    have hmem : ∀ i, S.cont_diff_at_complex_linear_apply^[l] y i ∈ O :=
      S.mem_of_image_coordinates_mem hc.1 (le_of_eq (Eq.symm hz)) hc.2.1
    obtain ⟨D', hc'⟩ := exists_valuation_center hc.1 hmem
    have h_loc_12400 : S.push D' = D := valuation_center_unique (S.valuation_center_push hc') hc
    have hprime : D'.IsPrime := valuation_center_prime hc'
    have hI : S.I ≤ D' := fun P hP => by
      have h0 : P ∈ eval_eq_zero_of_mapped_theta_vanishing k (S.cont_diff_at_complex_linear_apply^[l] y) := by
        rw [show eval_eq_zero_of_mapped_theta_vanishing k (S.cont_diff_at_complex_linear_apply^[l] y) = S.I from hz]; exact hP
      have h_loc_23187 : aeval (S.cont_diff_at_complex_linear_apply^[l] y) P = 0 := RingHom.mem_ker.1 h0
      rw [hc'.2.2, h_loc_23187, Valuation.map_zero]
      exact zero_lt_one
    have hD' : S.is_metric_interpolant D' := (S.push_preserves_metric_interpolation hprime hI).1 (h_loc_12400 ▸ hD)
    have hf' : S.IndependentTriple (S.push '' {c | S.is_metric_interpolant c ∧ S.SeparatedCriticalValues c}) D' := fun j c h_loc_19548 hj =>
      hf (j + 1) c h_loc_19548 (by rw [Function.iterate_succ_apply', hj, h_loc_12400])
    have hnc : S.Loc 1 D' 1 := by
      by_contra hn
      exact hf 0 (S.push D') ⟨D', ⟨hD', hn⟩, rfl⟩ h_loc_12400
    obtain ⟨u, -, -, -, szp_100, -, a, ha, hau⟩ := S.exists_cofinal_valuation_element hS hz hD' hc' hnc
    intro x hx
    obtain ⟨b, hb, hxb⟩ := ih hD' hc' hf' x hx
    by_cases analytic_polynomial_condition_of_special_linear : b = 0
    · exact ⟨0, zero_mem _, by rw [hxb, analytic_polynomial_condition_of_special_linear]⟩
    obtain ⟨n, hn⟩ := szp_100 b hb analytic_polynomial_condition_of_special_linear
    refine ⟨a ^ n, zpow_mem ha n, ?_⟩
    rw [hxb, hn, map_zpow₀, hau, pow_one]

theorem valuation_relation_of_critical_avoidance {l : ℕ} {y : S.ι → Ω} (hy : S.GeneralPosition_1 y) {O : ValuationSubring Ω} {D} (hD : S.is_metric_interpolant D)
    (hc : valuation_relation_condition O (S.cont_diff_at_complex_linear_apply^[l] y) D) (hf : S.IndependentTriple (S.push '' {c | S.is_metric_interpolant c ∧ S.SeparatedCriticalValues c}) D) :
    valuation_set_relation_1 O (S.exists_bounded_conjugate_fields y) (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y)) :=
  S.valuation_relation_of_independent_iterate hS hy l hD hc hf
theorem embedded_push_iterate_iff (j : ℕ) (D : Ideal S.R) (h : D.IsPrime) (hI : S.I ≤ D) :
    (S.push^[j] D).IsPrime ∧ S.I ≤ S.push^[j] D ∧ (S.is_metric_interpolant (S.push^[j] D) ↔ S.is_metric_interpolant D) ∧
      (S.is_metric_interpolant D → (S.embedded_point_condition (S.push^[j] D) ↔ S.embedded_point_condition D)) := by
  induction j with
  | zero => exact ⟨h, hI, Iff.rfl, fun _ => Iff.rfl⟩
  | succ j ih =>
    obtain ⟨hp, hI', hd, he⟩ := ih
    rw [Function.iterate_succ_apply']
    have hp2 : (S.push (S.push^[j] D)).IsPrime := by
      have := hp
      show (Ideal.comap (bind₁ S.F) (S.push^[j] D)).IsPrime
      exact Ideal.comap_isPrime _ _
    have hI2 : S.I ≤ S.push (S.push^[j] D) := fun P hP => Ideal.mem_comap.mpr (hI' (S.maps P hP))
    refine ⟨hp2, hI2, (S.push_preserves_metric_interpolation hp hI').trans hd, fun hD => ?_⟩
    exact (S.embedded_point_push_iff hS (hd.2 hD)).trans (he hD)

theorem valuation_bound_outside_pushed_ideal : ∃ C lam : ℝ, 0 < lam ∧ lam < S.d ∧ ∀ (i : ℕ) (D), S.is_metric_interpolant D → ¬ S.embedded_point_condition D → ∃ ρ ∉ D,
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (O : ValuationSubring Ω) (P), S.power_series_evaluation_condition y → valuation_relation_condition O y P →
      ρ ∉ S.push^[i] P → ((S.mab_100 O i y).ncard : ℝ) ≤ C * lam ^ i := by
  obtain ⟨C, lam, h0, hd, hb⟩ := S.local_multiplicity_exponential_bound hS
  refine ⟨max C 0, lam, h0, hd, fun i D hD hE => ?_⟩
  have hx : 0 ≤ max C 0 * lam ^ i := mul_nonneg (le_max_right _ _) (pow_nonneg h0.le _)
  obtain ⟨ρ, hρ, H⟩ := S.exists_open_multiplicity_bound hS (l := i) (Λ := ⌊max C 0 * lam ^ i⌋₊) hD.1 hD.2.1 (by
    intro D' e hp hI h_loc_12400 hloc
    obtain ⟨-, -, height_ratio_le, h_loc_16384⟩ := S.embedded_push_iterate_iff hS i D' hp hI
    have hD' : S.is_metric_interpolant D' := height_ratio_le.1 (by rw [h_loc_12400]; exact hD)
    have hle_121 : ¬ S.embedded_point_condition D' := fun h => by
      have h2 := (h_loc_16384 hD').2 h
      rw [h_loc_12400] at h2
      exact hE h2
    apply Nat.le_floor
    exact (hb i e D' hD' hle_121 hloc).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg h0.le _)))
  refine ⟨ρ, hρ, fun Ω _ _ y O P hy hc hP => ?_⟩
  have h1 := H Ω y O P hy hc hP
  calc ((S.mab_100 O i y).ncard : ℝ) ≤ (⌊max C 0 * lam ^ i⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ max C 0 * lam ^ i := Nat.floor_le hx
omit hS in
theorem iterate_sequence_add {y : ℤ → S.ι → Ω} (hy : S.valuation_sequence_condition y) (a : ℤ) (l : ℕ) :
    S.cont_diff_at_complex_linear_apply^[l] (y (a + l)) = y a := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    have h : S.cont_diff_at_complex_linear_apply (y (a + ((l + 1 : ℕ) : ℤ))) = y (a + l) := by
      rw [show a + ((l + 1 : ℕ) : ℤ) = a + l + 1 by push_cast; ring]
      exact hy.2 (a + l)
    rw [h, ih]

omit hS in
theorem embedding_comp_iterate (τ : Ω ≃ₐ[k] Ω) (Y : S.ι → Ω) (l : ℕ) :
    τ ∘ S.cont_diff_at_complex_linear_apply^[l] Y = S.cont_diff_at_complex_linear_apply^[l] (τ ∘ Y) := by
  induction l generalizing Y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    congr 1
    funext i
    exact MvPolynomial.comp_aeval_apply Y τ.toAlgHom (S.F i)

omit hS in
theorem vanishing_ideal_comp_equiv (τ : Ω ≃ₐ[k] Ω) (Y : S.ι → Ω) : eval_eq_zero_of_mapped_theta_vanishing k (τ ∘ Y) = eval_eq_zero_of_mapped_theta_vanishing k Y := by
  ext P
  simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker]
  rw [show (aeval (τ ∘ Y) : S.R →ₐ[k] Ω) P = τ (aeval Y P) from
    (MvPolynomial.comp_aeval_apply Y τ.toAlgHom P).symm]
  exact map_eq_zero_iff τ τ.injective

omit hS in
theorem general_position_of_iterate (l : ℕ) {Y : S.ι → Ω} (h : S.power_series_evaluation_condition Y) (hg : S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply^[l] Y)) :
    S.GeneralPosition_1 Y := by
  induction l generalizing Y with
  | zero => exact hg
  | succ l ih =>
    rw [Function.iterate_succ_apply] at hg
    exact (S.general_position_transform_iff h).1 (ih h.cont_diff_at_complex_linear_apply hg)

omit hS in
theorem coordinates_mem_of_iterate_mem (O : ValuationSubring Ω) (hO : Over k O) (l : ℕ) {Y : S.ι → Ω}
    (h : S.power_series_evaluation_condition Y) (hY : ∀ i, S.cont_diff_at_complex_linear_apply^[l] Y i ∈ O) : ∀ i, Y i ∈ O := by
  induction l generalizing Y with
  | zero => exact hY
  | succ l ih =>
    simp only [Function.iterate_succ_apply] at hY
    have h1 : ∀ j, S.cont_diff_at_complex_linear_apply Y j ∈ O := ih h.cont_diff_at_complex_linear_apply hY
    intro i
    let A : Subalgebra k Ω := { O.toSubring with algebraMap_mem' := hO }
    have hA : Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply Y)) ≤ A :=
      Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact h1 j)
    exact (ValuedFieldExtensions_6.D.is_integral_iff_polynomial_expansion _ (Y i)).1 (S.coordinate_algebraic_over_generated_algebra h i) O (fun x hx => hA hx)

omit hS in
theorem exists_center_of_coordinates_mem (O : ValuationSubring Ω) (hO : Over k O) {Y : S.ι → Ω}
    (hY : ∀ i, Y i ∈ O) : ∃ D' : Ideal S.R, valuation_relation_condition O Y D' := by
  let A : Subalgebra k Ω := { O.toSubring with algebraMap_mem' := hO }
  have hA : Algebra.adjoin k (Set.range Y) ≤ A :=
    Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hY j)
  have hm : ∀ P : S.R, aeval Y P ∈ O := fun P =>
    hA (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  refine ⟨
    { carrier := {P | O.valuation (aeval Y P) < 1}
      add_mem' := ?_
      zero_mem' := ?_
      smul_mem' := ?_ }, hO, hY, fun P => Iff.rfl⟩
  · intro P Q hP hQ
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact lt_of_le_of_lt (O.valuation.map_add _ _) (max_lt hP hQ)
  · simp
  · intro c P hP
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
    have h1 : O.valuation (aeval Y c) ≤ 1 := (O.valuation_le_one_iff _).2 (hm c)
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hP

omit hS in
theorem exists_base_algebra_equiv {K' : Type} [Field K'] [Algebra K' Ω] (σ : Ω ≃ₐ[K'] Ω)
    (h : ∀ c : k, ∃ c' : K', algebraMap K' Ω c' = algebraMap k Ω c) :
    ∃ τ : Ω ≃ₐ[k] Ω, ∀ x, τ x = σ x :=
  ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun c => by
      obtain ⟨c', hc'⟩ := h c
      rw [← hc']
      exact σ.commutes c'), fun _ => rfl⟩

omit hS in
theorem exists_intermediate_algebra_equiv (E : IntermediateField k Ω) (τ : Ω ≃ₐ[k] Ω) (h : ∀ x ∈ E, τ x = x) :
    ∃ σ : Ω ≃ₐ[E] Ω, ∀ x, σ x = τ x :=
  ⟨AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) (fun c => h _ c.2), fun _ => rfl⟩

omit hS in
theorem fixes_adjoin_of_fixes (τ : Ω ≃ₐ[k] Ω) (s : Set Ω) (h : ∀ x ∈ s, τ x = x) :
    ∀ x ∈ adjoin k s, τ x = x := by
  have hle : adjoin k s ≤ fixedField (Subgroup.zpowers τ) := by
    rw [adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, mem_fixedField_iff]
    intro f hf
    have hτ : τ ∈ MulAction.stabilizer (Ω ≃ₐ[k] Ω) x := by
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
      exact h x hx
    have := MulAction.mem_stabilizer_iff.1 (Subgroup.zpowers_le.2 hτ hf)
    rwa [AlgEquiv.smul_def] at this
  intro x hx
  exact (mem_fixedField_iff _ x).1 (hle hx) τ (Subgroup.mem_zpowers τ)

theorem homogeneous_tangent_relation [IsAlgClosed Ω] {y : ℤ → S.ι → Ω} (hy : S.valuation_sequence_condition y) (a : ℤ) (O : ValuationSubring Ω) {D} (hD : S.is_metric_interpolant D)
    (hc : valuation_relation_condition O (y a) D) (he : ¬ S.embedded_point_condition D) (L : Finset Ω) (C : Set (Ideal S.R)) (hC : C.Finite) : ∃ b₀, ∀ b ≥ b₀,
    ∃ (τ : Ω ≃ₐ[k] Ω) (D' : Ideal S.R), (∀ x ∈ L, τ x = x) ∧ (∀ i, τ (y a i) = y a i) ∧ valuation_relation_condition O (τ ∘ y b) D' ∧
      S.IndependentTriple C D' := by
  classical
  obtain ⟨N, -, hN⟩ := ValuedFieldExtensions_6.D.finrank_le_mul_relative_degree (k := S.exists_bounded_conjugate_fields (y a)) L
  obtain ⟨l₀, hl₀⟩ := S.eventual_fiber_count_bound hS (hy.1 a) O hD hc he C hC N
  refine ⟨a + l₀, fun b hb => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, b = a + l := ⟨(b - a).toNat, by omega⟩
  have hll : l₀ ≤ l := by omega
  have h_loc_20638 : S.cont_diff_at_complex_linear_apply^[l] (y (a + l)) = y a := S.iterate_sequence_add hy a l
  have h_loc_1165 : S.power_series_evaluation_condition (y (a + l)) := (hy.1 (a + l)).ge
  have hsep : ∀ i, IsSeparable (S.exists_bounded_conjugate_fields (y a)) (y (a + l) i) := fun i => by
    have := (S.minpoly_coordinate_degree_le hS h_loc_1165 l i).1
    rwa [h_loc_20638] at this
  have hint : ∀ x ∈ Set.range (y (a + l)), IsIntegral (S.exists_bounded_conjugate_fields (y a)) x := by
    rintro _ ⟨i, rfl⟩
    exact (hsep i).isIntegral
  have : FiniteDimensional (S.exists_bounded_conjugate_fields (y a)) (adjoin (S.exists_bounded_conjugate_fields (y a)) (Set.range (y (a + l)))) :=
    IntermediateField.finiteDimensional_adjoin hint
  have : Algebra.IsSeparable (S.exists_bounded_conjugate_fields (y a)) (adjoin (S.exists_bounded_conjugate_fields (y a)) (Set.range (y (a + l)))) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable _ _).2
      (by rintro _ ⟨i, rfl⟩; exact hsep i)
  have h_loc_24907 := hN (adjoin (S.exists_bounded_conjugate_fields (y a)) (Set.range (y (a + l)))) inferInstance inferInstance
  have h_loc_8037 := ValuedFieldExtensions_6.D.iterate_relative_rank_bound (k := S.exists_bounded_conjugate_fields (y a)) (y (a + l)) hsep
  have h_loc_19512 : ∀ i, IsSeparable (adjoin (S.exists_bounded_conjugate_fields (y a)) (L : Set Ω)) (y (a + l) i) :=
    fun i => (hsep i).tower_top _
  have h_loc_15242 := ValuedFieldExtensions_6.D.iterate_relative_rank_bound (k := adjoin (S.exists_bounded_conjugate_fields (y a)) (L : Set Ω)) (y (a + l)) h_loc_19512
  have hrel : (adjoin (S.exists_bounded_conjugate_fields (y a)) (L : Set Ω)).relfinrank (adjoin (S.exists_bounded_conjugate_fields (y a)) (L : Set Ω) ⊔
      adjoin (S.exists_bounded_conjugate_fields (y a)) (Set.range (y (a + l)))) = Module.finrank
      (adjoin (S.exists_bounded_conjugate_fields (y a)) (L : Set Ω)) (adjoin (adjoin (S.exists_bounded_conjugate_fields (y a)) (L : Set Ω))
        (Set.range (y (a + l)))) := by
    rw [relfinrank_eq_finrank_of_le le_sup_left]
    have heq : extendScalars (le_sup_left : adjoin (S.exists_bounded_conjugate_fields (y a)) (L : Set Ω) ≤
        adjoin (S.exists_bounded_conjugate_fields (y a)) (L : Set Ω) ⊔ adjoin (S.exists_bounded_conjugate_fields (y a)) (Set.range (y (a + l)))) =
        adjoin (adjoin (S.exists_bounded_conjugate_fields (y a)) (L : Set Ω)) (Set.range (y (a + l))) :=
      restrictScalars_injective (S.exists_bounded_conjugate_fields (y a)) (by
        rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup])
    rw [heq]
  have hlo_133 : {y' | S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = y a} ⊆
      {y' | ∃ τ : Ω ≃ₐ[S.exists_bounded_conjugate_fields (y a)] Ω, y' = τ ∘ y (a + l)} := by
    rintro y' ⟨hon, hap⟩
    have hg : S.GeneralPosition_1 y' := S.general_position_of_iterate l hon (by rw [hap]; exact hy.1 a)
    obtain ⟨τ, hτ⟩ := ValuedFieldExtensions_6.D.algebraic_adjoin_of_dimension_gap (k := k) (show eval_eq_zero_of_mapped_theta_vanishing k (y (a + l)) = eval_eq_zero_of_mapped_theta_vanishing k y' by
      rw [hy.1 (a + l), hg])
    have h_mem_1445 : ∀ x ∈ Set.range (y a), τ x = x := by
      rintro _ ⟨i, rfl⟩
      have h1 := S.embedding_comp_iterate τ (y (a + l)) l
      rw [h_loc_20638, hτ, hap] at h1
      exact congrFun h1 i
    obtain ⟨σ, hσ⟩ := exists_intermediate_algebra_equiv (S.exists_bounded_conjugate_fields (y a)) τ (fixes_adjoin_of_fixes τ _ h_mem_1445)
    exact ⟨σ, by rw [← hτ]; funext i; exact (hσ _).symm⟩
  have h_exists_55 : {y' | ∃ τ : Ω ≃ₐ[S.exists_bounded_conjugate_fields (y a)] Ω, y' = τ ∘ y (a + l)}.Finite := by
    apply Set.finite_of_ncard_pos
    rw [h_loc_8037]
    exact Module.finrank_pos
  have h_loc_6095 : {y' | S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = y a ∧ ∃ D', valuation_relation_condition O y' D' ∧ ¬ S.IndependentTriple C D'}.Finite :=
    (S.exists_finite_field_parameters l (y a)).subset (fun y' h => ⟨h.1, h.2.1⟩)
  by_contra hno
  push Not at hno
  have hsub : {y' | ∃ σ : Ω ≃ₐ[adjoin (S.exists_bounded_conjugate_fields (y a)) (L : Set Ω)] Ω, y' = σ ∘ y (a + l)} ⊆
      {y' | S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = y a ∧ ∃ D', valuation_relation_condition O y' D' ∧ ¬ S.IndependentTriple C D'} := by
    rintro y' ⟨σ, rfl⟩
    obtain ⟨τ, hτ⟩ := exists_base_algebra_equiv σ
      (fun c => ⟨algebraMap (S.exists_bounded_conjugate_fields (y a)) (adjoin (S.exists_bounded_conjugate_fields (y a)) (L : Set Ω))
        (algebraMap k (S.exists_bounded_conjugate_fields (y a)) c), rfl⟩)
    have h_loc_24996 : ⇑τ ∘ y (a + l) = ⇑σ ∘ y (a + l) := funext fun i => hτ _
    have h_mem_305 : ∀ x ∈ adjoin (S.exists_bounded_conjugate_fields (y a)) (L : Set Ω), σ x = x :=
      fun x hx => σ.commutes ⟨x, hx⟩
    have hL : ∀ x ∈ L, τ x = x := fun x hx => by
      rw [hτ]; exact h_mem_305 x (subset_adjoin _ _ (Finset.mem_coe.2 hx))
    have ha : ∀ i, τ (y a i) = y a i := fun i => by
      rw [hτ]
      exact h_mem_305 _ ((adjoin (S.exists_bounded_conjugate_fields (y a)) (L : Set Ω)).algebraMap_mem
        ⟨y a i, subset_adjoin k _ ⟨i, rfl⟩⟩)
    have hon : S.power_series_evaluation_condition (⇑τ ∘ y (a + l)) := by
      unfold power_series_evaluation_condition
      rw [S.vanishing_ideal_comp_equiv τ]
      exact (hy.1 _).ge
    have hap : S.cont_diff_at_complex_linear_apply^[l] (⇑τ ∘ y (a + l)) = y a := by
      rw [← S.embedding_comp_iterate τ, h_loc_20638]
      exact funext ha
    have hmem : ∀ i, (⇑τ ∘ y (a + l)) i ∈ O :=
      S.coordinates_mem_of_iterate_mem O hc.1 l hon (by rw [hap]; exact hc.2.1)
    obtain ⟨D', hD'⟩ := S.exists_center_of_coordinates_mem O hc.1 hmem
    rw [Set.mem_ofPred_eq, ← h_loc_24996]
    exact ⟨hon, hap, D', hD', hno τ D' hL ha hD'⟩
  have h1 := hl₀ l hll
  have h2 := Set.ncard_le_ncard hsub h_loc_6095
  have h3 : S.d ^ (l * S.n) ≤ {y' | ∃ τ : Ω ≃ₐ[S.exists_bounded_conjugate_fields (y a)] Ω, y' = τ ∘ y (a + l)}.ncard := by
    rw [← S.ncard_iterate_fiber hS l (hy.1 a)]
    exact Set.ncard_le_ncard hlo_133 h_exists_55
  rw [h_loc_8037] at h3
  rw [hrel, ← h_loc_15242] at h_loc_24907
  have h4 := Nat.mul_le_mul_left N h2
  exact absurd (lt_of_le_of_lt (h3.trans (h_loc_24907.trans h4)) h1) (lt_irrefl _)
omit hS in
theorem comap_valuation_le_iff_5 {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L)
    (x y : K) :
    (O.comap f).valuation x ≤ (O.comap f).valuation y ↔ O.valuation (f x) ≤ O.valuation (f y) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨f a, ValuationSubring.mem_comap.1 a.2⟩, by simp⟩
  · rintro ⟨a, ha⟩
    by_cases hy : y = 0
    · subst hy
      refine ⟨0, ?_⟩
      have : f x = 0 := by simpa using ha.symm
      simp [(map_eq_zero f).1 this]
    · have hfy : f y ≠ 0 := (map_ne_zero f).2 hy
      refine ⟨⟨x / y, ValuationSubring.mem_comap.2 ?_⟩, ?_⟩
      · rw [map_div₀, ← ha, mul_div_assoc, div_self hfy, mul_one]
        exact a.2
      · simp [div_mul_cancel₀ _ hy]

omit hS in
theorem valuation_comap_lt_one_iff_map_lt_one_1 {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L)
    (x : K) : (O.comap f).valuation x < 1 ↔ O.valuation (f x) < 1 := by
  have h := comap_valuation_le_iff_5 O f 1 x
  simp only [map_one] at h
  rw [← not_le, ← not_le, h]

omit hS in
theorem valuation_comap_eq_iff_map_eq {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L)
    (x y : K) :
    (O.comap f).valuation x = (O.comap f).valuation y ↔ O.valuation (f x) = O.valuation (f y) := by
  rw [le_antisymm_iff, le_antisymm_iff, comap_valuation_le_iff_5, comap_valuation_le_iff_5]

omit hS in
theorem aeval_mem_of_coordinates_mem {ι : Type} (O : ValuationSubring Ω) (hO : Over k O) {z : ι → Ω}
    (hz : ∀ i, z i ∈ O) (P : MvPolynomial ι k) : aeval z P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hz i)

omit hS in
theorem push_of_center {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : valuation_relation_condition O y D) :
    valuation_relation_condition O (S.cont_diff_at_complex_linear_apply y) (S.push D) := by
  refine ⟨h.1, fun i => aeval_mem_of_coordinates_mem O h.1 h.2.1 _, fun P => ?_⟩
  rw [BigradedVariableIdeal.push, Ideal.mem_comap, h.2.2]
  simp only [MvPolynomial.aeval_bind₁]
  rfl

omit hS in
theorem valuation_relation_iterate {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : valuation_relation_condition O y D)
    (j : ℕ) : valuation_relation_condition O (S.cont_diff_at_complex_linear_apply^[j] y) (S.push^[j] D) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact S.push_of_center ih

omit hS in
theorem valuation_relation_unique {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D D' : Ideal (MvPolynomial ι k)} (h : valuation_relation_condition O y D) (h' : valuation_relation_condition O y D') : D = D' :=
  Ideal.ext fun P => (h.2.2 P).trans (h'.2.2 P).symm

omit hS in
theorem valuation_relation_is_prime {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D : Ideal (MvPolynomial ι k)} (h : valuation_relation_condition O y D) : D.IsPrime := by
  refine ⟨fun htop => ?_, fun {P Q} hPQ => ?_⟩
  · have h1 : (1 : MvPolynomial ι k) ∈ D := by rw [htop]; trivial
    have := (h.2.2 1).1 h1
    simp at this
  · rw [h.2.2, map_mul, map_mul] at hPQ
    rw [h.2.2, h.2.2]
    have hP := (O.valuation_le_one_iff _).2 (aeval_mem_of_coordinates_mem O h.1 h.2.1 P)
    have hQ := (O.valuation_le_one_iff _).2 (aeval_mem_of_coordinates_mem O h.1 h.2.1 Q)
    by_contra hc
    push Not at hc
    have h1 : O.valuation (aeval y P) = 1 := le_antisymm hP hc.1
    have h2 : O.valuation (aeval y Q) = 1 := le_antisymm hQ hc.2
    rw [h1, h2, one_mul] at hPQ
    exact lt_irrefl _ hPQ

omit hS in
theorem exists_valuation_relation {ι : Type} (O : ValuationSubring Ω) (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) : ∃ D : Ideal (MvPolynomial ι k), valuation_relation_condition O y D := by
  let D : Ideal (MvPolynomial ι k) :=
    { carrier := {P | O.valuation (aeval y P) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *
        exact Valuation.map_add_lt _ ha hb
      zero_mem' := by simp
      smul_mem' := fun c P hP => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at *
        calc _ ≤ O.valuation (aeval y P) :=
              mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (aeval_mem_of_coordinates_mem O hO hy c))
          _ < 1 := hP }
  exact ⟨D, hO, hy, fun P => Iff.rfl⟩

omit hS in
theorem iterate_sequence_shift {y : ℤ → S.ι → Ω} (h : S.valuation_sequence_condition y) (c : ℤ) (j : ℕ) :
    S.cont_diff_at_complex_linear_apply^[j] (y (c + j)) = y c := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    rw [Function.iterate_succ_apply, ← add_assoc, h.2, ih]

omit hS in
theorem iterate_valuation_sequence_1 {y : ℤ → S.ι → Ω} (h : S.valuation_sequence_condition y) {c b : ℤ} (hcb : c ≤ b) :
    S.cont_diff_at_complex_linear_apply^[(b - c).toNat] (y b) = y c := by
  have := S.iterate_sequence_shift h c (b - c).toNat
  have e : c + ((b - c).toNat : ℤ) = b := by omega
  rwa [e] at this

omit hS in
theorem coordinate_mem_of_image_mem {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω} (h : S.power_series_evaluation_condition y)
    (hy : ∀ i, S.cont_diff_at_complex_linear_apply y i ∈ O) (i : S.ι) : y i ∈ O := by
  refine (ValuedFieldExtensions_6.D.is_integral_iff_polynomial_expansion _ (y i)).1 (S.coordinate_algebraic_over_generated_algebra h i) O ?_
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hy j
  | algebraMap r => exact hO r
  | add x z _ _ hx hz => exact add_mem hx hz
  | mul x z _ _ hx hz => exact mul_mem hx hz

omit hS in
theorem sequence_coordinate_mem_forward {O : ValuationSubring Ω} (hO : Over k O) {y : ℤ → S.ι → Ω} (h : S.valuation_sequence_condition y)
    (c : ℤ) (hc : ∀ i, y c i ∈ O) (j : ℕ) (i : S.ι) : y (c + j) i ∈ O := by
  induction j generalizing i with
  | zero => simpa using hc i
  | succ j ih =>
    have e : c + ((j + 1 : ℕ) : ℤ) = c + j + 1 := by push_cast; ring
    rw [e]
    refine S.coordinate_mem_of_image_mem hO (h.1 _).ge ?_ i
    rw [h.2]
    exact ih

omit hS in
theorem iterate_push_prime_over_ideal {D : Ideal S.R} (hD : D.IsPrime) (hI : S.I ≤ D) (j : ℕ) :
    (S.push^[j] D).IsPrime ∧ S.I ≤ S.push^[j] D := by
  induction j with
  | zero => exact ⟨hD, hI⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have := ih.1
    exact ⟨show (Ideal.comap (bind₁ S.F) (S.push^[j] D)).IsPrime from Ideal.IsPrime.comap _,
      fun P hP => show P ∈ Ideal.comap (bind₁ S.F) (S.push^[j] D) from
        Ideal.mem_comap.2 (ih.2 (S.maps P hP))⟩

omit hS in
theorem interpolant_iterate_push_iff {D : Ideal S.R} (hD : D.IsPrime) (hI : S.I ≤ D) (j : ℕ) :
    S.is_metric_interpolant (S.push^[j] D) ↔ S.is_metric_interpolant D := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', S.push_preserves_metric_interpolation (S.iterate_push_prime_over_ideal hD hI j).1
      (S.iterate_push_prime_over_ideal hD hI j).2, ih]

theorem embedded_iterate_push_iff_1 {D : Ideal S.R} (hD : S.is_metric_interpolant D) (j : ℕ) : S.embedded_point_condition (S.push^[j] D) ↔ S.embedded_point_condition D := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', S.embedded_point_push_iff hS ((S.interpolant_iterate_push_iff hD.1 hD.2.1 j).2 hD), ih]

omit hS in
theorem independent_triple_of_iterate_1 {C : Set (Ideal S.R)} {D₁ D₂ : Ideal S.R} (h : S.IndependentTriple C D₁) (j : ℕ)
    (he : S.push^[j] D₂ = D₁) : S.IndependentTriple C D₂ := by
  intro m c hc hm
  apply h (j + m) c hc
  rw [Function.iterate_add_apply, hm, he]

omit hS in
theorem image_coordinate_field_le {y : S.ι → Ω} : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y) ≤ S.exists_bounded_conjugate_fields y := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i, rfl⟩
  refine IntermediateField.algebra_adjoin_le_adjoin k (Set.range y) ?_
  rw [← MvPolynomial.aeval_range]
  exact AlgHom.mem_range_self _ _

omit hS in
theorem iterate_field_le_source {y : S.ι → Ω} (j : ℕ) : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[j] y) ≤ S.exists_bounded_conjugate_fields y := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [Function.iterate_succ_apply']; exact S.image_coordinate_field_le.trans ih

omit hS in
theorem fixes_adjoin_range {ι : Type} {z : ι → Ω} (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ i, τ (z i) = z i) :
    ∀ x ∈ IntermediateField.adjoin k (Set.range z), τ x = x := by
  intro x hx
  have := IntermediateField.adjoin_algHom_ext k (s := Set.range z)
    (φ₁ := (τ : Ω →ₐ[k] Ω).comp (IntermediateField.val _)) (φ₂ := IntermediateField.val _)
    (by rintro _ ⟨i, rfl⟩; simp [hτ])
  simpa using DFunLike.congr_fun this ⟨x, hx⟩

omit hS in
theorem valuation_relation_comap_iff_1 {ι : Type} (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (z : ι → Ω)
    (D : Ideal (MvPolynomial ι k)) : valuation_relation_condition (O.comap (τ : Ω →+* Ω)) z D ↔ valuation_relation_condition O (τ ∘ z) D := by
  have e : ∀ P : MvPolynomial ι k, (τ : Ω →+* Ω) (aeval z P) = aeval (τ ∘ z) P := fun P => by
    rw [RingHom.coe_coe, Function.comp_def]
    exact DFunLike.congr_fun (MvPolynomial.comp_aeval (f := z) (τ : Ω →ₐ[k] Ω)) P
  unfold valuation_relation_condition Over
  simp only [ValuationSubring.mem_comap, valuation_comap_lt_one_iff_map_lt_one_1, e]
  simp

omit hS in
theorem exists_place_of_comap_1 {O : ValuationSubring Ω} (hO : Over k O) {z : S.ι → Ω} (hz : S.GeneralPosition_1 z)
    {D : Ideal S.R} (hD : S.is_metric_interpolant D) (hc : valuation_relation_condition O z D) :
    ∃ v : Place_1 k (S.exists_bounded_conjugate_fields z), O.comap (algebraMap (S.exists_bounded_conjugate_fields z) Ω) = place_valuation_subring v := by
  let t : S.ι → S.exists_bounded_conjugate_fields z := fun i => ⟨z i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have htop : IntermediateField.adjoin k (Set.range t) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    have hx : (x : Ω) ∈ (IntermediateField.adjoin k (Set.range t)).map (S.exists_bounded_conjugate_fields z).val := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      exact x.2
    obtain ⟨w, hw, hwx⟩ := hx
    have : w = x := Subtype.ext hwx
    exact this ▸ hw
  have : FiniteDimensional (IntermediateField.adjoin k (Set.range t)) (S.exists_bounded_conjugate_fields z) := by
    refine ⟨⟨{1}, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k (Set.range t) := htop ▸ IntermediateField.mem_top
    have : x = (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range t)) • (1 : S.exists_bounded_conjugate_fields z) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hct : valuation_relation_condition (O.comap (algebraMap (S.exists_bounded_conjugate_fields z) Ω)) t D := by
    refine ⟨fun r => ?_, fun i => ?_, fun P => ?_⟩
    · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hO r
    · rw [ValuationSubring.mem_comap]; exact hc.2.1 i
    · rw [valuation_comap_lt_one_iff_map_lt_one_1, hc.2.2]
      have : algebraMap (S.exists_bounded_conjugate_fields z) Ω (aeval t P) = aeval z P :=
        DFunLike.congr_fun (MvPolynomial.comp_aeval (f := t) (S.exists_bounded_conjugate_fields z).val) P
      rw [this]
  have trace_bound_of_entry_bounds : Algebra.trdeg k (S.R ⧸ D) + 1 = Algebra.trdeg k (S.exists_bounded_conjugate_fields z) :=
    hD.2.2.trans ((S.general_position_iff hz.ge).1 hz).symm
  obtain ⟨v, wed_100, -⟩ := ValuedFieldExtensions_6.exists_place_of_valuation_subring_1 t _ D hct trace_bound_of_entry_bounds
  exact ⟨v, wed_100.symm⟩

theorem BlockNormalForm.valuation_relation_of_independent_triple [IsAlgClosed Ω] {y y' : ℤ → S.ι → Ω} (h : S.BlockNormalForm y y') (b : ℤ) (O : ValuationSubring Ω) {D}
    (hD : S.is_metric_interpolant D) (hc : valuation_relation_condition O (y b) D) (hf : S.IndependentTriple (S.push '' {c | S.is_metric_interpolant c ∧ S.SeparatedCriticalValues c}) D) :
    valuation_set_relation_1 O (S.exists_bounded_conjugate_fields (y b) ⊔ S.exists_bounded_conjugate_fields (y' b) : IntermediateField k Ω) (S.exists_bounded_conjugate_fields (y b)) := by
  classical
  obtain ⟨a, ha⟩ := h.meet
  obtain ⟨C₀, hC₀, hex⟩ := h.exact
  have h_loc_4856 : (S.push '' {c | S.is_metric_interpolant c ∧ S.SeparatedCriticalValues c}).Finite := (S.finite_separated_interpolants hS).image _
  have hC₁ : (C₀ ∪ S.push '' {c | S.is_metric_interpolant c ∧ S.SeparatedCriticalValues c}).Finite := hC₀.union h_loc_4856
  have hO : Over k O := hc.1
  have he : ¬ S.embedded_point_condition D := S.not_embedded_of_critical_image_condition hS hD hf
  have hcb : min a b ≤ b := min_le_right _ _
  have hca : min a b ≤ a := min_le_left _ _
  have hyc : y (min a b) = y' (min a b) := by
    rw [← S.iterate_valuation_sequence_1 h.valuation_condition_at hca, ← S.iterate_valuation_sequence_1 h.target_condition hca, ha]
  have uniform_points_of_field_descent : S.cont_diff_at_complex_linear_apply^[(b - min a b).toNat] (y b) = y (min a b) := S.iterate_valuation_sequence_1 h.valuation_condition_at hcb
  have h_loc_877 : S.cont_diff_at_complex_linear_apply^[(b - min a b).toNat] (y' b) = y (min a b) := by
    rw [hyc]; exact S.iterate_valuation_sequence_1 h.target_condition hcb
  have hcc : valuation_relation_condition O (y (min a b)) (S.push^[(b - min a b).toNat] D) := by
    have := S.valuation_relation_iterate hc (b - min a b).toNat
    rwa [uniform_points_of_field_descent] at this
  have h_mem_1167 : ∀ i, y' b i ∈ O := by
    intro i
    have := S.sequence_coordinate_mem_forward hO h.target_condition (min a b) (hyc ▸ hcc.2.1) (b - min a b).toNat i
    have e : min a b + ((b - min a b).toNat : ℤ) = b := by omega
    rwa [e] at this
  obtain ⟨D₂, h_loc_679⟩ := exists_valuation_relation O hO h_mem_1167
  have h_loc_9312 := valuation_relation_is_prime h_loc_679
  have h_loc_12262 : S.push^[(b - min a b).toNat] D₂ = S.push^[(b - min a b).toNat] D := by
    have := S.valuation_relation_iterate h_loc_679 (b - min a b).toNat
    rw [h_loc_877] at this
    exact valuation_relation_unique this hcc
  have h_le_4161 : S.I ≤ D₂ := fun P hP => (h_loc_679.2.2 P).2 (by
    have : aeval (y' b) P = 0 := RingHom.mem_ker.1 ((h.target_condition.1 b).ge hP)
    simp [this])
  have h_loc_3794 : S.is_metric_interpolant D₂ := (S.interpolant_iterate_push_iff h_loc_9312 h_le_4161 _).1
    (h_loc_12262 ▸ (S.interpolant_iterate_push_iff hD.1 hD.2.1 _).2 hD)
  have he₂ : ¬ S.embedded_point_condition D₂ := by
    intro hx
    apply he
    rw [← S.embedded_iterate_push_iff_1 hS hD (b - min a b).toNat, ← h_loc_12262, S.embedded_iterate_push_iff_1 hS h_loc_3794]
    exact hx
  obtain ⟨b₁, hb₁⟩ := S.homogeneous_tangent_relation hS h.valuation_condition_at b O hD hc he (Finset.univ.image (y' b)) _ hC₁
  obtain ⟨τ₁, D₁, h_arg_13793, h_arg_11788, h_arg_7676, h_arg_7161⟩ := hb₁ (max b₁ b) (le_max_left _ _)
  have h_loc_1439 : ∀ i, τ₁ (y' b i) = y' b i := fun i =>
    h_arg_13793 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have h_loc_7627 : valuation_relation_condition (O.comap (τ₁ : Ω →+* Ω)) (y b) D := by
    rw [valuation_relation_comap_iff_1, show (τ₁ ∘ y b) = y b from funext h_arg_11788]; exact hc
  have h_loc_14858 : valuation_relation_condition (O.comap (τ₁ : Ω →+* Ω)) (y' b) D₂ := by
    rw [valuation_relation_comap_iff_1, show (τ₁ ∘ y' b) = y' b from funext h_loc_1439]; exact h_loc_679
  have h_loc_20851 : valuation_relation_condition (O.comap (τ₁ : Ω →+* Ω)) (y (max b₁ b)) D₁ := (valuation_relation_comap_iff_1 _ _ _ _).2 h_arg_7676
  obtain ⟨b₂, hb₂⟩ := S.homogeneous_tangent_relation hS h.target_condition b (O.comap (τ₁ : Ω →+* Ω)) h_loc_3794 h_loc_14858 he₂
    (Finset.univ.image (y (max b₁ b)) ∪ Finset.univ.image (y b)) _ hC₁
  obtain ⟨τ₂, D₃, h_arg_13577, h_arg_5555, h_arg_13735, h_arg_1457⟩ := hb₂ (max b₂ (max b₁ b)) (le_max_left _ _)
  have h_loc_19266 : ∀ i, τ₂ (y (max b₁ b) i) = y (max b₁ b) i := fun i =>
    h_arg_13577 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have h_loc_18661 : ∀ i, τ₂ (y b i) = y b i := fun i =>
    h_arg_13577 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have h_loc_4111 : valuation_relation_condition ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (y' (max b₂ (max b₁ b))) D₃ :=
    (valuation_relation_comap_iff_1 _ _ _ _).2 h_arg_13735
  have h_loc_15208 : valuation_relation_condition ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (y (max b₁ b)) D₁ := by
    rw [valuation_relation_comap_iff_1, show (τ₂ ∘ y (max b₁ b)) = y (max b₁ b) from funext h_loc_19266]; exact h_loc_20851
  have h_loc_2013 : valuation_relation_condition ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (y b) D := by
    rw [valuation_relation_comap_iff_1, show (τ₂ ∘ y b) = y b from funext h_loc_18661]; exact h_loc_7627
  have hle₁ : max b₁ b ≤ max b₂ (max b₁ b) := le_max_right _ _
  have hle : b ≤ max b₂ (max b₁ b) := (le_max_right _ _).trans hle₁
  have hmem : ∀ i, y (max b₂ (max b₁ b)) i ∈ (O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω) := by
    intro i
    have := S.sequence_coordinate_mem_forward h_loc_2013.1 h.valuation_condition_at (max b₁ b) h_loc_15208.2.1
      (max b₂ (max b₁ b) - max b₁ b).toNat i
    have e : max b₁ b + ((max b₂ (max b₁ b) - max b₁ b).toNat : ℤ) = max b₂ (max b₁ b) := by omega
    rwa [e] at this
  obtain ⟨D₄, h_arg_3139⟩ := exists_valuation_relation _ h_loc_2013.1 hmem
  have h_loc_5574 : S.push^[(max b₂ (max b₁ b) - max b₁ b).toNat] D₄ = D₁ := by
    have := S.valuation_relation_iterate h_arg_3139 (max b₂ (max b₁ b) - max b₁ b).toNat
    rw [S.iterate_valuation_sequence_1 h.valuation_condition_at hle₁] at this
    exact valuation_relation_unique this h_loc_15208
  have h_loc_16564 : S.push^[(max b₂ (max b₁ b) - b).toNat] D₄ = D := by
    have := S.valuation_relation_iterate h_arg_3139 (max b₂ (max b₁ b) - b).toNat
    rw [S.iterate_valuation_sequence_1 h.valuation_condition_at hle] at this
    exact valuation_relation_unique this h_loc_2013
  have h_le_2438 : S.I ≤ D₄ := fun P hP => (h_arg_3139.2.2 P).2 (by
    have : aeval (y (max b₂ (max b₁ b))) P = 0 := RingHom.mem_ker.1 ((h.valuation_condition_at.1 _).ge hP)
    simp [this])
  have h_loc_2563 : S.is_metric_interpolant D₄ :=
    (S.interpolant_iterate_push_iff (valuation_relation_is_prime h_arg_3139) h_le_2438 _).1 (h_loc_16564 ▸ hD)
  have h_loc_7553 := S.independent_triple_of_iterate_1 h_arg_7161 _ h_loc_5574
  have hx := (hex (max b₂ (max b₁ b)) _ D₄ D₃ h_loc_2563 h_arg_3139 h_loc_4111
    (fun j c hc => h_loc_7553 j c (Set.mem_union_left _ hc))
    (fun j c hc => h_arg_1457 j c (Set.mem_union_left _ hc))).1
  have wed_100 := S.valuation_relation_of_critical_avoidance hS (l := (max b₂ (max b₁ b) - b).toNat) (h.valuation_condition_at.1 _) hD
    (by rw [S.iterate_valuation_sequence_1 h.valuation_condition_at hle]; exact h_loc_2013) hf
  rw [S.iterate_valuation_sequence_1 h.valuation_condition_at hle] at wed_100
  have hB₂ : valuation_set_relation_1 ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (S.exists_bounded_conjugate_fields (y' b))
      (S.exists_bounded_conjugate_fields (y b)) := by
    intro x hx'
    have hx'' : x ∈ S.exists_bounded_conjugate_fields (y' (max b₂ (max b₁ b))) := by
      have := S.iterate_field_le_source (y := y' (max b₂ (max b₁ b))) (max b₂ (max b₁ b) - b).toNat
      rw [S.iterate_valuation_sequence_1 h.target_condition hle] at this
      exact this hx'
    obtain ⟨x₁, hx₁, e₁⟩ := hx x hx''
    obtain ⟨x₂, hx₂, e₂⟩ := wed_100 x₁ hx₁
    exact ⟨x₂, hx₂, e₁.trans e₂⟩
  have hB : valuation_set_relation_1 O (S.exists_bounded_conjugate_fields (y' b)) (S.exists_bounded_conjugate_fields (y b)) := by
    intro x hx'
    obtain ⟨x₂, hx₂, e⟩ := hB₂ x hx'
    refine ⟨x₂, hx₂, ?_⟩
    rw [valuation_comap_eq_iff_map_eq, valuation_comap_eq_iff_map_eq] at e
    have f1 := fixes_adjoin_range τ₂ h_arg_5555 x hx'
    have f2 := fixes_adjoin_range τ₂ h_loc_18661 x₂ hx₂
    have map_ring_bifiltration_exp_mul_exp := fixes_adjoin_range τ₁ h_loc_1439 x hx'
    have lie_bracket_matrix_intertwine := fixes_adjoin_range τ₁ h_arg_11788 x₂ hx₂
    simp only [RingHom.coe_coe] at e
    rwa [f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine] at e
  obtain ⟨M, hM, hG, hp, hw⟩ := S.exists_galois_extension_of_solution hS (b - min a b).toNat (z := y (min a b)) (h.valuation_condition_at.1 _).ge
  have h₁ : S.exists_bounded_conjugate_fields (y (min a b)) ≤ S.exists_bounded_conjugate_fields (y b) := by
    have := S.iterate_field_le_source (y := y b) (b - min a b).toNat
    rwa [uniform_points_of_field_descent] at this
  have h₂ : S.exists_bounded_conjugate_fields (y (min a b)) ≤ S.exists_bounded_conjugate_fields (y' b) := by
    have := S.iterate_field_le_source (y := y' b) (b - min a b).toNat
    rwa [h_loc_877] at this
  have h₁' : S.exists_bounded_conjugate_fields (y b) ≤ M := hw _ (h.valuation_condition_at.1 b).ge uniform_points_of_field_descent
  have h₂' : S.exists_bounded_conjugate_fields (y' b) ≤ M := hw _ (h.target_condition.1 b).ge h_loc_877
  obtain ⟨v, wed_100⟩ : ∃ v : Place_1 k (S.exists_bounded_conjugate_fields (y (min a b))),
      O.comap (algebraMap (S.exists_bounded_conjugate_fields (y (min a b))) Ω) = place_valuation_subring v :=
    exists_place_of_comap_1 S hO (h.valuation_condition_at.1 _) ((S.interpolant_iterate_push_iff hD.1 hD.2.1 _).2 hD) hcc
  have := hG
  exact galois_intermediate_degree_comparison O hO (S.exists_bounded_conjugate_fields (y (min a b))) (S.exists_bounded_conjugate_fields (y b)) (S.exists_bounded_conjugate_fields (y' b)) M h₁ h₂ h₁' h₂' hp v wed_100 hB
omit hS in
theorem aeval_mem_valuation_subring_7 {ι : Type} {z : ι → Ω} {O : ValuationSubring Ω} (hO : Over k O)
    (hz : ∀ i, z i ∈ O) (P : MvPolynomial ι k) : aeval z P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact hO c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz i)

omit hS in
theorem eq_of_common_center {ι : Type} {z : ι → Ω} {O : ValuationSubring Ω}
    {E E' : Ideal (MvPolynomial ι k)} (h : valuation_relation_condition O z E) (h' : valuation_relation_condition O z E') : E = E' :=
  Ideal.ext fun P => (h.2.2 P).trans (h'.2.2 P).symm

omit hS in
theorem center_map_push {z : S.ι → Ω} {O : ValuationSubring Ω} {E : Ideal S.R} (h : valuation_relation_condition O z E) :
    valuation_relation_condition O (S.cont_diff_at_complex_linear_apply z) (S.push E) := by
  refine ⟨h.1, fun i => aeval_mem_valuation_subring_7 h.1 h.2.1 (S.F i), fun P => ?_⟩
  show P ∈ E.comap (bind₁ S.F) ↔ _
  rw [Ideal.mem_comap, h.2.2, MvPolynomial.aeval_bind₁]
  rfl

omit hS in
theorem general_center_prime_over_ideal {z : S.ι → Ω} {O : ValuationSubring Ω} {E : Ideal S.R} (hz : S.GeneralPosition_1 z)
    (h : valuation_relation_condition O z E) : E.IsPrime ∧ S.I ≤ E := by
  have hz' : eval_eq_zero_of_mapped_theta_vanishing k z = S.I := hz
  refine ⟨⟨fun hE => ?_, fun {P Q} hPQ => ?_⟩, fun P hP => ?_⟩
  · have h1 : (1 : S.R) ∈ E := by rw [hE]; exact Submodule.mem_top
    have := (h.2.2 1).1 h1
    simp at this
  · rw [h.2.2, map_mul, map_mul] at hPQ
    rw [h.2.2, h.2.2]
    have hP := (O.valuation_le_one_iff _).2 (aeval_mem_valuation_subring_7 h.1 h.2.1 P)
    have hQ := (O.valuation_le_one_iff _).2 (aeval_mem_valuation_subring_7 h.1 h.2.1 Q)
    by_contra hn
    push_neg at hn
    rw [le_antisymm hP hn.1, le_antisymm hQ hn.2, one_mul] at hPQ
    exact lt_irrefl _ hPQ
  · have hP' : P ∈ eval_eq_zero_of_mapped_theta_vanishing k z := by rw [hz']; exact hP
    have h0 : aeval z P = 0 := RingHom.mem_ker.1 hP'
    rw [h.2.2, h0, map_zero]
    exact zero_lt_one

omit hS in
theorem iterate_sequence_eq_shift {y : ℤ → S.ι → Ω} (hy : S.valuation_sequence_condition y) (j : ℕ) (b : ℤ) :
    S.cont_diff_at_complex_linear_apply^[j] (y b) = y (b - j) := by
  induction j generalizing b with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    have := hy.2 (b - ((j + 1 : ℕ) : ℤ))
    rwa [show b - ((j + 1 : ℕ) : ℤ) + 1 = b - j by push_cast; ring] at this

omit hS in
theorem sequence_eq_of_le {y y' : ℤ → S.ι → Ω} (hy : S.valuation_sequence_condition y) (hy' : S.valuation_sequence_condition y') {a : ℤ}
    (ha : y a = y' a) {c : ℤ} (hc : c ≤ a) : y c = y' c := by
  have h1 := S.iterate_sequence_eq_shift hy (a - c).toNat a
  have h2 := S.iterate_sequence_eq_shift hy' (a - c).toNat a
  have e : a - ((a - c).toNat : ℤ) = c := by omega
  rw [ha, h2, e] at h1
  exact h1.symm

omit hS in
theorem valuation_relation_shift_push {y : ℤ → S.ι → Ω} (hy : S.valuation_sequence_condition y) {O : ValuationSubring Ω} (j : ℕ) :
    ∀ (b : ℤ) (E : Ideal S.R), valuation_relation_condition O (y b) E →
      valuation_relation_condition O (y (b - j)) (S.push^[j] E) ∧ (S.is_metric_interpolant (S.push^[j] E) ↔ S.is_metric_interpolant E) := by
  induction j with
  | zero => intro b E h; simpa using h
  | succ j ih =>
    intro b E h
    have hb : S.cont_diff_at_complex_linear_apply (y b) = y (b - 1) := by
      have := hy.2 (b - 1)
      rwa [sub_add_cancel] at this
    have h1 : valuation_relation_condition O (y (b - 1)) (S.push E) := by rw [← hb]; exact S.center_map_push h
    obtain ⟨h2, h3⟩ := ih (b - 1) (S.push E) h1
    have hp := S.general_center_prime_over_ideal (hy.1 b) h
    rw [Function.iterate_succ_apply]
    refine ⟨?_, h3.trans (S.push_preserves_metric_interpolation hp.1 hp.2)⟩
    rwa [show b - ((j + 1 : ℕ) : ℤ) = b - 1 - j by push_cast; ring]

theorem BlockNormalForm.symm {y y' : ℤ → S.ι → Ω} (h : S.BlockNormalForm y y') : S.BlockNormalForm y' y := by
  obtain ⟨a, ha⟩ := h.meet
  obtain ⟨C, hC, hx⟩ := h.exact
  refine ⟨h.target_condition, h.valuation_condition_at, ⟨a, ha.symm⟩, ⟨C, hC, ?_⟩⟩
  intro b O D D' hD hc hc' hf hf'
  have hD' : S.is_metric_interpolant D' := by
    obtain ⟨c1, d1⟩ := S.valuation_relation_shift_push h.target_condition (b - a).toNat b D hc
    obtain ⟨c2, d2⟩ := S.valuation_relation_shift_push h.valuation_condition_at (b - a).toNat b D' hc'
    have he : y (b - ((b - a).toNat : ℤ)) = y' (b - ((b - a).toNat : ℤ)) :=
      S.sequence_eq_of_le h.valuation_condition_at h.target_condition ha (by omega)
    rw [he] at c2
    rw [← d2, eq_of_common_center c2 c1, d1]
    exact hD
  exact (hx b O D' D hD' hc' hc hf' hf).symm
omit [IsAlgClosed k] hS in
theorem aeval_mem_of_over {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

omit [IsAlgClosed k] hS in
theorem exists_reduction_ideal {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) : ∃ D : Ideal (MvPolynomial ι k), valuation_relation_condition O y D := by
  refine ⟨{ carrier := {P | O.valuation (aeval y P) < 1}
            add_mem' := fun {a b} ha hb => ?_
            zero_mem' := by simp
            smul_mem' := fun c P hP => ?_ }, hO, hy, fun P => Iff.rfl⟩
  · change O.valuation (aeval y a) < 1 at ha
    change O.valuation (aeval y b) < 1 at hb
    show O.valuation (aeval y (a + b)) < 1
    rw [map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)
  · change O.valuation (aeval y P) < 1 at hP
    show O.valuation (aeval y (c • P)) < 1
    rw [smul_eq_mul, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2
      (aeval_mem_of_over hO hy c))) hP

omit [IsAlgClosed k] hS in
theorem prime_of_valuation_relation {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D : Ideal (MvPolynomial ι k)} (h : valuation_relation_condition O y D) : D.IsPrime := by
  obtain ⟨hO, hy, hD⟩ := h
  have hle : ∀ P, O.valuation (aeval y P) ≤ 1 := fun P =>
    (O.valuation_le_one_iff _).2 (aeval_mem_of_over hO hy P)
  refine ⟨fun htop => ?_, fun {P Q} hPQ => ?_⟩
  · have h1 : (1 : MvPolynomial ι k) ∈ D := by rw [htop]; exact Submodule.mem_top
    have := (hD 1).1 h1
    simp at this
  · rw [hD, hD]
    rw [hD, map_mul, map_mul] at hPQ
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    have h1 := le_antisymm (hle P) hc.1
    have h2 := le_antisymm (hle Q) hc.2
    rw [h1, h2, one_mul] at hPQ
    exact lt_irrefl _ hPQ

omit [IsAlgClosed k] hS in
theorem valuation_relation_unique_2 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D D' : Ideal (MvPolynomial ι k)} (h : valuation_relation_condition O y D) (h' : valuation_relation_condition O y D') : D = D' := by
  ext P
  rw [h.2.2, h'.2.2]

omit [IsAlgClosed k] hS in
theorem defining_ideal_le_center {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : valuation_relation_condition O y D)
    (hy : S.power_series_evaluation_condition y) : S.I ≤ D := by
  intro P hP
  have h0 : aeval y P = 0 := RingHom.mem_ker.1 (hy hP)
  rw [h.2.2, h0]
  simp

omit [IsAlgClosed k] hS in
theorem valuation_relation_iterate_push_1 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : valuation_relation_condition O y D)
    (l : ℕ) : valuation_relation_condition O (S.cont_diff_at_complex_linear_apply^[l] y) (S.push^[l] D) := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    obtain ⟨hO, hy, hD⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨hO, fun i => aeval_mem_of_over hO hy (S.F i), fun P => ?_⟩
    rw [BigradedVariableIdeal.push, Ideal.mem_comap, hD, aeval_bind₁]
    rfl

omit [IsAlgClosed k] hS in
theorem iterate_valuation_sequence {y : ℤ → S.ι → Ω} (hy : S.valuation_sequence_condition y) (c : ℤ) (j : ℕ) :
    S.cont_diff_at_complex_linear_apply^[j] (y (c + j)) = y c := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, show c + ((j + 1 : ℕ) : ℤ) = c + j + 1 by push_cast; ring,
      hy.2]
    exact ih

omit [IsAlgClosed k] hS in
theorem sequence_eq_of_le_1 {y y' : ℤ → S.ι → Ω} (hy : S.valuation_sequence_condition y) (hy' : S.valuation_sequence_condition y') {a : ℤ}
    (h : y a = y' a) {m : ℤ} (hm : m ≤ a) : y m = y' m := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, a = m + j := ⟨(a - m).toNat, by omega⟩
  rw [← iterate_valuation_sequence S hy m j, ← iterate_valuation_sequence S hy' m j, h]

omit [IsAlgClosed k] hS in
theorem iterate_coordinate_field_le_1 (y : S.ι → Ω) (l : ℕ) : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply^[l] y) ≤ S.exists_bounded_conjugate_fields y := by
  induction l generalizing y with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans (ih _) ?_
    rw [BigradedVariableIdeal.exists_bounded_conjugate_fields, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine IntermediateField.algebra_adjoin_le_adjoin k _ ?_
    rw [← MvPolynomial.aeval_range]
    exact (AlgHom.mem_range _).2 ⟨S.F i, rfl⟩

omit [IsAlgClosed k] hS in
theorem fixes_generated_field {τ : Ω ≃ₐ[k] Ω} {y : S.ι → Ω} (h : ∀ i, τ (y i) = y i) {x : Ω}
    (hx : x ∈ S.exists_bounded_conjugate_fields y) : τ x = x := by
  unfold BigradedVariableIdeal.exists_bounded_conjugate_fields at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | algebraMap c => exact τ.commutes c
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | inv a _ ha => rw [map_inv₀, ha]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb]

omit [IsAlgClosed k] hS in
theorem automorphism_comap_valuation_le_iff (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (x z : Ω) :
    (O.comap (τ : Ω →+* Ω)).valuation x ≤ (O.comap (τ : Ω →+* Ω)).valuation z ↔
      O.valuation (τ x) ≤ O.valuation (τ z) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨τ a, ValuationSubring.mem_comap.1 a.2⟩, by rw [← ha, map_mul]⟩
  · rintro ⟨a, ha⟩
    refine ⟨⟨τ.symm a, ValuationSubring.mem_comap.2 (by simp)⟩, τ.injective ?_⟩
    rw [map_mul, AlgEquiv.apply_symm_apply, ha]

omit [IsAlgClosed k] hS in
theorem comap_valuation_eq_iff_4 (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (x z : Ω) :
    (O.comap (τ : Ω →+* Ω)).valuation x = (O.comap (τ : Ω →+* Ω)).valuation z ↔
      O.valuation (τ x) = O.valuation (τ z) := by
  rw [le_antisymm_iff, le_antisymm_iff, automorphism_comap_valuation_le_iff, automorphism_comap_valuation_le_iff]

omit [IsAlgClosed k] hS in
theorem comap_valuation_lt_one_iff_1 (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (x : Ω) :
    (O.comap (τ : Ω →+* Ω)).valuation x < 1 ↔ O.valuation (τ x) < 1 := by
  have := automorphism_comap_valuation_le_iff O τ 1 x
  simp only [map_one] at this
  rw [← not_le, ← not_le, this]

omit [IsAlgClosed k] hS in
theorem valuation_relation_comap {ι : Type} {O : ValuationSubring Ω} {τ : Ω ≃ₐ[k] Ω} {z : ι → Ω}
    {E : Ideal (MvPolynomial ι k)} (h : valuation_relation_condition O (τ ∘ z) E) :
    valuation_relation_condition (O.comap (τ : Ω →+* Ω)) z E := by
  obtain ⟨hO, hz, hE⟩ := h
  have key : ∀ P : MvPolynomial ι k, aeval (τ ∘ z) P = τ (aeval z P) := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  refine ⟨fun c => ValuationSubring.mem_comap.2 ?_, fun i => ValuationSubring.mem_comap.2 ?_,
    fun P => ?_⟩
  · simpa using hO c
  · simpa using hz i
  · rw [hE, key, comap_valuation_lt_one_iff_1]

omit hS in
theorem sequence_mem_valuation_ring_forward {y : ℤ → S.ι → Ω} (hy : S.valuation_sequence_condition y) {O : ValuationSubring Ω} (hO : Over k O)
    {c : ℤ} (hc : ∀ i, y c i ∈ O) (j : ℕ) : ∀ i, y (c + j) i ∈ O := by
  induction j with
  | zero => simpa using hc
  | succ j ih =>
    intro i
    have hon : S.power_series_evaluation_condition (y (c + (j + 1 : ℕ))) := (hy.1 _).ge
    have happ : S.cont_diff_at_complex_linear_apply (y (c + (j + 1 : ℕ))) = y (c + j) := by
      rw [show c + ((j + 1 : ℕ) : ℤ) = c + j + 1 by push_cast; ring]
      exact hy.2 _
    have hint := S.coordinate_algebraic_over_generated_algebra hon i
    have hle : ∀ b ∈ Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply (y (c + (j + 1 : ℕ))))), b ∈ O := by
      intro b hb
      rw [← MvPolynomial.aeval_range] at hb
      obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hb
      exact aeval_mem_of_over hO (by rw [happ]; exact ih) P
    let φ : Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply (y (c + (j + 1 : ℕ))))) →+* O :=
      { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    have h2 := IsIntegral.map_of_comp_eq φ (RingHom.id Ω) (RingHom.ext fun _ => rfl) hint
    obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
    have hx' : (x : Ω) = y (c + ((j + 1 : ℕ) : ℤ)) i := hx
    rw [← hx']
    exact x.2

omit hS in
theorem interpolant_of_iterated_push {y : ℤ → S.ι → Ω} (hy : S.valuation_sequence_condition y) {O : ValuationSubring Ω} (c : ℤ) (j : ℕ)
    {E : Ideal S.R} (hE : valuation_relation_condition O (y (c + j)) E) (hD : S.is_metric_interpolant (S.push^[j] E)) : S.is_metric_interpolant E := by
  induction j generalizing E with
  | zero => simpa using hD
  | succ j ih =>
    have h1 : valuation_relation_condition O (y (c + j)) (S.push E) := by
      have := valuation_relation_iterate_push_1 S hE 1
      simp only [Function.iterate_one] at this
      rwa [show c + ((j + 1 : ℕ) : ℤ) = c + j + 1 by push_cast; ring, hy.2] at this
    rw [Function.iterate_succ_apply] at hD
    exact (S.push_preserves_metric_interpolation (prime_of_valuation_relation hE) (defining_ideal_le_center S hE (hy.1 _).ge)).1 (ih h1 hD)

omit [IsAlgClosed k] hS in
theorem independent_triple_of_iterate_push {C : Set (Ideal S.R)} {E : Ideal S.R} (l : ℕ) (h : S.IndependentTriple C (S.push^[l] E)) :
    S.IndependentTriple C E := by
  intro j c hc he
  apply h (l + j) c hc
  rw [Function.iterate_add_apply, he]

theorem iterate_nonembedded_interpolant {D : Ideal S.R} (hD : S.is_metric_interpolant D) (he : ¬ S.embedded_point_condition D) (j : ℕ) :
    S.is_metric_interpolant (S.push^[j] D) ∧ ¬ S.embedded_point_condition (S.push^[j] D) := by
  induction j with
  | zero => simpa using ⟨hD, he⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(S.push_preserves_metric_interpolation ih.1.1 ih.1.2.1).2 ih.1, ?_⟩
    rw [S.embedded_point_push_iff hS ih.1]
    exact ih.2

omit [IsAlgClosed k] hS in
theorem valuation_set_relation_trans {O : ValuationSubring Ω} {A B C : Set Ω} (h1 : valuation_set_relation_1 O A B)
    (h2 : valuation_set_relation_1 O B C) : valuation_set_relation_1 O A C := by
  intro x hx
  obtain ⟨b, hb, e⟩ := h1 x hx
  obtain ⟨c, hc, e'⟩ := h2 b hb
  exact ⟨c, hc, e.trans e'⟩

omit [IsAlgClosed k] hS in
theorem valuation_relation_of_fixed_sets {O : ValuationSubring Ω} {τ : Ω ≃ₐ[k] Ω} {A A' B B' : Set Ω} (hA : A ⊆ A')
    (h1 : valuation_set_relation_1 (O.comap (τ : Ω →+* Ω)) A' B') (h2 : valuation_set_relation_1 (O.comap (τ : Ω →+* Ω)) B' B)
    (hfA : ∀ x ∈ A, τ x = x) (hfB : ∀ x ∈ B, τ x = x) : valuation_set_relation_1 O A B := by
  intro x hx
  obtain ⟨c, hc, e⟩ := h1 x (hA hx)
  obtain ⟨c', hc', e'⟩ := h2 c hc
  refine ⟨c', hc', ?_⟩
  have := (comap_valuation_eq_iff_4 O τ x c').1 (e.trans e')
  rwa [hfA x hx, hfB c' hc'] at this

theorem BlockNormalForm.trans [IsAlgClosed Ω] {y y' y'' : ℤ → S.ι → Ω} (h : S.BlockNormalForm y y') (h' : S.BlockNormalForm y' y'') :
    S.BlockNormalForm y y'' := by
  classical
  obtain ⟨hy, hy', ⟨a, ha⟩, C, hC, hE⟩ := h
  obtain ⟨-, h_loc_10606, ⟨a', ha'⟩, C', hC', hle_121⟩ := h'
  have hKf : (S.push '' {c | S.is_metric_interpolant c ∧ S.SeparatedCriticalValues c}).Finite := (S.finite_separated_interpolants hS).image _
  refine ⟨hy, h_loc_10606, ⟨min a a', ?_⟩, C ∪ C' ∪ S.push '' {c | S.is_metric_interpolant c ∧ S.SeparatedCriticalValues c},
    (hC.union hC').union hKf, ?_⟩
  · rw [sequence_eq_of_le_1 S hy hy' ha (min_le_left _ _), sequence_eq_of_le_1 S hy' h_loc_10606 ha' (min_le_right _ _)]
  intro b O D D'' hD hc combined_constant_le hf hf''
  have hfr : ∀ {E : Ideal S.R}, S.IndependentTriple (C ∪ C' ∪ S.push '' {c | S.is_metric_interpolant c ∧ S.SeparatedCriticalValues c}) E →
      S.IndependentTriple (C ∪ C') E ∧ S.IndependentTriple (S.push '' {c | S.is_metric_interpolant c ∧ S.SeparatedCriticalValues c}) E :=
    fun hE => ⟨fun j c hc => hE j c (Or.inl hc), fun j c hc => hE j c (Or.inr hc)⟩
  obtain ⟨m, parabolic_automorphism_of_scale, h_le_2030, hmb⟩ : ∃ m, m ≤ a ∧ m ≤ a' ∧ m ≤ b :=
    ⟨min (min a a') b, by omega, by omega, by omega⟩
  have hm : y m = y' m := sequence_eq_of_le_1 S hy hy' ha parabolic_automorphism_of_scale
  obtain ⟨eventually_eq_of_equal_invariants, rfl⟩ : ∃ j : ℕ, b = m + j := ⟨(b - m).toNat, by omega⟩
  have commute_adjoin_of_commute_pow : valuation_relation_condition O (y m) (S.push^[eventually_eq_of_equal_invariants] D) := by
    have := valuation_relation_iterate_push_1 S hc eventually_eq_of_equal_invariants
    rwa [iterate_valuation_sequence S hy] at this
  obtain ⟨h_loc_21879, hXm⟩ := iterate_nonembedded_interpolant S hS hD (S.not_embedded_of_critical_image_condition hS hD (hfr hf).2) eventually_eq_of_equal_invariants
  have h_loc_22289 : valuation_relation_condition O (y' m) (S.push^[eventually_eq_of_equal_invariants] D) := by rw [← hm]; exact commute_adjoin_of_commute_pow
  let L : Finset Ω := Finset.univ.image (y (m + eventually_eq_of_equal_invariants)) ∪ Finset.univ.image (y'' (m + eventually_eq_of_equal_invariants))
  obtain ⟨b₀, hb₀⟩ := S.homogeneous_tangent_relation hS hy' m O h_loc_21879 h_loc_22289 hXm L (C ∪ C') (hC.union hC')
  obtain ⟨l, hl⟩ : ∃ l : ℕ, max b₀ (m + eventually_eq_of_equal_invariants) = m + eventually_eq_of_equal_invariants + l :=
    ⟨(max b₀ (m + eventually_eq_of_equal_invariants) - (m + eventually_eq_of_equal_invariants)).toNat, by omega⟩
  obtain ⟨τ, E', hL, h_le_6863, h_arg_11153, h_loc_20822⟩ := hb₀ (m + eventually_eq_of_equal_invariants + l) (by omega)
  have hfix : ∀ i, τ (y (m + eventually_eq_of_equal_invariants) i) = y (m + eventually_eq_of_equal_invariants) i := fun i => hL _ (by simp [L])
  have h_loc_22516 : ∀ i, τ (y'' (m + eventually_eq_of_equal_invariants) i) = y'' (m + eventually_eq_of_equal_invariants) i := fun i => hL _ (by simp [L])
  have h_loc_15053 : Over k (O.comap (τ : Ω →+* Ω)) := fun c =>
    ValuationSubring.mem_comap.2 (by simpa using hc.1 c)
  have combine_arithmetic_bounds : ∀ i, y (m + eventually_eq_of_equal_invariants) i ∈ O.comap (τ : Ω →+* Ω) := fun i =>
    ValuationSubring.mem_comap.2 (by simpa [hfix i] using hc.2.1 i)
  have h_mem_1857 : ∀ i, y'' (m + eventually_eq_of_equal_invariants) i ∈ O.comap (τ : Ω →+* Ω) := fun i =>
    ValuationSubring.mem_comap.2 (by simpa [h_loc_22516 i] using combined_constant_le.2.1 i)
  obtain ⟨E, h_loc_15537⟩ := exists_reduction_ideal h_loc_15053 (sequence_mem_valuation_ring_forward S hy h_loc_15053 combine_arithmetic_bounds l)
  obtain ⟨E'', h_arg_5060⟩ := exists_reduction_ideal h_loc_15053 (sequence_mem_valuation_ring_forward S h_loc_10606 h_loc_15053 h_mem_1857 l)
  have h_loc_7223 : valuation_relation_condition (O.comap (τ : Ω →+* Ω)) (y' (m + eventually_eq_of_equal_invariants + l)) E' := valuation_relation_comap h_arg_11153
  have h_loc_904 : valuation_relation_condition (O.comap (τ : Ω →+* Ω)) (y (m + eventually_eq_of_equal_invariants)) D :=
    valuation_relation_comap (by rwa [show (τ ∘ y (m + eventually_eq_of_equal_invariants)) = y (m + eventually_eq_of_equal_invariants) from funext hfix])
  have h_loc_4479 : valuation_relation_condition (O.comap (τ : Ω →+* Ω)) (y'' (m + eventually_eq_of_equal_invariants)) D'' :=
    valuation_relation_comap (by rwa [show (τ ∘ y'' (m + eventually_eq_of_equal_invariants)) = y'' (m + eventually_eq_of_equal_invariants) from funext h_loc_22516])
  have h_loc_8133 : valuation_relation_condition (O.comap (τ : Ω →+* Ω)) (y' m) (S.push^[eventually_eq_of_equal_invariants] D) :=
    valuation_relation_comap (by rwa [show (τ ∘ y' m) = y' m from funext h_le_6863])
  have h_loc_19534 : S.push^[l] E = D := by
    have := valuation_relation_iterate_push_1 S h_loc_15537 l
    rw [iterate_valuation_sequence S hy] at this
    exact valuation_relation_unique_2 this h_loc_904
  have h_loc_22170 : S.push^[l] E'' = D'' := by
    have := valuation_relation_iterate_push_1 S h_arg_5060 l
    rw [iterate_valuation_sequence S h_loc_10606] at this
    exact valuation_relation_unique_2 this h_loc_4479
  have h_loc_9611 : m + eventually_eq_of_equal_invariants + l = m + ((eventually_eq_of_equal_invariants + l : ℕ) : ℤ) := by push_cast; ring
  have h_loc_10583 : valuation_relation_condition (O.comap (τ : Ω →+* Ω)) (y' (m + ((eventually_eq_of_equal_invariants + l : ℕ) : ℤ))) E' := by
    rw [← h_loc_9611]; exact h_loc_7223
  have h_loc_690 : S.push^[eventually_eq_of_equal_invariants + l] E' = S.push^[eventually_eq_of_equal_invariants] D := by
    have := valuation_relation_iterate_push_1 S h_loc_10583 (eventually_eq_of_equal_invariants + l)
    rw [iterate_valuation_sequence S hy'] at this
    exact valuation_relation_unique_2 this h_loc_8133
  have hDE : S.is_metric_interpolant E := interpolant_of_iterated_push S hy (m + eventually_eq_of_equal_invariants) l h_loc_15537 (by rw [h_loc_19534]; exact hD)
  have h_loc_8386 : S.is_metric_interpolant E' := interpolant_of_iterated_push S hy' m (eventually_eq_of_equal_invariants + l) h_loc_10583 (by rw [h_loc_690]; exact h_loc_21879)
  have hfE := hfr (independent_triple_of_iterate_push S l (by rw [h_loc_19534]; exact hf))
  have h_loc_14827 := hfr (independent_triple_of_iterate_push S l (by rw [h_loc_22170]; exact hf''))
  obtain ⟨e1, e2⟩ := hE (m + eventually_eq_of_equal_invariants + l) _ E E' hDE h_loc_15537 h_loc_7223
    (fun j c hc => hfE.1 j c (Or.inl hc)) (fun j c hc => h_loc_20822 j c (Or.inl hc))
  obtain ⟨spe_100, finite_prime_condition_of_max_valuation_diff⟩ := hle_121 (m + eventually_eq_of_equal_invariants + l) _ E' E'' h_loc_8386 h_loc_7223 h_arg_5060
    (fun j c hc => h_loc_20822 j c (Or.inr hc)) (fun j c hc => h_loc_14827.1 j c (Or.inr hc))
  have hd := S.valuation_relation_of_critical_avoidance hS (l := l) (hy.1 (m + eventually_eq_of_equal_invariants + l)) hD
    (by rw [iterate_valuation_sequence S hy]; exact h_loc_904) (hfr hf).2
  have hm' : y' m = y'' m := sequence_eq_of_le_1 S hy' h_loc_10606 ha' h_le_2030
  have h_loc_22606 : S.push^[eventually_eq_of_equal_invariants] D'' = S.push^[eventually_eq_of_equal_invariants] D := by
    have := valuation_relation_iterate_push_1 S combined_constant_le eventually_eq_of_equal_invariants
    rw [iterate_valuation_sequence S h_loc_10606, ← hm', ← hm] at this
    exact valuation_relation_unique_2 this commute_adjoin_of_commute_pow
  have h_loc_10948 : S.is_metric_interpolant D'' := interpolant_of_iterated_push S h_loc_10606 m eventually_eq_of_equal_invariants combined_constant_le (by rw [h_loc_22606]; exact h_loc_21879)
  have h_loc_21113 := S.valuation_relation_of_critical_avoidance hS (l := l) (h_loc_10606.1 (m + eventually_eq_of_equal_invariants + l)) h_loc_10948
    (by rw [iterate_valuation_sequence S h_loc_10606]; exact h_loc_4479) (hfr hf'').2
  rw [iterate_valuation_sequence S hy] at hd
  rw [iterate_valuation_sequence S h_loc_10606] at h_loc_21113
  refine ⟨valuation_relation_of_fixed_sets (fun x hx => ?_) (valuation_set_relation_trans spe_100 e1) hd
      (fun x hx => fixes_generated_field S h_loc_22516 hx) (fun x hx => fixes_generated_field S hfix hx),
    valuation_relation_of_fixed_sets (fun x hx => ?_) (valuation_set_relation_trans e2 finite_prime_condition_of_max_valuation_diff) h_loc_21113
      (fun x hx => fixes_generated_field S hfix hx) (fun x hx => fixes_generated_field S h_loc_22516 hx)⟩
  · have h1 := iterate_coordinate_field_le_1 S (y'' (m + eventually_eq_of_equal_invariants + l)) l
    rw [iterate_valuation_sequence S h_loc_10606] at h1
    exact h1 hx
  · have h1 := iterate_coordinate_field_le_1 S (y (m + eventually_eq_of_equal_invariants + l)) l
    rw [iterate_valuation_sequence S hy] at h1
    exact h1 hx
omit [IsAlgClosed k] hS in
theorem aeval_zero_iff_of_equal_ideals {L L' J : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : eval_eq_zero_of_mapped_theta_vanishing k u = eval_eq_zero_of_mapped_theta_vanishing k w) (P : MvPolynomial J k) :
    aeval u P = 0 ↔ aeval w P = 0 := by
  have h1 : P ∈ eval_eq_zero_of_mapped_theta_vanishing k u ↔ P ∈ eval_eq_zero_of_mapped_theta_vanishing k w := by rw [hq]
  simpa [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker] using h1

omit [IsAlgClosed k] hS in
theorem valuation_eq_iff_mutual_division {L : Type} [Field L] (V : ValuationSubring L) (a b : L) :
    V.valuation a = V.valuation b ↔ (a = 0 ↔ b = 0) ∧ a / b ∈ V ∧ b / a ∈ V := by
  rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
  · simp
  · constructor
    · intro h; exact absurd h.symm ((Valuation.ne_zero_iff _).2 hb)
    · rintro ⟨h, -⟩; exact absurd (h.1 rfl) hb
  · constructor
    · intro h; exact absurd h ((Valuation.ne_zero_iff _).2 ha)
    · rintro ⟨h, -⟩; exact absurd (h.2 rfl) ha
  · have pa : 0 < V.valuation a := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha)
    have pb : 0 < V.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
    rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_div₀, map_div₀,
      div_le_one₀ pb, div_le_one₀ pa, le_antisymm_iff]
    simp [ha, hb]

omit [IsAlgClosed k] hS in
theorem valuation_lt_one_iff_zero_or_inv_not_mem_1 {L : Type} [Field L] (V : ValuationSubring L) (a : L) :
    V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have pa : 0 < V.valuation a := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha)
    rw [← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ pa]
    simp [ha]

omit [IsAlgClosed k] hS in
theorem exists_valuation_transfer {L L' J : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    (u : J → L') (w : J → L) (hq : eval_eq_zero_of_mapped_theta_vanishing k u = eval_eq_zero_of_mapped_theta_vanishing k w) (O : ValuationSubring L') :
    ∃ O₁ : ValuationSubring L, ∀ P Q : MvPolynomial J k,
      (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁) := by
  classical
  have : (eval_eq_zero_of_mapped_theta_vanishing k u).IsPrime := RingHom.ker_isPrime _
  let is_unit_det_of_mem_group : (MvPolynomial J k ⧸ eval_eq_zero_of_mapped_theta_vanishing k u) →+* L' :=
    Ideal.Quotient.lift (eval_eq_zero_of_mapped_theta_vanishing k u) (aeval u : MvPolynomial J k →ₐ[k] L').toRingHom
      (fun a ha => (RingHom.mem_ker).1 ha)
  let exists_simultaneous_valuation_decomposition : (MvPolynomial J k ⧸ eval_eq_zero_of_mapped_theta_vanishing k u) →+* L :=
    Ideal.Quotient.lift (eval_eq_zero_of_mapped_theta_vanishing k u) (aeval w : MvPolynomial J k →ₐ[k] L).toRingHom
      (fun a ha => (RingHom.mem_ker).1 (show a ∈ eval_eq_zero_of_mapped_theta_vanishing k w from hq ▸ ha))
  have hgu : Function.Injective is_unit_det_of_mem_group := by
    refine (injective_iff_map_eq_zero is_unit_det_of_mem_group).2 fun a ha => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((RingHom.mem_ker).2 ha)
  have h_loc_18451 : Function.Injective exists_simultaneous_valuation_decomposition := by
    refine (injective_iff_map_eq_zero exists_simultaneous_valuation_decomposition).2 fun a ha => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hq ▸ (RingHom.mem_ker).2 ha)
  let K := FractionRing (MvPolynomial J k ⧸ eval_eq_zero_of_mapped_theta_vanishing k u)
  let transform_polynomial_pair : K →+* L' := IsFractionRing.lift hgu
  let witt_linear_map : K →+* L := IsFractionRing.lift h_loc_18451
  have hu : ∀ P : MvPolynomial J k,
      transform_polynomial_pair (algebraMap _ K (Ideal.Quotient.mk (eval_eq_zero_of_mapped_theta_vanishing k u) P)) = aeval u P := fun P => by
    show IsFractionRing.lift hgu _ = _
    rw [IsFractionRing.lift_algebraMap]; rfl
  have hw : ∀ P : MvPolynomial J k,
      witt_linear_map (algebraMap _ K (Ideal.Quotient.mk (eval_eq_zero_of_mapped_theta_vanishing k u) P)) = aeval w P := fun P => by
    show IsFractionRing.lift h_loc_18451 _ = _
    rw [IsFractionRing.lift_algebraMap]; rfl
  let R := O.comap transform_polynomial_pair
  obtain ⟨O₁, h_loc_11790, hloc⟩ := IsLocalRing.exists_factor_valuationRing (witt_linear_map.comp (algebraMap R K))
  have key : ∀ x : K, x ∈ R ↔ witt_linear_map x ∈ O₁ := by
    intro x
    refine ⟨fun hx => h_loc_11790 ⟨x, hx⟩, fun hx => ?_⟩
    by_contra hxR
    have hx0 : x ≠ 0 := fun h => hxR (h ▸ R.zero_mem)
    have hi : x⁻¹ ∈ R := (R.mem_or_inv_mem x).resolve_left hxR
    have hunit : IsUnit (⟨x⁻¹, hi⟩ : R) := by
      refine hloc.map_nonunit _ (isUnit_iff_exists_inv.2 ⟨⟨witt_linear_map x, hx⟩, Subtype.ext ?_⟩)
      show witt_linear_map x⁻¹ * witt_linear_map x = 1
      rw [map_inv₀, inv_mul_cancel₀ ((map_ne_zero witt_linear_map).2 hx0)]
    obtain ⟨s, hs⟩ := isUnit_iff_exists_inv.1 hunit
    have hs' : x⁻¹ * (s : K) = 1 := congrArg Subtype.val hs
    have hsx : (s : K) = x := by
      calc (s : K) = x * (x⁻¹ * s) := by rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
        _ = x := by rw [hs', mul_one]
    exact hxR (hsx ▸ s.2)
  refine ⟨O₁, fun P Q => ?_⟩
  rw [← hu P, ← hu Q, ← hw P, ← hw Q, ← map_div₀ transform_polynomial_pair, ← map_div₀ witt_linear_map, ← key]
  exact ValuationSubring.mem_comap.symm

omit [IsAlgClosed k] hS in
theorem valuation_transfer_of_ratios {L L' J : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : eval_eq_zero_of_mapped_theta_vanishing k u = eval_eq_zero_of_mapped_theta_vanishing k w) {O : ValuationSubring L'}
    {O₁ : ValuationSubring L}
    (T : ∀ P Q : MvPolynomial J k, (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁))
    (P Q P' Q' : MvPolynomial J k) :
    O.valuation (aeval u P / aeval u Q) = O.valuation (aeval u P' / aeval u Q') ↔
      O₁.valuation (aeval w P / aeval w Q) = O₁.valuation (aeval w P' / aeval w Q') := by
  have int_109 := aeval_zero_iff_of_equal_ideals hq
  have e1 := T (P * Q') (Q * P')
  have e2 := T (P' * Q) (Q' * P)
  simp only [map_mul] at e1 e2
  rw [valuation_eq_iff_mutual_division, valuation_eq_iff_mutual_division]
  simp only [div_div_div_eq]
  rw [e1, e2, div_eq_zero_iff, div_eq_zero_iff, div_eq_zero_iff, div_eq_zero_iff, int_109, int_109, int_109, int_109]

omit [IsAlgClosed k] hS in
theorem transfer_valuation_polynomial_relations {L L' J σ : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : eval_eq_zero_of_mapped_theta_vanishing k u = eval_eq_zero_of_mapped_theta_vanishing k w) {O : ValuationSubring L'}
    {O₁ : ValuationSubring L}
    (T : ∀ P Q : MvPolynomial J k, (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁))
    (f : σ → J) (D : Ideal (MvPolynomial σ k)) (hc : valuation_relation_condition O (u ∘ f) D) : valuation_relation_condition O₁ (w ∘ f) D := by
  have int_109 := aeval_zero_iff_of_equal_ideals hq
  have hle : ∀ P : MvPolynomial J k, aeval u P ∈ O ↔ aeval w P ∈ O₁ := fun P => by simpa using T P 1
  have hlt : ∀ P : MvPolynomial J k,
      O.valuation (aeval u P) < 1 ↔ O₁.valuation (aeval w P) < 1 := fun P => by
    have h1 : (aeval u P)⁻¹ ∈ O ↔ (aeval w P)⁻¹ ∈ O₁ := by simpa using T 1 P
    rw [valuation_lt_one_iff_zero_or_inv_not_mem_1, valuation_lt_one_iff_zero_or_inv_not_mem_1, int_109 P, h1]
  unfold valuation_relation_condition Over at hc ⊢
  refine ⟨fun a => ?_, fun i => ?_, fun P => ?_⟩
  · simpa using (hle (C a)).1 (by simpa using hc.1 a)
  · simpa using (hle (X (f i))).1 (by simpa using hc.2.1 i)
  · rw [hc.2.2 P, ← aeval_rename, ← aeval_rename]
    exact hlt _

omit [IsAlgClosed k] hS in
theorem transfer_joint_valuation_relations {L L' J σ τ : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : eval_eq_zero_of_mapped_theta_vanishing k u = eval_eq_zero_of_mapped_theta_vanishing k w) {O : ValuationSubring L'}
    {O₁ : ValuationSubring L}
    (T : ∀ P Q : MvPolynomial J k, (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁))
    (f : σ → J) (g : τ → J)
    (h : valuation_set_relation_1 O₁ (adjoin k (Set.range (w ∘ f)) : IntermediateField k L)
      (adjoin k (Set.range (w ∘ g)) : IntermediateField k L)) :
    valuation_set_relation_1 O (adjoin k (Set.range (u ∘ f)) : IntermediateField k L')
      (adjoin k (Set.range (u ∘ g)) : IntermediateField k L') := by
  intro a ha
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k _ a).1 ha
  obtain ⟨b, hb, wed_100⟩ := h (aeval w (rename f P) / aeval w (rename f Q))
    ((IntermediateField.mem_adjoin_range_iff k _ _).2 ⟨P, Q, by simp [aeval_rename]⟩)
  obtain ⟨P', Q', rfl⟩ := (IntermediateField.mem_adjoin_range_iff k _ b).1 hb
  refine ⟨aeval (u ∘ g) P' / aeval (u ∘ g) Q',
    (IntermediateField.mem_adjoin_range_iff k _ _).2 ⟨P', Q', rfl⟩, ?_⟩
  have := (valuation_transfer_of_ratios hq T (rename f P) (rename f Q) (rename g P') (rename g Q')).2
    (by simpa [aeval_rename] using wed_100)
  simpa [aeval_rename] using this

theorem BlockNormalForm.paired_vanishing_ideal_eq {Ω' : Type} [Field Ω'] [Algebra k Ω'] {y y' : ℤ → S.ι → Ω} {z z' : ℤ → S.ι → Ω'} (h : S.BlockNormalForm y y')
    (hz : S.valuation_sequence_condition z) (hz' : S.valuation_sequence_condition z') (c : ℤ)
    (hi : ∀ b, eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (z b) (z' b)) = eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (y (b + c)) (y' (b + c)))) : S.BlockNormalForm z z' := by
  obtain ⟨C, hC, hE⟩ := h.exact
  refine ⟨hz, hz', ?_, C, hC, ?_⟩
  · obtain ⟨a, ha⟩ := h.meet
    refine ⟨a - c, funext fun i => ?_⟩
    have hmem : (X (Sum.inl i) - X (Sum.inr i) : MvPolynomial (S.ι ⊕ S.ι) k) ∈
        eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (z (a - c)) (z' (a - c))) := by
      rw [hi, sub_add_cancel]
      simp [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, ha]
    simpa [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, sub_eq_zero] using hmem
  · intro b O D D' hD hc hc' hf hf'
    obtain ⟨O₁, T⟩ := exists_valuation_transfer (Sum.elim (z b) (z' b))
      (Sum.elim (y (b + c)) (y' (b + c))) (hi b) O
    have h₁ := transfer_valuation_polynomial_relations (hi b) T Sum.inl D hc
    have h₂ := transfer_valuation_polynomial_relations (hi b) T Sum.inr D' hc'
    obtain ⟨e₁, e₂⟩ := hE (b + c) O₁ D D' hD h₁ h₂ hf hf'
    exact ⟨transfer_joint_valuation_relations (hi b) T Sum.inr Sum.inl e₁, transfer_joint_valuation_relations (hi b) T Sum.inl Sum.inr e₂⟩

end
end ValuedFieldExtensions_6.BigradedVariableIdeal

namespace ValuedFieldExtensions_6.DerivationEmbeddingInvariance
variable {k : Type} [Field k] [IsAlgClosed k] (S : DerivationEmbeddingInvariance k) {D : Ideal S.R}
theorem homogeneous_bind_of_homogeneous {σ : Type} {d : ℕ} (F : σ → MvPolynomial σ k)
    (hF : ∀ i, (F i).IsHomogeneous d) {P : MvPolynomial σ k} {m : ℕ} (hP : P.IsHomogeneous m) :
    (MvPolynomial.bind₁ F P).IsHomogeneous (d * m) :=
  hP.eval₂ (algebraMap k (MvPolynomial σ k)) F
    (fun r => by rw [MvPolynomial.algebraMap_eq]; exact MvPolynomial.isHomogeneous_C _ r) hF

theorem homogeneous_component_bind_1 {σ : Type} {d : ℕ} (hd : 0 < d) (F : σ → MvPolynomial σ k)
    (hF : ∀ i, (F i).IsHomogeneous d) (P : MvPolynomial σ k) (m : ℕ) :
    MvPolynomial.homogeneousComponent (d * m) (MvPolynomial.bind₁ F P) =
      MvPolynomial.bind₁ F (MvPolynomial.homogeneousComponent m P) := by
  classical
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
  simp only [map_sum]
  have h : ∀ i ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.homogeneousComponent (d * m)
          (MvPolynomial.bind₁ F (MvPolynomial.homogeneousComponent i P)) =
        if m = i then MvPolynomial.bind₁ F (MvPolynomial.homogeneousComponent i P) else 0 := by
    intro i _
    rw [MvPolynomial.homogeneousComponent_of_mem ((MvPolynomial.mem_homogeneousSubmodule _ _).2
      (homogeneous_bind_of_homogeneous F hF (MvPolynomial.homogeneousComponent_isHomogeneous i P)))]
    by_cases hmi : m = i
    · simp [hmi]
    · have eva_108 : d * m ≠ d * i := fun h => hmi (Nat.eq_of_mul_eq_mul_left hd h)
      simp [hmi, eva_108]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    rw [Finset.mem_range, not_lt] at hm
    omega

theorem exists_homogeneous_prime_core {σ : Type} (A : Ideal (MvPolynomial σ k)) (hA : A.IsPrime) :
    ∃ E : Ideal (MvPolynomial σ k), E.IsPrime ∧ E ≤ A ∧ Hom E ∧
      ∀ (P : MvPolynomial σ k) (m : ℕ), P.IsHomogeneous m → P ∈ A → P ∈ E := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := σ) (R := k)
  refine ⟨(A.homogeneousCore (MvPolynomial.homogeneousSubmodule σ k)).toIdeal,
    hA.homogeneousCore, A.toIdeal_homogeneousCore_le _, ?_, ?_⟩
  · intro P hP m
    have h1 := (A.homogeneousCore (MvPolynomial.homogeneousSubmodule σ k)).isHomogeneous m hP
    have h2 : (DirectSum.decompose (MvPolynomial.homogeneousSubmodule σ k) P m :
        MvPolynomial σ k) = MvPolynomial.homogeneousComponent m P :=
      MvPolynomial.decomposition.decompose'_apply P m
    rwa [h2] at h1
  · intro P m hP h_loc_6093
    exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem
      ⟨m, (MvPolynomial.mem_homogeneousSubmodule _ _).2 hP⟩ h_loc_6093

theorem exists_monic_bind_relation (P : S.R) : ∃ (N : ℕ) (a : ℕ → S.R),
    P ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a j) * P ^ j ∈ S.I := by
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.toBigradedVariableIdeal.exists_witt_coefficients_of_support_bound
  have h_mem_1067 : S.power_series_evaluation_condition y := hy.ge
  have hint := S.toBigradedVariableIdeal.coordinate_algebraic_over_generated_algebra h_mem_1067
  have hx : IsIntegral (Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply y))) (MvPolynomial.aeval y P) := by
    have hle : Algebra.adjoin k (Set.range y) ≤
        (integralClosure (Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply y))) Ω).restrictScalars k :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hint i)
    have hmem : MvPolynomial.aeval y P ∈ Algebra.adjoin k (Set.range y) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨P, rfl⟩
    exact hle hmem
  obtain ⟨p, projection_intertwines_matrix, hp⟩ := hx
  have hc : ∀ j, ∃ a : S.R,
      MvPolynomial.aeval y (MvPolynomial.bind₁ S.F a) = ((p.coeff j : _) : Ω) := by
    intro j
    have hj : ((p.coeff j : _) : Ω) ∈ (MvPolynomial.aeval (R := k) (S.cont_diff_at_complex_linear_apply y)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff j).2
    obtain ⟨a, ha⟩ := hj
    exact ⟨a, by rw [MvPolynomial.aeval_bind₁]; exact ha⟩
  choose a ha using hc
  refine ⟨p.natDegree, a, ?_⟩
  rw [← hy]
  show _ ∈ RingHom.ker _
  rw [RingHom.mem_ker]
  simp only [map_add, map_sum, map_mul, map_pow, ha]
  rw [projection_intertwines_matrix.as_sum] at hp
  simpa [Polynomial.eval₂_finsetSum] using hp

theorem le_of_bind_mem {E : Ideal S.R} (hE : E.IsPrime) (hI : S.I ≤ E) (h_le_1681 : E ≤ D)
    (hc : ∀ P, MvPolynomial.bind₁ S.F P ∈ D → MvPolynomial.bind₁ S.F P ∈ E) : D ≤ E := by
  intro x hx
  by_contra hxE
  obtain ⟨N, a, hN⟩ := exists_monic_bind_relation S x
  have key : ∀ (N : ℕ) (a : ℕ → S.R),
      x ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a j) * x ^ j ∈ E → False := by
    intro N
    induction N with
    | zero =>
      intro a h
      simp only [pow_zero, Finset.range_zero, Finset.sum_empty, add_zero] at h
      exact hE.ne_top ((Ideal.eq_top_iff_one _).2 h)
    | succ N ih =>
      intro a h
      have hsplit : x ^ (N + 1) + ∑ j ∈ Finset.range (N + 1),
          MvPolynomial.bind₁ S.F (a j) * x ^ j =
          x * (x ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ j) +
            MvPolynomial.bind₁ S.F (a 0) := by
        rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
        have e : ∀ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ (j + 1) =
            x * (MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ j) := fun j _ => by ring
        rw [Finset.sum_congr rfl e]
        ring
      rw [hsplit] at h
      have h_mem_2552 : MvPolynomial.bind₁ S.F (a 0) ∈ D := by
        have h1 := D.sub_mem (h_le_1681 h) (D.mul_mem_right
          (x ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ j) hx)
        simpa using h1
      have h1 := E.sub_mem h (hc _ h_mem_2552)
      simp only [add_sub_cancel_right] at h1
      rcases hE.mem_or_mem h1 with h2 | h2
      · exact hxE h2
      · exact ih (fun j => a (j + 1)) h2
  exact key N a (hI hN)

theorem hom_push_iff (h : D.IsPrime) (h' : S.I ≤ D) : Hom (S.push D) ↔ Hom D := by
  have hd : 0 < S.d := by have := S.two_le; omega
  constructor
  · intro hQ
    obtain ⟨E, hE, h_le_1681, h_arg_1180, h_mem_1426⟩ := exists_homogeneous_prime_core D h
    have hsum : ∀ P : S.R, (∀ m, MvPolynomial.homogeneousComponent m P ∈ E) → P ∈ E :=
      fun P hP => by
        rw [← MvPolynomial.sum_homogeneousComponent P]
        exact E.sum_mem fun m _ => hP m
    have hIE : S.I ≤ E := fun P hP => hsum P fun m =>
      h_mem_1426 _ m (MvPolynomial.homogeneousComponent_isHomogeneous m P) (h' (S.hom P hP m))
    have hc : ∀ P, MvPolynomial.bind₁ S.F P ∈ D → MvPolynomial.bind₁ S.F P ∈ E := by
      intro P hP
      have hPQ : P ∈ S.push D := hP
      rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
      exact E.sum_mem fun m _ => h_mem_1426 _ (S.d * m)
        (homogeneous_bind_of_homogeneous S.F S.induced_element_map (MvPolynomial.homogeneousComponent_isHomogeneous m P))
        (hQ P hPQ m)
    have hDE := le_of_bind_mem S hE hIE h_le_1681 hc
    intro P hP m
    exact h_le_1681 (h_arg_1180 P (hDE hP) m)
  · intro hD P hP m
    show MvPolynomial.bind₁ S.F (MvPolynomial.homogeneousComponent m P) ∈ D
    rw [← homogeneous_component_bind_1 hd S.F S.induced_element_map]
    exact hD _ hP _
theorem trdeg_quotient_lt {κ A : Type} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A]
    [Algebra.FiniteType κ A] (P : Ideal A) [P.IsPrime] (hP : P ≠ ⊥) :
    Algebra.trdeg κ (A ⧸ P) < Algebra.trdeg κ A := by
  classical
  have hft : Algebra.FiniteType κ (A ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ κ P) (Ideal.Quotient.mkₐ_surjective κ P)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ (A ⧸ P)
  have hfin : Algebra.trdeg κ (A ⧸ P) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have hcard : Cardinal.mk s = Algebra.trdeg κ (A ⧸ P) := by
    simpa using hs.lift_cardinalMk_eq_trdeg
  have hsfin : s.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hcard ▸ hfin)
  have : Finite s := hsfin.to_subtype
  have hx : ∀ a : s, ∃ b : A, Ideal.Quotient.mk P b = a := fun a => Ideal.Quotient.mk_surjective _
  choose x hx using hx
  have hcomp : (Ideal.Quotient.mkₐ κ P) ∘ x = ((↑) : s → A ⧸ P) := funext fun a => hx a
  have hind : AlgebraicIndependent κ x :=
    AlgebraicIndependent.of_comp (Ideal.Quotient.mkₐ κ P) (by rw [hcomp]; exact hs.1)
  by_contra hle
  rw [not_lt] at hle
  have hb : IsTranscendenceBasis κ x :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (hle.trans hcard.ge)
  have := hb.isAlgebraic
  obtain ⟨p, hpP, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  have eva_108 : P.under (Algebra.adjoin κ (Set.range x)) ≠ ⊥ :=
    Ideal.under_ne_bot_of_algebraic_mem hp0 hpP (Algebra.IsAlgebraic.isAlgebraic p)
  obtain ⟨b, h_le_4639, analytic_polynomial_condition_of_special_linear⟩ := Submodule.exists_mem_ne_zero_of_ne_bot eva_108
  have h_loc_5200 : (b : A) ∈ (MvPolynomial.aeval (R := κ) x).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact b.2
  obtain ⟨f, hf⟩ := h_loc_5200
  change MvPolynomial.aeval x f = (b : A) at hf
  have uniform_intermediate_valuation_condition_1 : MvPolynomial.aeval ((Ideal.Quotient.mkₐ κ P) ∘ x) f = 0 := by
    rw [show ((Ideal.Quotient.mkₐ κ P) ∘ x) = fun i => Ideal.Quotient.mkₐ κ P (x i) from rfl,
      ← MvPolynomial.comp_aeval_apply, hf]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h_le_4639
  rw [hcomp] at uniform_intermediate_valuation_condition_1
  have eq_zero_of_rat_mul_integral : f = 0 := hs.1 (by rw [uniform_intermediate_valuation_condition_1, map_zero])
  apply analytic_polynomial_condition_of_special_linear
  apply Subtype.ext
  simp [← hf, eq_zero_of_rat_mul_integral]

theorem quotient_trdeg_strict_anti {κ σ : Type} [Field κ] [Finite σ] {P Q : Ideal (MvPolynomial σ κ)}
    [P.IsPrime] [Q.IsPrime] (h : P < Q) :
    Algebra.trdeg κ (MvPolynomial σ κ ⧸ Q) < Algebra.trdeg κ (MvPolynomial σ κ ⧸ P) := by
  classical
  have hft : Algebra.FiniteType κ (MvPolynomial σ κ ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ κ P) (Ideal.Quotient.mkₐ_surjective κ P)
  have hprime : (Q.map (Ideal.Quotient.mkₐ κ P)).IsPrime :=
    Ideal.map_isPrime_of_surjective (Ideal.Quotient.mkₐ_surjective κ P)
      (by show RingHom.ker (Ideal.Quotient.mk P) ≤ Q; rw [Ideal.mk_ker]; exact h.le)
  obtain ⟨q, h_loc_1783, h_loc_17231⟩ := SetLike.exists_of_lt h
  have hbot : Q.map (Ideal.Quotient.mkₐ κ P) ≠ ⊥ := by
    intro hq
    have : Ideal.Quotient.mkₐ κ P q ∈ Q.map (Ideal.Quotient.mkₐ κ P) := Ideal.mem_map_of_mem _ h_loc_1783
    rw [hq, Ideal.mem_bot, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at this
    exact h_loc_17231 this
  have := trdeg_quotient_lt (κ := κ) (Q.map (Ideal.Quotient.mkₐ κ P)) hbot
  rwa [(DoubleQuot.quotQuotEquivQuotOfLEₐ κ h.le).trdeg_eq] at this


theorem hom_of_homogeneous_mem (h : S.is_metric_interpolant D) {g : S.R} {m : ℕ} (hg : g.IsHomogeneous m) (hI : g ∉ S.I) (hD : g ∈ D) : Hom D := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := S.ι) (R := k)
  obtain ⟨h_loc_6066, hID, h_loc_9617⟩ := h
  have h_mem_1416 : ∀ (r : S.R) (i : ℕ),
      (DirectSum.decompose (MvPolynomial.homogeneousSubmodule S.ι k) r i : S.R) =
        MvPolynomial.homogeneousComponent i r :=
    fun r i => MvPolynomial.decomposition.decompose'_apply r i
  have h_loc_1519 : S.I.IsHomogeneous (MvPolynomial.homogeneousSubmodule S.ι k) := by
    intro i r hr
    rw [h_mem_1416]
    exact S.hom r hr i
  set C := (D.homogeneousCore (MvPolynomial.homogeneousSubmodule S.ι k)).toIdeal with h_loc_13171
  have h_loc_5678 : C.IsPrime := h_loc_6066.homogeneousCore
  have h_le_1228 : S.I ≤ C := by
    have := Ideal.homogeneousCore_mono (MvPolynomial.homogeneousSubmodule S.ι k) hID
    rw [← h_loc_1519.toIdeal_homogeneousCore_eq_self]
    exact this
  have h_loc_20745 : g ∈ C :=
    Ideal.mem_homogeneousCore_of_homogeneous_of_mem
      ⟨m, (MvPolynomial.mem_homogeneousSubmodule m g).mpr hg⟩ hD
  have hCD : C ≤ D := Ideal.toIdeal_homogeneousCore_le _ D
  have h_loc_20057 : C = D := by
    by_contra eva_108
    have h_lt_299 : C < D := lt_of_le_of_ne hCD eva_108
    have h_loc_12698 : S.I < C := lt_of_le_of_ne h_le_1228 (fun he => hI (he ▸ h_loc_20745))
    have := S.prime
    have h1 := quotient_trdeg_strict_anti h_lt_299
    have h2 := quotient_trdeg_strict_anti h_loc_12698
    obtain ⟨K, _, _, _, z, hz⟩ := ValuedFieldExtensions_6.D.exi_109 (k := k) S.prime
    have h_mem_1067 : S.power_series_evaluation_condition z := hz.ge
    have hgen := (S.toBigradedVariableIdeal.general_position_iff h_mem_1067).mp hz
    rw [ValuedFieldExtensions_6.D.symplectic_transform_formula, hz] at hgen
    rw [hgen] at h2
    obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.mp (h2.trans Cardinal.natCast_lt_aleph0)
    obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.mp (h1.trans (hb ▸ Cardinal.natCast_lt_aleph0))
    rw [ha, hb] at h1
    rw [hb] at h2
    rw [ha] at h_loc_9617
    have e1 : a < b := by exact_mod_cast h1
    have e2 : b < S.n := by exact_mod_cast h2
    have spe_100 : a + 1 = S.n := by exact_mod_cast h_loc_9617
    omega
  intro P hP i
  have := ((Ideal.IsHomogeneous.iff_eq _ D).mpr h_loc_20057) i hP
  rwa [h_mem_1416] at this
open MvPolynomial in
theorem bind_scale_of_homogeneous {K ι : Type} [Field K] (a : K) {Q : MvPolynomial ι K} {m : ℕ}
    (hQ : Q.IsHomogeneous m) : bind₁ (fun i => C a * X i) Q = C (a ^ m) * Q := by
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have exists_weighted_homogeneous_monic_relation : s.degree = m := by
    have := hQ (mem_support_iff.mp hs)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  rw [bind₁_monomial, monomial_eq, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [← Finsupp.degree_apply, exists_weighted_homogeneous_monic_relation, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    mul_comm (Q.coeff s)]

open MvPolynomial in
theorem bind_scale_eq_sum_components {K ι : Type} [Field K] (a : K) (P : MvPolynomial ι K) :
    bind₁ (fun i => C a * X i) P =
      ∑ j ∈ Finset.range (P.totalDegree + 1), C (a ^ j) * homogeneousComponent j P := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    bind_scale_of_homogeneous a (homogeneousComponent_isHomogeneous j P)

open MvPolynomial in
theorem bind_scale_mul {K ι : Type} [Field K] (a b : K) (P : MvPolynomial ι K) :
    bind₁ (fun i => C a * X i) (bind₁ (fun i => C b * X i) P) =
      bind₁ (fun i => C (a * b) * X i) P := by
  rw [bind₁_bind₁]
  refine congrArg (fun f => bind₁ f P) (funext fun i => ?_)
  simp only [map_mul, bind₁_C_right, bind₁_X_right]
  ring

open MvPolynomial in
theorem bind_scale_one {K ι : Type} [Field K] (P : MvPolynomial ι K) :
    bind₁ (fun i => C (1 : K) * X i) P = P := by
  simp only [map_one, one_mul]
  exact congrArg (fun f : MvPolynomial ι K →ₐ[K] MvPolynomial ι K => f P) bind₁_X_left

open MvPolynomial in
theorem aeval_bind_scaled_variables {K ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (a : K) (y : ι → Ω)
    (P : MvPolynomial ι K) :
    aeval y (bind₁ (fun i => C a * X i) P) = aeval (fun i => algebraMap K Ω a * y i) P := by
  rw [aeval_bind₁]
  refine congrArg (fun f => aeval f P) (funext fun i => ?_)
  simp

omit [IsAlgClosed k] in
open MvPolynomial in
theorem bind_scale_mem_ideal (S : DerivationEmbeddingInvariance k) (a : k) {P : S.R} (hP : P ∈ S.I) :
    bind₁ (fun i => C a * X i) P ∈ S.I := by
  rw [bind_scale_eq_sum_components]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (S.hom P hP j)

omit [IsAlgClosed k] in
open MvPolynomial in
theorem comap_scale_defining_ideal (S : DerivationEmbeddingInvariance k) {a : k} (ha : a ≠ 0) :
    S.I.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R) = S.I := by
  ext P
  rw [Ideal.mem_comap]
  refine ⟨fun h => ?_, bind_scale_mem_ideal S a⟩
  have := bind_scale_mem_ideal S a⁻¹ h
  rwa [bind_scale_mul, inv_mul_cancel₀ ha, bind_scale_one] at this

open MvPolynomial in
theorem evaluation_ideal_scale_comap {K ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (a : K) (y : ι → Ω) :
    eval_eq_zero_of_mapped_theta_vanishing K (fun i => algebraMap K Ω a * y i) =
      (eval_eq_zero_of_mapped_theta_vanishing K y).comap (bind₁ (fun i => C a * X i) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) := by
  ext P
  simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, Ideal.mem_comap, aeval_bind_scaled_variables]

omit [IsAlgClosed k] in
theorem point_condition_scale (S : DerivationEmbeddingInvariance k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k) {w : S.ι → Ω}
    (h : S.power_series_evaluation_condition w) : S.power_series_evaluation_condition (fun i => algebraMap k Ω a * w i) := by
  intro P hP
  show P ∈ eval_eq_zero_of_mapped_theta_vanishing k (fun i => algebraMap k Ω a * w i)
  rw [evaluation_ideal_scale_comap, Ideal.mem_comap]
  exact h (bind_scale_mem_ideal S a hP)

omit [IsAlgClosed k] in
open MvPolynomial in
theorem map_scale_eq_pow_scale (S : DerivationEmbeddingInvariance k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k) (w : S.ι → Ω) :
    S.cont_diff_at_complex_linear_apply (fun i => algebraMap k Ω a * w i) = fun i => algebraMap k Ω (a ^ S.d) * S.cont_diff_at_complex_linear_apply w i := by
  funext i
  simp only [BigradedVariableIdeal.cont_diff_at_complex_linear_apply]
  rw [← aeval_bind_scaled_variables, bind_scale_of_homogeneous a (S.induced_element_map i), map_mul, aeval_C]

omit [IsAlgClosed k] in
theorem iterate_scale_homogeneous (S : DerivationEmbeddingInvariance k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k) (l : ℕ) (w : S.ι → Ω) :
    S.cont_diff_at_complex_linear_apply^[l] (fun i => algebraMap k Ω a * w i) =
      fun i => algebraMap k Ω (a ^ (S.d ^ l)) * S.cont_diff_at_complex_linear_apply^[l] w i := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_scale_eq_pow_scale, ← pow_mul,
      pow_succ]

omit [IsAlgClosed k] in
theorem valuation_fiber_subset_scaled (S : DerivationEmbeddingInvariance k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k)
    (O : ValuationSubring Ω) (hO : Over k O) (l : ℕ) (y : S.ι → Ω) :
    (fun w i => algebraMap k Ω a * w i) '' S.mab_100 O l y ⊆
      S.mab_100 O l (fun i => algebraMap k Ω a * y i) := by
  rintro _ ⟨w, ⟨hw, happ, wed_100⟩, rfl⟩
  refine ⟨point_condition_scale S a hw, ?_, fun i => ?_⟩
  · rw [iterate_scale_homogeneous, iterate_scale_homogeneous, happ]
  · have hva : O.valuation (algebraMap k Ω a) ≤ 1 := (O.valuation_le_one_iff _).mpr (hO a)
    rw [← mul_sub, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hva) (wed_100 i)

omit [IsAlgClosed k] in
open MvPolynomial in
theorem loc_of_scaled_ideal (S : DerivationEmbeddingInvariance k) {a : k} (ha : a ≠ 0) {l e : ℕ} {D : Ideal S.R}
    (h : S.Loc l (D.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R)) e) : S.Loc l D e := by
  intro Ω _ _ _ y O hy hc
  have ha' : algebraMap k Ω a ≠ 0 := (map_ne_zero _).mpr ha
  have hy' : S.GeneralPosition_1 (fun i => algebraMap k Ω a * y i) := by
    show eval_eq_zero_of_mapped_theta_vanishing k _ = S.I
    rw [evaluation_ideal_scale_comap, show eval_eq_zero_of_mapped_theta_vanishing k y = S.I from hy, comap_scale_defining_ideal S ha]
  have hc' : valuation_relation_condition O (fun i => algebraMap k Ω a * y i)
      (D.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R)) :=
    ⟨hc.1, fun i => O.mul_mem _ _ (hc.1 a) (hc.2.1 i), fun P => by
      rw [Ideal.mem_comap, hc.2.2, aeval_bind_scaled_variables]⟩
  have hlo_120 : (fun i => algebraMap k Ω a⁻¹ * (algebraMap k Ω a * y i)) = y := by
    funext i
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  have h_loc_4613 : S.mab_100 O l (fun i => algebraMap k Ω a * y i) =
      (fun w i => algebraMap k Ω a * w i) '' S.mab_100 O l y := by
    refine Set.Subset.antisymm (fun w' hw' => ?_) (valuation_fiber_subset_scaled S a O hc.1 l y)
    have := valuation_fiber_subset_scaled S a⁻¹ O hc.1 l _ ⟨w', hw', rfl⟩
    rw [hlo_120] at this
    refine ⟨_, this, ?_⟩
    funext i
    show algebraMap k Ω a * (algebraMap k Ω a⁻¹ * w' i) = w' i
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
  have hinj : Function.Injective (fun (w : S.ι → Ω) i => algebraMap k Ω a * w i) := by
    intro w w' hww
    funext i
    exact mul_left_cancel₀ ha' (congrFun hww i)
  rw [← h Ω _ O hy' hc', h_loc_4613, Set.ncard_image_of_injective _ hinj]

omit [IsAlgClosed k] in
open MvPolynomial in
theorem interpolant_comap_scale (S : DerivationEmbeddingInvariance k) {a : k} (ha : a ≠ 0) {D : Ideal S.R} (h : S.is_metric_interpolant D) :
    S.is_metric_interpolant (D.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R)) := by
  have := h.1
  set σ : S.R →ₐ[k] S.R := bind₁ (fun i => C a * X i)
  set τ : S.R →ₐ[k] S.R := bind₁ (fun i => C a⁻¹ * X i)
  have hσ : Function.Surjective σ := fun P => ⟨τ P, by
    simp only [σ, τ]; rw [bind_scale_mul, mul_inv_cancel₀ ha, bind_scale_one]⟩
  have hτ : Function.Surjective τ := fun P => ⟨σ P, by
    simp only [σ, τ]; rw [bind_scale_mul, inv_mul_cancel₀ ha, bind_scale_one]⟩
  have hle : D ≤ (D.comap σ).comap τ := fun P hP => by
    simp only [Ideal.mem_comap, σ, τ]
    rwa [bind_scale_mul, mul_inv_cancel₀ ha, bind_scale_one]
  have surj : ∀ {I : Ideal S.R} (J : Ideal S.R) (f : S.R →ₐ[k] S.R) (hf : Function.Surjective f)
      (H : I ≤ J.comap f), Function.Surjective (Ideal.quotientMapₐ J f H) := by
    intro I J f hf H x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, rfl⟩ := hf b
    exact ⟨Ideal.Quotient.mk I c, rfl⟩
  refine ⟨Ideal.comap_isPrime _ _,
    fun P hP => Ideal.mem_comap.mpr (h.2.1 (bind_scale_mem_ideal S a hP)), ?_⟩
  rw [← h.2.2]
  congr 1
  exact le_antisymm (trdeg_le_of_surjective _ (surj _ τ hτ hle))
    (trdeg_le_of_surjective _ (surj D σ hσ le_rfl))

theorem fixed_of_finite_scalar_orbit {K β : Type} [Field K] [IsAlgClosed K] (T : Set β) (hT : T.Finite)
    (act : K → β → β) (hmul : ∀ a b x, act a (act b x) = act (a * b) x) (bounded_field_representation_one : ∀ x, act 1 x = x)
    (x : β) (hx : ∀ a, a ≠ 0 → act a x ∈ T) (a : K) (ha : a ≠ 0) : act a x = x := by
  classical
  set N := hT.toFinset.card
  have eve_101 : ∀ μ : K, μ ≠ 0 → ∀ i j, i < j → j ≤ N → act (μ ^ i) x = act (μ ^ j) x →
      act (μ ^ N.factorial) x = x := by
    intro μ hμ i j hij hj he
    have hp : act (μ ^ (j - i)) x = x := by
      have h1 := congrArg (act (μ⁻¹ ^ i)) he
      rw [hmul, hmul, ← mul_pow, inv_mul_cancel₀ hμ, one_pow, bounded_field_representation_one] at h1
      have e : μ ^ (j - i) = μ⁻¹ ^ i * μ ^ j := by rw [pow_sub₀ _ hμ hij.le, inv_pow, mul_comm]
      rw [e]
      exact h1.symm
    obtain ⟨q, hq⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hij) (le_trans (Nat.sub_le j i) hj)
    rw [hq]
    clear hq
    induction q with
    | zero => simp [bounded_field_representation_one]
    | succ q ih => rw [Nat.mul_succ, pow_add, ← hmul, hp, ih]
  have key : ∀ μ : K, μ ≠ 0 → act (μ ^ N.factorial) x = x := by
    intro μ hμ
    obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (N + 1)) (t := hT.toFinset) (by simp [N]) (f := fun j => act (μ ^ j) x)
      (fun j _ => by simpa using hx _ (pow_ne_zero j hμ))
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact eve_101 μ hμ i j hlt (by omega) he
    · exact eve_101 μ hμ j i hlt (by omega) he.symm
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq a (Nat.factorial_pos N)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact ha (by rw [← hμ, zero_pow (Nat.factorial_pos N).ne'])
  rw [← hμ]
  exact key μ hμ0
theorem hom_of_separated_critical_values (hS : S.SublatticeShiftAndTailConditions) (h : S.is_metric_interpolant D) (hc : S.SeparatedCriticalValues D) : Hom D := by
  classical
  have hfix : ∀ a : k, a ≠ 0 →
      D.comap (MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) :
        S.R →ₐ[k] S.R) = D :=
    fixed_of_finite_scalar_orbit _ (S.finite_separated_interpolants hS)
      (fun a D' => D'.comap (MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) :
        S.R →ₐ[k] S.R))
      (fun a b D' => by
        ext P
        simp only [Ideal.mem_comap]
        rw [bind_scale_mul, mul_comm])
      (fun D' => by
        ext P
        simp only [Ideal.mem_comap]
        rw [bind_scale_one])
      D (fun a ha => ⟨interpolant_comap_scale S ha h, fun hl => hc (loc_of_scaled_ideal S ha hl)⟩)
  intro P hP m
  have := h.1
  let Q : Polynomial (S.R ⧸ D) := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.monomial j (Ideal.Quotient.mk D (MvPolynomial.homogeneousComponent j P))
  let h_loc_25129 : k →+* S.R ⧸ D := (Ideal.Quotient.mk D).comp MvPolynomial.C
  have scaled_root_bound : ∀ a : k, a ≠ 0 → Q.IsRoot (h_loc_25129 a) := by
    intro a ha
    have h1 : MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) P ∈ D := by
      have : P ∈ D.comap (MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) :
        S.R →ₐ[k] S.R) := (hfix a ha).symm ▸ hP
      exact Ideal.mem_comap.mp this
    rw [bind_scale_eq_sum_components] at h1
    have h2 := Ideal.Quotient.eq_zero_iff_mem.mpr h1
    rw [Polynomial.IsRoot, Polynomial.eval_finsetSum, ← h2, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_monomial, map_mul, map_pow, h_loc_25129, RingHom.comp_apply]
    ring
  have hinf : Set.Infinite {x | Q.IsRoot x} := by
    have h0 : ({0}ᶜ : Set k).Infinite := (Set.finite_singleton 0).infinite_compl
    refine Set.Infinite.mono ?_ (h0.image h_loc_25129.injective.injOn)
    rintro _ ⟨a, ha, rfl⟩
    exact scaled_root_bound a ha
  have hQ : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q hinf
  by_cases hm : m ≤ P.totalDegree
  · have h3 := congrArg (fun q : Polynomial (S.R ⧸ D) => q.coeff m) hQ
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero,
      Finset.sum_ite_eq', Finset.mem_range] at h3
    split_ifs at h3 with hlt
    · exact Ideal.Quotient.eq_zero_iff_mem.mp h3
    · omega
  · rw [MvPolynomial.homogeneousComponent_eq_zero m P (by omega)]
    exact D.zero_mem
open MvPolynomial in
theorem homogeneous_dilation_identity {ι : Type} {P : MvPolynomial ι k} {m : ℕ} (hP : P.IsHomogeneous m)
    (c : k) : bind₁ (fun i => C c * X i) P = C (c ^ m) * P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [bind₁_monomial]
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ s.support, s i = m := by
    have := hP (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [Finset.prod_congr rfl (fun i _ => mul_pow (C c) (X i) (s i)), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation, monomial_eq, Finsupp.prod, ← map_pow]
  ring

open MvPolynomial in
theorem dilation_homogeneous_expansion {ι : Type} (P : MvPolynomial ι k) (c : k) :
    bind₁ (fun i => C c * X i) P =
      ∑ j ∈ Finset.range (P.totalDegree + 1), C (c ^ j) * homogeneousComponent j P := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    homogeneous_dilation_identity (homogeneousComponent_isHomogeneous j P) c

open MvPolynomial in
theorem homogeneous_of_infinite_scalings {ι : Type} (J : Ideal (MvPolynomial ι k)) (U : Set k)
    (hU : U.Infinite) (h : ∀ c ∈ U, ∀ P ∈ J, bind₁ (fun i => C c * X i) P ∈ J) : Hom J := by
  intro P hP m
  by_cases hm : m < P.totalDegree + 1
  swap
  · rw [homogeneousComponent_eq_zero _ _ (by omega)]
    exact J.zero_mem
  by_contra hn
  let q := (Ideal.Quotient.mkₐ k J).toLinearMap
  have hq : q (homogeneousComponent m P) ≠ 0 := by
    simpa [q, Ideal.Quotient.eq_zero_iff_mem] using hn
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k (MvPolynomial ι k ⧸ J),
      f (q (homogeneousComponent m P)) ≠ 0 := by
    by_contra H
    push Not at H
    exact hq ((Module.forall_dual_apply_eq_zero_iff k _).mp H)
  let Q : Polynomial k := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (f (q (homogeneousComponent j P))) * Polynomial.X ^ j
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hU.mono fun c hc => ?_
    have h1 := h c hc P hP
    rw [dilation_homogeneous_expansion] at h1
    have h2 : f (q (∑ j ∈ Finset.range (P.totalDegree + 1),
        C (c ^ j) * homogeneousComponent j P)) = 0 := by
      have : q (∑ j ∈ Finset.range (P.totalDegree + 1),
          C (c ^ j) * homogeneousComponent j P) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr h1
      rw [this, map_zero]
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot, Q, Polynomial.eval_finset_sum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h2, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul', map_smul, map_smul, smul_eq_mul, mul_comm]
  have hc := congrArg (fun R => Polynomial.coeff R m) hQ
  simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_ite_eq] at hc
  simp only [Finset.mem_range, hm, if_true] at hc
  exact hf hc

open MvPolynomial in
theorem scale_mem_defining_ideal (c : k) {P : S.R} (hP : P ∈ S.I) :
    bind₁ (fun i => C c * X i) P ∈ S.I := by
  rw [dilation_homogeneous_expansion]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (S.hom P hP j)

open MvPolynomial in
theorem scale_comp_bind (c : k) :
    (bind₁ (fun i => C c * X i) : S.R →ₐ[k] S.R).comp (bind₁ S.F) =
      (bind₁ S.F).comp (bind₁ (fun i => C (c ^ S.d) * X i)) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, bind₁_X_right, map_mul, algHom_C, algebraMap_eq]
  exact homogeneous_dilation_identity (S.induced_element_map i) c

open MvPolynomial in
theorem push_comap_scale (c : k) (J : Ideal S.R) :
    S.push (J.comap (bind₁ fun i => C c * X i)) =
      (S.push J).comap (bind₁ fun i => C (c ^ S.d) * X i) := by
  ext P
  simp only [BigradedVariableIdeal.push, Ideal.mem_comap]
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, scale_comp_bind]

open MvPolynomial in
theorem iterate_push_comap_scale (c : k) (J : Ideal S.R) (j : ℕ) :
    S.push^[j] (J.comap (bind₁ fun i => C c * X i)) =
      (S.push^[j] J).comap (bind₁ fun i => C (c ^ S.d ^ j) * X i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, push_comap_scale,
      ← pow_mul, ← pow_succ]

theorem prime_push_contains_defining_ideal {J : Ideal S.R} (blo_104 : J.IsPrime) (hI : S.I ≤ J) :
    (S.push J).IsPrime ∧ S.I ≤ S.push J := by
  refine ⟨Ideal.IsPrime.comap _, fun P hP => ?_⟩
  exact hI (S.maps P hP)

theorem push_iterate_prime_contains_ideal {J : Ideal S.R} (blo_104 : J.IsPrime) (hI : S.I ≤ J) (j : ℕ) :
    (S.push^[j] J).IsPrime ∧ S.I ≤ S.push^[j] J := by
  induction j with
  | zero => exact ⟨blo_104, hI⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact @prime_push_contains_defining_ideal _ _ _ S _ ih.1 ih.2

theorem interpolant_iterate_push_iff_1 {J : Ideal S.R} (blo_104 : J.IsPrime) (hI : S.I ≤ J) (j : ℕ) :
    S.is_metric_interpolant (S.push^[j] J) ↔ S.is_metric_interpolant J := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', S.toBigradedVariableIdeal.push_preserves_metric_interpolation (push_iterate_prime_contains_ideal S blo_104 hI j).1
      (push_iterate_prime_contains_ideal S blo_104 hI j).2, ih]

theorem relative_degree_over_projection {Ω : Type} [Field Ω] [Algebra k Ω] {y : S.ι → Ω} (hy : S.power_series_evaluation_condition y) :
    0 < (IntermediateField.adjoin k (Set.range fun i => y (.inl i))).relfinrank (S.exists_bounded_conjugate_fields y) := by
  set A := IntermediateField.adjoin k (Set.range fun i => y (.inl i))
  have hAB : A ≤ S.exists_bounded_conjugate_fields y := IntermediateField.adjoin.mono _ _ _ (by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩)
  have hmem : ∀ a, y (.inl a) ∈ A := fun a => IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  let φ : MvPolynomial (Fin S.n) k →+* A :=
    (MvPolynomial.aeval fun a => (⟨y (.inl a), hmem a⟩ : A)).toRingHom
  have hint : ∀ x ∈ Set.range y, IsIntegral A x := by
    rintro _ ⟨i, rfl⟩
    rcases i with a | j
    · exact (isIntegral_algebraMap (x := (⟨y (.inl a), hmem a⟩ : A)))
    · obtain ⟨χ, h_monic_49, hχ⟩ := S.integral j
      refine ⟨χ.map φ, h_monic_49.map φ, ?_⟩
      have h0 := hy hχ
      simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker] at h0
      rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h0
      have hφ : ((MvPolynomial.aeval y : MvPolynomial S.ι k →ₐ[k] Ω) :
          MvPolynomial S.ι k →+* Ω).comp
          (MvPolynomial.rename Sum.inl).toRingHom = (algebraMap A Ω).comp φ := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp [φ]
        · intro a
          simp [φ]
      rw [hφ] at h0
      rw [Polynomial.eval₂_map]
      simpa using h0
  have hfin : FiniteDimensional A (IntermediateField.adjoin A (Set.range y)) :=
    IntermediateField.finiteDimensional_adjoin hint
  have hle : IntermediateField.extendScalars hAB ≤ IntermediateField.adjoin A (Set.range y) := by
    rw [IntermediateField.extendScalars_le_iff]
    exact IntermediateField.adjoin_le_iff.mpr fun x hx =>
      IntermediateField.subset_adjoin A (Set.range y) hx
  have : FiniteDimensional A (IntermediateField.extendScalars hAB) :=
    Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion_injective hle)
  rw [IntermediateField.relfinrank_eq_finrank_of_le hAB]
  exact Module.finrank_pos

theorem degree_cast_ne_zero (hS : S.SublatticeShiftAndTailConditions) : (S.d : k) ≠ 0 := by
  intro h0
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.toBigradedVariableIdeal.exists_witt_coefficients_of_support_bound
  have hpd : ringChar k ∣ S.d := (CharP.cast_eq_zero_iff k (ringChar k) _).mp h0
  have hd := S.two_le
  have hp0 : ringChar k ≠ 0 := fun hp => by
    rw [hp, zero_dvd_iff] at hpd
    omega
  have hpr : (ringChar k).Prime := (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right hp0
  have ht := hS (ringChar k) hpr (ringChar.Nat.cast_ringChar) Ω y hy
  have hpos := relative_degree_over_projection S (le_of_eq hy.symm)
  have hn := S.pos
  have h1 : ringChar k ≤ S.d ^ S.n :=
    le_trans (Nat.le_of_dvd (by omega) hpd) (Nat.le_self_pow (by omega) _)
  nlinarith

theorem le_ncard_of_contains_roots_unity (N : ℕ) (hN : (N : k) ≠ 0) (U : Set k) (hU : U.Finite)
    (h : ∀ c : k, c ^ N = 1 → c ∈ U) : N ≤ U.ncard := by
  have hsep : (Polynomial.X ^ N - Polynomial.C (1 : k)).Separable :=
    Polynomial.separable_X_pow_sub_C 1 hN one_ne_zero
  have hcard := Polynomial.card_rootSet_eq_natDegree (K := k) hsep (IsAlgClosed.splits _)
  rw [Polynomial.natDegree_X_pow_sub_C] at hcard
  have hsub : (Polynomial.X ^ N - Polynomial.C (1 : k)).rootSet k ⊆ U := by
    intro c hc
    rw [Polynomial.mem_rootSet] at hc
    apply h
    simpa [sub_eq_zero] using hc.2
  have := Set.ncard_le_ncard hsub hU
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hcard] at this
  exact this

theorem homogeneous_of_embedded_interpolant (hS : S.SublatticeShiftAndTailConditions) (h : S.is_metric_interpolant D) (hc : S.embedded_point_condition D) : Hom D := by
  obtain ⟨π, hπ, hu⟩ := (S.toBigradedVariableIdeal.embedded_point_iff_unique_periodic_preimage h).mp hc
  have hfix : S.push^[π] D = D := (hu D h).mpr rfl
  have huniq : ∀ m, ∀ X, S.is_metric_interpolant X → S.push^[π * m] X = D → X = D := by
    intro m
    induction m with
    | zero => intro X _ hX; simpa using hX
    | succ m ih =>
      intro X hX hXD
      have hY : S.is_metric_interpolant (S.push^[π * m] X) :=
        (interpolant_iterate_push_iff_1 S hX.1 hX.2.1 _).mpr hX
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply] at hXD
      exact ih X hX ((hu _ hY).mp hXD)
  have hdk := degree_cast_ne_zero S hS
  let U : Set k := {c | ∃ m, c ^ S.d ^ (π * m) = 1}
  apply homogeneous_of_infinite_scalings D U
  · intro hfin
    have hd := S.two_le
    have hle := le_ncard_of_contains_roots_unity (S.d ^ (π * (U.ncard + 1))) (by exact_mod_cast pow_ne_zero _ hdk) U
      hfin (fun c hc => ⟨_, hc⟩)
    have h2 : U.ncard + 1 ≤ S.d ^ (π * (U.ncard + 1)) :=
      le_trans (Nat.lt_two_pow_self).le
        (le_trans (Nat.pow_le_pow_left hd _)
          (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ hπ)))
    omega
  · rintro c ⟨m, hm⟩ P hP
    have hX : (D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i)) = D := by
      have hpr :
          (D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i)).IsPrime :=
        Ideal.IsPrime.comap _ (hK := h.1)
      have hI : S.I ≤ D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i) :=
        fun Q hQ => h.2.1 (scale_mem_defining_ideal S c hQ)
      have h_loc_12400 : S.push^[π * m]
          (D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i)) = D := by
        rw [iterate_push_comap_scale, hm, Function.iterate_mul, Function.iterate_fixed hfix]
        ext Q
        simp
      refine huniq m _ ?_ h_loc_12400
      exact (interpolant_iterate_push_iff_1 S hpr hI _).mp (h_loc_12400 ▸ h)
    rw [← hX] at hP
    exact hP
theorem aeval_smul_of_homogeneous_5 {ι K : Type} [Field K] [Algebra k K] {P : MvPolynomial ι k} {m : ℕ}
    (hP : P.IsHomogeneous m) (c : K) (y : ι → K) :
    MvPolynomial.aeval (c • y) P = c ^ m * MvPolynomial.aeval y P := by
  classical
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hP.degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

theorem evaluation_condition_smul_3 {K : Type} [Field K] [Algebra k K] {y : S.ι → K} (h : S.power_series_evaluation_condition y) (c : K) :
    S.power_series_evaluation_condition (c • y) := by
  classical
  intro P hP
  rw [ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, ← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [aeval_smul_of_homogeneous_5 (MvPolynomial.homogeneousComponent_isHomogeneous i P)]
  have h2 := h (S.hom P hP i)
  rw [ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker] at h2
  rw [h2, mul_zero]

theorem valuation_le_sup_coordinate_1 {ι Ω : Type} [Fintype ι] [Field Ω] (O : ValuationSubring Ω) (y : ι → Ω)
    (i : ι) : O.valuation (y i) ≤ ValuedFieldExtensions_6.sup_coordinate_valuation O y :=
  Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ i)

theorem valuation_homogeneous_aeval_le {ι Ω : Type} [Fintype ι] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hO : ValuedFieldExtensions_6.Over k O) {P : MvPolynomial ι k} {m : ℕ} (hP : P.IsHomogeneous m) (y : ι → Ω) :
    O.valuation (MvPolynomial.aeval y P) ≤ ValuedFieldExtensions_6.sup_coordinate_valuation O y ^ m := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [map_mul, map_prod, hP.degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum]
  have h1 : O.valuation (algebraMap k Ω (P.coeff d)) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr (hO _)
  have h2 : ∏ i ∈ d.support, O.valuation (y i ^ d i) ≤ ∏ i ∈ d.support, ValuedFieldExtensions_6.sup_coordinate_valuation O y ^ d i :=
    Finset.prod_le_prod fun i _ => by
      rw [map_pow]; exact pow_le_pow_left' (valuation_le_sup_coordinate_1 O y i) _
  calc _ ≤ 1 * ∏ i ∈ d.support, ValuedFieldExtensions_6.sup_coordinate_valuation O y ^ d i := mul_le_mul' h1 h2
    _ = _ := one_mul _

theorem eq_zero_of_left_coordinates_zero {K : Type} [Field K] [Algebra k K] {w : S.ι → K} (h : S.power_series_evaluation_condition w)
    (h0 : ∀ i, w (.inl i) = 0) : w = 0 := by
  classical
  funext i
  rcases i with i | j
  · exact h0 i
  show w (.inr j) = 0
  by_contra hj
  obtain ⟨χ, hχ, h_mem_743⟩ := S.integral j
  have projection_intertwines_matrix : (χ.map ((algebraMap k K).comp MvPolynomial.constantCoeff)).Monic := hχ.map _
  have scaled_root_bound : ∀ c : K,
      (χ.map ((algebraMap k K).comp MvPolynomial.constantCoeff)).IsRoot (c * w (.inr j)) := by
    intro c
    have hc := evaluation_condition_smul_3 S h c h_mem_743
    rw [ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker] at hc
    have hcomp : ((MvPolynomial.aeval (c • w)).toRingHom.comp
        (MvPolynomial.rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom) =
        (algebraMap k K).comp MvPolynomial.constantCoeff := by
      refine RingHom.ext fun P => ?_
      have hz : (c • w) ∘ Sum.inl = (0 : Fin S.n → K) := funext fun i => by simp [h0]
      simp [MvPolynomial.aeval_rename, hz]
    have key := Polynomial.hom_eval₂ χ
      (MvPolynomial.rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
      (MvPolynomial.aeval (c • w)).toRingHom (MvPolynomial.X (Sum.inr j))
    rw [hcomp] at key
    have e1 : (MvPolynomial.aeval (c • w)).toRingHom (χ.eval₂
        (MvPolynomial.rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
        (MvPolynomial.X (Sum.inr j))) = 0 := hc
    have e2 : (MvPolynomial.aeval (R := k) (c • w)).toRingHom (MvPolynomial.X (Sum.inr j)) =
        c * w (.inr j) := by simp
    rw [e1, e2] at key
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    exact key.symm
  haveI : Infinite K := Infinite.of_injective (algebraMap k K) (algebraMap k K).injective
  have hinj : Function.Injective fun c : K => c * w (.inr j) :=
    fun a b hab => mul_right_cancel₀ hj hab
  exact (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨c, rfl⟩; exact scaled_root_bound c)
    (Polynomial.finite_setOfPred_isRoot projection_intertwines_matrix.ne_zero)

theorem exists_nonzero_image_coordinate {K : Type} [Field K] [Algebra k K] {w : S.ι → K} (h : S.power_series_evaluation_condition w) (hw : w ≠ 0) :
    ∃ i, S.cont_diff_at_complex_linear_apply w (.inl i) ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, w (.inl i) ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hw (eq_zero_of_left_coordinates_zero S h hc)
  by_contra hc
  push_neg at hc
  let O' : ValuationSubring (RatFunc K) := (RatFunc.inftyValuation K).valuationSubring
  have hC : ∀ a : K, a ≠ 0 → RatFunc.inftyValuation K (algebraMap K (RatFunc K) a) = 1 :=
    fun a ha => by rw [RatFunc.algebraMap_eq_C]; exact RatFunc.inftyValuation.C K ha
  have h_loc_12522 : ValuedFieldExtensions_6.Over k O' := fun c => by
    rw [Valuation.mem_valuationSubring_iff, IsScalarTower.algebraMap_apply k K (RatFunc K)]
    by_cases hc0 : c = 0
    · simp [hc0]
    · exact (hC _ ((map_ne_zero (algebraMap k K)).mpr hc0)).le
  let w' : S.ι → RatFunc K := (RatFunc.X : RatFunc K) • fun i => algebraMap K (RatFunc K) (w i)
  have hw' : S.power_series_evaluation_condition w' := by
    refine evaluation_condition_smul_3 S ?_ _
    intro P hP
    have := h hP
    rw [ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker] at this ⊢
    rw [show (fun i => algebraMap K (RatFunc K) (w i)) = algebraMap K (RatFunc K) ∘ w from rfl,
      MvPolynomial.aeval_algebraMap_apply, this, map_zero]
  have h_loc_23654 := S.pole (RatFunc K) w' O' h_loc_12522 hw'
  have hl : ValuedFieldExtensions_6.sup_coordinate_valuation O' (fun i => MvPolynomial.aeval w' (S.F (.inl i))) ≤ 1 := by
    refine Finset.sup_le fun i _ => ?_
    show O'.valuation (MvPolynomial.aeval ((RatFunc.X : RatFunc K) •
      fun i => algebraMap K (RatFunc K) (w i)) (S.F (.inl i))) ≤ 1
    rw [aeval_smul_of_homogeneous_5 (S.induced_element_map _),
      show (fun i => algebraMap K (RatFunc K) (w i)) = algebraMap K (RatFunc K) ∘ w from rfl,
      MvPolynomial.aeval_algebraMap_apply]
    have : MvPolynomial.aeval w (S.F (.inl i)) = 0 := hc i
    rw [this, map_zero, mul_zero, map_zero]
    exact zero_le'
  have hr : 1 < O'.valuation (w' (.inl i₀)) := by
    rw [← not_le, O'.valuation_le_one_iff, Valuation.mem_valuationSubring_iff]
    simp only [w', Pi.smul_apply, smul_eq_mul, map_mul, RatFunc.inftyValuation.X, hC _ hi₀, mul_one]
    simp
  have hr' : 1 < ValuedFieldExtensions_6.sup_coordinate_valuation O' fun i => w' (.inl i) :=
    hr.trans_le (valuation_le_sup_coordinate_1 O' (fun i => w' (.inl i)) i₀)
  rw [max_eq_left hl, max_eq_right hr'.le] at h_loc_23654
  exact (one_lt_pow' hr' (by have := S.two_le; omega)).ne h_loc_23654

theorem exists_residue_field_point {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hO : ValuedFieldExtensions_6.Over k O) (z : ι → Ω) (hz : ∀ i, z i ∈ O) :
    ∃ (κ : Type) (_ : Field κ) (_ : Algebra k κ) (w : ι → κ), ∀ P : MvPolynomial ι k,
      MvPolynomial.aeval w P = 0 ↔ O.valuation (MvPolynomial.aeval z P) < 1 := by
  let φ : k →+* O := (algebraMap k Ω).codRestrict O hO
  let r : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  letI : Algebra k (IsLocalRing.ResidueField O) := (r.comp φ).toAlgebra
  let z' : ι → O := fun i => ⟨z i, hz i⟩
  refine ⟨IsLocalRing.ResidueField O, inferInstance, this, fun i => r (z' i), fun P => ?_⟩
  have e1 : MvPolynomial.aeval (fun i => r (z' i)) P = r (MvPolynomial.eval₂ φ z' P) := by
    rw [MvPolynomial.eval₂_comp_left]; rfl
  have e2 : ((MvPolynomial.eval₂ φ z' P : O) : Ω) = MvPolynomial.aeval z P := by
    rw [MvPolynomial.aeval_def]
    exact MvPolynomial.eval₂_comp_left O.subtype φ z' P
  rw [e1, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, e2]

theorem inv_mul_compare_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≠ 0) :
    (a⁻¹ * b ≤ 1 ↔ b ≤ a) ∧ (1 ≤ a⁻¹ * b ↔ a ≤ b) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · calc b = a * (a⁻¹ * b) := by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      _ ≤ a * 1 := mul_le_mul' le_rfl h
      _ = a := mul_one a
  · calc a⁻¹ * b ≤ a⁻¹ * a := mul_le_mul' le_rfl h
      _ = 1 := inv_mul_cancel₀ ha
  · calc a = a * 1 := (mul_one a).symm
      _ ≤ a * (a⁻¹ * b) := mul_le_mul' le_rfl h
      _ = b := by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  · calc 1 = a⁻¹ * a := (inv_mul_cancel₀ ha).symm
      _ ≤ a⁻¹ * b := mul_le_mul' le_rfl h

theorem exists_lift_preserving_sup_valuation {Ω : Type} [Field Ω] [Algebra k Ω] {y : S.ι → Ω} (h : S.power_series_evaluation_condition y) (O : ValuationSubring Ω) (hO : Over k O) :
    sup_coordinate_valuation O (S.cont_diff_at_complex_linear_apply y) = sup_coordinate_valuation O y ^ S.d ∧ sup_coordinate_valuation O (fun i => y (.inl i)) = sup_coordinate_valuation O y := by
  classical
  haveI : Nonempty S.ι := ⟨.inl ⟨0, S.pos⟩⟩
  have hsup : ∀ z : S.ι → Ω, ∃ i, O.valuation (z i) = ValuedFieldExtensions_6.sup_coordinate_valuation O z := fun z => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => O.valuation (z i))
    exact ⟨i, hi.symm⟩
  obtain ⟨i, hi⟩ := hsup y
  have hnorm : y i ≠ 0 → ∃ (κ : Type) (_ : Field κ) (_ : Algebra k κ) (w : S.ι → κ), S.power_series_evaluation_condition w ∧
      (∀ j, w j = 0 ↔ O.valuation (y j) < O.valuation (y i)) ∧ ∀ j,
        (S.cont_diff_at_complex_linear_apply w j = 0 ↔ O.valuation (S.cont_diff_at_complex_linear_apply y j) < O.valuation (y i) ^ S.d) := by
    intro hyi
    have wed_100 : O.valuation (y i) ≠ 0 := by simpa using hyi
    have com_102 : ∀ j, O.valuation (((y i)⁻¹ • y) j) = (O.valuation (y i))⁻¹ * O.valuation (y j) :=
      fun j => by simp
    have hz : ∀ j, ((y i)⁻¹ • y) j ∈ O := fun j => by
      rw [← O.valuation_le_one_iff, com_102, (inv_mul_compare_one wed_100).1]
      exact hi ▸ valuation_le_sup_coordinate_1 O y j
    obtain ⟨κ, _, _, w, hw⟩ := exists_residue_field_point O hO _ hz
    have h_mem_1067 : S.power_series_evaluation_condition w := fun P hP => by
      have h1 := evaluation_condition_smul_3 S h (y i)⁻¹ hP
      rw [ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker] at h1 ⊢
      rw [hw, h1, map_zero]
      exact zero_lt_one
    refine ⟨κ, inferInstance, inferInstance, w, h_mem_1067, fun j => ?_, fun j => ?_⟩
    · have := hw (MvPolynomial.X j)
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, com_102] at this
      rw [this, ← not_le, ← not_le, (inv_mul_compare_one wed_100).2]
    · have := hw (S.F j)
      have hs : MvPolynomial.aeval ((y i)⁻¹ • y) (S.F j) = (y i)⁻¹ ^ S.d * S.cont_diff_at_complex_linear_apply y j :=
        aeval_smul_of_homogeneous_5 (S.induced_element_map j) _ _
      have hv' : O.valuation (y i) ^ S.d ≠ 0 := pow_ne_zero _ wed_100
      rw [hs, map_mul, map_pow, map_inv₀, inv_pow] at this
      exact this.trans (by rw [← not_le, ← not_le, (inv_mul_compare_one hv').2])
  have h2 : ValuedFieldExtensions_6.sup_coordinate_valuation O (fun i => y (.inl i)) = ValuedFieldExtensions_6.sup_coordinate_valuation O y := by
    refine le_antisymm (Finset.sup_le fun j _ => valuation_le_sup_coordinate_1 O y (.inl j)) ?_
    rw [← hi]
    by_contra hlt
    push_neg at hlt
    have hyi : y i ≠ 0 := fun h0 => by simp [h0] at hlt
    obtain ⟨κ, _, _, w, h_mem_1067, hw, -⟩ := hnorm hyi
    have h0 : w = 0 := eq_zero_of_left_coordinates_zero S h_mem_1067 fun j =>
      (hw _).mpr ((valuation_le_sup_coordinate_1 O (fun i => y (.inl i)) j).trans_lt hlt)
    exact lt_irrefl _ ((hw i).mp (by rw [h0]; rfl))
  refine ⟨le_antisymm (Finset.sup_le fun j _ => valuation_homogeneous_aeval_le O hO (S.induced_element_map j) y) ?_, h2⟩
  rw [← hi]
  by_cases hyi : y i = 0
  · rw [hyi, map_zero, zero_pow (by have := S.two_le; omega)]
    exact zero_le'
  obtain ⟨κ, _, _, w, h_mem_1067, hw, hF⟩ := hnorm hyi
  have hw0 : w ≠ 0 := fun h0 => lt_irrefl _ ((hw i).mp (by rw [h0]; rfl))
  obtain ⟨j, hj⟩ := exists_nonzero_image_coordinate S h_mem_1067 hw0
  exact (not_lt.mp fun hlt => hj ((hF _).mpr hlt)).trans (valuation_le_sup_coordinate_1 O _ _)
end ValuedFieldExtensions_6.DerivationEmbeddingInvariance
