module
public import P.UniformModelCondition_M38986
public import P.SmoothHomogeneousPresentation_M58529
public import P.AnalyticNumberFieldProperty_M50897
public import P.AnalyticFinitenessPrinciple_M79849
public import P.MatrixFunctionBoundHolds_M63911
public import P.MatrixDifferentialEstimate_M39149
public import P.AnalyticDedekindEstimate_M85321
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory

private lemma twisted_theta_ideal_refl {g : ℕ} (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) :
    twisted_theta_relation_ideal L i τ M (Equiv.refl _) (fun _ => 1) = period_relation_ideal L i τ M := by
  unfold twisted_theta_relation_ideal period_relation_ideal
  congr 2
  funext c z
  simp

private lemma smooth_homogeneous_presentation_of_compatible {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    {L : Type} [Field L] {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F} (hρ : period_evaluation_compatible L i τ M F ρ) :
    IntermediateFieldDifferential.SmoothHomogeneousPresentation i τ ρ :=
  ⟨hρ, fun c => differentiableOn_univ.mp (matrix_function_bound_holds g M τ hτ c).differentiableOn,
    analytic_number_field_property matrix_function_bound_holds analytic_finiteness_principle g M τ hτ L i⟩

section Lift

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L L' : Type} [Field L] [Field L']
  [Algebra L L'] {i : L →+* ℂ} {i' : L' →+* ℂ} {F F' : Type} [Field F] [Field F'] [Algebra L F]
  [Algebra L' F'] {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F}
  {ρ' : MvPolynomial (Der_100 g M) L' →ₐ[L'] F'}

private lemma complex_polynomial_evaluation_map (hi : i'.comp (algebraMap L L') = i)
    (P : MvPolynomial (Der_100 g M) L) (z : Fin g → ℂ) :
    IntermediateFieldDifferential.complex_polynomial_evaluation i' τ (MvPolynomial.map (algebraMap L L') P) z =
      IntermediateFieldDifferential.complex_polynomial_evaluation i τ P z := by
  simp only [IntermediateFieldDifferential.complex_polynomial_evaluation, twisted_theta_evaluation, MvPolynomial.eval₂_map, hi]

private lemma map_mem_period_ideal_iff (hi : i'.comp (algebraMap L L') = i)
    (P : MvPolynomial (Der_100 g M) L) :
    MvPolynomial.map (algebraMap L L') P ∈ period_relation_ideal L' i' τ M ↔
      P ∈ period_relation_ideal L i τ M := by
  simp only [period_relation_ideal, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
    RingHom.comp_assoc, hi]

private lemma mapped_evaluation_zero_iff (hi : i'.comp (algebraMap L L') = i)
    (hρ : period_evaluation_compatible L i τ M F ρ) (h_loc_17569 : period_evaluation_compatible L' i' τ M F' ρ')
    (P : MvPolynomial (Der_100 g M) L) :
    ρ' (MvPolynomial.map (algebraMap L L') P) = 0 ↔ ρ P = 0 := by
  rw [← RingHom.mem_ker, ← RingHom.mem_ker, show RingHom.ker ρ' = _ from h_loc_17569,
    show RingHom.ker ρ = _ from hρ]
  exact map_mem_period_ideal_iff hi P

private def evaluation_field_transfer (hM : 0 < M) (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F)
    (ρ' : MvPolynomial (Der_100 g M) L' →ₐ[L'] F') (k : evaluation_field hM ρ) : F' :=
  ρ' (MvPolynomial.map (algebraMap L L') (IntermediateFieldDifferential.exists_local_quotient_1 k).choose) /
    ρ' (MvPolynomial.map (algebraMap L L') (IntermediateFieldDifferential.exists_local_quotient_1 k).choose_spec.choose)

private lemma degree_bound_of_ratio {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : period_evaluation_compatible L i τ M F ρ) (h_loc_17569 : period_evaluation_compatible L' i' τ M F' ρ')
    (k : evaluation_field hM ρ) {P Q : MvPolynomial (Der_100 g M) L} (hQ : ρ Q ≠ 0)
    (hk : (k : F) = ρ P / ρ Q) :
    evaluation_field_transfer hM ρ ρ' k = ρ' (MvPolynomial.map (algebraMap L L') P) /
      ρ' (MvPolynomial.map (algebraMap L L') Q) := by
  unfold evaluation_field_transfer
  generalize_proofs h
  obtain ⟨h_monic_37, hk₀⟩ := h.choose_spec.choose_spec
  have h_loc_13759 := (mapped_evaluation_zero_iff hi hρ h_loc_17569 h.choose_spec.choose).not.mpr h_monic_37
  have hQ' := (mapped_evaluation_zero_iff hi hρ h_loc_17569 Q).not.mpr hQ
  rw [div_eq_div_iff h_loc_13759 hQ']
  have h1 : ρ (h.choose * Q - P * h.choose_spec.choose) = 0 := by
    have h2 := hk₀.symm.trans hk
    rw [div_eq_div_iff h_monic_37 hQ] at h2
    rw [map_sub, map_mul, map_mul, h2, sub_self]
  have h3 := (mapped_evaluation_zero_iff hi hρ h_loc_17569 _).mpr h1
  simp only [map_sub, map_mul, sub_eq_zero] at h3
  exact h3

private def evaluation_field_hom {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : period_evaluation_compatible L i τ M F ρ) (h_loc_17569 : period_evaluation_compatible L' i' τ M F' ρ') :
    evaluation_field hM ρ →+* F' where
  toFun := evaluation_field_transfer hM ρ ρ'
  map_one' := by
    change evaluation_field_transfer hM ρ ρ' 1 = 1
    rw [degree_bound_of_ratio hi hρ h_loc_17569 1 (P := 1) (Q := 1) (by simp) (by simp)]
    simp
  map_mul' a b := by
    change evaluation_field_transfer hM ρ ρ' (a * b) = evaluation_field_transfer hM ρ ρ' a * evaluation_field_transfer hM ρ ρ' b
    obtain ⟨P, Q, hQ, ha⟩ := IntermediateFieldDifferential.exists_local_quotient_1 a
    obtain ⟨P', Q', hQ', hb⟩ := IntermediateFieldDifferential.exists_local_quotient_1 b
    rw [degree_bound_of_ratio hi hρ h_loc_17569 a hQ ha, degree_bound_of_ratio hi hρ h_loc_17569 b hQ' hb,
      degree_bound_of_ratio hi hρ h_loc_17569 (a * b) (P := P * P') (Q := Q * Q') (by simpa using mul_ne_zero hQ hQ')
        (by rw [IntermediateField.coe_mul, ha, hb, map_mul, map_mul, mul_div_mul_comm])]
    simp only [map_mul, mul_div_mul_comm]
  map_zero' := by
    change evaluation_field_transfer hM ρ ρ' 0 = 0
    rw [degree_bound_of_ratio hi hρ h_loc_17569 0 (P := 0) (Q := 1) (by simp) (by simp)]
    simp
  map_add' a b := by
    change evaluation_field_transfer hM ρ ρ' (a + b) = evaluation_field_transfer hM ρ ρ' a + evaluation_field_transfer hM ρ ρ' b
    obtain ⟨P, Q, hQ, ha⟩ := IntermediateFieldDifferential.exists_local_quotient_1 a
    obtain ⟨P', Q', hQ', hb⟩ := IntermediateFieldDifferential.exists_local_quotient_1 b
    have h_monic_31 := (mapped_evaluation_zero_iff hi hρ h_loc_17569 Q).not.mpr hQ
    have h_loc_24707 := (mapped_evaluation_zero_iff hi hρ h_loc_17569 Q').not.mpr hQ'
    rw [degree_bound_of_ratio hi hρ h_loc_17569 a hQ ha, degree_bound_of_ratio hi hρ h_loc_17569 b hQ' hb,
      degree_bound_of_ratio hi hρ h_loc_17569 (a + b) (P := P * Q' + P' * Q) (Q := Q * Q')
        (by simpa using mul_ne_zero hQ hQ')
        (by rw [IntermediateField.coe_add, ha, hb, div_add_div _ _ hQ hQ']; simp only [map_add,
          map_mul]; ring),
      div_add_div _ _ h_monic_31 h_loc_24707]
    simp only [map_add, map_mul]
    ring

private lemma evaluation_compatible_of_extension {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : period_evaluation_compatible L i τ M F ρ) (h_loc_17569 : period_evaluation_compatible L' i' τ M F' ρ') (a : L) :
    evaluation_field_hom (hM := hM) hi hρ h_loc_17569 (algebraMap L (evaluation_field hM ρ) a) =
      algebraMap L' F' (algebraMap L L' a) := by
  change evaluation_field_transfer hM ρ ρ' _ = _
  rw [degree_bound_of_ratio hi hρ h_loc_17569 _ (P := C a) (Q := 1) (by simp) (by simp [MvPolynomial.algHom_C])]
  simp [MvPolynomial.algHom_C]

private lemma evaluation_compatible_of_mem {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : period_evaluation_compatible L i τ M F ρ) (h_loc_17569 : period_evaluation_compatible L' i' τ M F' ρ') (c : Der_100 g M)
    (hx : ρ (X c) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ∈ evaluation_field hM ρ) :
    evaluation_field_hom (hM := hM) hi hρ h_loc_17569 ⟨_, hx⟩ =
      ρ' (X c) / ρ' (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) := by
  change evaluation_field_transfer hM ρ ρ' _ = _
  by_cases h0 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : MvPolynomial (Der_100 g M) L) = 0
  · have h_loc_23187 := (mapped_evaluation_zero_iff hi hρ h_loc_17569 _).mpr h0
    rw [MvPolynomial.map_X] at h_loc_23187
    rw [degree_bound_of_ratio hi hρ h_loc_17569 _ (P := 0) (Q := 1) (by simp) (by simp [h0]), h_loc_23187]
    simp
  · rw [degree_bound_of_ratio hi hρ h_loc_17569 _ h0 rfl]
    simp only [MvPolynomial.map_X]

private lemma map_mem_evaluation_field {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : period_evaluation_compatible L i τ M F ρ) (h_loc_17569 : period_evaluation_compatible L' i' τ M F' ρ')
    (k : evaluation_field hM ρ) : evaluation_field_hom hi hρ h_loc_17569 k ∈ evaluation_field hM ρ' := by
  obtain ⟨x, hx⟩ := k
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    have h := evaluation_compatible_of_mem (hM := hM) hi hρ h_loc_17569 c (IntermediateField.subset_adjoin L _ ⟨c, rfl⟩)
    have hmem : ρ' (X c) / ρ' (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ∈
        evaluation_field hM ρ' := IntermediateField.subset_adjoin L' _ ⟨c, rfl⟩
    rw [← h] at hmem
    exact hmem
  | algebraMap a =>
    rw [show (⟨algebraMap L F a, _⟩ : evaluation_field hM ρ) =
      algebraMap L (evaluation_field hM ρ) a from rfl, evaluation_compatible_of_extension hi hρ h_loc_17569]
    exact IntermediateField.algebraMap_mem _ _
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, _⟩ : evaluation_field hM ρ) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add]
    exact add_mem ihx ihy
  | inv x hx ih =>
    rw [show (⟨x⁻¹, _⟩ : evaluation_field hM ρ) = (⟨x, hx⟩)⁻¹ from rfl, map_inv₀]
    exact inv_mem ih
  | mul x y hx hy ihx ihy =>
    rw [show (⟨x * y, _⟩ : evaluation_field hM ρ) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul]
    exact mul_mem ihx ihy

private def evaluation_field_map {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : period_evaluation_compatible L i τ M F ρ) (h_loc_17569 : period_evaluation_compatible L' i' τ M F' ρ') :
    evaluation_field hM ρ →+* evaluation_field hM ρ' :=
  (evaluation_field_hom hi hρ h_loc_17569).codRestrict _ (map_mem_evaluation_field hi hρ h_loc_17569)

private lemma complex_coordinate_map {hM : 0 < M} (hτ : Siegel_1 τ)
    (hi : i'.comp (algebraMap L L') = i)
    (hρ : period_evaluation_compatible L i τ M F ρ) (h_loc_17569 : period_evaluation_compatible L' i' τ M F' ρ')
    (k : evaluation_field hM ρ) :
    ∀ᵐ z, IntermediateFieldDifferential.complex_coordinate_function i' τ ρ' ((evaluation_field_map hi hρ h_loc_17569 k : _) : F') z =
      IntermediateFieldDifferential.complex_coordinate_function i τ ρ (k : F) z := by
  obtain ⟨P, Q, hQ, hk⟩ := IntermediateFieldDifferential.exists_local_quotient_1 k
  have hQ' := (mapped_evaluation_zero_iff hi hρ h_loc_17569 Q).not.mpr hQ
  have h1 := IntermediateFieldDifferential.evaluation_div (smooth_homogeneous_presentation_of_compatible hτ hρ) hQ hk
  have h2 := IntermediateFieldDifferential.evaluation_div (smooth_homogeneous_presentation_of_compatible hτ h_loc_17569) hQ'
    (k := ((evaluation_field_map hi hρ h_loc_17569 k : _) : F')) (degree_bound_of_ratio hi hρ h_loc_17569 k hQ hk)
  refine IntermediateFieldDifferential.ae_of_eventually ?_
  filter_upwards [h1, h2] with z coordinate_height_bound_one hz2
  rw [hz2.2, coordinate_height_bound_one.2, complex_polynomial_evaluation_map hi, complex_polynomial_evaluation_map hi]

end Lift

private lemma algebraic_base_change_finite_extension {L L' K K' : Type} [Field L] [Field L'] [Field K]
    [Field K'] [CharZero K] [Algebra L L'] [Algebra L K] [Algebra L' K'] [Algebra K K']
    [FiniteDimensional K K'] [Algebra.IsAlgebraic L L']
    (hΦ : ∀ a, algebraMap K K' (algebraMap L K a) = algebraMap L' K' (algebraMap L L' a))
    {n : ℕ} (r : Fin n → K) (e' : Fin n → K') (halg : ∀ j, IsAlgebraic L' (e' j)) (eva_108 : e' ≠ 0)
    (hsum : ∑ j, e' j * algebraMap K K' (r j) = 0) :
    ∃ e : Fin n → K, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧ ∑ j, e j * r j = 0 := by
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun a => (hΦ a).symm
  obtain ⟨j₀, degree_budget⟩ := Function.ne_iff.mp eva_108
  have h_loc_22898 : ∀ j, IsAlgebraic L (e' j) := fun j => (halg j).restrictScalars L
  have hint : ∀ j, IsIntegral L ((e' j₀)⁻¹ * e' j) := fun j =>
    isAlgebraic_iff_isIntegral.mp ((IsAlgebraic.inv_iff.mpr (h_loc_22898 j₀)).mul (h_loc_22898 j))
  refine ⟨fun j => Algebra.trace K K' ((e' j₀)⁻¹ * e' j),
    fun j => (Algebra.isIntegral_trace (hint j)).isAlgebraic, ?_, ?_⟩
  · intro h
    have h1 := congr_fun h j₀
    simp only [inv_mul_cancel₀ degree_budget, Pi.zero_apply] at h1
    rw [← map_one (algebraMap K K'), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one,
      Nat.cast_eq_zero] at h1
    exact Module.finrank_pos.ne' h1
  · have h1 : ∑ j, Algebra.trace K K' ((e' j₀)⁻¹ * e' j) * r j =
        Algebra.trace K K' ((e' j₀)⁻¹ * ∑ j, e' j * algebraMap K K' (r j)) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, ← smul_eq_mul (r j), ← LinearMap.map_smul, Algebra.smul_def]
      ring_nf
    rw [h1, hsum, mul_zero, map_zero]

private lemma finite_base_change_comparison {L L' K K' : Type} [Field L] [Field L'] [Field K]
    [Field K'] [Algebra L L'] [Algebra L K] [Algebra L' K'] [Algebra K K']
    [FiniteDimensional L L']
    (hΦ : ∀ a, algebraMap K K' (algebraMap L K a) = algebraMap L' K' (algebraMap L L' a))
    (htop : ∀ y : K', y ∈ IntermediateField.adjoin K (Set.range (algebraMap L' K'))) :
    FiniteDimensional K K' := by
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun a => (hΦ a).symm
  let b := Module.finBasis L L'
  let T := IntermediateField.adjoin K (Set.range fun k => algebraMap L' K' (b k))
  have : FiniteDimensional K T := IntermediateField.finiteDimensional_adjoin fun x hx => by
    obtain ⟨k, rfl⟩ := hx
    exact ((Algebra.IsIntegral.isIntegral (R := L) (b k)).algebraMap).tower_top
  have hle : IntermediateField.adjoin K (Set.range (algebraMap L' K')) ≤ T := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun k _ => ?_
    rw [Algebra.smul_def, map_mul, ← hΦ]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩)
  have hT : T = ⊤ := eq_top_iff.mpr fun y _ => hle (htop y)
  have : FiniteDimensional K (⊤ : IntermediateField K K') := hT ▸ inferInstance
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

private lemma exists_number_field_extension_embedding (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (N : ℕ) [NeZero N] :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L')
      (_ : FiniteDimensional L L') (i' : L' →+* ℂ),
      i'.comp (algebraMap L L') = i ∧ ∃ ζ : L', IsPrimitiveRoot ζ N := by
  let _ : Algebra L ℂ := i.toAlgebra
  have : FiniteDimensional L (CyclotomicField N L) :=
    IsCyclotomicExtension.finiteDimensional {N} L (CyclotomicField N L)
  let φ : CyclotomicField N L →ₐ[L] ℂ := IsAlgClosed.lift
  exact ⟨CyclotomicField N L, inferInstance, inferInstance, inferInstance, inferInstance,
    φ.toRingHom, RingHom.ext fun a => φ.commutes a,
    IsCyclotomicExtension.zeta N L _, IsCyclotomicExtension.zeta_spec N L _⟩

private lemma period_evaluation_compatibility_1 {g : ℕ} (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (hP : (period_relation_ideal L i τ M).IsPrime) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F)
      (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F), period_evaluation_compatible L i τ M F ρ := by
  have := hP
  refine ⟨FractionRing (MvPolynomial (Der_100 g M) L ⧸ period_relation_ideal L i τ M),
    inferInstance, inferInstance,
    (IsScalarTower.toAlgHom L (MvPolynomial (Der_100 g M) L ⧸ period_relation_ideal L i τ M)
      (FractionRing (MvPolynomial (Der_100 g M) L ⧸ period_relation_ideal L i τ M))).comp
      (Ideal.Quotient.mkₐ L (period_relation_ideal L i τ M)), ?_⟩
  show RingHom.ker _ = _
  ext P
  rw [RingHom.mem_ker, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk,
    IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

private lemma theta_coordinates_of_embedding {g M : ℕ} (hM : 0 < M) (h_arg_5090 : finite_rank_measure_condition_1 g M hM)
    (h_arg_13165 : genus_measure_bound g M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {y : Der_100 g M → L}
    (hy : embedded_coordinate_condition i (theta_value_at_level M τ) y) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F} (hρ : period_evaluation_compatible L i τ M F ρ)
    {L' : Type} [Field L'] [NumberField L'] [Algebra L L'] [FiniteDimensional L L']
    {i' : L' →+* ℂ} (hi : i'.comp (algebraMap L L') = i)
    (hζ : ∃ ζ : L', IsPrimitiveRoot ζ (M ^ 2)) {F' : Type} [Field F'] [Algebra L' F']
    {ρ' : MvPolynomial (Der_100 g M) L' →ₐ[L'] F'} (h_loc_17569 : period_evaluation_compatible L' i' τ M F' ρ')
    {n : ℕ} (r : Fin n → evaluation_field hM ρ) (c : Fin n → ℂ) (hc : c ≠ 0)
    (hz : ∀ᵐ z, ∑ j, c j * twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ
      ((r j : evaluation_field hM ρ) : F) z = 0) :
    ∃ e : Fin n → evaluation_field hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
      ∑ j, e j * r j = 0 := by
  have hy' : embedded_coordinate_condition i' (theta_value_at_level M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    exact ⟨κ, by rw [hκ, ← hi]; rfl⟩
  have h_loc_20176 : period_relation_ideal_base_change L' i' τ M := by
    refine le_antisymm ?_ (h_arg_13165 τ hτ L' i' _ hy' hζ)
    rw [Ideal.map_le_iff_le_comap]
    intro P hP
    rw [Ideal.mem_comap]
    simp only [period_relation_ideal, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_map, RingHom.comp_id] at hP ⊢
    exact hP
  have hz' : ∀ᵐ z, ∑ j, c j * twisted_period_evaluation i' τ (Equiv.refl _) (fun _ => 1) ρ'
      ((evaluation_field_map hi hρ h_loc_17569 (r j) : evaluation_field hM ρ') : F') z = 0 := by
    have szp_100 := ae_all_iff.mpr fun j => complex_coordinate_map hτ hi hρ h_loc_17569 (r j)
    filter_upwards [hz, szp_100] with z coordinate_height_bound_one hz2
    simp only [IntermediateFieldDifferential.complex_coordinate_function] at hz2
    simp only [hz2]
    exact coordinate_height_bound_one
  have exists_det_difference_representation : RingHom.ker ρ' = twisted_theta_relation_ideal L' i' τ M (Equiv.refl _) (fun _ => 1) := by
    rw [twisted_theta_ideal_refl]
    exact h_loc_17569
  obtain ⟨e', halg, eva_108, hsum⟩ := h_arg_5090 τ hτ L' i' _ hy' h_loc_20176 F' ρ' h_loc_17569 i' τ (Equiv.refl _)
    (fun _ => 1) hτ (fun _ => norm_one) exists_det_difference_representation n (fun j => evaluation_field_map hi hρ h_loc_17569 (r j)) c hc hz'
  let _ : Algebra (evaluation_field hM ρ) (evaluation_field hM ρ') :=
    (evaluation_field_map hi hρ h_loc_17569).toAlgebra
  have hΦ : ∀ a, algebraMap (evaluation_field hM ρ) (evaluation_field hM ρ')
      (algebraMap L (evaluation_field hM ρ) a) =
      algebraMap L' (evaluation_field hM ρ') (algebraMap L L' a) := fun a =>
    Subtype.ext (evaluation_compatible_of_extension hi hρ h_loc_17569 a)
  have htop : ∀ y : evaluation_field hM ρ', y ∈ IntermediateField.adjoin
      (evaluation_field hM ρ) (Set.range (algebraMap L' (evaluation_field hM ρ'))) := by
    rintro ⟨x, hx⟩
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      convert IntermediateField.algebraMap_mem _
        (⟨_, IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : evaluation_field hM ρ) using 1
      exact Subtype.ext (evaluation_compatible_of_mem hi hρ h_loc_17569 c _).symm
    | algebraMap a => exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
    | add x y hx hy ihx ihy => exact add_mem ihx ihy
    | inv x hx ih => exact inv_mem ih
    | mul x y hx hy ihx ihy => exact mul_mem ihx ihy
  have := finite_base_change_comparison hΦ htop
  have : CharZero (evaluation_field hM ρ) :=
    charZero_of_injective_algebraMap (algebraMap L (evaluation_field hM ρ)).injective
  exact algebraic_base_change_finite_extension hΦ r e' halg eva_108 hsum

theorem number_field_measure_condition_2 : uniform_model_number_field_measure_hypothesis := by
  intro h_loc_14065 h_loc_24236 g
  obtain ⟨M₁, hM₁, h_arg_5090⟩ := h_loc_14065 g
  obtain ⟨M₂, hM₂, h_arg_13165⟩ := h_loc_24236 g
  refine ⟨Nat.lcm M₁ M₂, Nat.lcm_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ n r c hc hz => ?_⟩
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  obtain ⟨L', _, _, _, _, i', hi, hζ⟩ := exists_number_field_extension_embedding L i (M ^ 2)
  obtain ⟨F', _, _, ρ', h_loc_17569⟩ := period_evaluation_compatibility_1 L' i' τ M
    (analytic_dedekind_estimate matrix_differential_estimate_1 g M L' i' τ hτ)
  exact theta_coordinates_of_embedding hM (h_arg_5090 M hM ((Nat.dvd_lcm_left M₁ M₂).trans hdvd))
    (h_arg_13165 M hM ((Nat.dvd_lcm_right M₁ M₂).trans hdvd)) hτ hy hρ hi hζ h_loc_17569 r c hc hz

end w_arith.AbelianHeights_1
