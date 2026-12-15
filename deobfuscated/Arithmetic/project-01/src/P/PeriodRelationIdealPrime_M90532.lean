module
public import P.PeriodNeighborhood_M54826
import P.DifferentiableThetaValue_M59562

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

private theorem theta_eval_as_function {k : Type} [Field k] (s : k →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (p : MvPolynomial (Der_100 g M) k) :
    Differentiable ℂ (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => the_102 M τ z c) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C]; exact differentiable_const (s a)
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p c hp =>
    rw [map_mul, eval₂Hom_X']
    exact hp.mul (ComplexDifferentialRank.differentiable_theta_value hτ.2 c)

private theorem period_relation_ideal_prime {k : Type} [Field k] (s : k →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) : (period_relation_ideal k s τ M).IsPrime := by
  refine ⟨fun h => ?_, fun {p q} hpq => ?_⟩
  · have h1 := congrFun (RingHom.mem_ker.mp ((Ideal.eq_top_iff_one _).mp h)) 0
    simp at h1
  · simp only [period_relation_ideal, RingHom.mem_ker, map_mul] at hpq ⊢
    by_contra! h
    obtain ⟨hp, hq⟩ := h
    have ex : ∀ f : (Fin g → ℂ) → ℂ, f ≠ 0 → ∃ z, f z ≠ 0 := fun f hf => by
      by_contra! h'
      exact hf (funext h')
    have h1 := ComplexDifferentialRank.ae_ne_zero_of_differentiable_1
      (theta_eval_as_function s hτ p) (ex _ hp)
    have h2 := ComplexDifferentialRank.ae_ne_zero_of_differentiable_1
      (theta_eval_as_function s hτ q) (ex _ hq)
    obtain ⟨z, coordinate_height_bound_one, hz2⟩ := (h1.and h2).exists
    exact mul_ne_zero coordinate_height_bound_one hz2 (congrFun hpq z)

private theorem period_relation_ideal_eq_comap {k : Type} [Field k] (s : k →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    period_relation_ideal k s τ M =
      Ideal.comap (MvPolynomial.map s) (period_relation_ideal ℂ (RingHom.id ℂ) τ M) := by
  ext p
  simp only [period_relation_ideal, Ideal.mem_comap, RingHom.mem_ker, coe_eval₂Hom, eval₂_map,
    RingHom.comp_id]

private theorem algebraic_field_embedding_compatibility {L L₁ K K₁ : Type} [Field L] [NumberField L]
    [Field L₁] [NumberField L₁] [Field K] [Field K₁] [Algebra L L₁]
    (b : L →+* K) (c : L₁ →+* K₁) (φ : K →+* K₁) (hφ : φ.comp b = c.comp (algebraMap L L₁))
    (halg : ∀ k : K, (letI := b.toAlgebra; IsAlgebraic L k) → k ∈ Set.range b) :
    letI := b.toAlgebra; letI := c.toAlgebra
    ∀ (n : ℕ) (x : Fin n → K), LinearIndependent L x → LinearIndependent L₁ (φ ∘ x) := by
  let := b.toAlgebra
  let := c.toAlgebra
  intro n x hx
  let : Algebra L K₁ := (c.comp (algebraMap L L₁)).toAlgebra
  have : IsScalarTower L L₁ K₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let h_loc_21634 : K →ₐ[L] K₁ := { φ with commutes' := fun a => RingHom.congr_fun hφ a }
  let A : IntermediateField L K₁ := h_loc_21634.fieldRange
  have : FiniteDimensional L L₁ := Module.Finite.of_restrictScalars_finite ℚ L L₁
  let pb := Field.powerBasisOfFiniteOfSeparable L L₁
  have hint : IsIntegral L (algebraMap L₁ K₁ pb.gen) :=
    (Algebra.IsIntegral.isIntegral pb.gen).map (IsScalarTower.toAlgHom L L₁ K₁)
  have hintA : IsIntegral A (algebraMap L₁ K₁ pb.gen) := hint.tower_top
  have hdvd : minpoly A (algebraMap L₁ K₁ pb.gen) ∣
      (minpoly L pb.gen).map (algebraMap L A) := by
    rw [← minpoly.algHom_eq (IsScalarTower.toAlgHom L L₁ K₁) (algebraMap L₁ K₁).injective pb.gen]
    exact minpoly.dvd_map_of_isScalarTower L A _
  have hcoeff : ∀ j, (minpoly A (algebraMap L₁ K₁ pb.gen)).coeff j ∈
      Set.range (algebraMap L A) := by
    intro j
    have hj := Polynomial.isIntegral_coeff_of_dvd _ _
      (minpoly.monic (Algebra.IsIntegral.isIntegral pb.gen)) (minpoly.monic hintA) hdvd j
    obtain ⟨k, hk⟩ := AlgHom.mem_fieldRange.mp ((minpoly A (algebraMap L₁ K₁ pb.gen)).coeff j).2
    have h_integrable_71 : IsIntegral L k := by
      rw [← isIntegral_algHom_iff h_loc_21634 h_loc_21634.injective, hk]
      exact hj.map A.val
    obtain ⟨a, rfl⟩ := halg k h_integrable_71.isAlgebraic
    exact ⟨a, Subtype.ext ((h_loc_21634.commutes a).symm.trans hk)⟩
  obtain ⟨q₀, h_arg_8439, h_arg_6732, h_arg_8677⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts _).mpr hcoeff) (minpoly.monic hintA)
  have scaled_root_bound : Polynomial.aeval pb.gen q₀ = 0 := by
    apply (algebraMap L₁ K₁).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_map_algebraMap A,
      h_arg_8439, minpoly.aeval]
  have exists_weighted_homogeneous_monic_relation : pb.dim ≤ (minpoly A (algebraMap L₁ K₁ pb.gen)).natDegree := by
    rw [← h_arg_6732, ← pb.natDegree_minpoly]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd L pb.gen scaled_root_bound) h_arg_8677.ne_zero
  have hli : LinearIndependent A (algebraMap L₁ K₁ ∘ pb.basis) := by
    have := (linearIndependent_pow (K := A) (algebraMap L₁ K₁ pb.gen)).comp (Fin.castLE exists_weighted_homogeneous_monic_relation)
      (Fin.castLE_injective exists_weighted_homogeneous_monic_relation)
    convert this using 1
    funext i
    simp [pb.coe_basis]
  have H : A.LinearDisjoint L₁ := IntermediateField.LinearDisjoint.of_basis_right' pb.basis hli
  have hxA : LinearIndependent L
      (fun j => (⟨φ (x j), AlgHom.mem_fieldRange.mpr ⟨x j, rfl⟩⟩ : A)) := by
    apply LinearIndependent.of_comp A.val.toLinearMap
    exact hx.map' h_loc_21634.toLinearMap (LinearMap.ker_eq_bot.mpr h_loc_21634.injective)
  exact H.linearIndependent_left hxA

theorem dedekind_arithmetic_condition_holds_7 : period_compatible_compositum_condition := by
  intro g M hM τ L _ _ i L₁ _ _ _ i₁ F _ _ ρ hτ hi hρ h_loc_20176 halg
  classical
  have hI₁ := period_relation_ideal_eq_comap (M := M) i₁ τ
  have hI := period_relation_ideal_eq_comap (M := M) i τ
  have h_loc_6405 : (MvPolynomial.map i₁).comp (MvPolynomial.map (algebraMap L L₁)) =
      (MvPolynomial.map i : MvPolynomial (Der_100 g M) L →+* _) := by
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, MvPolynomial.map_map, hi]
  have h_mem_438 : Ideal.comap (MvPolynomial.map (algebraMap L L₁)) (period_relation_ideal L₁ i₁ τ M) =
      period_relation_ideal L i τ M := by
    rw [hI₁, hI, Ideal.comap_comap, h_loc_6405]
  have : (period_relation_ideal L₁ i₁ τ M).IsPrime := period_relation_ideal_prime i₁ hτ
  let Q₁ := MvPolynomial (Der_100 g M) L₁ ⧸ period_relation_ideal L₁ i₁ τ M
  let F₁ := FractionRing Q₁
  let ρ₁ : MvPolynomial (Der_100 g M) L₁ →ₐ[L₁] F₁ :=
    (IsScalarTower.toAlgHom L₁ Q₁ F₁).comp (Ideal.Quotient.mkₐ L₁ _)
  have h_le_7006 : RingHom.ker ρ₁ = period_relation_ideal L₁ i₁ τ M := by
    ext p
    simp [ρ₁, RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem
  have h_loc_1959 : period_relation_ideal_base_change L₁ i₁ τ M := by
    unfold period_relation_ideal_base_change
    apply le_antisymm
    · exact Ideal.map_le_iff_le_comap.mpr hI₁.le
    · rw [← h_loc_20176, ← h_loc_6405, ← Ideal.map_map]
      exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr h_mem_438.ge)
  have hC₁ : ∀ a : L₁, ρ₁ (C a) = algebraMap L₁ F₁ a := fun a => ρ₁.commutes a
  have hC : ∀ a : L, ρ (C a) = algebraMap L F a := fun a => ρ.commutes a
  let ψ : MvPolynomial (Der_100 g M) L →+* F₁ :=
    (ρ₁ : MvPolynomial (Der_100 g M) L₁ →+* F₁).comp (MvPolynomial.map (algebraMap L L₁))
  have h_loc_5758 : ∀ a : L, ψ (C a) = algebraMap L₁ F₁ (algebraMap L L₁ a) := fun a => by
    simp only [ψ, RingHom.comp_apply, MvPolynomial.map_C, RingHom.coe_coe, hC₁]
  have h_loc_18362 : ∀ c, ψ (X c) = ρ₁ (X c) := fun c => by
    simp only [ψ, RingHom.comp_apply, MvPolynomial.map_X, RingHom.coe_coe]
  have hψ : ∀ p, ψ p = 0 ↔ p ∈ period_relation_ideal L i τ M := fun p => by
    have h := RingHom.mem_ker (f := ρ₁) (r := MvPolynomial.map (algebraMap L L₁) p)
    rw [h_le_7006] at h
    rw [← h_mem_438, Ideal.mem_comap, h]
    rfl
  have h_loc_22524 : ∀ p, ρ p = 0 ↔ p ∈ period_relation_ideal L i τ M := fun p => by
    rw [← hρ, RingHom.mem_ker]
  have : (period_relation_ideal L i τ M).IsPrime := hρ ▸ RingHom.ker_isPrime ρ
  let Q := MvPolynomial (Der_100 g M) L ⧸ period_relation_ideal L i τ M
  let h_loc_11423 : Q →ₐ[L] F := Ideal.Quotient.liftₐ _ ρ fun p hp => (h_loc_22524 p).mpr hp
  let psi_lift_eq_phi : Q →+* F₁ := Ideal.Quotient.lift _ ψ fun p hp => (hψ p).mpr hp
  have h_loc_4894 : Function.Injective h_loc_11423 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h_loc_22524 p).mp hx)
  have h_loc_5539 : Function.Injective psi_lift_eq_phi := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hψ p).mp hx)
  let GroupActions := FractionRing Q
  let α : GroupActions →ₐ[L] F := IsFractionRing.liftAlgHom h_loc_4894
  let β : GroupActions →+* F₁ := IsFractionRing.lift h_loc_5539
  let π : MvPolynomial (Der_100 g M) L →+* GroupActions :=
    (algebraMap Q GroupActions).comp (Ideal.Quotient.mk _)
  have h_loc_12142 : ∀ p, α (π p) = ρ p := fun p => by
    simp [α, π, h_loc_11423, IsFractionRing.lift_algebraMap]
    rfl
  have h_loc_19669 : ∀ p, β (π p) = ψ p := fun p => by
    simp [β, π, psi_lift_eq_phi, IsFractionRing.lift_algebraMap]
    rfl
  have h_loc_20812 : ∀ x ∈ evaluation_field hM ρ, ∃ y, β y ∈ evaluation_field hM ρ₁ ∧ α y = x := by
    intro x hx
    have hle : (evaluation_field hM ρ).toSubfield ≤
        ((evaluation_field hM ρ₁).toSubfield.comap β).map (α : GroupActions →+* F) := by
      rw [evaluation_field, IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · refine Subfield.mem_map.mpr ⟨π (C a), ?_, ?_⟩
        · show β (π (C a)) ∈ evaluation_field hM ρ₁
          rw [h_loc_19669, h_loc_5758]
          exact (evaluation_field hM ρ₁).algebraMap_mem _
        · show α (π (C a)) = _
          rw [h_loc_12142, hC]
      · refine Subfield.mem_map.mpr ⟨π (X c) / π (X (standard_derivation_conditions hM)), ?_, ?_⟩
        · show β (π (X c) / π (X (standard_derivation_conditions hM))) ∈ evaluation_field hM ρ₁
          rw [map_div₀, h_loc_19669, h_loc_19669, h_loc_18362, h_loc_18362]
          exact IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩
        · show α (π (X c) / π (X (standard_derivation_conditions hM))) = _
          rw [map_div₀, h_loc_12142, h_loc_12142]
          rfl
    obtain ⟨y, hy, hxy⟩ := Subfield.mem_map.mp (hle hx)
    exact ⟨y, hy, hxy⟩
  have h_loc_10531 : ∀ x : evaluation_field hM ρ, (x : F) ∈ α.range := fun x => by
    obtain ⟨y, -, hy⟩ := h_loc_20812 x x.2
    exact ⟨y, hy⟩
  let e := AlgEquiv.ofInjectiveField α
  have he : ∀ y (h : α y ∈ α.range), e.symm ⟨α y, h⟩ = y := fun y h => by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  let ι : evaluation_field hM ρ →+* α.range :=
    ((evaluation_field hM ρ).val.toRingHom).codRestrict α.range h_loc_10531
  let φ' : evaluation_field hM ρ →+* F₁ := β.comp (e.symm.toAlgHom.toRingHom.comp ι)
  have h_loc_1211 : ∀ (y : GroupActions) (x : evaluation_field hM ρ), (x : F) = α y → φ' x = β y := by
    intro y x hxy
    have hι : ι x = ⟨α y, AlgHom.mem_range_self α y⟩ := Subtype.ext hxy
    show β (e.symm (ι x)) = β y
    rw [hι]
    exact congrArg β (he y _)
  have h_mem_2311 : ∀ x, φ' x ∈ evaluation_field hM ρ₁ := fun x => by
    obtain ⟨y, hy, hxy⟩ := h_loc_20812 x x.2
    rw [h_loc_1211 y x hxy.symm]
    exact hy
  let φ : evaluation_field hM ρ →+* evaluation_field hM ρ₁ := φ'.codRestrict _ h_mem_2311
  have h_loc_4289 : ∀ (y : GroupActions) (x : evaluation_field hM ρ), (x : F) = α y → (φ x : F₁) = β y :=
    h_loc_1211
  have h_loc_7993 : φ.comp (algebraMap L (evaluation_field hM ρ)) =
      (algebraMap L₁ (evaluation_field hM ρ₁)).comp (algebraMap L L₁) := by
    ext a
    simp only [RingHom.comp_apply]
    rw [h_loc_4289 (π (C a)) _ (by rw [h_loc_12142, hC]; rfl), h_loc_19669, h_loc_5758]
    rfl
  refine ⟨F₁, inferInstance, inferInstance, ρ₁, φ, h_le_7006, h_loc_1959, h_loc_7993, ?_, ?_⟩
  · have hb : (algebraMap L (evaluation_field hM ρ)).toAlgebra =
        (inferInstance : Algebra L (evaluation_field hM ρ)) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    refine algebraic_field_embedding_compatibility _ _ φ h_loc_7993 fun k hk => halg k ?_
    rw [hb] at hk
    exact hk
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    have hle : (evaluation_field hM ρ₁).toSubfield ≤
        (Subfield.closure (Set.range (algebraMap L₁ (evaluation_field hM ρ₁)) ∪
          Set.range φ)).map (evaluation_field hM ρ₁).val.toRingHom := by
      have hadj : (evaluation_field hM ρ₁).toSubfield = Subfield.closure
          (Set.range (algebraMap L₁ F₁) ∪ Set.range fun c =>
            ρ₁ (X c) / ρ₁ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩))) :=
        IntermediateField.adjoin_toSubfield _ _
      rw [hadj]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · exact Subfield.mem_map.mpr
          ⟨algebraMap L₁ _ a, Subfield.subset_closure (Or.inl ⟨a, rfl⟩), rfl⟩
      · refine Subfield.mem_map.mpr
          ⟨φ (evaluation_coordinate hM ρ c), Subfield.subset_closure (Or.inr ⟨_, rfl⟩), ?_⟩
        show (φ (evaluation_coordinate hM ρ c) : F₁) = _
        rw [h_loc_4289 (π (X c) / π (X (standard_derivation_conditions hM))) _
          (by rw [map_div₀, h_loc_12142, h_loc_12142]; rfl), map_div₀, h_loc_19669, h_loc_19669, h_loc_18362, h_loc_18362]
        rfl
    obtain ⟨y, hy, hyx⟩ := Subfield.mem_map.mp (hle hx)
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact this ▸ hy

end w_arith.AbelianHeights_1
