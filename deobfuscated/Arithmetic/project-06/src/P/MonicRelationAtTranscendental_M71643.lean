import P.PolynomialExpressionBoundMapOfMonomial_M81678
import P.ExistsEventualResidueBound_M90260

noncomputable section
namespace w_arith.IntegralPoints_1.intermediate_number_field_condition_2
open NumberField Polynomial IntermediateField Module PlaneModel_1 D

def iterated_polynomial_to_bivariate {R : Type} [CommRing R] : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

theorem bivariate_to_iterated_roundtrip {R : Type} [CommRing R] (p : R[X][X]) : bivariate_to_iterated_2 (iterated_polynomial_to_bivariate p) = p := by
  have h : (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp C) ![C X, X]).comp iterated_polynomial_to_bivariate = RingHom.id _ := by
    refine ringHom_ext' (ringHom_ext (fun a ↦ ?_) ?_) ?_ <;> simp [iterated_polynomial_to_bivariate]
  exact DFunLike.congr_fun h p

variable {K : Type} [Field K] [NumberField K]

theorem eval_mapped_bivariate_polynomial {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (f : 𝓞 K →+* Alg_100) (g : (𝓞 K)[X][X]) (Q : Fin 2 → Ω) :
    MvPolynomial.aeval Q (iterated_polynomial_to_bivariate (g.map (mapRingHom f))) = g.eval₂ (eval₂RingHom ((algebraMap Alg_100 Ω).comp f) (Q 0)) (Q 1) := by
  have h : (MvPolynomial.aeval Q).toRingHom.comp (iterated_polynomial_to_bivariate.comp (mapRingHom (mapRingHom f))) =
      eval₂RingHom (eval₂RingHom ((algebraMap Alg_100 Ω).comp f) (Q 0)) (Q 1) := by
    refine ringHom_ext' (ringHom_ext (fun a ↦ ?_) ?_) ?_ <;> simp [iterated_polynomial_to_bivariate]
  exact DFunLike.congr_fun h g

def coordinate_triple_equiv (κ : ℕ) (A : Alg_100) (hA : A ≠ 0) : MvPolynomial (Fin 2) Alg_100 ≃ₐ[Alg_100] MvPolynomial (Fin 2) Alg_100 :=
  have h_loc_18478 : (MvPolynomial.C A * MvPolynomial.C A⁻¹ : MvPolynomial (Fin 2) Alg_100) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hA, map_one]
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.X 0 + (κ : MvPolynomial (Fin 2) Alg_100) * MvPolynomial.C A⁻¹ * MvPolynomial.X 1,
      MvPolynomial.C A⁻¹ * MvPolynomial.X 1])
    (MvPolynomial.aeval ![MvPolynomial.X 0 - (κ : MvPolynomial (Fin 2) Alg_100) * MvPolynomial.X 1,
      MvPolynomial.C A * MvPolynomial.X 1])
    (MvPolynomial.algHom_ext fun j ↦ by
      fin_cases j
      · simp
        ring
      · simp
        linear_combination (MvPolynomial.X 1 : MvPolynomial (Fin 2) Alg_100) * h_loc_18478)
    (MvPolynomial.algHom_ext fun j ↦ by
      fin_cases j
      · simp
        linear_combination ((κ : MvPolynomial (Fin 2) Alg_100) * MvPolynomial.X 1) * h_loc_18478
      · simp
        linear_combination (MvPolynomial.X 1 : MvPolynomial (Fin 2) Alg_100) * h_loc_18478)

theorem irreducible_bivariate_of_linear_change (f : 𝓞 K →+* Alg_100) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) (N κ : ℕ) (hN : 1 ≤ N)
    (hG : G₀.totalDegree ≤ N) (hA : f ((binary_specialization_1 G₀ N).eval (κ : 𝓞 K)) ≠ 0)
    (hirr : Irreducible (MvPolynomial.map f G₀)) :
    Irreducible (iterated_polynomial_to_bivariate ((finite_polynomial_system_estimate G₀ N ((binary_specialization_1 G₀ N).eval (κ : 𝓞 K)) κ).map (mapRingHom f))) := by
  set A := f ((binary_specialization_1 G₀ N).eval (κ : 𝓞 K)) with h_arg_14139
  have heq : iterated_polynomial_to_bivariate ((finite_polynomial_system_estimate G₀ N ((binary_specialization_1 G₀ N).eval (κ : 𝓞 K)) κ).map (mapRingHom f)) =
      MvPolynomial.C (A ^ (N - 1)) * coordinate_triple_equiv κ A hA (MvPolynomial.map f G₀) := by
    refine MvPolynomial.funext fun P ↦ ?_
    have h1 : MvPolynomial.eval P (iterated_polynomial_to_bivariate ((finite_polynomial_system_estimate G₀ N ((binary_specialization_1 G₀ N).eval (κ : 𝓞 K)) κ).map (mapRingHom f))) =
        (finite_polynomial_system_estimate G₀ N ((binary_specialization_1 G₀ N).eval (κ : 𝓞 K)) κ).eval₂ (eval₂RingHom f (P 0)) (P 1) :=
      eval_mapped_bivariate_polynomial (Ω := Alg_100) f (finite_polynomial_system_estimate G₀ N ((binary_specialization_1 G₀ N).eval (κ : 𝓞 K)) κ) P
    rw [h1, map_mul, MvPolynomial.eval_C]
    have h2 := affine_specialization_identity f G₀ N (κ : 𝓞 K) hN hG (P 0) (A⁻¹ * P 1)
    rw [← h_arg_14139, mul_inv_cancel_left₀ hA] at h2
    have h3 : MvPolynomial.eval P (coordinate_triple_equiv κ A hA (MvPolynomial.map f G₀)) =
        MvPolynomial.eval₂ f ![P 0 + f (κ : 𝓞 K) * (A⁻¹ * P 1), A⁻¹ * P 1] G₀ := by
      have h4 : (MvPolynomial.eval P).comp (coordinate_triple_equiv κ A hA : MvPolynomial (Fin 2) Alg_100 →ₐ[Alg_100] _).toRingHom =
          MvPolynomial.eval ![P 0 + f (κ : 𝓞 K) * (A⁻¹ * P 1), A⁻¹ * P 1] := by
        refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
        · simp [coordinate_triple_equiv]
        · fin_cases j
          · simp [coordinate_triple_equiv]
            ring
          · simp [coordinate_triple_equiv]
      have h5 := DFunLike.congr_fun h4 (MvPolynomial.map f G₀)
      simp only [RingHom.coe_comp, Function.comp_apply] at h5
      rw [MvPolynomial.eval_map] at h5
      exact h5
    rw [h3]
    have hNN : A ^ N = A * A ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
    rw [hNN, mul_assoc] at h2
    exact mul_left_cancel₀ hA h2
  rw [heq]
  refine (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr (pow_ne_zero _ hA)).map MvPolynomial.C)).mpr ?_
  exact (MulEquiv.irreducible_iff (coordinate_triple_equiv κ A hA)).mpr hirr

theorem monic_relation_at_transcendental {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (f : 𝓞 K →+* Alg_100) (g : (𝓞 K)[X][X])
    (h_monic_17 : g.Monic) (x y : Ω) (A : Alg_100) (hA : A ≠ 0) (κ : ℕ) (hx : Transcendental Alg_100 x)
    (com_102 : g.eval₂ (eval₂RingHom ((algebraMap Alg_100 Ω).comp f) (x - κ * y)) (algebraMap Alg_100 Ω A * y) = 0) :
    Transcendental Alg_100 (x - κ * y) := by
  intro halg
  have hint : IsIntegral Alg_100 (x - κ * y) := halg.isIntegral
  haveI := IntermediateField.isAlgebraic_adjoin_simple hint
  have hbot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic Alg_100⟮x - κ * y⟯
  have hmem : x - κ * y ∈ (⊥ : IntermediateField Alg_100 Ω) := hbot ▸ IntermediateField.mem_adjoin_simple_self Alg_100 _
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp hmem
  have hcomp : ((algebraMap Alg_100 Ω).comp (evalRingHom b)).comp (mapRingHom f) =
      eval₂RingHom ((algebraMap Alg_100 Ω).comp f) (x - κ * y) := by
    refine ringHom_ext (fun r ↦ ?_) ?_ <;> simp [← hb]
  have hq : ((g.map (mapRingHom f)).map (evalRingHom b)).Monic := (h_monic_17.map _).map _
  have hqz : aeval (algebraMap Alg_100 Ω A * y) ((g.map (mapRingHom f)).map (evalRingHom b)) = 0 := by
    rw [aeval_def, eval₂_map, eval₂_map, hcomp]
    exact com_102
  have h1 : IsAlgebraic Alg_100 (algebraMap Alg_100 Ω A * y) := ⟨_, hq.ne_zero, hqz⟩
  have hy : IsIntegral Alg_100 y := by
    have h := (isIntegral_algebraMap (R := Alg_100) (A := Ω) (x := A⁻¹)).mul h1.isIntegral
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hA, map_one, one_mul] at h
  apply hx
  have hxe : x = algebraMap Alg_100 Ω b + algebraMap Alg_100 Ω (κ : Alg_100) * y := by rw [hb, map_natCast]; ring
  rw [hxe]
  exact (isIntegral_algebraMap.add (isIntegral_algebraMap.mul hy)).isAlgebraic

theorem adjoin_shear_scale_eq_top {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (x y : Ω) (A : Alg_100) (hA : A ≠ 0) (κ : ℕ)
    (hgen : Alg_100⟮x, y⟯ = ⊤) : Alg_100⟮x - κ * y, algebraMap Alg_100 Ω A * y⟯ = ⊤ := by
  set L := Alg_100⟮x - κ * y, algebraMap Alg_100 Ω A * y⟯
  have ht : x - κ * y ∈ L := subset_adjoin _ _ (by simp)
  have hay : algebraMap Alg_100 Ω A * y ∈ L := subset_adjoin _ _ (by simp)
  have hyL : y ∈ L := by
    have h := mul_mem (IntermediateField.algebraMap_mem L A⁻¹) hay
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hA, map_one, one_mul] at h
  have hxL : x ∈ L := by
    have h := add_mem ht (mul_mem (IntermediateField.natCast_mem L κ) hyL)
    rwa [sub_add_cancel] at h
  rw [eq_top_iff, ← hgen, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hxL, hyL⟩

end w_arith.IntegralPoints_1.intermediate_number_field_condition_2
