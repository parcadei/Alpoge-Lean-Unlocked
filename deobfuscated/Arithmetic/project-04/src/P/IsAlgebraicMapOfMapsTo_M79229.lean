module
public import P.IsScalarMatrix_M39924
public import P.SymplecticValuationWeierstrassBound_M62728
public import P.ReductionLiftMatrixIdentity_M30387
public import P.ExistsShiftedFourierExpansion_M62546
public import P.ExistsNumberFieldOfModularValue_M44638
public import P.ExistsExtensionOfComplexEmbedding_M25793
import P.CombinedArithmeticConditions_M53852
import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Classical

private lemma map_specialize_bivariate_coeffs {R K E : Type*} [CommRing R] [Field K] [Field E] (f : R →+* K)
    (σ : K →+* E) (Q : Polynomial (MvPolynomial (Fin 2) R)) (a : K) :
    (specialize_bivariate_coeffs_1 f Q a).map (mapRingHom σ) = specialize_bivariate_coeffs_1 (σ.comp f) Q (σ a) := by
  unfold specialize_bivariate_coeffs_1
  rw [Polynomial.map_map, MvPolynomial.comp_eval₂Hom]
  congr 2
  · ext x
    simp
  · funext i
    fin_cases i <;> simp

private lemma std_add_char_one_algebraic (p : ℕ) [Fact p.Prime] :
    IsAlgebraic ℚ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
  refine (IsIntegral.of_pow (Fact.out : p.Prime).pos ?_).isAlgebraic
  rw [← AddChar.map_nsmul_eq_pow, show p • (1 : ZMod p) = 0 by simp, AddChar.map_zero_eq_one]
  exact isIntegral_one

private lemma is_algebraic_map_of_maps_to {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (x : L) :
    IsAlgebraic ℚ (ι x) :=
  ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map ι.toRatAlgHom).isAlgebraic

private lemma prime_subring_matrix_relation {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (τ₀ τ₁ : ℍ) (h0 : modular_discriminant τ₁ ≠ 0)
    (h1728 : modular_discriminant τ₁ ≠ 1728) (e : ℕ)
    (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (h_loc_1282 : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (modular_discriminant (ofComplex z) - modular_discriminant τ₁) ^ e * H z)
    (ha₀ : IsAlgebraic ℚ (modular_discriminant τ₀)) (ha₁ : IsAlgebraic ℚ (modular_discriminant τ₁)) :
    IsAlgebraic ℚ (H τ₁) := by
  obtain ⟨Q, hQ, -, hσ⟩ := CompatibleReductionLift.cyclotomic_matrix_family_expansion hR
  obtain ⟨φ, -, local_valuation_transfer_of_variable_family, hfac⟩ := hσ (RingEquiv.refl _)
  have h_loc_2017 : ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom (prime_complex_subring p).subtype
      ![modular_discriminant z₁, modular_discriminant z₂]) =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t),
        (X - C (R ψ z₁ z₂)) := by
    intro z₁ z₂
    simpa [local_valuation_transfer_of_variable_family rfl] using hfac z₁ z₂
  set K := algebraicClosure ℚ ℂ
  have hcyc : ∀ x ∈ prime_complex_subring p, x ∈ K := fun x hx =>
    (Subring.closure_le (t := K.toSubalgebra.toSubring)).2
      (by simpa [K, mem_algebraicClosure_iff] using std_add_char_one_algebraic p) hx
  let complex_function_space : prime_complex_subring p →+* K := RingHom.codRestrict (prime_complex_subring p).subtype K
    fun x => hcyc x.1 x.2
  let σ : K →+* (⊤ : Subfield ℂ) := RingHom.codRestrict K.val.toRingHom ⊤
    fun _ => Subfield.mem_top _
  have hE : ∀ x ∈ prime_complex_subring p, x ∈ (⊤ : Subfield ℂ) := fun _ _ => Subfield.mem_top _
  let a₀ : K := ⟨modular_discriminant τ₀, mem_algebraicClosure_iff.2 ha₀⟩
  let a₁ : K := ⟨modular_discriminant τ₁, mem_algebraicClosure_iff.2 ha₁⟩
  have scaled_root_bound := (reduction_lift_matrix_identity hR Q hQ h_loc_2017 ψ hψ τ₀ τ₁ h0 h1728 e hle H hH h_loc_1282 ⊤ hE
    (σ a₀) (σ a₁) rfl rfl (Subfield.mem_top _)).2
  have h_diff_7 : specialize_bivariate_coeffs_1 (prime_subring_inclusion p ⊤ hE) Q (σ a₀) = (specialize_bivariate_coeffs_1 complex_function_space Q a₀).map (mapRingHom σ) := by
    rw [map_specialize_bivariate_coeffs]
    rfl
  rw [h_diff_7, ← map_specialized_polynomial_1, IsRoot.def, eval_map] at scaled_root_bound
  have h_monic_17 : (specialized_coefficient_polynomial (specialize_bivariate_coeffs_1 complex_function_space Q a₀) a₁ e).Monic :=
    monic_of_monic_specialization (hQ.map _) a₁ e
  have com_102 := congrArg (fun y : (⊤ : Subfield ℂ) => (y : ℂ)) scaled_root_bound
  simp only [Subfield.coe_zero] at com_102
  refine (IsIntegral.isAlgebraic ⟨_, h_monic_17, ?_⟩).restrictScalars ℚ
  rw [← com_102]
  change _ = (⊤ : Subfield ℂ).subtype (eval₂ σ _ _)
  rw [hom_eval₂]
  rfl

theorem modular_discriminant_family_bound {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) {p : ℕ}
    [Fact p.Prime] (hp : 10 ^ 40 ≤ p) (τ : Fin 2 → ℍ) (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (hτ : ∀ i, ι (j i) = modular_discriminant (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = modular_torsion_coordinate k p v (τ i))
    {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R)
    (h_loc_20689 : matrix_kernel_condition t R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t)
    (hmo : residue_matrix_period_condition ψ (τ 0) (τ 1)) :
    ∃ (e : ℕ) (H : ℂ → ℂ) (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M)
      (_ : FiniteDimensional L M) (_ : IsGalois L M) (κ : M →+* ℂ) (ζ : M)
      (W : WeierstrassCurve L) (P : WeierstrassLevelStructure L M W p κ ζ) (γ₀ : SL(2, ℤ)) (M' : Type)
      (_ : Field M') (_ : NumberField M') (_ : Algebra M M') (κ' : M' →+* ℂ) (ρ : M'),
      IsPrimitiveRoot ζ p ∧ κ.comp (algebraMap L M) = ι ∧ W.Δ ≠ 0 ∧ jInv_1 W = j 0 ∧
      P.τ = γ₀ • τ 0 ∧ κ'.comp (algebraMap M M') = κ ∧
      (∀ c : ℕ, c = 0 ∨ c = 1728 → complex_subfield_parameter_condition κ'.fieldRange p c) ∧
      κ' ρ = H (τ 1) ∧ ρ ≠ 0 ∧ AnalyticAt ℂ H (τ 1) ∧
      (∀ᶠ z in nhds ((τ 1 : ℍ) : ℂ),
        R ψ (τ 0) (ofComplex z) = (modular_discriminant (ofComplex z) - modular_discriminant (τ 1)) ^ e * H z) ∧
      (∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
        AnalyticAt ℂ (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1) ∧
          (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1)) ∧
      e ≤ A / p := by
  have hp' : 1000 ≤ p := le_trans (by norm_num) hp
  have h0 : modular_discriminant (τ 1) ≠ 0 := by
    rw [← (hτ 1).1]
    exact (map_ne_zero ι).2 (hτ 1).2.1
  have h1728 : modular_discriminant (τ 1) ≠ 1728 := by
    rw [← (hτ 1).1, ← map_ofNat ι 1728]
    exact ι.injective.ne (hτ 1).2.2.1
  obtain ⟨e, H, h_analytic_40, h_ne_zero_173, h_loc_1282, hle, he⟩ :=
    analytic_matrix_relation hR h_loc_20689 ψ hψ (τ 0) (τ 1) hmo h0 h1728
  obtain ⟨M, _, _, _, _, _, κ, ζ, W, P, γ₀, hκ, hζ, hΔ, hj, hP⟩ :=
    exists_number_field_of_modular_value ι p hp' (τ 0) (j 0) (hτ 0).1 (hτ 0).2.1 (hτ 0).2.2.1
  have h_loc_13466 : IsAlgebraic ℚ (H (τ 1)) := by
    refine prime_subring_matrix_relation hR ψ hψ (τ 0) (τ 1) h0 h1728 e hle H h_analytic_40.continuousAt h_loc_1282
      ?_ ?_
    · rw [← (hτ 0).1]
      exact is_algebraic_map_of_maps_to ι (j 0)
    · rw [← (hτ 1).1]
      exact is_algebraic_map_of_maps_to ι (j 1)
  have hW := prime_residue_properties
  obtain ⟨S₀, h_arg_10400, h_arg_7971, h_loc_5334⟩ := exists_finite_algebraic_exceptional_set hW.2.1 hW.2.2.1
    hW.2.2.2.2.2.1 valuation_condition_holds number_field_condition_holds_2 modular_polynomial_condition_holds p
    (c := 0) (Or.inl rfl)
  obtain ⟨S₁, h_arg_1850, h_arg_8571, hS₁⟩ := exists_finite_algebraic_exceptional_set hW.2.1 hW.2.2.1
    hW.2.2.2.2.2.1 valuation_condition_holds number_field_condition_holds_2 modular_polynomial_condition_holds p
    (c := 1728) (Or.inr rfl)
  obtain ⟨M', _, _, _, κ', hκ', hS⟩ := exists_extension_of_complex_embedding_1 κ
    (insert (H (τ 1)) (S₀ ∪ S₁)) ((h_arg_10400.union h_arg_1850).insert _)
    (by
      rintro s (rfl | hs | hs)
      · exact h_loc_13466
      · exact h_arg_7971 s hs
      · exact h_arg_8571 s hs)
  obtain ⟨ρ, hρ⟩ := hS (Set.mem_insert _ _)
  have hmem : ∀ s ∈ S₀ ∪ S₁, s ∈ κ'.fieldRange := fun s hs =>
    RingHom.mem_fieldRange.2 (hS (Set.mem_insert_of_mem _ hs))
  refine ⟨e, H, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, κ, ζ,
    W, P, γ₀, M', inferInstance, inferInstance, inferInstance, κ', ρ, hζ, hκ, hΔ, hj, hP, hκ',
    ?_, hρ, ?_, h_analytic_40, h_loc_1282, hle, he⟩
  · rintro c (rfl | rfl) γ k a b
    · exact ⟨hmem _ (Or.inl (h_loc_5334 γ k a b).1), hmem _ (Or.inl (h_loc_5334 γ k a b).2)⟩
    · exact ⟨hmem _ (Or.inr (hS₁ γ k a b).1), hmem _ (Or.inr (hS₁ γ k a b).2)⟩
  · rintro rfl
    exact h_ne_zero_173 (by rw [← hρ, map_zero])

end Corollaries_1.SubspaceDegree
