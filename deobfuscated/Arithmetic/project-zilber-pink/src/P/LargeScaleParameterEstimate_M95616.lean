module
public import P.UltrascaleValuationFamily_M97227
public import P.InvariantPairApproximation_M30483
public import P.FiniteUnionLeSum_M19182
public import P.ExistsUnitBasisImage_M90820
public import P.UniformizationOfBasisResidues_M89008
public import P.SiegelUniformizationCompEquiv_M60858

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalFieldMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem large_scale_parameter_estimate {d : ℕ} {P n c cF : ℕ} {Y β T τ measure_eq_2 Q : ℝ} (hP2 : 2 ≤ P) (h_loc_19448 : (P : ℝ) ≤ Y)
    (hc : 1 ≤ c) (hcF : 1 ≤ cF) (h_loc_13560 : 100 ≤ measure_eq_2) (hT : T = measure_eq_2 ^ 30) (hβ : T ^ c ≤ β) (hτ : β⁻¹ ≤ τ)
    (hQ : Y ^ n * (β * T) ^ (cF : ℝ) ≤ Q) (exh_100 : (d : ℝ) * Real.log Q ≤ measure_eq_2) :
    (d : ℝ) * ((P : ℝ) ^ n) / Q ≤ τ / 4 ∧ (P : ℝ) ^ n ≤ Q := by
  have h_loc_22210 : 100 * measure_eq_2 ≤ T := by
    rw [hT]
    have h1 : (1 : ℝ) ≤ measure_eq_2 := by linarith
    have : measure_eq_2 ^ 2 ≤ measure_eq_2 ^ 30 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have pol_110 : (1 : ℝ) ≤ T := by nlinarith
  have h_loc_22088 : T ≤ β := by
    have : T ^ 1 ≤ T ^ c := pow_le_pow_right₀ pol_110 hc
    simpa using this.trans hβ
  have h_ne_zero_1056 : 0 < β := by linarith
  have h_mem_2083 : 1 ≤ β * T := by nlinarith
  have hrp : β * T ≤ (β * T) ^ (cF : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le h_mem_2083 (show (1 : ℝ) ≤ cF by exact_mod_cast hcF)
    simpa using this
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have h_loc_4999 : (1 : ℝ) ≤ (P : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ P))
  have h_loc_13118 : (P : ℝ) ^ n ≤ Y ^ n := pow_le_pow_left₀ hP0 h_loc_19448 n
  have h_loc_3705 : (P : ℝ) ^ n * (β * T) ≤ Q := by
    have h0 : (0 : ℝ) ≤ (P : ℝ) ^ n := by linarith
    calc (P : ℝ) ^ n * (β * T) ≤ Y ^ n * (β * T) ^ (cF : ℝ) :=
          mul_le_mul h_loc_13118 hrp (by linarith) (by linarith)
      _ ≤ Q := hQ
  have h_loc_21966 : β * T ≤ Q := by nlinarith
  have h_lt_421 : 0 < Q := by linarith
  have h_loc_2990 : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le h_lt_421]
    have := Real.exp_one_lt_d9
    nlinarith
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hd : (d : ℝ) ≤ measure_eq_2 := by nlinarith
  refine ⟨?_, by nlinarith⟩
  rw [div_le_iff₀ h_lt_421]
  have h_loc_15369 : 1 ≤ τ * β := by
    have := mul_le_mul_of_nonneg_right hτ h_ne_zero_1056.le
    rwa [inv_mul_cancel₀ h_ne_zero_1056.ne'] at this
  have h_le_4907 : 0 < τ := by
    by_contra h
    push_neg at h
    nlinarith
  have h_ne_zero_1186 : (0 : ℝ) ≤ (P : ℝ) ^ n := by linarith
  calc (d : ℝ) * (P : ℝ) ^ n ≤ measure_eq_2 * (P : ℝ) ^ n := mul_le_mul_of_nonneg_right hd h_ne_zero_1186
    _ ≤ (T / 4) * (P : ℝ) ^ n := mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_1186
    _ ≤ (τ * β) * ((T / 4) * (P : ℝ) ^ n) := le_mul_of_one_le_left (mul_nonneg (by linarith) h_ne_zero_1186) h_loc_15369
    _ = τ / 4 * ((P : ℝ) ^ n * (β * T)) := by ring
    _ ≤ τ / 4 * Q := mul_le_mul_of_nonneg_left h_loc_3705 (by linarith)

theorem exists_ball_family_threshold : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (uniform_polynomial_criterion_bind : ℝ) (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind)
      (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω),
      UltrascaleValuationFamily K Alg_100 a Λ X pos ω W →
    ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      w.prime_power_approximation_1 P sc.n (sc.τ / 4) E (fun γ => w.conjugate_integer_family 1 (X γ)) ∧ Indep (fun t i => E i t) (fun o α => W α o) := by
  refine ⟨1, fun c hc cF hcF w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ X pos ω _ W hG P hP => ?_⟩
  classical
  have hSp : P ∈ w.GermExpressionBound := K.log_terms_le_fractional_powers.2.2.1.2.1 (Finset.mem_coe.mpr hP)
  obtain ⟨h_mem_1528, form_nonneg_of_mem, h_loc_2679, h_le_4595, -⟩ := K.scale_parameters_eq
  have hb : ∀ γ, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Alg_100 γ ≤ sc.τ / 4 ∧
      (P : ℕ) ^ sc.n ≤ Alg_100 γ := by
    intro γ
    obtain ⟨-, hS, exh_100⟩ := hG.paired_bounds.2 γ
    rw [form_nonneg_of_mem, h_loc_2679, h_le_4595] at hS
    have h_loc_2028 := large_scale_parameter_estimate (d := Fintype.card w.D) (P := (P : ℕ)) (n := sc.n) (c := c) (cF := cF)
      (Y := sc.Y) (β := g.β) (T := sc.T) (τ := sc.τ) (measure_eq_2 := measure_eq_2) (Q := (Alg_100 γ : ℝ)) P.prop.two_le
      (sc.exists_computable_growth_exponent P hP).2 hc (hc.trans hcF) K.hundred_le_parameter K.T_eq K.log_terms_le_fractional_powers.1.2.2.2.1 K.log_terms_le_fractional_powers.1.1.2 hS exh_100
    refine ⟨by push_cast; exact h_loc_2028.1, ?_⟩
    exact_mod_cast h_loc_2028.2
  haveI hm0 : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  set m := (P : ℕ) ^ sc.n with hm
  have h_le_2645 : Indep (fun o γ => X γ o) (fun o α => W α o) := FiniteAverages.indep_of_joint_uniformization hG.inherited_identity
  have h_loc_20003 : Loc (fun o α => W α o) := hG.inherited_identity.1.comp Prod.snd
  obtain ⟨F, indexed_auxiliary_polynomial_1, h_loc_3372, h_loc_10636, hpr⟩ := residue_uniformization_estimate (σ := ν) (m := m) (fun _ => w.is_transcendence_basis_sum_elim 1)
    (q := Alg_100) (X := X) hG.measure_data_identity h_loc_20003 h_le_2645 (fun γ => (hb γ).2)
  let e2 : ((γ : ν) → mem_of_coordinate_extension w.D m × (w.D → Fin (Alg_100 γ / m))) ≃
      (ν → mem_of_coordinate_extension w.D m) × ((γ : ν) → (w.D → Fin (Alg_100 γ / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have dimension_eq_1 := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_3372 e2
  have hF : siegel_uniformization_1 fun o (u : ν) => F u o :=
    Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun o (u : ν) => indexed_auxiliary_polynomial_1 u o) dimension_eq_1
  let coordinate_polynomials_1 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.prime_power_reduction P hSp sc.n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hbij : Function.Bijective (real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1) := w.reduction_comp_galois hSp sc.n
  refine ⟨fun i o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert uniformization_of_basis_residues (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 hbij hF
  · have hrd : ∀ a, w.pow_100 P sc.n a = w.prime_power_reduction P hSp sc.n a := fun a => by rw [FlatUltrafilterModel.pow_100, dif_pos hSp]; rfl
    have hg : ∀ a : 𝓞 L, w.pow_100 P sc.n (τ' • a) = coordinate_polynomials_1 τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X α o) =
        exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (F α o) + (m : ℤ) • ∑ j, ((indexed_auxiliary_polynomial_1 α o j : ℕ) : ℤ) • w.is_transcendence_basis_sum_elim 1 j →
        real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (F α o) τ' = w.pow_100 P sc.n (τ' • w.conjugate_integer_family 1 (X α) o) := by
      intro o ho
      rw [hg, FlatUltrafilterModel.conjugate_integer_family, ho, map_add, map_zsmul, map_adjoint_residual_eq_sum]
      simp only [real_linear_of_complex_matrix, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc thi_100 (fun o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (F α o) τ' ≠ w.pow_100 P sc.n (τ' • w.conjugate_integer_family 1 (X α) o))
        ≤ thi_100 (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X α o) ≠
            exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (F α o) + (m : ℤ) • ∑ j, ((indexed_auxiliary_polynomial_1 α o j : ℕ) : ℤ) • w.is_transcendence_basis_sum_elim 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / Alg_100 α := hpr α
      _ ≤ sc.τ / 4 := (hb α).1
  · refine Indep.mono h_loc_10636 (fun o o' h => ?_) (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl _)
    have hF' : (fun α => F α o) = fun α => F α o' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalFieldMeasure
