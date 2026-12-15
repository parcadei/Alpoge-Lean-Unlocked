module
public import P.PadicPointProximity_M70871
public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.MatrixFactorZero_M50049
public import P.PrimePowerSumEqSumComponents_M87564
public import P.FinitePolynomialSystemEstimate_M26091
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticDistribution_2

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem lift_neg_cancel {R : Type} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    PrimeMeasureTheory.exists_unique_power_series_lift s (PrimeMeasureTheory.exists_unique_power_series_lift (-s) Z) = Z := by
  unfold PrimeMeasureTheory.exists_unique_power_series_lift
  rw [Matrix.mulVec_mulVec, PrimeMeasureTheory.matrix_family_mul, add_neg_cancel, PrimeMeasureTheory.matrix_factor_zero, Matrix.one_mulVec]

private theorem lift_neg_lift {R : Type} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    PrimeMeasureTheory.exists_unique_power_series_lift (-s) (PrimeMeasureTheory.exists_unique_power_series_lift s Z) = Z := by
  unfold PrimeMeasureTheory.exists_unique_power_series_lift
  rw [Matrix.mulVec_mulVec, PrimeMeasureTheory.matrix_family_mul, neg_add_cancel, PrimeMeasureTheory.matrix_factor_zero, Matrix.one_mulVec]

private def swap_index_equiv {ν Λ R : Type} [CommRing R] {r : ℕ} (s : Λ → R) (h : (Fin (r + 1) × ν) × Λ → R) :
    ((Fin (r + 1) × ν) × Λ → R) ≃ ((ν × Fin (r + 1)) × Λ → R) where
  toFun f y := PrimeMeasureTheory.exists_unique_power_series_lift (-s y.2) (fun i => f ((i, y.1.1), y.2) + h ((i, y.1.1), y.2)) y.1.2
  invFun g x := PrimeMeasureTheory.exists_unique_power_series_lift (s x.2) (fun k => g ((x.1.2, k), x.2)) x.1.1 - h x
  left_inv f := by
    funext x
    obtain ⟨⟨i, j⟩, τ⟩ := x
    show PrimeMeasureTheory.exists_unique_power_series_lift (s τ) (PrimeMeasureTheory.exists_unique_power_series_lift (-s τ) (fun i => f ((i, j), τ) + h ((i, j), τ))) i - h ((i, j), τ) =
      f ((i, j), τ)
    rw [lift_neg_cancel]
    ring
  right_inv g := by
    funext y
    obtain ⟨⟨j, k⟩, τ⟩ := y
    show PrimeMeasureTheory.exists_unique_power_series_lift (-s τ) (fun i => (PrimeMeasureTheory.exists_unique_power_series_lift (s τ) (fun k => g ((j, k), τ)) i - h ((i, j), τ)) + h ((i, j), τ)) k =
      g ((j, k), τ)
    simp only [sub_add_cancel]
    rw [lift_neg_lift]

private theorem frame_matrix_mul_apply_mono_1 {A B : characteristic_locus → Prop} (h : ∀ o, A o → B o) : thi_100 A ≤ thi_100 B :=
  measureReal_mono fun o ho => h o ho

private theorem frame_matrix_apply_add (A B : characteristic_locus → Prop) : thi_100 (fun o => A o ∨ B o) ≤ thi_100 A + thi_100 B :=
  measureReal_union_le _ _

private theorem frame_mass_union_le_sum {ι : Type} [Fintype ι] (A : ι → characteristic_locus → Prop) :
    thi_100 (fun o => ∃ i, A i o) ≤ ∑ i, thi_100 (A i) := by
  unfold thi_100
  have hU : {o | ∃ i, A i o} = ⋃ i, {o | A i o} := by
    ext o
    simp
  rw [hU]
  exact measureReal_iUnion_fintype_le _


open Classical in
theorem prime_power_coordinate_transfer (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {ν : Type} [Fintype ν]
    [DecidableEq ν] {r q₁ m : ℕ} [NeZero q₁] [NeZero m] (ϖ : 𝓞 L) (X : Fin (r + 1) × ν → characteristic_locus → mem_of_coordinate_extension w.D q₁)
    (T : characteristic_locus → Fin (r + 1) × ν → mem_of_coordinate_extension w.D m) (Z : ν × Fin (r + 1) → characteristic_locus → mem_of_coordinate_extension w.D (q₁ * m))
    (c : (Fin (r + 1) × ν → mem_of_coordinate_extension w.D m) → Fin (r + 1) × ν → 𝓞 L) {ε₁ ε₂ : ℝ}
    (int_109 : thi_100 (fun o => ∃ x : Fin (r + 1) × ν,
               ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) * w.conjugate_integer_family 1 (Z (x.2, l)) o ≠
                 w.conjugate_integer_family 1 (X x) o + (q₁ : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x) ≤ ε₂)
    (F : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n))
    (hF : w.prime_power_approximation_1 P n ε₁ F fun x => w.conjugate_integer_family 1 (X x)) (h_le_5388 : siegel_uniformization_1 (exi_114 (fun o i => F i o) T)) :
    w.prime_power_approximation_1 P n (ε₂ + (r + 1) * ε₁)
      (fun y o => PrimeMeasureTheory.exists_unique_power_series_lift (-w.pow_100 P n (y.2 • ϖ)) (fun i => F ((i, y.1.1), y.2) o +
        w.pow_100 P n (y.2 • ((q₁ : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (T o (i, y.1.1)) -
          ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, y.1.1)))) y.1.2)
      fun y => w.conjugate_integer_family 1 (Z y) := by
  let ρ : ((ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    Equiv.arrowCongr (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)) (Equiv.refl _)
  refine ⟨?_, ?_⟩
  · have h_loc_20222 := siegel_uniformization_1.finite_polynomial_system_estimate h_le_5388 fun t => (swap_index_equiv (fun τ => w.pow_100 P n (τ • ϖ))
      (fun x => w.pow_100 P n (x.2 • ((q₁ : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (t x.1) -
        ((q₁ * m : ℕ) : 𝓞 L) * c t x.1)))).trans ρ
    have h1 := FiniteMeasureModels.siegel_uniformization_comp_equiv (siegel_uniformization_1.exists_level_three_translate h_loc_20222) ρ.symm
    convert h1 using 1
    · funext o
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    all_goals first | rfl | (classical exact inferInstance)
  · rintro ⟨j, k⟩ τ'
    have log_height_nat_cast_le_finrank_mul : ∀ a : ℕ, τ' • (a : 𝓞 L) = a := fun a => by
      first
        | simp
        | (rw [← nsmul_one, smul_comm, smul_one])
        | exact map_natCast (MulSemiringAction.toRingHom _ (𝓞 L) τ') a
    have ten_101 : ∀ (a : 𝓞 L) (e : ℕ), w.pow_100 P n (a ^ e) = w.pow_100 P n a ^ e := fun a e => by
      rw [w.prime_power_sum_eq_sum_components hP, w.prime_power_sum_eq_sum_components hP, map_pow]
    have hε₁ : 0 ≤ ε₁ := le_trans measureReal_nonneg (hF.2 (0, j) τ')
    refine (frame_matrix_mul_apply_mono_1 (B := fun o => (∃ x : Fin (r + 1) × ν,
          ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) *
              w.conjugate_integer_family 1 (Z (x.2, l)) o ≠
            w.conjugate_integer_family 1 (X x) o + (q₁ : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x) ∨
        ∃ i : Fin (r + 1), F ((i, j), τ') o ≠ w.pow_100 P n (τ' • w.conjugate_integer_family 1 (X (i, j)) o)) ?_).trans ?_
    · intro o eva_108
      by_contra hc
      push_neg at hc
      obtain ⟨hfr, hFi⟩ := hc
      apply eva_108
      have key : PrimeMeasureTheory.exists_unique_power_series_lift (w.pow_100 P n (τ' • ϖ)) (fun l => w.pow_100 P n (τ' • w.conjugate_integer_family 1 (Z (j, l)) o)) =
          fun i => F ((i, j), τ') o + w.pow_100 P n (τ' • ((q₁ : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (T o (i, j)) -
            ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, j))) := by
        funext i
        rw [PrimeMeasureTheory.binomial_translation_tail_sum]
        beta_reduce
        rw [hFi i, ← map_add, ← smul_add, ← add_sub_assoc, ← hfr (i, j)]
        dsimp only
        rw [Finset.smul_sum, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [smul_mul', smul_mul', w.reduce_matrix_mul_1 hP, w.reduce_matrix_mul_1 hP, smul_pow', log_height_nat_cast_le_finrank_mul, w.residue_map_nat_cast hP, ten_101]
      show PrimeMeasureTheory.exists_unique_power_series_lift (-w.pow_100 P n (τ' • ϖ)) (fun i => F ((i, j), τ') o + w.pow_100 P n (τ' • ((q₁ : 𝓞 L) *
          exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (T o (i, j)) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, j)))) k =
        w.pow_100 P n (τ' • w.conjugate_integer_family 1 (Z (j, k)) o)
      rw [← key, lift_neg_lift]
    · refine (frame_matrix_apply_add _ _).trans (add_le_add int_109 ?_)
      refine (frame_mass_union_le_sum _).trans ?_
      calc ∑ i : Fin (r + 1), thi_100 (fun o => F ((i, j), τ') o ≠ w.pow_100 P n (τ' • w.conjugate_integer_family 1 (X (i, j)) o))
          ≤ ∑ _i : Fin (r + 1), ε₁ := Finset.sum_le_sum fun i _ => hF.2 (i, j) τ'
        _ = (r + 1) * ε₁ := by simp [Finset.sum_const, nsmul_eq_mul]

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticDistribution_2
