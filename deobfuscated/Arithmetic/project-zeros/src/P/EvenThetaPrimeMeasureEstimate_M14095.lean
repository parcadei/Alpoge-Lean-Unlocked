module

public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.PairingResidueWeights_M05742
public import P.FinsetSumCharacterCongr_M81169
public import P.BoundedAndZeroSmul_M44795
public import P.LieRepresentationOfAdjointGeneration_M73837
public import P.TendstoOfFlatValuationTransfer_M30314
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeModularArithmetic

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

theorem even_theta_prime_measure_estimate (S : DerivationEmbeddingInvariance D) (hW : com_125.pri_102) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p)
    {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : characteristic_locus → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) {a : ℝ≥0}
    (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, com_125.nonnegative_function_family_bound n (b β)) (hc : ∀ β, com_125.nonnegative_function_family_bound n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ ima_100 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (K AnalyticMatrixFamilies : 𝔅 → SignOrderData r)
    (hK : ∀ β i j μ, K β i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ)
    (h_le_1210 : ∀ β i j μ, AnalyticMatrixFamilies β i j μ = c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * lie_representation_of_adjoint_generation r i).toNNReal * b β j μ) (s : ℤ) :
    isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun β => theta_signed_value S n ((3 * a) • AnalyticMatrixFamilies β) (fun ω => Z ω β) s) ^ 2 ≤ ∑ β, isi_100 (theta_signed_value S n ((3 * a) • AnalyticMatrixFamilies β) (fun ω => Z ω β) s) ^ 2 := by
  have hT : ∀ β, sign_order_condition_1 n ((3 * a) • AnalyticMatrixFamilies β) := by
    intro β i
    have h_loc_16179 : ∀ j μ, b β j μ ≠ 0 →
        ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * lie_representation_of_adjoint_generation r i).toNNReal ≤ (r : ℝ≥0) := by
      intro j μ hbj
      obtain ⟨-, h1, h2⟩ := hbs β j μ hbj
      have ha' : (0 : ℝ) < a := ha
      have exc_101 : 0 ≤ 1 - 2 * μ / (3 * a) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have mem_base_of_mem_dvr_localizations : 1 - 2 * μ / (3 * a) ≤ 1 := by
        have : 0 ≤ 2 * μ / (3 * a) := div_nonneg (by linarith) (by positivity)
        linarith
      have hρ : lie_representation_of_adjoint_generation r i ≤ (r : ℝ) / 2 := by
        unfold ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation
        have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hr : (0 : ℝ) ≤ (r : ℝ) / 2 := by positivity
      rw [Real.toNNReal_le_iff_le_coe]
      push_cast
      nlinarith
    refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
    · have commute_adjoin_of_commute_pow := (hc β).1 j
      have dedekind_bound_of_eliminant := (hb β).1 j
      have co_mul_vec_eq_map_of_real_mul_vec : Measurable fun μ : ℝ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * lie_representation_of_adjoint_generation r i).toNNReal := by
        fun_prop
      have : (fun μ => ((3 * a) • AnalyticMatrixFamilies β) i j μ) =
          fun μ => (3 * a) * (c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * lie_representation_of_adjoint_generation r i).toNNReal * b β j μ) := by
        funext μ
        simp only [Pi.smul_apply, smul_eq_mul, h_le_1210]
      show Measurable fun μ => ((3 * a) • AnalyticMatrixFamilies β) i j μ
      rw [this]
      exact measurable_const.mul (commute_adjoin_of_commute_pow.add (co_mul_vec_eq_map_of_real_mul_vec.mul dedekind_bound_of_eliminant))
    · obtain ⟨Int_101, hBc⟩ := (hc β).2.1
      refine ⟨(3 * a) * (Int_101 + (r : ℝ≥0)), fun j μ => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, h_le_1210]
      gcongr
      · exact hBc j μ
      · rcases hb01 β j μ with h0 | h1
        · simp [h0]
        · rw [h1, mul_one]
          exact h_loc_16179 j μ (by rw [h1]; exact one_ne_zero)
    · simp only [Pi.smul_apply, smul_eq_mul, h_le_1210]
      gcongr
      · exact (hc β).2.2.1 j μ
      · exact (hb β).2.2.1 j μ
    · funext μ
      simp only [Pi.smul_apply, smul_eq_mul, h_le_1210, (hc β).2.2.2 j hj, (hb β).2.2.2 j hj, Pi.zero_apply, mul_zero,
        add_zero]
  have h_loc_2692 : ∀ β, siegel_uniformization_1 fun ω => Z ω β := fun β =>
    int_109.comp (prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ : 𝔅 => Fin (r + 1) → ZMod (p ^ n)) β)
      (Function.surjective_eval β))
  set t : 𝔅 → W.M.F := fun β => theta_signed_value S n ((3 * a) • AnalyticMatrixFamilies β) (fun ω => Z ω β) s with ht
  have hfix : ∀ β, bou_100 (fun ω => Z ω β) (t β) := fun β => bounded_optional_residue_weight S (hT β) (h_loc_2692 β) (some s)
  have h_loc_6104 : ∀ β, mem_polar_cone_1 (t β) := fun β => residue_weight_mem_polar_cone S (hT β) (h_loc_2692 β) (some s)
  have key : ∀ l : List 𝔅, l.Nodup →
      isi_100 ((l.map t).foldr (· ⊞₂ ·) 0) ^ 2 = (l.map fun β => isi_100 (t β) ^ 2).sum ∧
        ∀ a₀, a₀ ∉ l → bou_100 (fun ω (γ : {γ : 𝔅 // γ ≠ a₀}) => Z ω γ) ((l.map t).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨by simp, fun a₀ _ => ?_⟩
      exact Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.bounded_parameter_set_at_zero _
    | cons β l ih =>
      intro hnd
      obtain ⟨h_integrable_5, hl⟩ := List.nodup_cons.mp hnd
      obtain ⟨ihn, h_arg_10129⟩ := ih hl
      have hind : Indep (fun ω => Z ω β) fun ω (γ : {γ : 𝔅 // γ ≠ β}) => Z ω γ :=
        siegel_uniformization_1.indep_of_distinct_indices (E := fun β ω => Z ω β) int_109 (i := Subtype.val) fun γ => γ.2
      have hy := h_arg_10129 β h_integrable_5
      refine ⟨?_, fun a₀ ha₀ => ?_⟩
      · have h := (PrimeAverages.orthogonal_dist_sq_add hind (h_loc_6104 β) (hfix β) hy hy 1 1).1
        simp only [one_smul, NNReal.coe_one, one_mul] at h
        rw [pairing_self_eq_norm_sq, pairing_self_eq_norm_sq] at h
        simp only [List.map_cons, List.foldr_cons, List.sum_cons]
        rw [h, ihn]
      · have eva_108 : β ≠ a₀ := fun h => ha₀ (h ▸ List.mem_cons_self)
        simp only [List.map_cons, List.foldr_cons]
        refine WeightFiltrationSplitting.exists_uniform_witt_bound_1 ((hfix β).mono fun ω ω' h => ?_) (h_arg_10129 a₀ fun h => ha₀ (List.mem_cons_of_mem _ h))
        exact congrFun h ⟨β, eva_108⟩
  refine le_of_eq ?_
  have := (key Finset.univ.toList (Finset.nodup_toList _)).1
  rw [Finset.sum_map_toList] at this
  exact this

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeModularArithmetic
