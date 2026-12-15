module
public import P.FinsetSumCharacterCongr_M76167
public import P.ExistsScaledComparisonMaps_M33698
public import P.NormalizeEqSelfOfZero_M27767

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem projection_finset_sum_eq_zero {A : DenseRationalPlaceSystem} {σ : Type} (s : Finset σ) (u : σ → A.M.F) (hu : ∀ i ∈ s, (u i).mul_volume_ball_le_lintegral_of_circle_average = 0) :
    (prime_power_fiber_scaling_finset_sum s u).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).mul_volume_ball_le_lintegral_of_circle_average = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    intro l hl
    induction l with
    | nil =>
      show (0 : A.M.F).mul_volume_ball_le_lintegral_of_circle_average = 0
      rw [← MetricCone.nnreal_zero_smul (0 : A.M.F), Mri_100.residue_weight_eq_succ]
      simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [Mri_100.filtration_sum_projection, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

namespace PrimeBoundParameters
variable (L : PrimeBoundParameters)

theorem truncated_orbit_approximation (w : FlatUltrafilterModel) {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {Lp : ℕ} (t : Tow_100 g Lp) {c : ℕ} {G₀ e₀ ε₀ : ℝ}
    (hF : L.AuxiliarySizeBounds c sc g t G₀ e₀ ε₀) (hnpos : 0 < L.n)
    (ExtendedLieSubalgebraData : ∀ r k, w.EquivariantApproximation sc.ω (L.MonotoneOrbitBounds k) sc.n (t.trunc r).concatenate_intervals G₀ G₀ e₀ sc.τ ε₀)
    (Z : ∀ k, characteristic_locus → ZMod (L.MonotoneOrbitBounds k)) (int_109 : ∀ k < L.n, siegel_uniformization_1 (Z k)) (V : Fin L.n → characteristic_locus → ℤ)
    (hV : ∀ k : Fin L.n, V k = exists_uniform_adjoint_residual_bound (Z k)) :
    w.galois_approximation_condition sc (fun α : Fin L.n => (t.trunc (L.n - α)).concatenate_intervals) V
      (prime_power_fiber_scaling_finset_sum (Finset.range L.n) fun k => (ExtendedLieSubalgebraData (L.n - k) k).Y (Z k)) := by
  classical
  have hε₀ : 0 ≤ ε₀ :=
    le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P) ((ExtendedLieSubalgebraData (L.n - 0) 0).names (Z 0) (int_109 0 hnpos))
  have hN : (L.n : ℝ) + 1 ≤ Real.exp sc.T := by
    have := hF.card_le
    have := Real.add_one_le_exp sc.T
    linarith
  let a : Fin L.n → ℕ → ℝ → ℝ≥0 := fun α => (t.trunc (L.n - α)).concatenate_intervals
  let e : ℕ → Fin L.n := fun k => if h : k < L.n then ⟨k, h⟩ else ⟨0, hnpos⟩
  have he : ∀ k (hk : k < L.n), e k = ⟨k, hk⟩ := fun k hk => dif_pos hk
  let J : ∀ k, w.EquivariantApproximation sc.ω (L.MonotoneOrbitBounds k) sc.n (a (e k)) G₀ G₀ e₀ sc.τ ε₀ := fun k => ExtendedLieSubalgebraData (L.n - (e k : ℕ)) k
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (prime_power_fiber_scaling_finset_sum (Finset.range L.n) fun k => (J k).Y (Z k)) =
      prime_power_fiber_scaling_finset_sum (Finset.range L.n) fun k => (ExtendedLieSubalgebraData (L.n - k) k).Y (Z k) := by
    refine finset_sum_character_congr_1 _ fun k hk => ?_
    show (ExtendedLieSubalgebraData (L.n - (e k : ℕ)) k).Y (Z k) = _
    rw [he k (Finset.mem_range.1 hk)]
  have hcard : (Finset.range L.n).card ≤ L.n + 1 := by
    rw [Finset.card_range]
    omega
  have hinj : ∀ i ∈ Finset.range L.n, ∀ j ∈ Finset.range L.n, e i = e j → i = j := by
    intro i hi j hj hij
    rw [he i (Finset.mem_range.1 hi), he j (Finset.mem_range.1 hj)] at hij
    exact congrArg Fin.val hij
  have ha0 : ∀ α, (∀ i ∈ Finset.range L.n, e i ≠ α) → a α = 0 := fun α hα =>
    absurd (he α α.2) (hα α (Finset.mem_range.2 α.2))
  have ha : ∀ α, nonnegative_function_family_bound sc.n (a α) := fun α => t.trunc_concatenate_intervals_bound ((Nat.sub_le _ _).trans hF.scale_error_le_fourth_pow)
  have hZ' : ∀ k ∈ Finset.range L.n, siegel_uniformization_1 (Z k) := fun k hk => int_109 k (Finset.mem_range.1 hk)
  have hV' : ∀ k ∈ Finset.range L.n, V (e k) = exists_uniform_adjoint_residual_bound (Z k) := by
    intro k hk
    rw [he k (Finset.mem_range.1 hk)]
    exact hV ⟨k, Finset.mem_range.1 hk⟩
  have h1 : ((L.n + 1 : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by push_cast; linarith [hF.share]
  have h2 : 60 * ((L.n + 1 : ℕ) : ℝ) * e₀ ≤ sc.e := by push_cast; linarith [hF.residue_condition_2]
  have h3 : ((L.n + 1 : ℕ) : ℝ) ≤ Real.exp sc.T := by push_cast; linarith
  have h4 : 10 ^ 5 * ((L.n + 1 : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by push_cast; linarith [hF.prime_power_condition]
  have key := w.injective_profile_estimate (sc := sc) (Finset.range L.n) hcard (by omega) e hinj a ha0 ha J hε₀ Z hZ' V hV'
    hF.parameter_pos_2 h1 h2 hF.one_le_power hF.prime_residue_compatibility_2 h3 h4
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings] at key
  exact key

theorem equivariant_approximation_truncation (w : FlatUltrafilterModel) {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {Lp : ℕ} (t : Tow_100 g Lp) {c : ℕ} {G₀ e₀ ε₀ : ℝ}
    (hF : L.AuxiliarySizeBounds c sc g t G₀ e₀ ε₀) (hnpos : 0 < L.n)
    (ExtendedLieSubalgebraData : ∀ r k, w.EquivariantApproximation sc.ω (L.MonotoneOrbitBounds k) sc.n (t.trunc r).concatenate_intervals G₀ G₀ e₀ sc.τ ε₀) (γ γ₀ : residue_coordinate_space)
    (hγ : ∀ k < L.n, prime_power_lift_condition_reindex γ (L.X k) = valuation_of_directional_difference (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * exists_uniform_adjoint_residual_bound L.R ω)
    (h_loc_18427 : ∀ k < L.n, thi_100 (fun ω => exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex γ₀ (valuation_of_directional_difference (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * exists_uniform_adjoint_residual_bound L.R ω)) ω ≠
      L.small (exists_uniform_adjoint_residual_bound L.R) k ω) ≤ L.n / (L.u : ℝ)) :
    dist (prime_power_fiber_scaling_finset_sum (Finset.range L.n) fun k => (ExtendedLieSubalgebraData (L.n - k) k).Y (prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (L.X k))))
      (prime_power_fiber_scaling_finset_sum (Finset.range L.n) fun k => (ExtendedLieSubalgebraData (L.n - k) k).Y (derivation_residue_set (L.MonotoneOrbitBounds k) (L.small (L.witt_root_polynomial_bounds 1) k))) ≤ 20 * sc.e := by
  classical
  have h_loc_8640 : L.witt_root_polynomial_bounds 1 = exists_uniform_adjoint_residual_bound L.R := by
    funext ω
    simp [witt_root_polynomial_bounds]
  have trdeg_of_surjective_eval_with_relation := L.truncated_orbit_approximation w t hF hnpos ExtendedLieSubalgebraData (fun k => prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (L.X k)))
    (fun k hk => ((L.siegel_uniformization_coordinate_2 hk).prime_power_lift_condition_reindex γ).prime_power_lift_condition_reindex γ₀) (fun α => exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (L.X α)))) (fun α => rfl)
  have trdeg_quotient_ker_of_independent_vars := L.truncated_orbit_approximation w t hF hnpos ExtendedLieSubalgebraData (fun k => derivation_residue_set (L.MonotoneOrbitBounds k) (L.small (L.witt_root_polynomial_bounds 1) k))
    (fun k hk => L.small_basis_coordinates_mod (Or.inr rfl) hk) (fun α => L.small (L.witt_root_polynomial_bounds 1) α)
    (fun α => (L.small_set_preimage (Or.inr rfl) α.2).symm)
  have hu : (0 : ℝ) < L.u := by exact_mod_cast pow_pos L.q₀.2.pos L.b
  have h_loc_1979 : 8 * ((L.n : ℝ) + 1) ≤ sc.τ * L.u := (div_le_iff₀ hu).1 hF.residue_condition
  refine FlatUltrafilterModel.galois_approximation_condition.dist_le_of_approx_minimizers w trdeg_of_surjective_eval_with_relation trdeg_quotient_ker_of_independent_vars (fun α => ?_) (fun P hP => ?_)
  · have h := h_loc_18427 α α.2
    rw [← hγ α α.2, ← h_loc_8640] at h
    refine h.trans ?_
    rw [div_le_iff₀ hu]
    linarith
  · obtain ⟨E₀, h_loc_2542, h_loc_11073⟩ := L.exists_residue_coordinate_approximation (k := L.n) le_rfl ((P : ℕ) ^ sc.n)
    let res : (Fin (L.n + 1) → ZMod ((P : ℕ) ^ sc.n)) →+ (Fin L.n → ZMod ((P : ℕ) ^ sc.n)) :=
      { toFun := fun f => f ∘ Fin.castSucc, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hres : Function.Surjective res := fun g₀ =>
      ⟨Fin.snoc (α := fun _ => ZMod ((P : ℕ) ^ sc.n)) g₀ 0, funext fun i => by simp [res]⟩
    have hU : siegel_uniformization_1 (fun ω (α : Fin L.n) => E₀ ω (Fin.castSucc α)) := h_loc_2542.comp (prime_condition_of_surjective res hres)
    refine ⟨fun α => prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ fun ω => E₀ ω (Fin.castSucc α)), (hU.prime_power_lift_condition_reindex γ).prime_power_lift_condition_reindex γ₀, fun α => ?_⟩
    let A : characteristic_locus → Prop := fun ω => E₀ ω (Fin.castSucc α) ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (L.X α)) ω
    have hA : Loc A := by
      have h1 : Loc (fun ω => E₀ ω (Fin.castSucc α)) := Loc.comp h_loc_2542.1 (fun f => f (Fin.castSucc α))
      have h2 : Loc (derivation_residue_set ((P : ℕ) ^ sc.n) (exists_uniform_adjoint_residual_bound (L.X α))) :=
        Loc.comp (L.siegel_uniformization_coordinate_2 α.2).1 (fun x => ((x.val : ℤ) : ZMod ((P : ℕ) ^ sc.n)))
      exact Loc.comp (Loc.exi_114 h1 h2) (fun p => p.1 ≠ p.2)
    have hpr : thi_100 (fun ω => prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ fun ω => E₀ ω (Fin.castSucc α)) ω ≠
        derivation_residue_set _ (exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (L.X α)))) ω) = thi_100 A := by
      show thi_100 (prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ A)) = thi_100 A
      rw [frame_matrix_reindex_eq γ₀ (hA.prime_power_lift_condition_reindex γ), frame_matrix_reindex_eq γ hA]
    rw [hpr]
    have hmono : thi_100 A ≤ thi_100 (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ L.n ∧
        E₀ ω j ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (L.integral_coordinate_family L.n j) ω) := by
      unfold thi_100
      refine MeasureTheory.measureReal_mono ?_
      intro ω hω
      refine ⟨Fin.castSucc α, by simp only [Fin.coe_castSucc]; exact Nat.ne_of_lt α.2, ?_⟩
      have e1 : L.integral_coordinate_family L.n (Fin.castSucc α) = exists_uniform_adjoint_residual_bound (L.X α) := by
        simp only [integral_coordinate_family, Fin.coe_castSucc, if_pos α.2]
      rw [e1]
      exact hω
    refine hmono.trans (h_loc_11073.trans ?_)
    have hq₀ : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
    have hB : ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ (L.B₀ : ℝ) := by
      push_cast [PrimeBoundParameters.B₀]
      exact pow_le_pow_right₀ hq₀ (by have := L.residue_eq_2; omega)
    have h_mem_1226 : 0 < ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := pow_pos (by linarith) _
    have hm : (((P : ℕ) ^ sc.n : ℕ) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n := by push_cast; ring
    have t1 : 2 * ((L.n : ℝ) + 1) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / L.B₀ ≤
        2 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
      rw [hm]
      exact div_le_div_of_nonneg_left (by positivity) h_mem_1226 hB
    have t2 : 2 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ =
        (4 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) / 2 := by ring
    have matrix_submodule_bound_combined : ((L.n : ℝ) + 1) / L.u ≤ sc.τ / 8 := by
      rw [div_le_iff₀ hu]
      linarith
    have hh := hF.exists_uniform_witt_lifts P hP
    have := sc.tau_pos
    linarith

end PrimeBoundParameters
end com_125
