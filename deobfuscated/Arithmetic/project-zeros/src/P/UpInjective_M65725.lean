module

public import P.InjectiveFiberMapEstimate_M13121
public import P.ValuationMatrixAddAssoc_M07286
public import P.ExistsInverseErrorScale_M14576
public import P.IndependentPairApproximation_M17583

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies

open ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies.FiniteResidueCoordinates

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueSets

namespace FinitePartition_2

theorem zero_add_left {A : DenseRationalPlaceSystem} (x : A.M.F) : (0 : A.M.F) ⊞₂ x = x := by
  have h := smul_add_smul_same (0 : ℝ≥0) 1 x
  rwa [MetricCone.zero_smul', one_smul, zero_add, one_smul] at h

variable {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : endpoint_order_condition Pl h_arg_11590 σ)

def iterate_selected_coordinates (a : ℕ) (q : σ → ℕ) (S : Finset Pl) (c : Pl → Fin 3) : Pl → ℤ := fun π =>
  if π ∈ S then -((a : ℤ) * q (e.up π) * integer_triple_1 (c π)) else 0

theorem endpoint_sum_empty (a : ℕ) (q : σ → ℕ) (c : Pl → Fin 3) : iterate_selected_coordinates e a q ∅ c = 0 := by
  funext π
  simp [iterate_selected_coordinates]

theorem up_injective_1 : Function.Injective e.up := by
  intro π π' h
  simpa [endpoint_order_condition.up] using h

end FinitePartition_2

theorem endpoint_residue_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_arg_11590] {e : endpoint_order_condition Pl h_arg_11590 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (ha : e.AuxiliarySizeBounds a q) (h_loc_11852 : e.AuxiliarySizeBounds a Q) (polynomial_differentiation : a ≤ 2)
    (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (h_le_6175 : 1 ≤ Hn) (weight_difference_bound : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (blo_104 : 4 ≤ J)
    (h_loc_12039 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.InvariantPairApproximation sc (e.skew_adjoint_of_hermitian_contraction a Q α) (st' α)) (h_loc_19163 : ∀ π, w.InvariantPairApproximation sc (Q (e.lo π)) (st' (e.lo π))) :
    Le (fun b c => single_variable_substitution e 0 (fun π => -((a : ℤ) * q (e.up π) * e.box_place_weight_1 a wi c π)) b)
      (box_index_data e h_loc_11852 (fun α => (J' α).toEquivariantApproximation.toInv_100) (fun π => (h_loc_19163 π).toEquivariantApproximation.toInv_100))
      (square_corner_bounds_map 1 (e.box_place_color a wi) (exists_bounded_local_ideal_expansion : Inv_100 w (Box (e.skew_adjoint_of_hermitian_contraction a q))))
      (prime_power_residue_family_condition.neg_mul_error_bound sc 2 * Real.sqrt (Fintype.card σ)) := by
  refine ⟨fun d => single_substitution_bijective e _, fun A X h_le_5470 => ?_⟩
  beta_reduce
  obtain ⟨hA, hX, h_arg_4933⟩ := uniform_pair_iff.mp h_le_5470
  set β : characteristic_locus → Pl → Fin 3 := fun o => e.box_place_color a wi (X o) with h_loc_17078
  have h_le_1416 : observable_relation β X := fun ω ω' h => by simp only [h_loc_17078, h]
  have h_loc_5020 : Loc β := hX.1.smooth_curve_pair_function h_le_1416
  set DifferentialGeneratingSystem := box_index_data e h_loc_11852 (fun α => (J' α).toEquivariantApproximation.toInv_100) (fun π => (h_loc_19163 π).toEquivariantApproximation.toInv_100) with h_le_5518
  set c0 : ℝ := 50 * sc.e + 20 * exists_uniform_approximation_exponent (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T with hc0
  have hy : (square_corner_bounds_map 1 (e.box_place_color a wi) (exists_bounded_local_ideal_expansion : Inv_100 w (Box (e.skew_adjoint_of_hermitian_contraction a q)))).Y X = witt_lift_matrix_condition w.A.toNormalizedMeasureAction β := by
    show (0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction β = witt_lift_matrix_condition w.A.toNormalizedMeasureAction β
    rw [one_smul, FinitePartition_2.zero_add_left]
  set B : Finset Pl → characteristic_locus → Box (e.skew_adjoint_of_hermitian_contraction a Q) :=
    fun S o => single_variable_substitution e 0 (FinitePartition_2.iterate_selected_coordinates e a q S (β o)) (A o) with h_le_2249
  have hact : (fun o => single_variable_substitution e 0 (fun π => -((a : ℤ) * q (e.up π) * e.box_place_weight_1 a wi (X o) π)) (A o)) =
      B Finset.univ := by
    funext o
    simp only [h_le_2249]
    congr 1
    funext π
    simp only [FinitePartition_2.iterate_selected_coordinates, Finset.mem_univ, if_true, h_loc_17078]
    rw [endpoint_modulus_weight_estimate e ha.1 polynomial_differentiation hw hwH h_le_6175 weight_difference_bound blo_104 (X o) π]
  rw [hy, hact]
  have h_ne_zero_1238 : ∀ S, siegel_uniformization_1 (B S) ∧ Indep β (B S) := by
    intro S
    have h := Indep.finite_polynomial_system_estimate hA h_arg_4933 (fun x : Box (e.skew_adjoint_of_hermitian_contraction a q) =>
      Equiv.ofBijective _ (single_substitution_bijective e (Q' := e.skew_adjoint_of_hermitian_contraction a Q) (FinitePartition_2.iterate_selected_coordinates e a q S (e.box_place_color a wi x))))
    exact ⟨h.1, (h.2.mono (fun _ _ h => h) h_le_1416).symm⟩
  have h_loc_11059 : Fintype.card Pl ≤ Fintype.card σ := Fintype.card_le_of_injective _ (FinitePartition_2.up_injective_1 e)
  have hPl : (Fintype.card Pl : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (by exact_mod_cast h_loc_11059) hσ
  have hH : H β ≤ sc.G := entropy_le_scale h_loc_5020 sc hT hPl
  have integral_base_eq : (4 : ℝ) ≤ sc.T ^ 10 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) sc.hundred_le_thirtieth_power 10)
  have h_loc_6163 : (sc.T ^ 10)⁻¹ ≤ 1 / 4 := by
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 4) integral_base_eq
    simpa [one_div] using h1
  have hκ : ∀ (π₀ : Pl) (c : Pl → Fin 3), |(((-((a : ℤ) * q (e.up π₀) * integer_triple_1 (c π₀))) : ℤ) : ℝ)| ≤
      (sc.T ^ 10)⁻¹ * (e.skew_adjoint_of_hermitian_contraction a Q (e.up π₀) : ℝ) := by
    intro π₀ c
    have hd : |((integer_triple_1 (c π₀) : ℤ) : ℝ)| ≤ 1 := by
      generalize c π₀ = i
      fin_cases i <;> simp [integer_triple_1]
    have hq : (q (e.up π₀) : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q (e.up π₀) := by
      rw [le_inv_mul_iff₀ (by positivity)]
      linarith [hQ (e.up π₀)]
    have ha0 : (0 : ℝ) ≤ a := by positivity
    have tan_101 : (0 : ℝ) ≤ q (e.up π₀) := by positivity
    rw [lifted_modulus_apply e a Q π₀]
    push_cast
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg tan_101]
    calc (a : ℝ) * q (e.up π₀) * |((integer_triple_1 (c π₀) : ℤ) : ℝ)| ≤ a * q (e.up π₀) * 1 := by gcongr
      _ ≤ a * ((sc.T ^ 10)⁻¹ * Q (e.up π₀)) := by rw [mul_one]; gcongr
      _ = (sc.T ^ 10)⁻¹ * (a * Q (e.up π₀)) := by ring
  have exists_square_parameter_configuration : ∀ (S : Finset Pl) (π₀ : Pl), π₀ ∉ S →
      dist (DifferentialGeneratingSystem.Y (B S) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction β) (DifferentialGeneratingSystem.Y (B (insert π₀ S)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction β) ≤ c0 := by
    intro S π₀ hπ₀
    set k : (Pl → Fin 3) → ℤ := fun c => -((a : ℤ) * q (e.up π₀) * integer_triple_1 (c π₀)) with entry_bound_and_exists_pullback
    have hk : ∀ c, (a : ℤ) ∣ k c := fun c => by
      simp only [entry_bound_and_exists_pullback]
      exact (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _).neg_right
    have hB' : B (insert π₀ S) = fun o => single_variable_substitution e 0 (fun π => if π = π₀ then k (β o) else 0) (B S o) := by
      funext o
      simp only [h_le_2249]
      rw [substitution_add]
      congr 1
      funext π
      simp only [entry_bound_and_exists_pullback, Pi.add_apply, FinitePartition_2.iterate_selected_coordinates, Finset.mem_insert]
      by_cases hπ : π = π₀
      · rw [hπ]
        simp [hπ₀]
      · simp [hπ]
    refine (endpoint_siegel_family_bound h_loc_11852 (fun α => (J' α).toEquivariantApproximation.toInv_100) (fun π => (h_loc_19163 π).toEquivariantApproximation.toInv_100) h_loc_5020
      (h_ne_zero_1238 S).1 (h_ne_zero_1238 _).1 (h_ne_zero_1238 S).2 (h_ne_zero_1238 _).2 π₀ k hk hB').trans ?_
    have hU : siegel_uniformization_1 (fun o => B S o (e.up π₀)) := siegel_uniformization_1.comp (h_ne_zero_1238 S).1 (padic_coefficient_proj (Q := e.skew_adjoint_of_hermitian_contraction a Q) (e.up π₀))
    have h_loc_22271 : Indep (fun o => B S o (e.up π₀)) β :=
      (h_ne_zero_1238 S).2.symm.mono (fun ω ω' h => congrFun h _) (fun _ _ h => h)
    exact FlatUltrafilterModel.InvariantPairApproximation.independent_pair_approximation_1 w (J' (e.up π₀)) hU h_loc_5020 h_loc_22271 hH k h_loc_6163 (hκ π₀)
  have hchain : ∀ S : Finset Pl,
      dist (DifferentialGeneratingSystem.Y A ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction β) (DifferentialGeneratingSystem.Y (B S) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction β) ≤ S.card * c0 := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · have h0 : B ∅ = A := by
        funext o
        simp only [h_le_2249, FinitePartition_2.endpoint_sum_empty, substitution_zero]
      rw [h0, dist_self]
      simp
    · intro π₀ S hπ₀ ih
      calc dist (DifferentialGeneratingSystem.Y A ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction β) (DifferentialGeneratingSystem.Y (B (insert π₀ S)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction β)
          ≤ dist (DifferentialGeneratingSystem.Y A ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction β) (DifferentialGeneratingSystem.Y (B S) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction β) +
            dist (DifferentialGeneratingSystem.Y (B S) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction β) (DifferentialGeneratingSystem.Y (B (insert π₀ S)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction β) :=
            dist_triangle _ _ _
        _ ≤ S.card * c0 + c0 := add_le_add ih (exists_square_parameter_configuration S π₀ hπ₀)
        _ = (insert π₀ S).card * c0 := by
            rw [Finset.card_insert_of_notMem hπ₀]
            push_cast
            ring
  refine (hchain Finset.univ).trans ?_
  rw [Finset.card_univ]
  exact prime_power_residue_error_le sc hT h_loc_11059 Fintype.card_pos hσ

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies
