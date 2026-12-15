import P.FiberDegreeBounds_M00430

noncomputable section

namespace w_arith.AbelianHeights_1.WeierstrassModelHeights

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace weierstrass_integrality_condition_holds

variable {K F : Type} [Field K] [Field F] [Algebra K F] {g : ℕ}

theorem linear_independent_scalar_tower :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K F F)
      (IsScalarTower.toAlgHom K K F)) := by
  have h : Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K F F)
      (IsScalarTower.toAlgHom K K F) = (Algebra.TensorProduct.rid K K F).toAlgHom := by
    ext a
    simp
  rw [h]
  exact (Algebra.TensorProduct.rid K K F).injective

theorem local_height_contribution_nonpos [NumberField K] (m : AffineFunctionFieldModel K F g)
    (exh_100 : ∀ O : ValuationSubring F, InLogLattice_1 O 1 (m.base_change_volume_form K F))
    (w : HeightOneSpectrum (𝓞 K)) : m.local_height_contribution w ≤ 0 := by
  unfold AffineFunctionFieldModel.local_height_contribution
  refine iInf_le_of_le K ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le (Algebra.id K) ?_
  refine iInf_le_of_le F ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le (Algebra.id F) ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le w ?_
  refine iInf_le_of_le linear_independent_scalar_tower ?_
  refine iInf_le_of_le ?_ ?_
  · simp
  refine iInf_le_of_le (fun c => by simp) ?_
  refine iSup_le fun O => iSup_le fun _ => iSup_le fun _ => ?_
  refine sInf_le_of_le (b := ((0 : ℝ) : EReal)) ⟨0, ⟨1, one_ne_zero, ?_, ?_⟩, rfl⟩ le_rfl
  · simpa using exh_100 O
  · simp [normalizedLogAbs_1, placeOrder_1]

end weierstrass_integrality_condition_holds

theorem weierstrass_integrality_condition_holds : weierstrass_integrality_condition_9 := by
  intro K F _ _ _ _ g m V hV h_loc_1904 exh_100
  have hfin : m.height_threshold_1 ≤ 0 := by
    unfold AffineFunctionFieldModel.height_threshold_1
    have h0 : ∑' w : HeightOneSpectrum (𝓞 K), (m.local_height_contribution w).toENNReal = 0 :=
      ENNReal.tsum_eq_zero.mpr fun w =>
        EReal.toENNReal_of_nonpos (weierstrass_integrality_condition_holds.local_height_contribution_nonpos m exh_100 w)
    rw [h0]
    simp
    exact EReal.coe_ennreal_nonneg _
  have h_loc_5629 : ∀ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archimedean_contribution s) ≤
      ((Real.log V / 2 : ℝ) : EReal) := by
    intro s
    have h1 : ENNReal.log (m.archimedean_contribution s) ≤ (Real.log V : EReal) := by
      rw [← ENNReal.log_ofReal_of_pos hV]
      exact ENNReal.log_le_log (h_loc_1904 s)
    calc ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archimedean_contribution s)
        ≤ ((1 / 2 : ℝ) : EReal) * (Real.log V : EReal) :=
          mul_le_mul_of_nonneg_left h1 (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))
      _ = ((Real.log V / 2 : ℝ) : EReal) := by
          rw [← EReal.coe_mul]
          congr 1
          ring
  have h_loc_14565 : ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archimedean_contribution s) ≤
      ((finrank ℚ K * (Real.log V / 2) : ℝ) : EReal) := by
    calc ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archimedean_contribution s)
        ≤ ∑ _s : K →+* ℂ, ((Real.log V / 2 : ℝ) : EReal) :=
          Finset.sum_le_sum fun s _ => h_loc_5629 s
      _ = ((finrank ℚ K * (Real.log V / 2) : ℝ) : EReal) := by
          rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, ← EReal.coe_nsmul,
            _root_.nsmul_eq_mul]
  unfold AffineFunctionFieldModel.lang_silverman_constant
  rw [EReal.le_neg, ← EReal.coe_neg]
  calc m.height_threshold_1 + ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archimedean_contribution s)
      ≤ 0 + ((finrank ℚ K * (Real.log V / 2) : ℝ) : EReal) := add_le_add hfin h_loc_14565
    _ = ((-(finrank ℚ K * (-Real.log V / 2)) : ℝ) : EReal) := by
        rw [zero_add]
        congr 1
        ring

end w_arith.AbelianHeights_1.WeierstrassModelHeights
