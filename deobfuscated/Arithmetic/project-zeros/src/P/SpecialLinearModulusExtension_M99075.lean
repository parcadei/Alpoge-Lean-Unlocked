module

public import P.CoordinateExtensionVectorEstimate_M66060
public import P.ExistsPadicLiftOfInvariant_M10566
public import P.UniformizationOfEncodingBounds_M64431
public import P.UniformCompInjective_M26784
public import P.FrameMatrixMulApplyMono_M67572

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.MatrixMeasure_9.prime_power_residue_condition_1

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.DiscreteScaleBounds ExtendedRiemannHypothesis_1.DiscreteScaleBounds.MatrixMeasure_9

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem special_linear_modulus_extension {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] [NeZero m] (h_ne_zero_406 : q₃ = q₂ * m)
    (h_loc_15676 : ContainsSpecialLinear_1 ω S n q₂) (hm : (4 : ℝ) ^ r * S ^ 30 ≤ m)
    (h_arg_3372 : EncodingSizeBounds ω S n fun _ : κ × Fin (r + 1) × w.D => q₃) (v : ℤ) (wed_100 : 1 ≤ v ∧ v ≤ 3)
    (Z : κ × Fin (r + 1) → characteristic_locus → mem_of_coordinate_extension w.D q₂) (U : κ × Fin (r + 1) → characteristic_locus → mem_of_coordinate_extension w.D m)
    (hZU : siegel_uniformization_1 (exi_114 (fun o ν => Z ν o) fun o ν => U ν o)) {P : Nat.Primes} (hP : P ∈ ω.S) :
    ∃ (F₀ : κ × Fin (r + 1) → characteristic_locus → w.D → ZMod ((P : ℕ) ^ n))
      (Q : κ × Fin (r + 1) → characteristic_locus → w.D → Fin (q₂ / (P : ℕ) ^ n))
      (ψ : κ × Fin (r + 1) × w.D → (κ × Fin (r + 1) → mem_of_coordinate_extension w.D m) → ZMod ((P : ℕ) ^ n)),
      siegel_uniformization_1 (exi_114 (exi_114 (fun o x => F₀ x o) fun o x => Q x o) fun o ν => U ν o) ∧
      (∀ x j, thi_100 (fun o => (((Z x o j).val : ℕ) : ℤ) ≠
        (((F₀ x o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q₂) ∧
      com_125.prime_power_residue_condition_1 (local_component_lifting S) (fun (ν : κ × Fin (r + 1) × w.D) o =>
          PrimeMeasureTheory.exists_unique_power_series_lift (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o)
        (fun ν => Ari_102.PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound (residue_coordinate_map w q₂ m q₃ v Z U ν)) := by
  classical
  subst h_ne_zero_406
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_mem_1963 : (P : ℕ) ^ n ≤ q₂ := by
    have h := h_loc_15676 P hP
    have h1 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have h0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
    have h2 : (((P : ℕ) ^ n : ℕ) : ℝ) ≤ q₂ := by push_cast; nlinarith
    exact_mod_cast h2
  let e₁ : ((κ × Fin (r + 1) → mem_of_coordinate_extension w.D q₂) × (κ × Fin (r + 1) → mem_of_coordinate_extension w.D m)) ≃
      ((κ × Fin (r + 1) × w.D → ZMod q₂) × (κ × Fin (r + 1) → mem_of_coordinate_extension w.D m)) :=
    { toFun := fun p => (fun ν => p.1 (ν.1, ν.2.1) ν.2.2, p.2)
      invFun := fun p => (fun x j => p.1 (x.1, x.2, j), p.2)
      left_inv := fun p => rfl
      right_inv := fun p => rfl }
  have h_le_5808 : siegel_uniformization_1 (exi_114 (fun o (ν : κ × Fin (r + 1) × w.D) => Z (ν.1, ν.2.1) o ν.2.2) fun o ν => U ν o) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv hZU e₁
  obtain ⟨hX, hlo_105, hI⟩ := uniform_pair_iff.1 h_le_5808
  obtain ⟨E₀, Q₀, h_le_784, hind, hpr⟩ := uniformization_of_indep_local (q := fun _ : κ × Fin (r + 1) × w.D => q₂)
    (X := fun ν o => Z (ν.1, ν.2.1) o ν.2.2) hX hlo_105.1 hI (m := (P : ℕ) ^ n) (fun _ => h_mem_1963)
  have h_loc_15058 : siegel_uniformization_1 (exi_114 (fun o (ν : κ × Fin (r + 1) × w.D) => (E₀ ν o, Q₀ ν o)) fun o ν => U ν o) := by
    refine uniform_pair_iff.2 ⟨h_le_784, hlo_105, hind.mono (fun o o' h => ?_) (fun _ _ h => h)⟩
    have h1 := congrArg (fun t => t.2.1) h
    have h2 := congrArg (fun t => t.2.2) h
    funext ν
    exact Prod.ext (congrFun h1 ν) (congrFun h2 ν)
  let g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := PrimeMeasureTheory.scalar_step_matrix r v
  have hgU : IsUnit (g.map (Int.cast : ℤ → ZMod (q₂ * m))) := by
    rw [MatrixUnits.map_scalar_step_matrix_1]
    exact MatrixUnits.is_unit_scalar_step r _
  let G : characteristic_locus → κ × Fin (r + 1) × w.D → ZMod q₂ × ZMod m := fun o ν =>
    (Z (ν.1, ν.2.1) o ν.2.2, U (ν.1, ν.2.1) o ν.2.2)
  let h_loc_16674 : ((κ × Fin (r + 1) → mem_of_coordinate_extension w.D q₂) × (κ × Fin (r + 1) → mem_of_coordinate_extension w.D m)) ≃
      (κ × Fin (r + 1) × w.D → ZMod q₂ × ZMod m) :=
    { toFun := fun p ν => (p.1 (ν.1, ν.2.1) ν.2.2, p.2 (ν.1, ν.2.1) ν.2.2)
      invFun := fun f => (fun (x : κ × Fin (r + 1)) (j : w.D) => (f (x.1, x.2, j)).1,
        fun (x : κ × Fin (r + 1)) (j : w.D) => (f (x.1, x.2, j)).2)
      left_inv := fun p => rfl
      right_inv := fun f => rfl }
  have hG : siegel_uniformization_1 G := FiniteMeasureModels.siegel_uniformization_comp_equiv hZU h_loc_16674
  let W : κ → w.D → characteristic_locus → Fin (r + 1) → ZMod (q₂ * m) := fun b ι o l =>
    ResidueDensity.polynomial_matrix_induction_step q₂ m (Z (b, l) o ι, U (b, l) o ι)
  have hW : ∀ b ι, siegel_uniformization_1 (W b ι) := by
    intro b ι
    have h1 : siegel_uniformization_1 (fun o (l : Fin (r + 1)) => G o (b, l, ι)) :=
      com_125.Field.IntegralBasisPrimeParameters.GaloisEmbeddings_2.WittAuxiliaryPolynomial.uniform_comp_injective hG (f := fun l => (b, l, ι))
        (fun l l' h => by simpa using h)
    exact FiniteMeasureModels.siegel_uniformization_comp_equiv h1
      (Equiv.piCongrRight fun _ => Equiv.ofBijective _ (ResidueDensity.polynomial_matrix_step_bijective q₂ m))
  have hc : ∀ (b : κ) (ι : w.D), ∃ c : (Fin (r + 1) → ZMod m) → Fin (r + 1) → ℤ,
      thi_100 (fun o => integer_matrix_residue_lift (q₂ * m) g (W b ι o) ≠ c (upper_digits q₂ m (W b ι o))) ≤
        4 * Fintype.card (Fin (r + 1)) * ((r + 1) * 4 ^ r) / m :=
    fun b ι => exists_siegel_coefficient q₂ m g hgU _ (MatrixUnits.abs_scalar_step_matrix_le_1 r wed_100) (hW b ι)
  choose c h_arg_203 using hc
  let ψ : κ × Fin (r + 1) × w.D → (κ × Fin (r + 1) → mem_of_coordinate_extension w.D m) → ZMod ((P : ℕ) ^ n) := fun ν u =>
    ((∑ l, g ν.2.1 l * ((q₂ : ℤ) * ((u (ν.1, l) ν.2.2).val : ℤ)) -
      ((q₂ * m : ℕ) : ℤ) * c ν.1 ν.2.2 (fun l => u (ν.1, l) ν.2.2) ν.2.1 : ℤ) : ZMod ((P : ℕ) ^ n))
  have h_loc_3080 : siegel_uniformization_1 (exi_114 (exi_114 (fun o (x : κ × Fin (r + 1)) (j : w.D) => E₀ (x.1, x.2, j) o)
      fun o (x : κ × Fin (r + 1)) (j : w.D) => Q₀ (x.1, x.2, j) o) fun o ν => U ν o) := by
    let e₃ : ((κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n) × Fin (q₂ / (P : ℕ) ^ n)) ×
        (κ × Fin (r + 1) → mem_of_coordinate_extension w.D m)) ≃
        (((κ × Fin (r + 1) → w.D → ZMod ((P : ℕ) ^ n)) × (κ × Fin (r + 1) → w.D → Fin (q₂ / (P : ℕ) ^ n))) ×
          (κ × Fin (r + 1) → mem_of_coordinate_extension w.D m)) :=
      { toFun := fun p => ((fun x j => (p.1 (x.1, x.2, j)).1, fun x j => (p.1 (x.1, x.2, j)).2), p.2)
        invFun := fun p => (fun ν => (p.1.1 (ν.1, ν.2.1) ν.2.2, p.1.2 (ν.1, ν.2.1) ν.2.2), p.2)
        left_inv := fun p => rfl
        right_inv := fun p => rfl }
    exact FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_15058 e₃
  refine ⟨fun x o j => E₀ (x.1, x.2, j) o, fun x o j => Q₀ (x.1, x.2, j) o, ψ, h_loc_3080, fun x j => hpr (x.1, x.2, j), ?_, ?_⟩
  ·
    have h_le_374 : siegel_uniformization_1 (exi_114 (fun o (ν : κ × Fin (r + 1) × w.D) => E₀ ν o) fun o ν => U ν o) := by
      obtain ⟨h_arg_14162, h_loc_5493, hI'⟩ := uniform_pair_iff.1 h_loc_15058
      have h2 : siegel_uniformization_1 (exi_114 (fun o (ν : κ × Fin (r + 1) × w.D) => E₀ ν o) fun o (ν : κ × Fin (r + 1) × w.D) => Q₀ ν o) :=
        FiniteMeasureModels.siegel_uniformization_comp_equiv h_arg_14162 (Equiv.arrowProdEquivProdArrow _ _ _)
      exact uniform_pair_iff.2 ⟨(uniform_pair_iff.1 h2).1, h_loc_5493, hI'.mono
        (fun o o' h => by funext ν; exact congrArg Prod.fst (congrFun h ν)) (fun _ _ h => h)⟩
    let T : (κ × Fin (r + 1) → mem_of_coordinate_extension w.D m) → (κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) →
        (κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) :=
      fun u f ν => PrimeMeasureTheory.exists_unique_power_series_lift (v : ZMod ((P : ℕ) ^ n)) (fun l => f (ν.1, l, ν.2.2)) ν.2.1 + ψ ν u
    have hT : ∀ u, Function.Bijective (T u) := by
      intro u
      refine Finite.injective_iff_bijective.1 ?_
      intro f f' h
      funext ν
      have h2 : (fun l => f (ν.1, l, ν.2.2)) = fun l => f' (ν.1, l, ν.2.2) := by
        apply (MatrixUnits.power_series_lift_bijective_1 r (v : ZMod ((P : ℕ) ^ n))).1
        funext i
        have := congrFun h (ν.1, i, ν.2.2)
        simpa [T] using this
      exact congrFun h2 ν.2.1
    obtain ⟨h_arg_11689, -, imaginary_unit_cube⟩ := uniform_pair_iff.1 h_le_374
    exact (Indep.finite_polynomial_system_estimate h_arg_11689 imaginary_unit_cube fun u => Equiv.ofBijective (T u) (hT u)).1
  · rintro ⟨b, i, ι⟩
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ o, (∀ l, ((Z (b, l) o ι).val : ℤ) =
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)) →
        integer_matrix_residue_lift (q₂ * m) g (W b ι o) = c b ι (upper_digits q₂ m (W b ι o)) →
        PrimeMeasureTheory.exists_unique_power_series_lift (v : ZMod ((P : ℕ) ^ n)) (fun l => E₀ (b, l, ι) o) i + ψ (b, i, ι) (fun x => U x o) =
          derivation_residue_set ((P : ℕ) ^ n) (Ari_102.PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound (residue_coordinate_map w q₂ m (q₂ * m) v Z U (b, i, ι))) o := by
      intro o hz h_loc_3012
      have h_loc_13721 : upper_digits q₂ m (W b ι o) = fun l => U (b, l) o ι := by
        funext l
        exact ResidueDensity.cast_val_div_eq_snd q₂ m _
      rw [h_loc_13721] at h_loc_3012
      have hX : residue_coordinate_map w q₂ m (q₂ * m) v Z U (b, i, ι) o =
          ((g.map (Int.cast : ℤ → ZMod (q₂ * m))).mulVec (W b ι o)) i := by
        rw [MatrixUnits.map_scalar_step_matrix_1]
        rfl
      have hlift := congrFun (lift_sub_modulus_mul (q₂ * m) g (W b ι o)) i
      have com_102 : Ari_102.PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound (residue_coordinate_map w q₂ m (q₂ * m) v Z U (b, i, ι)) o =
          (g.mulVec (exists_padic_lift_of_invariant (W b ι o)) - ((q₂ * m : ℕ) : ℤ) • integer_matrix_residue_lift (q₂ * m) g (W b ι o)) i := by
        rw [← hlift]
        simp only [Ari_102.PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound, exists_padic_lift_of_invariant, hX]
      have h_loc_3366 : ∀ l, ((W b ι o l).val : ℤ) = ((Z (b, l) o ι).val : ℤ) + (q₂ : ℤ) * ((U (b, l) o ι).val : ℤ) := by
        intro l
        simp only [W]
        rw [ResidueDensity.zmod_step_val]
        push_cast
        ring
      simp only [derivation_residue_set, com_102, h_loc_3012, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, exists_padic_lift_of_invariant, h_loc_3366]
      have key := ResidueDensity.cast_affine_sum_mod (N := (P : ℕ) ^ n) (fun l => g i l) (fun l => ((Z (b, l) o ι).val : ℤ))
        (fun l => ((E₀ (b, l, ι) o).val : ℤ)) (fun l => ((U (b, l) o ι).val : ℤ))
        (fun l => ((Q₀ (b, l, ι) o : ℕ) : ℤ)) (fun l => E₀ (b, l, ι) o) (fun l => by simp) (fun l => hz l) (q₂ : ℤ)
        (((q₂ * m : ℕ) : ℤ) * c b ι (fun l => U (b, l) o ι) i)
      beta_reduce at key
      rw [key]
      congr 1
      show ((PrimeMeasureTheory.scalar_step_matrix r (v : ZMod ((P : ℕ) ^ n))).mulVec fun l => E₀ (b, l, ι) o) i = _
      rw [← MatrixUnits.map_scalar_step_matrix_1]
      simp [Matrix.mulVec, dotProduct, g]
    have hsub : ∀ o, PrimeMeasureTheory.exists_unique_power_series_lift (v : ZMod ((P : ℕ) ^ n)) (fun l => E₀ (b, l, ι) o) i + ψ (b, i, ι) (fun x => U x o) ≠
          derivation_residue_set ((P : ℕ) ^ n) (Ari_102.PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound (residue_coordinate_map w q₂ m (q₂ * m) v Z U (b, i, ι))) o →
        (∃ l, ((Z (b, l) o ι).val : ℤ) ≠
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)) ∨
        integer_matrix_residue_lift (q₂ * m) g (W b ι o) ≠ c b ι (upper_digits q₂ m (W b ι o)) := by
      intro o h
      by_contra hc
      push Not at hc
      exact h (exists_ad_nilpotent_eigenvector_of_row_pairings o hc.1 hc.2)
    have h1 : (thi_100 fun o => ∃ l, ((Z (b, l) o ι).val : ℤ) ≠
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)) ≤
        ∑ _l : Fin (r + 1), (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ :=
      le_trans (ResidueDensity.frame_mass_union_le_sum (fun l o => ((Z (b, l) o ι).val : ℤ) ≠
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)))
        (Finset.sum_le_sum fun l _ => hpr (b, l, ι))
    have h2 := h_arg_203 b ι
    refine le_trans (ResidueDensity.frame_matrix_mul_apply_mono_1 hsub) (le_trans (ResidueDensity.frame_matrix_apply_add _ _) ?_)
    refine le_trans (add_le_add h1 h2) ?_
    have hr : (r : ℝ) + 1 ≤ S := by
      have hf := (h_arg_3372 (b, i, ι)).1
      have h_le_1907 : (4 : ℝ) ^ r ≤ ((q₂ * m : ℕ) : ℝ) := by
        have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q₂ := by exact_mod_cast NeZero.one_le
        have h_le_6153 : (1 : ℝ) ≤ S ^ 30 := one_le_pow₀ hS1
        have h4 : (0 : ℝ) < 4 ^ r := by positivity
        push_cast
        nlinarith
      have exh_100 : (r : ℝ) * Real.log 4 ≤ S := by
        rw [← Real.log_pow]
        exact le_trans (Real.log_le_log (by positivity) h_le_1907) hf
      have h_lt_43 : (1.38 : ℝ) ≤ Real.log 4 := by
        have := Real.log_two_gt_d9
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        linarith
      have hr0 : (0 : ℝ) ≤ r := by positivity
      nlinarith
    have tan_101 : (0 : ℝ) < q₂ := by exact_mod_cast NeZero.pos q₂
    have hm0 : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
    have hS0 : (0 : ℝ) < S := by linarith
    have ha : (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ S⁻¹ ^ 80 := by
      rw [div_le_iff₀ tan_101, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      have := h_loc_15676 P hP
      push_cast
      linarith
    have hb : (4 : ℝ) ^ r / m ≤ S⁻¹ ^ 30 := by
      rw [div_le_iff₀ hm0, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      linarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have exc_101 : 0 < S⁻¹ := inv_pos.2 hS0
    have mem_base_of_mem_dvr_localizations : S⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hS
    have hSt : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
    have e1 : ((r : ℝ) + 1) * ((((P : ℕ) : ℝ) ^ n) / q₂) ≤ S⁻¹ ^ 79 := by
      have ha' : (((P : ℕ) : ℝ) ^ n) / q₂ ≤ S⁻¹ ^ 80 := by exact_mod_cast ha
      calc ((r : ℝ) + 1) * ((((P : ℕ) : ℝ) ^ n) / q₂) ≤ S * S⁻¹ ^ 80 := by
            apply mul_le_mul hr ha' (by positivity) hS0.le
        _ = S⁻¹ ^ 79 := by rw [pow_succ, ← mul_assoc, mul_comm S, mul_assoc, hSt, mul_one]
    have e2 : 4 * ((r : ℝ) + 1) * (((r : ℝ) + 1) * 4 ^ r) / m ≤ 4 * S⁻¹ ^ 28 := by
      have h_loc_5812 : ((r : ℝ) + 1) ^ 2 ≤ S ^ 2 := by
        have : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
        nlinarith
      calc 4 * ((r : ℝ) + 1) * (((r : ℝ) + 1) * 4 ^ r) / m = 4 * ((r : ℝ) + 1) ^ 2 * (4 ^ r / m) := by ring
        _ ≤ 4 * S ^ 2 * S⁻¹ ^ 30 := by
            apply mul_le_mul (by linarith) hb (by positivity) (by positivity)
        _ = 4 * S⁻¹ ^ 28 := by
            rw [show S⁻¹ ^ 30 = S⁻¹ ^ 2 * S⁻¹ ^ 28 by ring, ← mul_assoc, mul_assoc 4, ← mul_pow, hSt, one_pow,
              mul_one]
    have spe_100 : S⁻¹ ^ 79 + 4 * S⁻¹ ^ 28 ≤ S⁻¹ ^ 20 := by
      have h_loc_15699 : S⁻¹ ^ 59 ≤ 1 := pow_le_one₀ exc_101.le (by linarith)
      have h_le_6587 : 0 ≤ S⁻¹ ^ 20 := by positivity
      calc S⁻¹ ^ 79 + 4 * S⁻¹ ^ 28 = S⁻¹ ^ 20 * (S⁻¹ ^ 59 + 4 * S⁻¹ ^ 8) := by ring
        _ ≤ S⁻¹ ^ 20 * 1 := by
            apply mul_le_mul_of_nonneg_left _ h_le_6587
            have h_le_2637 : S⁻¹ ^ 59 ≤ S⁻¹ := pow_le_of_le_one exc_101.le (by linarith) (by norm_num)
            have h_loc_20698 : S⁻¹ ^ 8 ≤ S⁻¹ := pow_le_of_le_one exc_101.le (by linarith) (by norm_num)
            linarith
        _ = S⁻¹ ^ 20 := mul_one _
    have finite_prime_condition_of_max_valuation_diff : com_125.local_component_lifting S = S⁻¹ ^ 20 := rfl
    rw [finite_prime_condition_of_max_valuation_diff]
    linarith

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.MatrixMeasure_9.prime_power_residue_condition_1
