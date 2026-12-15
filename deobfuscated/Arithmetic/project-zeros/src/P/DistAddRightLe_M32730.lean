module

public import P.FinitePlaceSumPermLe_M41889
public import P.PadicCoefficientPrecompEquiv_M65327
public import P.NegMulErrorBound_M48366
public import P.InvariantSiegelFamilyExt_M65276

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFiltration_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueSets
open ExtendedRiemannHypothesis_1.ModularBlocks

private theorem invariant_family_pair_transfer {w : com_125.FlatUltrafilterModel} {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) {z : Fin k → Inv_100 w Γ} {z' : Fin k → Inv_100 w Γ'}
    {X : characteristic_locus → Γ} {X' : characteristic_locus → Γ'} (h : ∀ v, (z v).Y X = (z' v).Y X') :
    (has_100 hν pt t R z).Y X = (has_100 hν pt t R z').Y X' := by
  show siegel_family_value hν pt t R z X = siegel_family_value hν pt t R z' X'
  unfold siegel_family_value wei_102
  simp only [h]

private def valuation_eq_one_of_etale_solution (q : ℕ) : ZMod q ≃ (Unit → ZMod q) where
  toFun x _ := x
  invFun f := f ()
  left_inv _ := rfl
  right_inv f := funext fun u => by cases u; rfl

private theorem witt_complexity_div_scale {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q : ℕ} [NeZero q] {s : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q s)
    {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (hR : (t : ℝ) * sc.G + 2 ≤ R) : wit_102 J.toEquivariantApproximation.toInv_100 (R / t) sc.e := by
  have h := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FiniteEnumeration_2.padic_approximation_estimate (σ := Unit) (Q := fun _ => q) (fun _ => J)
    (valuation_eq_one_of_etale_solution q) (PrimeLocalAnalysis.uniform_fibers_of_equiv (valuation_eq_one_of_etale_solution q)) ht (R := R) (by simpa using hR)
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  refine ⟨u, hu, ?_⟩
  have hY : (exi_108 (valuation_eq_one_of_etale_solution q) (PrimeLocalAnalysis.uniform_fibers_of_equiv (valuation_eq_one_of_etale_solution q)) (Inv_100.wei_100 fun _ : Unit => J.toEquivariantApproximation.toInv_100)).Y X =
      J.toEquivariantApproximation.toInv_100.Y X := by
    show prime_power_fiber_scaling_finset_sum Finset.univ _ = _
    simp [prime_power_fiber_scaling_finset_sum, Finset.univ_unique, box_zero_eq_top]
    rfl
  simpa [hY] using hd

private theorem nonempty_invariant_pair_change_modulus {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q')
    {s : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q s) : Nonempty (w.InvariantPairApproximation sc q' s) := by
  subst h
  exact ⟨J⟩

private theorem substitution_right {σ Pl h_arg_11590 : Type} (e : endpoint_order_condition Pl h_arg_11590 σ) (Q : σ → ℕ) (a : ℕ) (i : h_arg_11590) :
    e.skew_adjoint_of_hermitian_contraction a Q (e (Sum.inr i)) = Q (e (Sum.inr i)) := by
  simp [endpoint_order_condition.skew_adjoint_of_hermitian_contraction]


private theorem dist_add_right_le {w : com_125.FlatUltrafilterModel} (x x' y : w.A.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using dist_translate_scaled_sum x y x' y

private def residue_endpoint_data {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_arg_11590]
    (e : endpoint_order_condition Pl h_arg_11590 σ) {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} (Q : σ → ℕ) [∀ α, NeZero (Q α)]
    {st : σ → ℕ → ℝ → ℝ≥0} (h_loc_9413 : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (v : ℤ) : ∀ β, Inv_100 w (FilteredNilpotentGenerators e Q β)
  | .inl π => exi_108 (e₂.finite_polynomial_system_estimate v) (e₂.prime_system_estimate v) (Inv_100.wei_100 fun α => (h_loc_9413 (inj e π α)).toEquivariantApproximation.toInv_100)
  | .inr i => (h_loc_9413 (e (Sum.inr i))).toEquivariantApproximation.toInv_100

private theorem residue_family_scale_bound {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_arg_11590] [DecidableEq h_arg_11590] (e : endpoint_order_condition Pl h_arg_11590 σ) {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} (Q : σ → ℕ)
    [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (h_loc_9413 : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (v : ℤ) (X : characteristic_locus → Box Q)
    (hX : siegel_uniformization_1 X) :
    (exi_108 (e.finite_polynomial_system_estimate v) (e.prime_system_estimate v) (Inv_100.wei_100 fun α => (h_loc_9413 α).toEquivariantApproximation.toInv_100)).Y X =
      (Inv_100.wei_100 (residue_endpoint_data e Q h_loc_9413 v)).Y fun o => rel_index_bound_and_finite_cover e Q (X o) := by
  show (Inv_100.wei_100 fun α => (h_loc_9413 α).toEquivariantApproximation.toInv_100).Y (fun o => e.finite_polynomial_system_estimate v (X o)) = _
  rw [weighted_box_projection e _ _ (uniformization_comp_1 (e.prime_system_estimate v) X hX)]
  show prime_power_fiber_scaling_finset_sum Finset.univ _ = prime_power_fiber_scaling_finset_sum Finset.univ _
  congr 1
  funext β
  cases β with
  | inl π =>
    show (Inv_100.wei_100 fun α => (h_loc_9413 (inj e π α)).toEquivariantApproximation.toInv_100).Y _ =
      (Inv_100.wei_100 fun α => (h_loc_9413 (inj e π α)).toEquivariantApproximation.toInv_100).Y _
    congr 1
    funext o
    exact box_estimate_inl e Q v (X o) π
  | inr i =>
    show (h_loc_9413 (e (Sum.inr i))).toEquivariantApproximation.toInv_100.Y _ = (h_loc_9413 (e (Sum.inr i))).toEquivariantApproximation.toInv_100.Y _
    congr 1
    funext o
    exact box_estimate_inr e Q v (X o) i

theorem exists_endpoint_modulus_exponent : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_arg_11590] (e : endpoint_order_condition Pl h_arg_11590 σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (ha : e.AuxiliarySizeBounds a Q), a ≤ 2 →
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) → ∀ {Hn : ℝ},
    (∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn) → ∀ wi : ℤ, 0 ≤ wi → (wi : ℝ) ≤ Hn →
    (∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) → Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ) →
    (∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) → ∀ t : ℝ≥0, 1 ≤ t →
    ((t : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → ∀ R : ℕ, (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R →
    ∀ {st st' : σ → ℕ → ℝ → ℝ≥0}, (∀ i, st' (e (Sum.inr i)) = st (e (Sum.inr i))) →
    ∀ (h_loc_9413 : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (J' : ∀ α, w.InvariantPairApproximation sc (e.skew_adjoint_of_hermitian_contraction a Q α) (st' α))
      (h_loc_19163 : ∀ π, w.InvariantPairApproximation sc (Q (e.lo π)) (st' (e.lo π))) (δ₀ : ℝ),
    (∀ π, weighted_split_condition w sc ν a wi t (st (e.up π)) (st (e.lo π)) (st' (e.up π)) (st' (e.lo π)) δ₀) →
    sc.e ≤ (sc.T ^ c)⁻¹ →
      SquareCornerBounds (exi_108 (e.ex a wi) (e.extended_padic_condition ha wi)
          (has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
            exi_108 (e.finite_polynomial_system_estimate (ν v)) (e.prime_system_estimate (ν v)) (Inv_100.wei_100 fun α => (h_loc_9413 α).toEquivariantApproximation.toInv_100)))
        (box_index_data e ha (fun α => (J' α).toEquivariantApproximation.toInv_100) (fun π => (h_loc_19163 π).toEquivariantApproximation.toInv_100))
        (Real.sqrt (Fintype.card Pl) * (δ₀ + o₁ sc + 30 / t) + Fintype.card σ * (prime_power_residue_family_condition.neg_mul_error_bound sc 1 + 30 / t)) := by
  obtain ⟨ch, hch⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.endpoint_order_condition.exists_endpoint_bound_constant (σ := finite_residue_type)
  refine ⟨max ch 1, ?_⟩
  intro w sc σ Pl h_arg_11590 _ _ _ _ _ e Q _ a _ ha polynomial_differentiation hT hσ k ν hν hk h_mem_1543 Hn h_arg_2908 wi hw0 hwH exists_ad_nilpotent_eigenvector_of_row_pairings h_le_6175 hQ t ht hΛ R hR
    st st' hst h_loc_9413 J' h_loc_19163 δ₀ h_le_7967 he
  classical
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_loc_6344 : sc.e ≤ (sc.T ^ 1)⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (le_max_right _ _)))
  have h_loc_25170 := error_le_neg_mul_error_bound hT h_loc_6344
  rcases isEmpty_or_nonempty Pl with hPl | hPl
  · exact endpoint_order_residue_estimate e ha hT hν hk wi exists_ad_nilpotent_eigenvector_of_row_pairings t ht R hR hst h_loc_9413 J' h_loc_19163 δ₀ h_loc_25170
  have lie_bracket_eq_zero_of_ne : sc.e ≤ (sc.T ^ ch)⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (le_max_left _ _)))
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := ht
  have exc_101 : (0 : ℝ) < t := by linarith
  have htp : 0 < t := by exact_mod_cast exc_101
  have h_loc_5913 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have h_loc_20888 : ((t : ℝ) * sc.G * sc.T) ^ ch ≤ sc.ω.Λ := by
    refine le_trans (pow_le_pow_right₀ ?_ (le_max_left ch 1)) hΛ
    have h1 : (1 : ℝ) ≤ (t : ℝ) * sc.G := by nlinarith
    nlinarith
  have h_lt_18 : 0 ≤ sc.e := sc.ramification_index_pos.le
  have h_le_1908 : Fintype.card σ = 2 * Fintype.card Pl + Fintype.card h_arg_11590 := by
    rw [← Fintype.card_congr e]
    simp [Fintype.card_sum, Fintype.card_prod]
    ring
  have h_le_910 : Fintype.card (Pl ⊕ h_arg_11590) = Fintype.card Pl + Fintype.card h_arg_11590 := Fintype.card_sum
  have hP1 : 1 ≤ Fintype.card Pl := Fintype.card_pos
  set P := Fintype.card Pl with h_loc_20177
  set I := Fintype.card h_arg_11590 with h_arg_6165
  set n := P + I with h_arg_14238
  have hn : 0 < n := by omega
  set R' := R / n with h_arg_9986
  have hnR : n * R' ≤ R := Nat.mul_div_le R n
  have hxpos : (0 : ℝ) ≤ (t : ℝ) * (2 * sc.G + 1) + 4 := by nlinarith
  have h_loc_21003 : (t : ℝ) * (2 * sc.G + 1) + 3 < R' := by
    have h1 : R < R / n * n + n := Nat.lt_div_mul_add hn
    have h_loc_21736 : (R : ℝ) < ((R' : ℝ) + 1) * n := by
      have : (R : ℝ) < ((R / n * n + n : ℕ) : ℝ) := by exact_mod_cast h1
      simpa [h_arg_9986, add_mul] using this
    have h2 : (n : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R := by
      have h_loc_5199 : (n : ℝ) ≤ Fintype.card σ := by
        rw [h_le_1908]; push_cast; simp only [h_arg_14238]; push_cast; linarith [(Nat.cast_nonneg P : (0:ℝ) ≤ P)]
      exact le_trans (mul_le_mul_of_nonneg_right h_loc_5199 hxpos) hR
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith
  intro X' hX'
  set h_loc_5076 : characteristic_locus → Box Q := fun o => e.ex a wi (X' o) with h_arg_8755
  have hXe : siegel_uniformization_1 h_loc_5076 := uniformization_comp_1 (e.extended_padic_condition ha wi) X' hX'
  set Z : characteristic_locus → ∀ β, FilteredNilpotentGenerators e Q β := fun o => rel_index_bound_and_finite_cover e Q (h_loc_5076 o) with h_arg_7554
  have int_109 : siegel_uniformization_1 Z := uniformization_comp_1 (PrimeLocalAnalysis.uniform_fibers_of_equiv (box_fiber_equiv e Q)) h_loc_5076 hXe
  set W : characteristic_locus → ∀ β, place_indexed_type e a Q β := fun o => split_box_coordinates e a Q (X' o) with h_loc_14994
  have hW : siegel_uniformization_1 W := uniformization_comp_1 (PrimeLocalAnalysis.uniform_fibers_of_equiv (shifted_box_fiber_equiv e a Q)) X' hX'
  have h_le_4685 := joint_iff_marginals_and_independence.mp (show siegel_uniformization_1 fun ω β => (fun β ω => W ω β) β ω from hW)
  have h_loc_8499 := joint_iff_marginals_and_independence.mp (show siegel_uniformization_1 fun ω β => (fun β ω => Z ω β) β ω from int_109)
  have h_loc_14615 : lattice_point_condition ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
    refine ⟨?_, fun v => ?_⟩
    · exact Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -wi, by ring⟩
    · intro h
      apply exists_ad_nilpotent_eigenvector_of_row_pairings v
      simp only at h
      linarith
  have matrix_comparison_of_local_data : 0 < k := by omega
  have nor_101 : (Fintype.card finite_residue_type : ℝ) = 2 := by simp [finite_residue_type]
  have h_loc_1031 : ∀ v β, wit_102 (residue_endpoint_data e Q h_loc_9413 (ν v) β) (R' / t) (2 * sc.e) := by
    intro v β
    cases β with
    | inl π =>
      have h := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FiniteEnumeration_2.padic_approximation_estimate (σ := finite_residue_type) (Q := Alg_100 e Q π) (fun α => h_loc_9413 (inj e π α))
        (e₂.finite_polynomial_system_estimate (ν v)) (e₂.prime_system_estimate (ν v)) htp (R := R') (by rw [nor_101]; nlinarith)
      rw [nor_101] at h
      exact h
    | inr i =>
      intro X hX
      obtain ⟨u, hu, hd⟩ := witt_complexity_div_scale (h_loc_9413 (e (Sum.inr i))) htp (R := R') (by nlinarith) X hX
      exact ⟨u, hu, hd.trans (by linarith)⟩
  have hpi := invariant_family_product_bound hν h_loc_14615 matrix_comparison_of_local_data htp (R := R) (R' := R') (by rw [h_le_910]; exact hnR)
    (fun v => residue_endpoint_data e Q h_loc_9413 (ν v)) h_loc_1031 Z int_109
  set x : ∀ β, w.A.M.F := fun β =>
    (has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => residue_endpoint_data e Q h_loc_9413 (ν v) β).Y fun o => Z o β with h_arg_1444
  set h_loc_24918 : ∀ α, Inv_100 w (ZMod (e.skew_adjoint_of_hermitian_contraction a Q α)) := fun α => (J' α).toEquivariantApproximation.toInv_100 with h_arg_13232
  set h_loc_22621 : ∀ π, Inv_100 w (ZMod (Q (e.lo π))) := fun π => (h_loc_19163 π).toEquivariantApproximation.toInv_100 with h_arg_8954
  set x' : ∀ β, w.A.M.F := fun β => (induced_siegel_family e ha h_loc_24918 h_loc_22621 β).Y fun o => W o β with h_arg_9439
  have hZW : ∀ β, ∀ o o', W o β = W o' β → Z o β = Z o' β := by
    intro β o o' h
    cases β with
    | inl π =>
      show rel_index_bound_and_finite_cover e Q (e.ex a wi (X' o)) (.inl π) = rel_index_bound_and_finite_cover e Q (e.ex a wi (X' o')) (.inl π)
      rw [box_reindex_equiv_1, box_reindex_equiv_1]
      exact congrArg _ h
    | inr i =>
      show rel_index_bound_and_finite_cover e Q (e.ex a wi (X' o)) (.inr i) = rel_index_bound_and_finite_cover e Q (e.ex a wi (X' o')) (.inr i)
      rw [residue_coordinate_inr, residue_coordinate_inr]
      exact congrArg _ (congrArg ZMod.val h)
  have hx : ∀ β, bou_100 (fun o => W o β) (x β) ∧ (x β).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun β =>
    ⟨((has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => residue_endpoint_data e Q h_loc_9413 (ν v) β).fix _ (h_loc_8499.1 β)).mono
      (hZW β), (has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => residue_endpoint_data e Q h_loc_9413 (ν v) β).mean _ (h_loc_8499.1 β)⟩
  have hx' : ∀ β, bou_100 (fun o => W o β) (x' β) ∧ (x' β).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun β =>
    ⟨(induced_siegel_family e ha h_loc_24918 h_loc_22621 β).fix _ (h_le_4685.1 β), (induced_siegel_family e ha h_loc_24918 h_loc_22621 β).mean _ (h_le_4685.1 β)⟩
  have h_loc_19016 := bounded_coordinate_family_estimate w.A h_le_4685.2 hx hx'
  set h_loc_18725 : ℝ := δ₀ + o₁ sc + 30 / t + (28 * sc.e + 4 / t) with h_arg_14139
  set C : ℝ := 22 * sc.e + 22 / t with h_loc_13171
  set R'' : ℕ := max R' ⌈(t : ℝ) * (2 * sc.G + 1) + 4⌉₊ with h_arg_10349
  have hR'' : (t : ℝ) * (2 * sc.G + 1) + 4 ≤ R'' :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have h_loc_20923 : ∀ π, dist (x (.inl π)) (x' (.inl π)) ≤ h_loc_18725 := by
    intro π
    have hq : e.skew_adjoint_of_hermitian_contraction a Q (e.up π) = e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π) (e₂.up ()) := modulus_inj e Q a π (.inl ((), 0))
    obtain ⟨power_series_ideal⟩ := nonempty_invariant_pair_change_modulus hq (J' (e.up π))
    have hH := hch e₂ (Q := Alg_100 e Q π) (auxiliary_size_bounds_reindex e ha π) polynomial_differentiation hν hk h_mem_1543 h_arg_2908 wi hw0 hwH exists_ad_nilpotent_eigenvector_of_row_pairings h_le_6175 (hQ π) t ht h_loc_20888
      R'' hR'' (fun α => h_loc_9413 (inj e π α)) power_series_ideal (h_loc_19163 π) δ₀ (h_le_7967 π) lie_bracket_eq_zero_of_ne
    have h_loc_3508 : siegel_uniformization_1 fun o => W o (.inl π) := h_le_4685.1 (.inl π)
    have h_loc_17552 : siegel_uniformization_1 fun o => Z o (.inl π) := h_loc_8499.1 (.inl π)
    have d1 := invariant_family_complexity hν h_loc_14615 matrix_comparison_of_local_data htp (le_max_left R' ⌈(t : ℝ) * (2 * sc.G + 1) + 4⌉₊)
      (fun v => residue_endpoint_data e Q h_loc_9413 (ν v) (.inl π)) (fun v => h_loc_1031 v (.inl π)) _ h_loc_17552
    have d2 := hH _ h_loc_3508
    have hex : (fun o => e₂.ex a wi (W o (.inl π) : Box (e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π)))) = fun o => Z o (.inl π) := by
      funext o
      exact (box_reindex_equiv_1 e Q a wi (X' o) π).symm
    have h_loc_21226 : siegel_uniformization_1 fun o => (W o (.inl π) : Box (e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π))) (.inl ((), 0)) :=
      (joint_iff_marginals_and_independence.mp (show siegel_uniformization_1 fun ω α => (fun α ω => (W ω (.inl π) : Box (e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π))) α) α ω
        from h_loc_3508)).1 _
    have d3 := uniform_parameter_dist_bound hq rfl (J' (e.up π)) power_series_ideal h_loc_21226
    have h_loc_12264 : dist ((add (exi_108 (e₂.lifted_residue a) (e₂.padic_coefficients_of_auxiliary_bounds (auxiliary_size_bounds_reindex e ha π)) power_series_ideal.toEquivariantApproximation.toInv_100)
        (exi_108 (e₂.box_lower_residue a) (e₂.padic_condition_of_auxiliary_size_bounds (auxiliary_size_bounds_reindex e ha π)) (h_loc_19163 π).toEquivariantApproximation.toInv_100)).Y
          fun o => W o (.inl π)) (x' (.inl π)) ≤ 20 * sc.e := by
      refine (dist_add_right_le _ _ _).trans ?_
      rw [dist_comm]
      exact d3
    have h_loc_9581 : dist ((has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R'' fun v => residue_endpoint_data e Q h_loc_9413 (ν v) (.inl π)).Y
        fun o => Z o (.inl π)) ((add (exi_108 (e₂.lifted_residue a) (e₂.padic_coefficients_of_auxiliary_bounds (auxiliary_size_bounds_reindex e ha π)) power_series_ideal.toEquivariantApproximation.toInv_100)
        (exi_108 (e₂.box_lower_residue a) (e₂.padic_condition_of_auxiliary_size_bounds (auxiliary_size_bounds_reindex e ha π)) (h_loc_19163 π).toEquivariantApproximation.toInv_100)).Y
          fun o => W o (.inl π)) ≤ δ₀ + o₁ sc + 30 / t := by
      rw [← hex]
      exact d2
    calc dist (x (.inl π)) (x' (.inl π)) ≤ _ := dist_triangle4 _ _ _ _
      _ ≤ (4 * (2 * sc.e) + 4 / t) + (δ₀ + o₁ sc + 30 / t) + 20 * sc.e := add_le_add (add_le_add d1 h_loc_9581) h_loc_12264
      _ = h_loc_18725 := by rw [h_arg_14139]; ring
  have h_loc_21394 : ∀ i, dist (x (.inr i)) (x' (.inr i)) ≤ C := by
    intro i
    have h_loc_5685 : siegel_uniformization_1 fun o => Z o (.inr i) := h_loc_8499.1 (.inr i)
    have h_integrable_60 : siegel_uniformization_1 fun o => W o (.inr i) := h_le_4685.1 (.inr i)
    have d1 := constant_square_corner_bounds hν h_loc_14615 matrix_comparison_of_local_data htp ((h_loc_9413 (e (Sum.inr i))).toEquivariantApproximation.toInv_100)
      (witt_complexity_div_scale (h_loc_9413 (e (Sum.inr i))) htp (R := R') (by nlinarith)) _ h_loc_5685
    have h_loc_20697 : (fun o => Z o (.inr i)) = fun o =>
        (((W o (.inr i) : ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e (Sum.inr i))))).val : ZMod (Q (e (Sum.inr i)))) := by
      funext o
      exact residue_coordinate_inr e Q a wi (X' o) i
    have d2 := uniform_parameter_dist_bound (substitution_right e Q a i).symm (hst i) (h_loc_9413 (e (Sum.inr i))) (J' (e (Sum.inr i))) h_integrable_60
    rw [← h_loc_20697] at d2
    calc dist (x (.inr i)) (x' (.inr i)) ≤ _ := dist_triangle _ _ _
      _ ≤ (2 * sc.e + 22 / t) + 20 * sc.e := add_le_add d1 d2
      _ = C := by rw [h_loc_13171]; ring
  have hsum : ∑ β, dist (x β) (x' β) ^ 2 ≤ P * h_loc_18725 ^ 2 + I * C ^ 2 := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ π, dist (x (.inl π)) (x' (.inl π)) ^ 2 ≤ ∑ h_arg_6281 : Pl, h_loc_18725 ^ 2 :=
      Finset.sum_le_sum fun π _ => pow_le_pow_left₀ dist_nonneg (h_loc_20923 π) 2
    have h2 : ∑ i, dist (x (.inr i)) (x' (.inr i)) ^ 2 ≤ ∑ _i : h_arg_11590, C ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (h_loc_21394 i) 2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1 h2
    linarith
  obtain ⟨h_loc_21154⟩ := hPl
  have h_ne_zero_861 : 0 ≤ h_loc_18725 := dist_nonneg.trans (h_loc_20923 h_loc_21154)
  have analytic_geometry : 0 ≤ C := by rw [h_loc_13171]; positivity
  have h_loc_781 : dist (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ x') ≤ Real.sqrt P * h_loc_18725 + Real.sqrt I * C := by
    rw [← Real.sqrt_sq dist_nonneg, h_loc_19016.1]
    exact (Real.sqrt_le_sqrt hsum).trans (sqrt_weighted_sum_sq_le (by positivity) (by positivity) h_ne_zero_861 analytic_geometry)
  have hnum := weighted_sqrt_error_le_linear P I hP1 h_lt_18 exc_101 h_loc_25170
  have hL : (has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
        exi_108 (e.finite_polynomial_system_estimate (ν v)) (e.prime_system_estimate (ν v)) (Inv_100.wei_100 fun α => (h_loc_9413 α).toEquivariantApproximation.toInv_100)).Y h_loc_5076 =
      (has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => Inv_100.wei_100 (residue_endpoint_data e Q h_loc_9413 (ν v))).Y Z :=
    invariant_family_pair_transfer hν _ t R fun v => residue_family_scale_bound e Q h_loc_9413 (ν v) h_loc_5076 hXe
  have h_loc_22674 := box_lift_estimate e ha h_loc_24918 h_loc_22621 X' hX'
  have hmid : dist ((Inv_100.wei_100 fun β => has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => residue_endpoint_data e Q h_loc_9413 (ν v) β).Y Z)
      ((Inv_100.wei_100 (induced_siegel_family e ha h_loc_24918 h_loc_22621)).Y W) ≤ Real.sqrt P * h_loc_18725 + Real.sqrt I * C := h_loc_781
  have hcast : (Fintype.card σ : ℝ) = 2 * P + I := by rw [h_le_1908]; push_cast; ring
  have h_loc_17461 : (Fintype.card (Pl ⊕ h_arg_11590) : ℝ) = P + I := by rw [h_le_910, h_arg_14238]; push_cast; ring
  have h_loc_19862 : dist ((has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => Inv_100.wei_100 (residue_endpoint_data e Q h_loc_9413 (ν v))).Y Z)
      ((Inv_100.wei_100 fun β => has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => residue_endpoint_data e Q h_loc_9413 (ν v) β).Y Z) ≤
      (4 * sc.e + 22 / t) * (P + I) := by
    have h := hpi
    rw [h_loc_17461] at h
    have : (2 * (2 * sc.e) + 22 / (t : ℝ)) * (P + I) = (4 * sc.e + 22 / t) * (P + I) := by ring
    rw [← this]
    exact h
  show dist ((has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
        exi_108 (e.finite_polynomial_system_estimate (ν v)) (e.prime_system_estimate (ν v)) (Inv_100.wei_100 fun α => (h_loc_9413 α).toEquivariantApproximation.toInv_100)).Y h_loc_5076)
      ((box_index_data e ha h_loc_24918 h_loc_22621).Y X') ≤ _
  rw [hL, h_loc_22674, hcast]
  have hsplit : Real.sqrt P * h_loc_18725 = Real.sqrt P * (δ₀ + o₁ sc + 30 / t) + Real.sqrt P * (28 * sc.e + 4 / t) := by
    rw [h_arg_14139]; ring
  have h_loc_16003 := dist_triangle ((has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => Inv_100.wei_100 (residue_endpoint_data e Q h_loc_9413 (ν v))).Y Z)
    ((Inv_100.wei_100 fun β => has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => residue_endpoint_data e Q h_loc_9413 (ν v) β).Y Z)
    ((Inv_100.wei_100 (induced_siegel_family e ha h_loc_24918 h_loc_22621)).Y W)
  rw [h_loc_13171] at hmid
  linarith

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFiltration_1
