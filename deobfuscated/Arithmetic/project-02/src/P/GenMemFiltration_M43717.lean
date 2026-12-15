import P.ExistsGeometricBoundOfGenerators_M46347
import P.FiniteAbsoluteValue_M81988

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem gen_mem_filtration (cl : Bou_101) (re : Regular_1) {S : ValuativeRankOneBounds} {k K : Type} [Field k] [Field K] [Algebra k K]
    [IsCurveFunctionField k K] {D : ApproximateRootTranslations k K S} (hD : D.PolynomialBranchConditions) (ν : Fin S.g) (n : ℕ) (t : CompatiblePairingCone S) :
    D.gen ν n t ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 ∧ ∀ j, BaseChangeCompatibility (D.Q (S.σ j)) (D.gen ν n t) ((D.one_le_valuation_of_integral_ratios ν).exists_finite_bihomogeneous_relations n j t) := by
  obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22⟩ := elimination_indices_mem S.n₀ S.n₁
  obtain ⟨q0, hE, bas⟩ := hD.cell ν
  have mem (w hw i) := Dua_100.pow_mul_mem_of_span_mul_le (bas w hw) i
  have re := re k K D.X S.s D.b hD.branch
  have hg (j) : D.Q j ∈ eq_zero_of_grid_vanishing D.X D.b S.L := hD.eq_zero_of_grid_vanishing.1.le ⟨j, rfl⟩
  have is_unit_of_invertible_change {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : BaseChangeCompatibility (D.Q j) φ ((D.Q j).val φ) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).1, rfl⟩
  have fderiv_coordinate_change {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : BaseChangeCompatibility (D.Q j) (D.X.D φ) ((D.Q j).val (D.X.D φ)) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).2, rfl⟩
  have mul {w w' : ℕ} {φ ψ} (h : φ ∈ D.X.R w 0) (h' : ψ ∈ D.X.R w' 0) (e : w + w' = 2 * S.n₀ + S.n₁ + 1) :
    φ * ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 := e ▸ (re w φ h).1 w' ψ h'
  have e2 : 2 + (2 * S.n₀ + S.n₁ - 1) = 2 * S.n₀ + S.n₁ + 1 := by have := hD.low.2.1; omega
  rcases t with t | t | t
  · exact ⟨mul ((re _ _ (mem _ dot_product_singleton_words _)).2.1 _ (mem _ dot_product_singleton_words _)) (mem _ ad_cube_apply_eq_ad_apply _) (by omega), fun j =>
      (((is_unit_of_invertible_change (mem _ dot_product_singleton_words _) _).mul cl (fderiv_coordinate_change (mem _ dot_product_singleton_words _) _)).fg_adjoin_and_is_transcendence_basis cl
        ((is_unit_of_invertible_change (mem _ dot_product_singleton_words _) _).mul cl (fderiv_coordinate_change (mem _ dot_product_singleton_words _) _))).mul cl (is_unit_of_invertible_change (mem _ ad_cube_apply_eq_ad_apply _) _)⟩
  · simp only [ApproximateRootTranslations.gen, OppositeUnipotentFactorization.exists_finite_bihomogeneous_relations, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
    split_ifs
    · exact ⟨mul (mem _ m1 _) (mem _ number_field_polynomial_data_2 _) e2, fun j => (is_unit_of_invertible_change (mem _ m1 _) _).mul cl (is_unit_of_invertible_change (mem _ number_field_polynomial_data_2 _) _)⟩
    · exact ⟨zero_mem _, fun j => by simpa using BaseChangeCompatibility.const cl (y := D.Q (S.σ j)) 0⟩
  · exact ⟨Submodule.smul_mem _ _ (mem _ core_condition_22 _), fun j => (is_unit_of_invertible_change (mem _ core_condition_22 _) _).smul cl _⟩

theorem radial_estimate_of_regular (cl : Bou_101) (cartan_sum_bracket_generators : RingExpr.EquivariantRadialContraction) (re : Regular_1) : local_height_condition := by
  intro S k K _ _ _ _ D hD v wed_100 ν n
  let g := D.gen ν n
  have g1 := gen_mem_filtration cl re hD ν n
  obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22⟩ := elimination_indices_mem S.n₀ S.n₁
  obtain ⟨q0, hE, bas⟩ := hD.cell ν
  have mem (w hw i) := Dua_100.pow_mul_mem_of_span_mul_le (bas w hw) i
  have re := re k K D.X S.s D.b hD.branch
  have hg (j) : D.Q j ∈ eq_zero_of_grid_vanishing D.X D.b S.L := hD.eq_zero_of_grid_vanishing.1.le ⟨j, rfl⟩
  have is_unit_of_invertible_change {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : BaseChangeCompatibility (D.Q j) φ ((D.Q j).val φ) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).1, rfl⟩
  have fderiv_coordinate_change {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : BaseChangeCompatibility (D.Q j) (D.X.D φ) ((D.Q j).val (D.X.D φ)) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).2, rfl⟩
  have mul {w w' : ℕ} {φ ψ} (h : φ ∈ D.X.R w 0) (h' : ψ ∈ D.X.R w' 0) (e : w + w' = 2 * S.n₀ + S.n₁ + 1) :
    φ * ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 := e ▸ (re w φ h).1 w' ψ h'
  have e2 : 2 + (2 * S.n₀ + S.n₁ - 1) = 2 * S.n₀ + S.n₁ + 1 := by have := hD.low.2.1; omega
  have inj {φ ψ} (h : φ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0) (h' : ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0)
      (e : ∀ j, (D.Q (S.σ j)).val φ = (D.Q (S.σ j)).val ψ) : φ = ψ := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp ((bas _ core_condition_22).2.ge (sub_mem h h'))
    have : a = 0 := Matrix.eq_zero_of_vecMul_eq_zero hE (funext fun j => by
      have h1 := (BaseChangeCompatibility.pol_100 cl Finset.univ fun i _ => (is_unit_of_invertible_change (mem _ core_condition_22 i) (S.σ j)).smul cl (a i)).2
      rw [ha, ((is_unit_of_invertible_change h _).fg_adjoin_and_is_transcendence_basis cl (is_unit_of_invertible_change h' _)).2, e, sub_self] at h1
      exact h1.symm)
    rw [← sub_eq_zero, ← ha, this]
    simp
  have pos : 0 < valuation_constant v ((D.one_le_valuation_of_integral_ratios ν).exists_finite_bihomogeneous_relations n) 1 := by
    refine lt_of_lt_of_le ?_ (((cartan_sum_bracket_generators.exists_complementary_rank_minor k _ _ ((D.one_le_valuation_of_integral_ratios ν).exists_finite_bihomogeneous_relations n)).2 v 1 fun _ => zero_le_one).2.1
      fun t => .inr (.inr t))
    have : ((D.one_le_valuation_of_integral_ratios ν).exists_finite_bihomogeneous_relations n).submatrix id (fun t => .inr (.inr t)) =
      D.q ν • ((D.one_le_valuation_of_integral_ratios ν).E.submatrix id S.σ).transpose := rfl
    rw [this, Matrix.det_smul, Matrix.det_transpose]
    simpa using v.pos (mul_ne_zero (pow_ne_zero _ q0) hE)
  have one (t : CompatiblePairingCone S) : ∃ c, (1 : CompatiblePairingCone S → ℝ) t = v c := ⟨1, by simp⟩
  have c1 (t) : ∃ c, (D.one_le_valuation_of_integral_ratios ν).polynomial_parameter_weight v n t = v c := by
    obtain ⟨c, hc⟩ := (cartan_sum_bracket_generators.absolute_value_valuation_compat k _ _ v ((D.one_le_valuation_of_integral_ratios ν).exists_finite_bihomogeneous_relations n) 1 wed_100 one).1
    rcases t with t | t
    exacts [⟨1, by simp [OppositeUnipotentFactorization.polynomial_parameter_weight]⟩, ⟨c⁻¹, by simp [OppositeUnipotentFactorization.polynomial_parameter_weight, hc]⟩]
  refine ⟨c1, ?_, fun η => ?_⟩
  · refine lt_of_lt_of_le ?_ (((cartan_sum_bracket_generators.exists_complementary_rank_minor k _ _ ((D.one_le_valuation_of_integral_ratios ν).enumerate_value_tests n)).2 v _ fun t =>
      (c1 t).elim fun c h => h ▸ v.nonneg c).2.1 Sum.inl)
    have : ((D.one_le_valuation_of_integral_ratios ν).enumerate_value_tests n).submatrix id Sum.inl = 1 := by
      ext i j
      simp [OppositeUnipotentFactorization.enumerate_value_tests, Matrix.one_apply]
    simp [this, OppositeUnipotentFactorization.polynomial_parameter_weight]
  have key (a : Fin (dim S.g 2) → k) (j) : (∃ c : CompatiblePairingCone S → k, (∀ t, v (c t) ≤ 1) ∧
      (∑ i, a i • D.G ν 2 i) * D.G ν _ j = ∑ t, c t • g t) ↔ ∀ σ i,
        v (∑ l, a l * (D.one_le_valuation_of_integral_ratios ν).enumerate_value_tests n l (.inr (j, σ, i))) * (D.one_le_valuation_of_integral_ratios ν).polynomial_parameter_weight v n (.inr (j, σ, i)) ≤ 1 := by
    have h1 (l) := ((BaseChangeCompatibility.pol_100 cl Finset.univ fun i _ => (is_unit_of_invertible_change (mem _ m1 i) (S.σ l)).smul cl (a i)).mul cl
      (is_unit_of_invertible_change (mem _ number_field_polynomial_data_2 j) _)).2
    have h2 (c : CompatiblePairingCone S → k) (l) := (BaseChangeCompatibility.pol_100 cl Finset.univ fun t _ => ((g1 t).2 l).smul cl (c t)).2
    have h3 (c : CompatiblePairingCone S → k) : (∀ l, (D.Q (S.σ l)).val ((∑ i, a i • D.G ν 2 i) * D.G ν _ j) =
        (D.Q (S.σ l)).val (∑ t, c t • g t)) ↔ (∑ i, a i • fun l => (D.one_le_valuation_of_integral_ratios ν).A i (S.σ l) * (D.one_le_valuation_of_integral_ratios ν).D j (S.σ l)) =
          ((D.one_le_valuation_of_integral_ratios ν).exists_finite_bihomogeneous_relations n).mulVec c := by
      rw [funext_iff]
      refine forall_congr' fun l => ?_
      rw [h1, h2, Finset.sum_mul, Finset.sum_apply]
      exact Eq.congr (Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    refine Iff.trans (exists_congr fun c => and_congr_right fun _ => Iff.trans ⟨fun h l => by rw [h], inj
      (mul (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem _ m1 i)) (mem _ number_field_polynomial_data_2 j) e2)
      (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (g1 t).1)⟩ (h3 c))
      ((cartan_sum_bracket_generators.span k _ _ v _ 1 wed_100 one pos _).trans (forall₂_congr fun σ i => ?_))
    rw [← Matrix.cramer_apply, map_sum, Finset.sum_apply, OppositeUnipotentFactorization.polynomial_parameter_weight, Sum.elim_inr, mul_inv_le_iff₀ pos, one_mul]
    simp only [Matrix.cramer_apply, Matrix.det_updateCol_smul]
    rfl
  have galois_valuation_estimate (a : Fin (dim S.g 2) → k) : isi_100 v ((D.one_le_valuation_of_integral_ratios ν).enumerate_value_tests n) ((D.one_le_valuation_of_integral_ratios ν).polynomial_parameter_weight v n) a ≤ 1 ↔ (∀ i, v (a i) ≤ 1) ∧
      ∀ j σ i, v (∑ l, a l * (D.one_le_valuation_of_integral_ratios ν).enumerate_value_tests n l (.inr (j, σ, i))) * (D.one_le_valuation_of_integral_ratios ν).polynomial_parameter_weight v n (.inr (j, σ, i)) ≤ 1 := by
    refine Iff.trans ⟨fun h t => (le_ciSup (Finite.bddAbove_range _) t).trans h, fun h => Real.iSup_le h zero_le_one⟩
      (Sum.forall.trans (and_congr ?_ ?_))
    · simp [OppositeUnipotentFactorization.enumerate_value_tests, OppositeUnipotentFactorization.polynomial_parameter_weight]
    · simp only [Prod.forall]
  have valuation_det_le_of_span (φ) := mem_span_of_enumeration wed_100 (g := g) (A := {φ | ∃ i i' l, φ = (D.G ν S.n₀ i * D.X.D (D.G ν S.n₀ i') -
      D.G ν S.n₀ i' * D.X.D (D.G ν S.n₀ i)) * D.G ν S.n₁ l} ∪ {φ | ∃ (i : Fin (dim S.g 2)) (l : _), n ≤ i ∧
        φ = D.G ν 2 i * D.G ν (2 * S.n₀ + S.n₁ - 1) l} ∪ .range fun i => D.q ν • D.G ν (2 * S.n₀ + S.n₁ + 1) i)
    (by
      rintro _ ((⟨i, i', l, rfl⟩ | ⟨i, l, h, rfl⟩) | ⟨i, rfl⟩)
      exacts [⟨.inl (i, i', l), rfl⟩, ⟨.inr (.inl (i, l)), if_pos h⟩, ⟨.inr (.inr i), rfl⟩])
    (by
      rintro (t | t | t)
      · exact .inl (.inl (.inl ⟨_, _, _, rfl⟩))
      · by_cases h : n ≤ t.1.1
        exacts [.inl (.inl (.inr ⟨_, _, h, if_pos h⟩)), .inr (if_neg h)]
      · exact .inl (.inr ⟨t, rfl⟩)) φ
  have valuation_family_of_filtered := mem_span_of_enumeration wed_100 (g := D.G ν 2) (fun _ h => h) fun t => .inl ⟨t, rfl⟩
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, rfl⟩ := (valuation_family_of_filtered η).mp h1
    exact ⟨a, (galois_valuation_estimate a).mpr ⟨ha, fun j => (key a j).mp ((valuation_det_le_of_span _).mp (h2 j))⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(valuation_family_of_filtered _).mpr ⟨a, ((galois_valuation_estimate a).mp ha).1, rfl⟩, fun j => (valuation_det_le_of_span _).mpr ((key a j).mpr (((galois_valuation_estimate a).mp ha).2 j))⟩

theorem interpolation_estimate_of_regular (cl : Bou_101) (re : Regular_1) : wronskian_bound_nonneg_and_le_iff := by
  intro S k K _ _ _ _ D hD v ν n m
  obtain ⟨q0, hE, bas⟩ := hD.cell ν
  replace bas := bas _ (elimination_indices_mem S.n₀ S.n₁).2.2.2.2
  have hg (j) : D.Q j ∈ eq_zero_of_grid_vanishing D.X D.b S.L := hD.eq_zero_of_grid_vanishing.1.le ⟨j, rfl⟩
  have co (t) (c : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) → k) (h : D.gen ν n t = ∑ j, c j • D.G ν _ j) (j) :
      (D.one_le_valuation_of_integral_ratios ν).exists_geometric_bound_of_generators n t j = c j := by
    have : (fun l => (D.one_le_valuation_of_integral_ratios ν).exists_finite_bihomogeneous_relations n l t) = ∑ i, c i • (D.one_le_valuation_of_integral_ratios ν).E.submatrix id S.σ i := funext fun l => by
      rw [← ((gen_mem_filtration cl re hD ν n t).2 l).2, h, Finset.sum_apply]
      exact (BaseChangeCompatibility.pol_100 cl Finset.univ fun i _ => BaseChangeCompatibility.smul cl ⟨((re k K D.X S.s D.b hD.branch _ _
        (Dua_100.pow_mul_mem_of_span_mul_le bas i)).2.2.2 _ (hg _).1 (hg _).2.1).1, rfl⟩ (c i)).2
    rw [OppositeUnipotentFactorization.exists_geometric_bound_of_generators, this, Matrix.det_updateRow_sum, smul_eq_mul, mul_div_cancel_right₀ _ hE]
  have key (t) (ρ : ℕ → ℝ) (hρ : ∀ j, 0 < ρ j) (δ : ℝ) :
      uniform_derivation_property v (D.G ν (2 * S.n₀ + S.n₁ + 1)) n (fun j => Real.exp δ * ρ j) (D.gen ν n t) ↔
        ∀ j : {j : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) // j.1 < n},
          v ((D.one_le_valuation_of_integral_ratios ν).exists_geometric_bound_of_generators n t j) * (ρ j.1)⁻¹ ≤ Real.exp δ := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (bas.2.ge (gen_mem_filtration cl re hD ν n t).1)
    simp only [mul_inv_le_iff₀ (hρ _)]
    exact ⟨fun ⟨c, h1, h2⟩ j => by rw [co t c h1]; exact h2 j j.2,
      fun h => ⟨c, hc.symm, fun j hj => by rw [← co t c hc.symm]; exact h ⟨j, hj⟩⟩⟩
  have shifted_commutator_sandwich_eq_zero (t) := key (.inl t) _ fun j => pow_pos (v.pos q0) (m j)
  have mul_106 (t) := key (.inr (.inl t)) _ fun _ => v.pos q0
  refine ⟨Real.log_nonneg (le_max_left _ _), fun δ hδ => ?_⟩
  rw [OppositeUnipotentFactorization.wronskian_bounds_of_group_data, Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos), max_le_iff, and_iff_right (Real.one_le_exp hδ)]
  refine ⟨fun h => ?_, fun h => Real.iSup_le (fun ⟨t, j⟩ => ?_) (Real.exp_pos δ).le⟩
  · have h' (t j) := (le_ciSup (Finite.bddAbove_range _) (t, j)).trans h
    refine ⟨fun i i' l => (shifted_commutator_sandwich_eq_zero (i, i', l) δ).mpr (h' (.inl _)), fun i l hi => ?_⟩
    have := (mul_106 (i, l) δ).mpr (h' (.inr (.inl _)))
    rwa [show D.gen ν n (.inr (.inl (i, l))) = _ from if_pos hi] at this
  rcases t with t | t | t
  · exact (shifted_commutator_sandwich_eq_zero t δ).mp (h.wr _ _ _) j
  · refine (mul_106 t δ).mp ?_ j
    by_cases hi : n ≤ t.1.1
    · rw [show D.gen ν n (.inr (.inl t)) = _ from if_pos hi]
      exact h.sq _ _ hi
    · rw [show D.gen ν n (.inr (.inl t)) = _ from if_neg hi]
      exact ⟨0, by simp, fun _ _ => (map_zero v).trans_le (mul_pos (Real.exp_pos δ) (v.pos q0)).le⟩
  · exact (mul_zero _).trans_le (Real.exp_pos δ).le

end w_arith.ValuedFieldExtensions_5.Data_1.AdmissibleScale
