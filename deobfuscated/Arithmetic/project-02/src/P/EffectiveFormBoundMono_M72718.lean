module
public import P.ResidueCongrMul_M50906

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.adapted_basis_valuation_height_bound
open AbcStatement_1 MvPolynomial NumberField Module Height w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

private def indexed_field_of_independent_coordinates_2 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : FinitelyIndexedField where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

private theorem effective_form_bound_mono {σ : Type} {e e' : ℕ} {Q : MvPolynomial σ ℤ} (h : Bounded_1 e Q) (he : e ≤ e') :
    Bounded_1 e' Q :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩

private theorem exceptional_mono_1 {σ K : Type} [CommRing K] {t : σ → K} {e e' : ℕ} (h : Exceptional_1 e t)
    (he : e ≤ e') : Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, effective_form_bound_mono hb he, hz⟩

private theorem bounded_of_variable_or_constant {σ : Type} (e : ℕ) : Bounded_1 e (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem pair_bound_mono {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : height_index_condition g P T)
    (hg : g ≤ g') : height_index_condition g' P T :=
  ⟨h.1.trans hg, h.2.1, fun b => exceptional_mono_1 (h.2.2.1 b) hg, fun j => effective_form_bound_mono (h.2.2.2 j) hg⟩

private theorem height_index_bounds {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : height_index_condition g P T) :
    P.n ≤ g ∧ P.M + 1 ≤ g := by
  have h1 := Fintype.card_le_of_injective T fun a b hab => h.2.1.injective (congrArg P.x hab)
  simp only [Fintype.card_fin] at h1
  obtain ⟨j, -⟩ := P.proper
  have h2 := h.1
  have h3 := j.pos
  omega

private theorem place_val_zero {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  simp only [FieldValuedPoint.val, zero_mem, ↓reduceDIte]
  exact map_zero z.φ
theorem height_index_of_bounded_conjugates {G : ℕ → ℕ} (hG : Num_100 G) (hS : Pol_100.EquivariantRadialContraction G)
    (hH : Lang_1.prime_power_specialization_condition G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {σ : Fin (P.n + 1) → P.K}
    (hP : height_index_condition g P T) (hσ : ∀ l, Alg_102 g (P.x ∘ T) (σ l)) (h0 : σ 0 ≠ 0)
    (hind : AlgebraicIndependent ℚ fun l : Fin P.n => σ l.succ / σ 0)
    {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint P.K F) (hz : point_complexity_bound (G^[8] g) (P.x ∘ T) z) :
    Exceptional_1 (G^[8] g) (z.val ∘ P.x ∘ T) ∨
      logHeight (z.val ∘ P.x) ≤ G^[8] g * (finrank ℚ F + logHeight (z.val ∘ σ)) := by
  classical
  obtain ⟨hn, hM⟩ := height_index_bounds hP
  have h_loc_12038 : Alg_102 (G g) (P.x ∘ T) (σ 0)⁻¹ := (hS.1 (indexed_field_of_independent_coordinates_2 P T hP.2.1) g _ _ (hσ 0) (hσ 0)).2.2.2.1
  have h_loc_12721 : ∀ l, Alg_102 (G (G g)) (P.x ∘ T) (σ l / σ 0) := fun l => by
    rw [div_eq_mul_inv]
    exact (hS.1 (indexed_field_of_independent_coordinates_2 P T hP.2.1) (G g) _ _ (exceptional_mono_1 (hσ l) (hG.le_iterate_of_growth 1 g)) h_loc_12038).2.1
  have extended_function_family : (indexed_field_of_independent_coordinates_2 P T hP.2.1).Inv_100 (G (G g)) P.x := by
    refine ⟨?_, ?_, fun b => exceptional_mono_1 (hP.2.2.1 b) (hG.le_iterate_of_growth 2 g)⟩
    · show Fintype.card (Fin P.n) ≤ _
      rw [Fintype.card_fin]
      exact hn.trans (hG.le_iterate_of_growth 2 g)
    · rw [Fintype.card_fin]
      exact hM.trans (hG.le_iterate_of_growth 2 g)
  have hgen : ∀ c : P.K, c ∈ gen P.x := fun c => by
    show c ∈ IntermediateField.adjoin ℚ (Set.range P.x)
    rw [P.integral_comparison_eq]
    exact IntermediateField.mem_top
  have hquot : ∀ l, Quo_100 (G (G (G g))) P.x (σ l / σ 0) := fun l =>
    hS.2.2.2.2.1 (indexed_field_of_independent_coordinates_2 P T hP.2.1) (G (G g)) (Fin (P.M + 1)) P.x (σ l / σ 0) extended_function_family (h_loc_12721 l) (hgen _)
  have h3 : g ≤ G (G (G g)) := hG.le_iterate_of_growth 3 g
  obtain ⟨p, q, hpq, h_loc_3471⟩ := hH (G (G (G g))) P T σ (pair_bound_mono hP h3) hind hquot
  have h4 : G (G (G (G g))) ≤ G^[8] g := hG.up (hG.apply_le_iterate_succ (hG.apply_le_iterate_succ (hG.apply_le_iterate_succ (hG.apply_le_iterate_succ
    (le_refl (G^[0] g)))))) (by norm_num)
  have hxA : ∀ b, P.x b ∈ z.A := fun b => hz _ (exceptional_mono_1 (hP.2.2.1 b) (hG.le_iterate_of_growth 8 g))
  have h_loc_12459 : ∀ l, σ l ∈ z.A := fun l => hz _ (exceptional_mono_1 (hσ l) (hG.le_iterate_of_growth 8 g))
  rcases h_loc_3471 F (z.val ∘ P.x) (specialises_valuation z hxA) with hE | hle
  · exact Or.inl (exceptional_mono_1 hE h4)
  right
  have h_loc_10208 := logHeight_nonneg (z.val ∘ σ)
  have key : logHeight (fun l => aeval (z.val ∘ P.x) (p l)) ≤ logHeight (z.val ∘ σ) := by
    by_cases hq : q = 0
    · have house_zero_2 : (fun l => aeval (z.val ∘ P.x) (p l)) = 0 := by
        funext l
        rw [← place_aeval z hxA, ← (hpq l).2, hq, zero_mul, place_val_zero]
        rfl
      rw [house_zero_2, logHeight_zero]
      exact h_loc_10208
    · have h_loc_13256 : q = aeval P.x (p 0) * (σ 0)⁻¹ := by rw [← (hpq 0).2, mul_inv_cancel_right₀ h0]
      have hp0 : Alg_102 (G (G (G (G (G g))))) (P.x ∘     T) (aeval P.x (p 0)) :=
        (hS.2.1 (indexed_field_of_independent_coordinates_2 P T hP.2.1) (G (G (G (G g))))    (Fin (P.M + 1))).1 P.x _
          (fun b => exceptional_mono_1 (hP.2.2.1 b) (hG.le_iterate_of_growth      4 g))
          ⟨p 0, 1, (hpq 0).1, bounded_of_variable_or_constant _, by simp, by      simp only [map_one]; exact one_mul _⟩
      have h_loc_11516 : Alg_102 (G (G (G (G (G g))))) (P.x   ∘ T) (σ 0)⁻¹ :=
        exceptional_mono_1 h_loc_12038 (hG.iterate_le_size_add_mul (i := 1)              (j := 5) (by norm_num) le_rfl)
      have h_loc_728 : Alg_102 (G (G (G (G (G (G g)))))) (P.x ∘ T) q := by
        rw [h_loc_13256]
        exact (hS.1 (indexed_field_of_independent_coordinates_2 P T hP.2.1) _ _ _ hp0 h_loc_11516).2.1
      have h_le_1315 : Alg_102 (G (G (G (G (G (G (G g))))))) (P.x ∘ T) q⁻¹ :=
        (hS.1 (indexed_field_of_independent_coordinates_2 P T hP.2.1) _ _ _ h_loc_728 h_loc_728).2.2.2.1
      have hlo_100 : q ∈ z.A := hz _ (exceptional_mono_1 h_loc_728     (hG.iterate_le_size_add_mul (i := 6) (j := 8) (by norm_num) le_rfl))
      have h_mem_1195 : q⁻¹ ∈ z.A := hz _ (exceptional_mono_1 h_le_1315   (hG.iterate_le_size_add_mul (i := 7) (j := 8) (by norm_num) le_rfl))
      have hqz := (map_inv_of_mem z hlo_100 h_mem_1195 hq).2
      have aeval_smul_of_homogeneous_2 : (fun l => aeval (z.val ∘ P.x) (p l)) = z.val q • (z.val ∘ σ) := by
        funext l
        rw [← place_aeval z hxA, ← (hpq l).2, residue_congr_mul z hlo_100 (h_loc_12459 l)]
        rfl
      rw [aeval_smul_of_homogeneous_2, logHeight_smul_eq_logHeight _ hqz]
  have hC : (G (G (G (G g))) : ℝ) ≤ G^[8] g := by exact_mod_cast h4
  calc logHeight (z.val ∘ P.x) ≤ G (G (G (G g))) * (finrank ℚ F + logHeight fun l => aeval (z.val ∘ P.x) (p l)) := hle
    _ ≤ G^[8] g * (finrank ℚ F + logHeight (z.val ∘ σ)) :=
      mul_le_mul hC (add_le_add le_rfl key) (by positivity) (by positivity)

end w_arith.MonotoneChainCompleteness.adapted_basis_valuation_height_bound
