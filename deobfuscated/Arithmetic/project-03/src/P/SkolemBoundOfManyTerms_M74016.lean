import P.AbcPolynomialBound_M44426
import P.MulHeightAlgebraMapEqPowFinrank_M50812
import P.FinitePlaceLeOneOfIsIntegral_M55551
import P.LogHeightLeSumLogHeight_M19804

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial NumberField

theorem skolem_bound_of_many_terms {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : quaternary_bound_condition A) (hC : uniform_polynomial_bound_condition_3 C) {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) {k B n t characters_agree_on_domain ConvexCoordinateChart : ℕ} (α : Fin n → K) (P : Fin n → K[X]) (h2 : 2 ≤ n)
    (hnk : n ≤ k) (h_loc_1026 : Module.finrank ℚ K ≤ k.factorial) (hα : abc_tuple_condition α)
    (exists_weighted_homogeneous_monic_relation : ∀ i, (P i).natDegree ≤ k) (h_loc_24293 : ∀ i, positivity_bound ((B : ℝ) + 1) (α i))
    (h_loc_24806 : ∀ i j, positivity_bound ((B : ℝ) + 1) ((P i).coeff j))
    (h_loc_20630 : ∀ n' ≤ k, ∀ d ≤ k.factorial, A n' k d t ≤ characters_agree_on_domain)
    (h_loc_18780 : ∀ N ≤ k * (k + 2), ∀ d ≤ k.factorial, C N d ≤ ConvexCoordinateChart) (m : ℕ)
    (hm : (characters_agree_on_domain : ℝ) * (1 + (k + 1) * ((B : ℝ) + 1) + ConvexCoordinateChart * ((B : ℝ) + 2)) ≤ m) (i : Fin n)
    (hPi : (P i).eval (m : K) ≠ 0) :
    ‖σ (α i)‖ ^ m * Real.exp (-(1 / ((t : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) ≤
      ‖∑ j, σ ((P j).eval (m : K)) * σ (α j) ^ m‖ := by
  classical
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hB1 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith
  have hle_124 : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg hB1
  have exh_100 : Real.log ((B : ℝ) + 1) ≤ (B : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (B : ℝ) + 1)
    linarith
  let g : Fin (n + n * (k + 1)) → K := Fin.append α fun p =>
    (P (finProdFinEquiv.symm p).1).coeff (finProdFinEquiv.symm p).2
  set F : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g) with hF
  have constantH_1 : ∀ p, g p ∈ F := fun p => IntermediateField.subset_adjoin ℚ _ ⟨p, rfl⟩
  have h_mem_2332 : ∀ i, α i ∈ F := fun i => by
    have := constantH_1 (Fin.castAdd _ i)
    simp only [g, Fin.append_left] at this
    exact this
  have hcF : ∀ i l, (P i).coeff l ∈ F := by
    intro i l
    by_cases hl : l ≤ k
    · have := constantH_1 (Fin.natAdd n (finProdFinEquiv (i, ⟨l, Nat.lt_succ_of_le hl⟩)))
      simp only [g, Fin.append_right, Equiv.symm_apply_apply] at this
      exact this
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((exists_weighted_homogeneous_monic_relation i).trans_lt (not_le.mp hl))]
      exact F.zero_mem
  have hgB : ∀ p, positivity_bound ((B : ℝ) + 1) (g p) := by
    intro p
    induction p using Fin.addCases with
    | left i =>
      simp only [g, Fin.append_left]
      exact h_loc_24293 i
    | right q =>
      simp only [g, Fin.append_right]
      exact h_loc_24806 _ _
  let h_loc_11262 : Fin n → F := fun i => ⟨α i, h_mem_2332 i⟩
  let indexed_substitution_condition : Fin n → F[X] := fun i => ∑ l ∈ Finset.range (k + 1),
    Polynomial.C (⟨(P i).coeff l, hcF i l⟩ : F) * Polynomial.X ^ l
  have h_loc_7460 : ∀ i, (indexed_substitution_condition i).map (algebraMap F K) = P i := by
    intro i
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (P i) (Nat.lt_succ_of_le (exists_weighted_homogeneous_monic_relation i))]
    simp [indexed_substitution_condition, Polynomial.map_sum]
  have h_loc_23264 : ∀ i, (indexed_substitution_condition i).natDegree ≤ k := fun i => by
    rw [← Polynomial.natDegree_map (algebraMap F K), h_loc_7460]
    exact exists_weighted_homogeneous_monic_relation i
  have heval : ∀ j, algebraMap F K ((indexed_substitution_condition j).eval (m : F)) = (P j).eval (m : K) := fun j => by
    rw [← h_loc_7460 j, Polynomial.eval_map, Polynomial.eval₂_at_natCast]
  have h_loc_11875 : (indexed_substitution_condition i).eval (m : F) ≠ 0 := fun h => hPi (by rw [← heval i, h, map_zero])
  have h_loc_1458 : abc_tuple_condition h_loc_11262 := by
    refine ⟨fun j h0 => hα.1 j (by simpa [h_loc_11262] using congrArg Subtype.val h0),
      fun j j' hjj' p hp h1 => hα.2 j j' hjj' p hp ?_⟩
    have := congrArg (algebraMap F K) h1
    simpa [h_loc_11262] using this
  have h_loc_10630 : Module.finrank ℚ F ≤ k.factorial :=
    (LinearMap.finrank_le_finrank_of_injective (f := (F.val : F →ₐ[ℚ] K).toLinearMap)
      fun a b h => Subtype.ext h).trans h_loc_1026
  have h_loc_23994 : ∀ {N : ℕ} (v : Fin N → F), affineHeight_1 (fun j => algebraMap F K (v j)) = affineHeight_1 v :=
    fun v => residue_action_condition_holds F K (algebraMap F K) _ v
  have h_loc_23626 : ∀ {N : ℕ} (v : Fin N → F), formHeight_1 (fun j => algebraMap F K (v j)) = formHeight_1 v := by
    intro N v
    unfold formHeight_1
    rw [← h_loc_23994]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  have h_le_7302 : formHeight_1 h_loc_11262 ≤ Real.log ((B : ℝ) + 1) := by
    rw [← h_loc_23626]
    exact log_height_property K n _ α hB1 h_loc_24293
  have h_loc_8818 : ∀ j, formHeight_1 (fun l : Fin (k + 1) => (indexed_substitution_condition j).coeff l) ≤ Real.log ((B : ℝ) + 1) := by
    intro j
    rw [← h_loc_23626]
    have hc : (fun l : Fin (k + 1) => algebraMap F K ((indexed_substitution_condition j).coeff l)) =
        fun l : Fin (k + 1) => (P j).coeff l := by
      funext l
      rw [← Polynomial.coeff_map, h_loc_7460]
    rw [hc]
    exact log_height_property K (k + 1) _ _ hB1 fun l => h_loc_24806 j l
  have h_le_7801 : abc_polynomial_bound k h_loc_11262 indexed_substitution_condition ≤ (k + 1) * ((B : ℝ) + 1) := by
    unfold abc_polynomial_bound
    have hsum : ∑ j, formHeight_1 (fun l : Fin (k + 1) => (indexed_substitution_condition j).coeff l) ≤
        n * Real.log ((B : ℝ) + 1) := by
      calc _ ≤ ∑ _j : Fin n, Real.log ((B : ℝ) + 1) := Finset.sum_le_sum fun j _ => h_loc_8818 j
        _ = n * Real.log ((B : ℝ) + 1) := by simp
    have h_loc_4838 : (n : ℝ) ≤ k := by exact_mod_cast hnk
    nlinarith
  let pol_113 : Fin (n + n * (k + 1)) → F := fun p => ⟨g p, constantH_1 p⟩
  have htop : IntermediateField.adjoin ℚ (Set.range pol_113) = ⊤ := by
    apply IntermediateField.map_injective F.val
    rw [IntermediateField.adjoin_map]
    have h_loc_2541 : (F.val : F → K) '' Set.range pol_113 = Set.range g := by
      rw [← Set.range_comp]
      rfl
    rw [h_loc_2541]
    apply SetLike.coe_injective
    rw [IntermediateField.coe_map, IntermediateField.coe_top, Set.image_univ]
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2
  have hdisc := hC (n + n * (k + 1)) (Module.finrank ℚ F) F rfl pol_113 htop
  have h_le_5731 : formHeight_1 pol_113 ≤ Real.log ((B : ℝ) + 1) := by
    rw [← h_loc_23626]
    exact log_height_property K _ _ g hB1 hgB
  have h_le_5179 : (C (n + n * (k + 1)) (Module.finrank ℚ F) : ℝ) ≤ ConvexCoordinateChart := by
    have : n + n * (k + 1) ≤ k * (k + 2) := by nlinarith
    exact_mod_cast h_loc_18780 _ this _ h_loc_10630
  have h_le_2929 : Real.log |(discr F : ℝ)| ≤ ConvexCoordinateChart * ((B : ℝ) + 2) := by
    refine hdisc.trans ?_
    calc (C (n + n * (k + 1)) (Module.finrank ℚ F) : ℝ) * (1 + formHeight_1 pol_113)
        ≤ (C (n + n * (k + 1)) (Module.finrank ℚ F) : ℝ) * ((B : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ ConvexCoordinateChart * ((B : ℝ) + 2) := mul_le_mul_of_nonneg_right h_le_5179 (by linarith)
  have h_le_2507 : (A n k (Module.finrank ℚ F) t : ℝ) *
      (1 + abc_polynomial_bound k h_loc_11262 indexed_substitution_condition + Real.log |(discr F : ℝ)|) ≤ m := by
    have h_loc_241 : (A n k (Module.finrank ℚ F) t : ℝ) ≤ characters_agree_on_domain := by exact_mod_cast h_loc_20630 n hnk _ h_loc_10630
    have hY : 0 ≤ 1 + (k + 1) * ((B : ℝ) + 1) + ConvexCoordinateChart * ((B : ℝ) + 2) := by positivity
    calc (A n k (Module.finrank ℚ F) t : ℝ) * (1 + abc_polynomial_bound k h_loc_11262 indexed_substitution_condition + Real.log |(discr F : ℝ)|)
        ≤ (A n k (Module.finrank ℚ F) t : ℝ) *
            (1 + (k + 1) * ((B : ℝ) + 1) + ConvexCoordinateChart * ((B : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ characters_agree_on_domain * (1 + (k + 1) * ((B : ℝ) + 1) + ConvexCoordinateChart * ((B : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right h_loc_241 hY
      _ ≤ m := hm
  have h_mem_2016 := hA n k (Module.finrank ℚ F) t h2 F rfl h_loc_11262 indexed_substitution_condition h_loc_1458 h_loc_23264 m h_le_2507
    (InfinitePlace.mk (σ.comp (algebraMap F K))) i h_loc_11875
  have hw : ∀ x : F, InfinitePlace.mk (σ.comp (algebraMap F K)) x = ‖σ (algebraMap F K x)‖ :=
    fun x => InfinitePlace.apply _ x
  rw [hw, hw, map_sum] at h_mem_2016
  have hsum : ∑ j, algebraMap F K ((indexed_substitution_condition j).eval (m : F) * h_loc_11262 j ^ m) =
      ∑ j, (P j).eval (m : K) * α j ^ m :=
    Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow, heval]; rfl
  rw [hsum, map_sum] at h_mem_2016
  simp only [map_mul, map_pow] at h_mem_2016
  have h_le_7741 : affineHeight_1 h_loc_11262 ≤ Real.log ((B : ℝ) + 1) :=
    ((field_element_bound F n h_loc_11262).2).trans h_le_7302
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) h_mem_2016
  have hc : 0 ≤ 1 / ((t : ℝ) + 1) * m := by positivity
  nlinarith

end w_arith.Roth_1.Positivity_1
