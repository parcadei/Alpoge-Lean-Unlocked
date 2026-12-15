module

public import P.ScaledModulusDvdShift_M74305
public import P.SiegelUniformizationFstOfProd_M63204
public import P.AnalyticMatrixBoundsMono_M00916
public import P.ScaleEstimateOfCardAndLogBounds_M88786
public import P.ExistsInverseErrorScale_M14576
public import P.FinsetSumCharacterCongr_M50030

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies.ResidueEnumeration

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueSets ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies

section h_arg_10397

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}

theorem analytic_bounds_log_modulus (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {M : ℕ} [NeZero M] (h_loc_11725 : Real.log M ≤ sc.T ^ (1 / 1000 : ℝ))
    {b : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc M b) : dist_le_of_observable_family_close J.toEquivariantApproximation.toInv_100 sc.T 8 (prime_power_residue_family_condition.neg_mul_error_bound sc 1) := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_le_8034 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow pol_110 (by norm_num)
  have h_loc_10516 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T :=
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hpi := prime_power_residue_family_condition.scale_estimate_of_card_and_log_bounds (σ := Unit) hT (by simpa using h_le_8034) (Q := fun _ => M) (fun _ => h_loc_11725)
    (a := fun _ => b) (fun _ => J) (S := sc.T) (by simpa using h_loc_11725.trans h_loc_10516)
  intro X X' hX hX' τ h0 h1 hpr
  let f := (Equiv.funUnique Unit (ZMod M)).symm
  have hu : ∀ Z : characteristic_locus → ZMod M, siegel_uniformization_1 Z → siegel_uniformization_1 (f ∘ Z) := fun Z int_109 => int_109.comp (FiniteIndexData.uniform_fibers_of_equiv f)
  have h_loc_18042 : thi_100 (fun o => (f ∘ X) o ≠ (f ∘ X') o) ≤ τ := by
    have he : (fun o => (f ∘ X) o ≠ (f ∘ X') o) = fun o => X o ≠ X' o := by
      funext o; simp only [Function.comp, ne_eq, f.injective.eq_iff]
    rw [he]; exact hpr
  have h := hpi (f ∘ X) (f ∘ X') (hu X hX) (hu X' hX') τ h0 h1 h_loc_18042
  have hY : ∀ Z : characteristic_locus → ZMod M,
      (Inv_100.wei_100 fun _ : Unit => J.toEquivariantApproximation.toInv_100).Y (f ∘ Z) = J.toEquivariantApproximation.toInv_100.Y Z := by
    intro Z
    show prime_power_fiber_scaling_finset_sum Finset.univ (fun α : Unit => J.toEquivariantApproximation.toInv_100.Y fun o => (f ∘ Z) o α) = _
    rw [PrimeIndexedMeasures.sum_character_eq_single (Finset.mem_univ ()) (fun i _ hi => absurd (Subsingleton.elim i ()) hi)]
    congr 1
  rw [hY, hY] at h
  simpa using h

theorem analytic_matrix_bounds_zero_1 {Γ : Type} [Fintype Γ] (S : ℝ) : dist_le_of_observable_family_close (exists_bounded_local_ideal_expansion : Inv_100 w Γ) S 0 0 := by
  intro X X' _ _ τ _ _ _
  simp [exists_bounded_local_ideal_expansion]

theorem analytic_matrix_bounds_foldr {Γ : Type} [Fintype Γ] {S Λ e : ℝ} (l : List (Inv_100 w Γ)) (h : ∀ y ∈ l, dist_le_of_observable_family_close y S Λ e) :
    dist_le_of_observable_family_close (l.foldr add exists_bounded_local_ideal_expansion) S (l.length * Λ) (l.length * e) := by
  induction l with
  | nil => simpa using analytic_matrix_bounds_zero_1 (w := w) (Γ := Γ) S
  | cons y l ih =>
    have h' := analytic_bounds_add (h y (by simp)) (ih fun z hz => h z (by simp [hz]))
    simp only [List.foldr_cons, List.length_cons, Nat.cast_succ]
    convert h' using 1 <;> ring

theorem analytic_matrix_bounds_sum_perm {Γ ι : Type} [Fintype Γ] [Fintype ι] {S Λ e : ℝ} (F : ι → Inv_100 w Γ)
    (h : ∀ i, dist_le_of_observable_family_close (F i) S Λ e) : dist_le_of_observable_family_close (finite_place_sum_perm_le F) S (Fintype.card ι * Λ) (Fintype.card ι * e) := by
  have := analytic_matrix_bounds_foldr (Finset.univ.toList.map F) (fun y hy => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact h i)
  simpa [finite_place_sum_perm_le, Finset.length_toList] using this

end h_arg_10397

theorem residue_box_addition_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] [Fintype h_arg_11590] {e : endpoint_order_condition Pl h_arg_11590 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)]
    {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (ha : e.AuxiliarySizeBounds a q) (h_loc_11852 : e.AuxiliarySizeBounds a Q)
    (polynomial_differentiation : a ≤ 2) (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) (h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_le_2286 : ∀ α, Real.log (e.skew_adjoint_of_hermitian_contraction a Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (wi : ℤ)
    {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.InvariantPairApproximation sc (e.skew_adjoint_of_hermitian_contraction a Q α) (st' α))
    (h_loc_19163 : ∀ π, w.InvariantPairApproximation sc (Q (e.lo π)) (st' (e.lo π))) {y : Inv_100 w (Box (e.skew_adjoint_of_hermitian_contraction a q))} {δ : ℝ}
    (h : Le (fun b c => single_variable_substitution e 0 (fun π => -((a : ℤ) * q (e.up π) * e.box_place_weight_1 a wi c π))
        ((Equiv.ofBijective _ (extension_bijective e h_loc_11852 wi)).symm (combine_residue_families_1 (e.ex a wi b) (e.ex a wi c))))
      (box_index_data e h_loc_11852 (fun α => (J' α).toEquivariantApproximation.toInv_100) (fun π => (h_loc_19163 π).toEquivariantApproximation.toInv_100)) y δ) :
    Le (fun b c => single_variable_substitution e 1 (box_place_coordinate e a b c) (combine_residue_families_1 b c))
      (box_index_data e h_loc_11852 (fun α => (J' α).toEquivariantApproximation.toInv_100) (fun π => (h_loc_19163 π).toEquivariantApproximation.toInv_100)) y
      (δ + prime_power_residue_family_condition.neg_mul_error_bound sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  obtain ⟨y, hy0, h_arg_9691, h_loc_22349, h_loc_22616, h_lt_179⟩ := exists_inverse_error_scale sc hT
  have tangent_size_one_of_height_axioms : ∀ α, q α ≤ Q α := fun α => by
    have h1 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (le_trans (one_le_pow₀ (by norm_num)) hT.1)
    have : (q α : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) (hQ α)
    exact_mod_cast this
  have ha0 : 0 < a := ha.1
  have hcard : (Fintype.card σ : ℝ) = 2 * Fintype.card Pl + Fintype.card h_arg_11590 := by
    have := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
    rw [← this]; push_cast; ring
  have hM : dist_le_of_observable_family_close (box_index_data e h_loc_11852 (fun α => (J' α).toEquivariantApproximation.toInv_100) (fun π => (h_loc_19163 π).toEquivariantApproximation.toInv_100)) sc.T
      (Fintype.card Pl * (8 + 8) + Fintype.card h_arg_11590 * 8)
      (Fintype.card Pl * (prime_power_residue_family_condition.neg_mul_error_bound sc 1 + prime_power_residue_family_condition.neg_mul_error_bound sc 1) + Fintype.card h_arg_11590 * prime_power_residue_family_condition.neg_mul_error_bound sc 1) :=
    analytic_bounds_add (analytic_matrix_bounds_sum_perm _ fun π => analytic_bounds_add (analytic_matrix_bounds_map_1 _ (analytic_bounds_log_modulus hT (h_le_2286 _) (J' (e.up π))))
        (analytic_matrix_bounds_map_1 _ (analytic_bounds_log_modulus hT (h_loc_21966 _) (h_loc_19163 π))))
      (analytic_matrix_bounds_sum_perm _ fun i => analytic_matrix_bounds_map_1 _ (analytic_bounds_log_modulus hT (h_le_2286 _) (J' (e (Sum.inr i)))))
  have h_loc_19329 : ∀ (b : Box (e.skew_adjoint_of_hermitian_contraction a Q)) (c : Box (e.skew_adjoint_of_hermitian_contraction a q)), (∀ π, e.box_place_index a b π + e.box_place_index a c π < Q (e.lo π)) →
      single_variable_substitution e 1 (box_place_coordinate e a b c) (combine_residue_families_1 b c) =
        single_variable_substitution e 0 (fun π => -((a : ℤ) * q (e.up π) * e.box_place_weight_1 a wi c π))
          ((Equiv.ofBijective _ (extension_bijective e h_loc_11852 wi)).symm (combine_residue_families_1 (e.ex a wi b) (e.ex a wi c))) := by
    intro b c hno
    have hs := box_change_modulus_bound e ha h_loc_11852 tangent_size_one_of_height_axioms wi b c hno
    rw [(Equiv.symm_apply_eq (Equiv.ofBijective _ (extension_bijective e h_loc_11852 wi))).2 hs.symm, substitution_add]
    have h0 : ((fun π => (a : ℤ) * q (e.up π) * e.box_place_weight_1 a wi c π) +
        fun π => -((a : ℤ) * q (e.up π) * e.box_place_weight_1 a wi c π)) = 0 := by
      funext π; simp
    rw [h0, substitution_zero]
  have h_loc_9509 : ∀ π, ((Finset.univ.filter fun b : Box (e.skew_adjoint_of_hermitian_contraction a Q) =>
      Q (e.lo π) < e.box_place_index a b π + q (e.lo π)).card : ℝ) ≤ (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a Q)) := by
    intro π
    obtain ⟨M', hM'⟩ := h_loc_11852.2 π
    obtain ⟨n', hn'⟩ := ha.2 π
    have hmM : e.skew_adjoint_of_hermitian_contraction a Q (e.lo π) = M' := by rw [contraction_lower_endpoint e a Q π, hM', Nat.mul_div_cancel_left _ ha0]
    have h_le_6398 : n' ≤ M' := by
      have := tangent_size_one_of_height_axioms (e.lo π); rw [hM', hn'] at this; exact Nat.le_of_mul_le_mul_left this ha0
    set V := (Finset.univ.filter fun v : ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e.lo π)) => M' - n' ≤ v.val) with hV
    have hsub : (Finset.univ.filter fun b : Box (e.skew_adjoint_of_hermitian_contraction a Q) => Q (e.lo π) < e.box_place_index a b π + q (e.lo π)) ⊆
        Finset.univ.filter fun b : Box (e.skew_adjoint_of_hermitian_contraction a Q) => b (e.lo π) ∈ V := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hV] at hb ⊢
      unfold endpoint_order_condition.box_place_index at hb
      rw [hM', hn'] at hb
      have hr : (b (e.up π)).val % a < a := Nat.mod_lt _ ha0
      have hlt : a * M' < a * ((b (e.lo π)).val + 1 + n') := by nlinarith
      have := Nat.lt_of_mul_lt_mul_left hlt
      omega
    have hlo_133 : ∀ v : ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e.lo π)),
        (Finset.univ.filter fun b : Box (e.skew_adjoint_of_hermitian_contraction a Q) => b (e.lo π) = v).card * e.skew_adjoint_of_hermitian_contraction a Q (e.lo π) =
          Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a Q)) := by
      intro v
      have := padic_coefficient_proj (Q := e.skew_adjoint_of_hermitian_contraction a Q) (e.lo π) v
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ZMod.card] at this
      exact this
    have h_loc_9729 : (Finset.univ.filter fun b : Box (e.skew_adjoint_of_hermitian_contraction a Q) => b (e.lo π) ∈ V).card * e.skew_adjoint_of_hermitian_contraction a Q (e.lo π) =
        V.card * Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a Q)) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun b : Box (e.skew_adjoint_of_hermitian_contraction a Q) => b (e.lo π)) (t := V)
        (s := Finset.univ.filter fun b : Box (e.skew_adjoint_of_hermitian_contraction a Q) => b (e.lo π) ∈ V)
        (by intro b hb; simpa using hb), Finset.sum_mul]
      rw [Finset.sum_congr rfl (g := fun _ => Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a Q))) (fun v wed_100 => by
        rw [← hlo_133 v]
        congr 2
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact wed_100, h⟩⟩)]
      simp
    have hVc : V.card ≤ n' := by
      have := Finset.card_le_card_of_injOn (fun v : ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e.lo π)) => v.val) (s := V)
        (t := Finset.Ico (M' - n') M')
        (by
          intro v wed_100
          simp only [hV, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
            Finset.mem_coe] at wed_100
          simp only [Finset.coe_Ico, Set.mem_Ico, Finset.mem_coe, Finset.mem_Ico]
          exact ⟨wed_100, by rw [← hmM]; exact ZMod.val_lt v⟩)
        (by intro v _ v' _ h; exact ZMod.val_injective _ h)
      simpa [Nat.card_Ico, Nat.sub_sub_self h_le_6398] using this
    have h_lt_1071 : (0 : ℝ) < M' := by rw [← hmM]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_ne_zero_1243 : (0 : ℝ) < sc.T ^ 10 := by rw [← h_loc_22349]; positivity
    have h_loc_8283 := hQ (e.lo π)
    rw [hn', hM'] at h_loc_8283
    push_cast at h_loc_8283
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha0
    have h_le_4595 : (n' : ℝ) * sc.T ^ 10 ≤ M' := le_of_mul_le_mul_left (by linarith [h_loc_8283]) ha'
    calc ((Finset.univ.filter fun b : Box (e.skew_adjoint_of_hermitian_contraction a Q) => Q (e.lo π) < e.box_place_index a b π + q (e.lo π)).card : ℝ)
        ≤ (Finset.univ.filter fun b : Box (e.skew_adjoint_of_hermitian_contraction a Q) => b (e.lo π) ∈ V).card := by
          exact_mod_cast Finset.card_le_card hsub
      _ = V.card * Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a Q)) / M' := by
          rw [eq_div_iff h_lt_1071.ne', ← hmM]; exact_mod_cast h_loc_9729
      _ ≤ n' * Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a Q)) / M' := by gcongr
      _ ≤ (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a Q)) := by
          rw [div_le_iff₀ h_lt_1071]
          calc (n' : ℝ) * Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a Q))
              = ((n' : ℝ) * sc.T ^ 10) * (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a Q)) := by
                rw [mul_assoc (n' : ℝ) (sc.T ^ 10), mul_inv_cancel₀ h_ne_zero_1243.ne', mul_one]
            _ ≤ M' * (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a Q)) := by gcongr
            _ = (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a Q)) * M' := by ring
  have hPl : (Fintype.card Pl : ℝ) ≤ y := by
    have h1 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
      rw [hcard]; linarith [(Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (Fintype.card h_arg_11590) : (0 : ℝ) ≤ _)]
    linarith [hσ, h_loc_22616]
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have h_loc_12749 : (Fintype.card Pl : ℝ) * (sc.T ^ 10)⁻¹ ≤ (y⁻¹) ^ 88 := by
    rw [← h_loc_22349, ← pow_mul, inv_pow]
    calc (Fintype.card Pl : ℝ) * (y ^ (9 * 10))⁻¹ ≤ y * (y ^ (9 * 10))⁻¹ := by gcongr
      _ = (y ^ 88)⁻¹ * y⁻¹ := by field_simp
      _ ≤ (y ^ 88)⁻¹ * 1 := by gcongr; exact inv_le_one_of_one_le₀ hy1
      _ = (y ^ 88)⁻¹ := mul_one _
  have hτ1 : (y⁻¹) ^ 88 ≤ 1 := pow_le_one₀ (inv_nonneg.2 hy0.le) (inv_le_one_of_one_le₀ hy1)
  refine family_le_mono (filtered_pair_density_bound (act' := fun b c => single_variable_substitution e 1 (box_place_coordinate e a b c) (combine_residue_families_1 b c)) (τ := (y⁻¹) ^ 88)
    h (fun c => substitution_combine_residue e c) (by positivity) hτ1 ?_ hM) ?_
  · calc _ ≤ ((Finset.univ.biUnion fun π : Pl => (Finset.univ.filter fun b : Box (e.skew_adjoint_of_hermitian_contraction a Q) =>
            Q (e.lo π) < e.box_place_index a b π + q (e.lo π)) ×ˢ (Finset.univ : Finset (Box (e.skew_adjoint_of_hermitian_contraction a q)))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (by
            intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter,
              and_true]
            by_contra hcon
            push_neg at hcon
            apply hp
            rw [h_loc_19329 p.1 p.2 fun π => by
              have h1 := hcon π
              have h2 := box_place_index_lt e ha p.2 π
              omega]
            simp only [Nat.cast_mul])
      _ ≤ ∑ π : Pl, (((Finset.univ.filter fun b : Box (e.skew_adjoint_of_hermitian_contraction a Q) =>
            Q (e.lo π) < e.box_place_index a b π + q (e.lo π)).card : ℝ) * Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a q))) := by
          have h := Finset.card_biUnion_le (s := Finset.univ) (t := fun π : Pl =>
            (Finset.univ.filter fun b : Box (e.skew_adjoint_of_hermitian_contraction a Q) => Q (e.lo π) < e.box_place_index a b π + q (e.lo π)) ×ˢ
              (Finset.univ : Finset (Box (e.skew_adjoint_of_hermitian_contraction a q))))
          simp only [Finset.card_product, Finset.card_univ] at h
          exact_mod_cast h
      _ ≤ ∑ h_arg_6281 : Pl, (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a Q)) * Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a q)) := by
          gcongr with π
          exact h_loc_9509 π
      _ = Fintype.card Pl * (sc.T ^ 10)⁻¹ *
            (Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a Q)) * Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a q))) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (y⁻¹) ^ 88 * (Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a Q)) * Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a q))) := by
          gcongr
  · set m : ℝ := ((Fintype.card σ : ℕ) : ℝ) with h_arg_5314
    set z : ℝ := y⁻¹ with h_arg_1171
    have h_loc_8439 : 0 ≤ z := inv_nonneg.2 hy0.le
    have hzy : z * y = 1 := inv_mul_cancel₀ hy0.ne'
    have coordinate_height_bound_one : z ≤ 1 / 51 := by rw [h_arg_1171, one_div]; exact inv_anti₀ (by norm_num) h_arg_9691
    have h_le_335 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 = z ^ 3 := by
      unfold prime_power_residue_family_condition.neg_mul_error_bound
      rw [← h_loc_22349, ← Real.rpow_natCast y 9, ← Real.rpow_mul hy0.le,
        show ((9 : ℕ) : ℝ) * -((1 / 3 : ℝ) ^ 1) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hy0.le, Real.rpow_natCast, h_arg_1171, inv_pow]
    have hκ : int_to_lex_product (z ^ 88) sc.T ≤ 2 * z ^ 33 := by
      have neg_three_quarters_lt_im : (z ^ 88) ^ ((3 : ℝ) / 4) = z ^ 66 := by
        rw [← Real.rpow_natCast z 88, ← Real.rpow_mul h_loc_8439,
          show ((88 : ℕ) : ℝ) * ((3 : ℝ) / 4) = ((66 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h_loc_16434 : z ^ 88 * sc.T ≤ z ^ 66 := by
        rw [← h_loc_22349]
        have h_le_6609 : z ^ 88 * y ^ 9 = z ^ 79 := by
          rw [show z ^ 88 = z ^ 79 * z ^ 9 by ring, mul_assoc, ← mul_pow, hzy, one_pow, mul_one]
        rw [h_le_6609]
        exact pow_le_pow_of_le_one h_loc_8439 (by linarith) (by norm_num)
      unfold int_to_lex_product
      rw [neg_three_quarters_lt_im]
      calc Real.sqrt (3 * z ^ 66 + z ^ 88 * sc.T) ≤ Real.sqrt ((2 * z ^ 33) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [h_loc_16434, pow_nonneg h_loc_8439 66])
        _ = 2 * z ^ 33 := Real.sqrt_sq (by positivity)
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have h_loc_12911 : m ≤ y := hσ.trans h_loc_22616
    have hs0 : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
    have det_eq_weight_two_minor : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
    have hsy : Real.sqrt m ≤ y :=
      calc Real.sqrt m ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = y := Real.sqrt_sq hy0.le
    have h_le_2841 : z ^ 33 ≤ z ^ 3 / 51 := by
      have h_le_6153 : z ^ 30 ≤ z := by
        simpa using pow_le_pow_of_le_one h_loc_8439 (by linarith) (by norm_num : 1 ≤ 30)
      calc z ^ 33 = z ^ 30 * z ^ 3 := by ring
        _ ≤ z * z ^ 3 := by gcongr
        _ ≤ (1 / 51) * z ^ 3 := by gcongr
        _ = z ^ 3 / 51 := by ring
    have h_le_3811 : 8 * m * int_to_lex_product (z ^ 88) sc.T ≤ m * z ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hκ (by positivity : (0 : ℝ) ≤ 8 * m)
      have h2 : m * z ^ 33 ≤ m * (z ^ 3 / 51) := mul_le_mul_of_nonneg_left h_le_2841 hm0
      have h3 : 0 ≤ m * z ^ 3 := by positivity
      nlinarith [h1, h2, h3]
    have hfin : 2 * (m * z ^ 3) ≤ z * Real.sqrt m := by
      have h_le_8158 : m * z ^ 3 = Real.sqrt m ^ 2 * z ^ 3 := by rw [det_eq_weight_two_minor]
      have h1 : Real.sqrt m ^ 2 * z ^ 3 ≤ Real.sqrt m * y * z ^ 3 := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsy hs0) (pow_nonneg h_loc_8439 3)
        nlinarith [this]
      have h2 : Real.sqrt m * y * z ^ 3 = Real.sqrt m * z ^ 2 := by
        rw [show Real.sqrt m * y * z ^ 3 = Real.sqrt m * z ^ 2 * (z * y) by ring, hzy, mul_one]
      have h3 : 2 * (Real.sqrt m * z ^ 2) ≤ z * Real.sqrt m := by
        nlinarith [mul_nonneg (mul_nonneg hs0 h_loc_8439) (by linarith : (0 : ℝ) ≤ 1 - 2 * z)]
      linarith [h_le_8158, h1, h2, h3]
    have h_mem_1342 : (Fintype.card Pl : ℝ) * (prime_power_residue_family_condition.neg_mul_error_bound sc 1 + prime_power_residue_family_condition.neg_mul_error_bound sc 1) + Fintype.card h_arg_11590 * prime_power_residue_family_condition.neg_mul_error_bound sc 1 =
        m * z ^ 3 := by rw [h_le_335, hcard]; ring
    have h_loc_9432 : ((Fintype.card Pl : ℝ) * (8 + 8) + Fintype.card h_arg_11590 * 8) * int_to_lex_product (z ^ 88) sc.T =
        8 * m * int_to_lex_product (z ^ 88) sc.T := by rw [hcard]; ring
    have intertwine_transformed_operator : prime_power_residue_family_condition.neg_mul_error_bound sc 2 * Real.sqrt m = z * Real.sqrt m := by rw [h_lt_179]
    linarith [h_mem_1342, h_loc_9432, h_le_3811, hfin, intertwine_transformed_operator]

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies.ResidueEnumeration
