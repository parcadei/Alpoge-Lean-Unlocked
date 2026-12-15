import P.CMFieldProperties_M94889
import P.IntertwinerBranchEq_M63507

open Equiv w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.bou_100.FiniteIndexOrder

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions

section Parity
variable {d : ℕ}

private def generator_parity (p : Fin d) : Order.DirectionalValuationData d →* Multiplicative (ZMod 2) :=
  PresentedGroup.toGroup (f := fun i => if i = p then Multiplicative.ofAdd 1 else 1) (by
    rintro _ ⟨i, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    split_ifs <;> decide)

private theorem projection_generator (p i : Fin d) :
    generator_parity p (gen i) = if i = p then Multiplicative.ofAdd 1 else 1 :=
  PresentedGroup.toGroup.of _

private theorem group_map_eq_one {p : Fin d} {S : Finset (Fin d)} (hp : p ∉ S) {g : Order.DirectionalValuationData d}
    (hg : g ∈ fg_adjoin_and_is_transcendence_basis S) : generator_parity p g = 1 := by
  have hle : fg_adjoin_and_is_transcendence_basis S ≤ (generator_parity p).ker := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, hi, rfl⟩
    have hip : i ≠ p := by rintro rfl; exact hp hi
    simp [projection_generator, hip]
  exact hle hg

private theorem generator_product_mem (l : List (Fin d)) : exists_eventual_affine_exponent l ∈ fg_adjoin_and_is_transcendence_basis l.toFinset := by
  unfold exists_eventual_affine_exponent
  apply Subgroup.list_prod_mem (K := fg_adjoin_and_is_transcendence_basis l.toFinset)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

end Parity

section Paths
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private theorem projection_intertwiner_eq_one (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) {p : Fin (d + 2)}
    {l : List (Fin (d + 2))} (hp : p ∉ l) (y : V) : generator_parity p (exists_real_invertible_intertwiner ε y (exists_eventual_affine_exponent l)) = 1 :=
  group_map_eq_one (by simpa using hp)
    (((hW d V ε y).2.2.2.2 (exists_eventual_affine_exponent l)).2.2.2.2.2 _ (generator_product_mem l)).1

private theorem closed_univ_of_pow (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) (w : V) {z : ℤ}
    (hz : z ≠ 0) (h : exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound Finset.univ ^ z) = 1) : Closed_1 ε Finset.univ w := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · refine ⟨(-z).toNat, by omega, ?_⟩
    have hd : paired_branch_step ε w (card_le_of_derivative_lower_bound Finset.univ ^ z) = w := by rw [← intertwiner_branch_eq hW, h, paired_branch_step_one hW]
    have h1 := intertwiner_cocycle_1 hW ε w (card_le_of_derivative_lower_bound Finset.univ ^ z) (card_le_of_derivative_lower_bound Finset.univ ^ (-z))
    rw [← zpow_add, add_neg_cancel, zpow_zero, intertwiner_one_2 hW, h, hd, one_mul] at h1
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    exact h1.symm
  · refine ⟨z.toNat, by omega, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    exact h

private theorem intertwiner_pow_eq (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) (g δ : Order.DirectionalValuationData (d + 2))
    (h : ∀ x, ∃ m : ℤ, exists_real_invertible_intertwiner ε x g = exists_real_invertible_intertwiner ε x (δ ^ m)) (x : V) (n : ℕ) :
    ∃ M : ℤ, exists_real_invertible_intertwiner ε x (g ^ n) = exists_real_invertible_intertwiner ε x (δ ^ M) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨m, hm⟩ := h (paired_branch_step ε x (g ^ n))
    have hd : paired_branch_step ε x (g ^ n) = paired_branch_step ε x (δ ^ M) := by
      rw [← intertwiner_branch_eq hW ε x (g ^ n), hM, intertwiner_branch_eq hW]
    refine ⟨M + m, ?_⟩
    rw [pow_succ, intertwiner_cocycle_1 hW, hM, hm, hd, zpow_add, intertwiner_cocycle_1 hW ε x (δ ^ M)]

end Paths

theorem group_power_condition : structural_bound_condition := by
  intro differential_membership_iff erase d D V _ _ j ε ε' ring_hom_ext_of_surjective_mod col v hcyc hnc hcol H
  have hW := differential_membership_iff.compatibility_condition_15
  obtain ⟨π, σ, -, -, nonvanishing_on_closed_ball_of_frequently, wed_100⟩ := erase d D V j ε ε' ring_hom_ext_of_surjective_mod
  have h_loc_10981 : π (card_le_of_derivative_lower_bound (Finset.univ : Finset (Fin (D + 2)))) = card_le_of_derivative_lower_bound (Finset.univ : Finset (Fin (d + 2))) := by
    rw [nonvanishing_on_closed_ball_of_frequently]; congr 1; ext; simp
  have h_loc_13220 : ∀ x g, paired_branch_step ε' x g = paired_branch_step ε x (π g) := fun x g => ((wed_100 x).1 g).1.symm
  have h_loc_11417 : ∀ x g, π (exists_real_invertible_intertwiner ε' x g) = exists_real_invertible_intertwiner ε x (π g) := fun x g => ((wed_100 x).1 g).2.symm
  refine ⟨fun n t hoff => ?_, fun p hp => ?_⟩
  · obtain ⟨z, hz⟩ : ∃ z : ℤ, exists_real_invertible_intertwiner ε' v (card_le_of_derivative_lower_bound Finset.univ ^ n * card_le_of_derivative_lower_bound {q | col q ≤ t}) =
        exists_real_invertible_intertwiner ε' v (card_le_of_derivative_lower_bound Finset.univ ^ z) := by
      have h := H n t
      simp only [uniform_polynomial_criterion, not_forall, not_not] at h
      exact h
    apply hoff z
    have hπ : π (card_le_of_derivative_lower_bound Finset.univ ^ n * card_le_of_derivative_lower_bound {q | col q ≤ t}) =
        card_le_of_derivative_lower_bound Finset.univ ^ n * card_le_of_derivative_lower_bound {i | col (j i) ≤ t} := by
      rw [map_mul, map_pow, h_loc_10981, nonvanishing_on_closed_ball_of_frequently]; congr 2; ext; simp
    rw [← hπ, ← h_loc_11417, hz, h_loc_11417, map_zpow, h_loc_10981]
  · by_contra szp_100
    push Not at szp_100
    have h_loc_18195 : π (card_le_of_derivative_lower_bound ({q | col q = col p} : Finset (Fin (D + 2)))) = card_le_of_derivative_lower_bound {i | col (j i) = col p} := by
      rw [nonvanishing_on_closed_ball_of_frequently]; congr 1; ext; simp
    have h_loc_22908 : ∀ n t : ℕ, ∃ z : ℤ, exists_real_invertible_intertwiner ε' v (card_le_of_derivative_lower_bound Finset.univ ^ n * card_le_of_derivative_lower_bound {q | col q < t}) =
        exists_real_invertible_intertwiner ε' v (card_le_of_derivative_lower_bound Finset.univ ^ z) := by
      intro n t
      cases t with
      | zero =>
        refine ⟨n, ?_⟩
        have he : ({q | col q < 0} : Finset (Fin (D + 2))) = ∅ := by ext; simp
        rw [he, index_weight_empty, mul_one, zpow_natCast]
      | succ k =>
        have he : (card_le_of_derivative_lower_bound {q | col q < k + 1} : Order.DirectionalValuationData (D + 2)) = card_le_of_derivative_lower_bound {q | col q ≤ k} := by
          congr 1; ext; simp
        have h := H n k
        simp only [uniform_polynomial_criterion, not_forall, not_not] at h
        rw [he]
        exact h
    have h_loc_3813 : ∀ x, ∃ m : ℤ, exists_real_invertible_intertwiner ε' x (card_le_of_derivative_lower_bound ({q | col q = col p} : Finset (Fin (D + 2)))) =
        exists_real_invertible_intertwiner ε' x (card_le_of_derivative_lower_bound Finset.univ ^ m) := by
      intro x
      obtain ⟨n, hn⟩ := hcyc v (paired_branch_step ε' x (card_le_of_derivative_lower_bound ({q | col q < col p} : Finset (Fin (D + 2))))⁻¹)
      have hx : paired_branch_step ε' v (card_le_of_derivative_lower_bound Finset.univ ^ n * card_le_of_derivative_lower_bound ({q | col q < col p} : Finset (Fin (D + 2)))) = x := by
        rw [paired_branch_step_mul_1 hW, h_loc_13220 v (card_le_of_derivative_lower_bound Finset.univ ^ n), map_pow, h_loc_10981, hn, ← paired_branch_step_mul_1 hW, inv_mul_cancel,
          paired_branch_step_one hW]
      obtain ⟨map_zeta_ratio_inv_action, h1⟩ := h_loc_22908 n (col p)
      obtain ⟨determinant_product_equations_of_fintype, h2⟩ := h_loc_22908 n (col p + 1)
      rw [index_weight_lt_succ hcol, ← mul_assoc, intertwiner_cocycle_1 hW, hx, h1] at h2
      have exists_normalized_moment_derivative : paired_branch_step ε' v (card_le_of_derivative_lower_bound Finset.univ ^ map_zeta_ratio_inv_action) = x := by
        rw [← intertwiner_branch_eq hW, ← h1, intertwiner_branch_eq hW, hx]
      refine ⟨determinant_product_equations_of_fintype - map_zeta_ratio_inv_action, mul_left_cancel (h2.trans ?_)⟩
      rw [← exists_normalized_moment_derivative, ← intertwiner_cocycle_1 hW, ← zpow_add, add_sub_cancel]
    obtain ⟨u, hu⟩ : ∃ u, Sym2.diag u = ε' p := ⟨_, Sym2.diag_diagElem (ring_hom_ext_of_surjective_mod.2 p hp)⟩
    obtain ⟨s, t, hst⟩ := List.append_of_mem (a := p)
      (l := (List.finRange (D + 2)).filter (· ∈ ({q | col q = col p} : Finset (Fin (D + 2))))) (by simp)
    have hnd : (s ++ p :: t).Nodup := hst ▸ (List.nodup_finRange _).filter _
    rw [List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hnd
    have hC : card_le_of_derivative_lower_bound ({q | col q = col p} : Finset (Fin (D + 2))) = exists_eventual_affine_exponent s * gen p * exists_eventual_affine_exponent t := by
      unfold card_le_of_derivative_lower_bound
      rw [hst]
      simp [exists_eventual_affine_exponent, List.prod_append, mul_assoc]
    have to_homogeneous_elimination_data : ∀ y, generator_parity p (exists_real_invertible_intertwiner ε' y (card_le_of_derivative_lower_bound ({q | col q = col p} : Finset (Fin (D + 2))))) =
        if paired_branch_step ε' y (exists_eventual_affine_exponent s) = u then Multiplicative.ofAdd 1 else 1 := by
      intro y
      rw [hC, intertwiner_cocycle_1 hW, intertwiner_cocycle_1 hW, map_mul, map_mul, projection_intertwiner_eq_one hW ε' hnd.1.1,
        projection_intertwiner_eq_one hW ε' hnd.1.2, one_mul, mul_one, ((hW D V ε' _).2.2.2.1 p).2, ← hu]
      by_cases h : paired_branch_step ε' y (exists_eventual_affine_exponent s) = u
      · simp [h, Sym2.diag, projection_generator]
      · simp [h, Sym2.diag]
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, paired_branch_step ε' w₀ (exists_eventual_affine_exponent s) = u :=
      ⟨paired_branch_step ε' u (exists_eventual_affine_exponent s)⁻¹, by rw [← paired_branch_step_mul_1 hW, inv_mul_cancel, paired_branch_step_one hW]⟩
    obtain ⟨K, hK, h_arg_2697⟩ := szp_100 w₀
    have h_loc_6184 : paired_branch_step ε w₀ (card_le_of_derivative_lower_bound {i | col (j i) = col p} ^ K) = w₀ := by
      rw [← intertwiner_branch_eq hW, h_arg_2697, paired_branch_step_one hW]
    classical
    have h_loc_15107 : ∃ n, 0 < n ∧ paired_branch_step ε' w₀ (card_le_of_derivative_lower_bound ({q | col q = col p} : Finset (Fin (D + 2))) ^ n) = w₀ :=
      ⟨K, hK, by rw [h_loc_13220, map_pow, h_loc_18195, h_loc_6184]⟩
    have hodd : ∀ n, 0 < n → n ≤ Nat.find h_loc_15107 →
        generator_parity p (exists_real_invertible_intertwiner ε' w₀ (card_le_of_derivative_lower_bound ({q | col q = col p} : Finset (Fin (D + 2))) ^ n)) =
          Multiplicative.ofAdd 1 := by
      intro n hn hle
      induction n with
      | zero => omega
      | succ n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · rw [pow_one, to_homogeneous_elimination_data]
          simp [hw₀]
        · have eva_108 : paired_branch_step ε' (paired_branch_step ε' w₀ (card_le_of_derivative_lower_bound ({q | col q = col p} : Finset (Fin (D + 2))) ^ n)) (exists_eventual_affine_exponent s) ≠ u :=
            fun heq => Nat.find_min h_loc_15107 (show n < Nat.find h_loc_15107 by omega)
              ⟨hpos, (paired_branch_perm hW ε' (exists_eventual_affine_exponent s)).injective (heq.trans hw₀.symm)⟩
          rw [pow_succ, intertwiner_cocycle_1 hW, map_mul, ih hpos (by omega), to_homogeneous_elimination_data]
          simp [eva_108]
    obtain ⟨hℓ, h_loc_20164⟩ := Nat.find_spec h_loc_15107
    obtain ⟨M, hM⟩ := intertwiner_pow_eq hW ε' _ _ h_loc_3813 w₀ (Nat.find h_loc_15107)
    have hE : exists_real_invertible_intertwiner ε w₀ (card_le_of_derivative_lower_bound {i | col (j i) = col p} ^ Nat.find h_loc_15107) =
        exists_real_invertible_intertwiner ε w₀ (card_le_of_derivative_lower_bound Finset.univ ^ M) := by
      rw [← h_loc_18195, ← map_pow, ← h_loc_11417, hM, h_loc_11417, map_zpow, h_loc_10981]
    have h_loc_4519 : paired_branch_step ε w₀ (card_le_of_derivative_lower_bound {i | col (j i) = col p} ^ Nat.find h_loc_15107) = w₀ := by
      rw [← h_loc_18195, ← map_pow, ← h_loc_13220, h_loc_20164]
    have hdU : paired_branch_step ε w₀ (card_le_of_derivative_lower_bound Finset.univ ^ M) = w₀ := by
      rw [← intertwiner_branch_eq hW, ← hE, intertwiner_branch_eq hW, h_loc_4519]
    have h_loc_7959 : exists_real_invertible_intertwiner ε w₀ (card_le_of_derivative_lower_bound Finset.univ ^ (M * K)) = 1 := by
      calc exists_real_invertible_intertwiner ε w₀ (card_le_of_derivative_lower_bound Finset.univ ^ (M * K)) = exists_real_invertible_intertwiner ε w₀ ((card_le_of_derivative_lower_bound Finset.univ ^ M) ^ K) := by
            rw [zpow_mul, zpow_natCast]
        _ = exists_real_invertible_intertwiner ε w₀ (card_le_of_derivative_lower_bound {i | col (j i) = col p} ^ Nat.find h_loc_15107) ^ K := by
            rw [intertwiner_pow hW ε _ w₀ hdU, hE]
        _ = exists_real_invertible_intertwiner ε w₀ ((card_le_of_derivative_lower_bound {i | col (j i) = col p} ^ K) ^ Nat.find h_loc_15107) := by
            rw [← intertwiner_pow hW ε _ w₀ h_loc_4519, ← pow_mul, ← pow_mul, mul_comm]
        _ = 1 := by rw [intertwiner_pow hW ε _ w₀ h_loc_6184, h_arg_2697, one_pow]
    have first_period_eq : M = 0 := by
      by_contra first_period_eq
      exact not_closed_of_not_closed hW ⟨fun i => (ring_hom_ext_of_surjective_mod.1 i).2, hcyc⟩ hnc w₀
        (closed_univ_of_pow hW ε w₀ (mul_ne_zero first_period_eq (by exact_mod_cast hK.ne')) h_loc_7959)
    have h1 := hodd _ hℓ le_rfl
    rw [hM, first_period_eq, zpow_zero, intertwiner_one_2 hW, map_one] at h1
    exact absurd h1 (by decide)

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
