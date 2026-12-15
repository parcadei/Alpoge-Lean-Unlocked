module

public import P.InjectiveFiberMapEstimate_M13121

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

section Change
variable {σ Pl h_arg_11590 : Type} (e : endpoint_order_condition Pl h_arg_11590 σ)

theorem lifted_modulus_apply (a : ℕ) (q : σ → ℕ) (π : Pl) : e.skew_adjoint_of_hermitian_contraction a q (e.up π) = a * q (e.up π) := by
  simp [endpoint_order_condition.skew_adjoint_of_hermitian_contraction, endpoint_order_condition.up]

theorem contraction_lower_endpoint (a : ℕ) (q : σ → ℕ) (π : Pl) : e.skew_adjoint_of_hermitian_contraction a q (e.lo π) = q (e.lo π) / a := by
  simp [endpoint_order_condition.skew_adjoint_of_hermitian_contraction, endpoint_order_condition.lo]

theorem substitution_right (a : ℕ) (q : σ → ℕ) (i : h_arg_11590) : e.skew_adjoint_of_hermitian_contraction a q (e (Sum.inr i)) = q (e (Sum.inr i)) := by
  simp [endpoint_order_condition.skew_adjoint_of_hermitian_contraction]

theorem ex_up_eq_int_cast {q : σ → ℕ} (a : ℕ) (w : ℤ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl) :
    e.ex a w X' (e.up π) = ((e.box_place_weight a w X' π : ℤ) : ZMod (q (e.up π))) := by
  simp [endpoint_order_condition.ex, endpoint_order_condition.up]

theorem extension_apply_lower {q : σ → ℕ} (a : ℕ) (w : ℤ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl) :
    e.ex a w X' (e.lo π) = ((e.box_place_index a X' π : ℕ) : ZMod (q (e.lo π))) := by
  simp [endpoint_order_condition.ex, endpoint_order_condition.lo]

theorem extend_right_coordinate {q : σ → ℕ} (a : ℕ) (w : ℤ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a q)) (i : h_arg_11590) :
    e.ex a w X' (e (Sum.inr i)) = ((X' (e (Sum.inr i))).val : ZMod (q (e (Sum.inr i)))) := by
  simp [endpoint_order_condition.ex]

end Change

section h_arg_13906
variable {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_arg_11590]
  (e : endpoint_order_condition Pl h_arg_11590 σ)

theorem box_place_index_lt {q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : e.AuxiliarySizeBounds a q) (X' : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl) :
    e.box_place_index a X' π < q (e.lo π) := by
  obtain ⟨harnack_imaginary_part, height_ratio_le⟩ := ha
  obtain ⟨m, hm⟩ := height_ratio_le π
  have h1 := (ZMod.val_lt (X' (e.lo π))).trans_eq (contraction_lower_endpoint e a q π)
  rw [hm, Nat.mul_div_cancel_left _ (by omega)] at h1
  have h2 : (X' (e.up π)).val % a < a := Nat.mod_lt _ (by omega)
  unfold endpoint_order_condition.box_place_index
  rw [hm]
  nlinarith

theorem coordinate_extension_injective_1 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : e.AuxiliarySizeBounds a q)
    (wi : ℤ) : Function.Injective (e.ex (q := q) a wi) := by
  intro X' X'' h
  have hlo : ∀ π, e.box_place_index a X' π = e.box_place_index a X'' π := by
    intro π
    have h1 := congrFun h (e.lo π)
    rw [extension_apply_lower, extension_apply_lower] at h1
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt (box_place_index_lt e ha X' π), ZMod.val_natCast_of_lt (box_place_index_lt e ha X'' π)] at h2
  have harnack_imaginary_part : 0 < a := ha.1
  have hsplit : ∀ π, (X' (e.lo π)).val = (X'' (e.lo π)).val ∧
      (X' (e.up π)).val % a = (X'' (e.up π)).val % a := by
    intro π
    have h1 := hlo π
    unfold endpoint_order_condition.box_place_index at h1
    have r1 : (X' (e.up π)).val % a < a := Nat.mod_lt _ harnack_imaginary_part
    have r2 : (X'' (e.up π)).val % a < a := Nat.mod_lt _ harnack_imaginary_part
    have d1 := congrArg (· / a) h1
    have m1 := congrArg (· % a) h1
    rw [Nat.mul_add_div harnack_imaginary_part, Nat.mul_add_div harnack_imaginary_part, Nat.div_eq_of_lt r1, Nat.div_eq_of_lt r2] at d1
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_mod, Nat.mod_mod] at m1
    exact ⟨by simpa using d1, m1⟩
  have com_102 : ∀ α, (X' α).val = (X'' α).val := by
    intro α
    obtain ⟨s, rfl⟩ := e.surjective α
    rcases s with ⟨π, i⟩ | i
    · fin_cases i
      ·
        have hu : e (Sum.inl (π, 0)) = e.up π := rfl
        have h1 := congrFun h (e.up π)
        rw [ex_up_eq_int_cast, ex_up_eq_int_cast] at h1
        have h2 := (ZMod.intCast_eq_intCast_iff' _ _ _).mp h1
        have hlt : ∀ X : Box (e.skew_adjoint_of_hermitian_contraction a q), (X (e.up π)).val / a < q (e.up π) := by
          intro X
          have := (ZMod.val_lt (X (e.up π))).trans_eq (lifted_modulus_apply e a q π)
          exact Nat.div_lt_of_lt_mul this
        have hq : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        unfold endpoint_order_condition.box_place_weight at h2
        rw [(hsplit π).1, hlo π] at h2
        have h3 : (((X' (e.up π)).val / a : ℕ) : ℤ) = (((X'' (e.up π)).val / a : ℕ) : ℤ) := by
          rw [sub_sub, sub_sub] at h2
          have h5 := (show Int.ModEq _ _ _ from h2).add_right (((X'' (e.lo π)).val : ℤ) + wi * ((e.box_place_index a X'' π : ℕ) : ℤ))
          rw [sub_add_cancel, sub_add_cancel] at h5
          unfold Int.ModEq at h5
          have l1 := hlt X'
          have exists_square_decomposition_of_quartic := hlt X''
          rwa [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast l1),
            Int.emod_eq_of_lt (by positivity) (by exact_mod_cast exists_square_decomposition_of_quartic)] at h5
        have h4 : (X' (e.up π)).val / a = (X'' (e.up π)).val / a := by exact_mod_cast h3
        show (X' (e.up π)).val = (X'' (e.up π)).val
        rw [← Nat.div_add_mod (X' (e.up π)).val a, ← Nat.div_add_mod (X'' (e.up π)).val a, h4, (hsplit π).2]
      · exact (hsplit π).1
    · have h1 := congrFun h (e (Sum.inr i))
      rw [extend_right_coordinate, extend_right_coordinate] at h1
      have h2 := congrArg ZMod.val h1
      have l1 := (ZMod.val_lt (X' (e (Sum.inr i)))).trans_eq (substitution_right e a q i)
      have exists_square_decomposition_of_quartic := (ZMod.val_lt (X'' (e (Sum.inr i)))).trans_eq (substitution_right e a q i)
      rwa [ZMod.val_natCast_of_lt l1, ZMod.val_natCast_of_lt exists_square_decomposition_of_quartic] at h2
  funext α
  exact ZMod.val_injective _ (com_102 α)

end h_arg_13906

section h_arg_7560
variable {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_arg_11590]
  (e : endpoint_order_condition Pl h_arg_11590 σ)

theorem prod_auxiliary_moduli_eq_prod {q : σ → ℕ} {a : ℕ} (ha : e.AuxiliarySizeBounds a q) : ∏ α, e.skew_adjoint_of_hermitian_contraction a q α = ∏ α, q α := by
  rw [← e.prod_comp (e.skew_adjoint_of_hermitian_contraction a q), ← e.prod_comp q]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun π _ => ?_
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    have h0 : e (Sum.inl (π, 0)) = e.up π := rfl
    have h1 : e (Sum.inl (π, 1)) = e.lo π := rfl
    rw [h0, h1, lifted_modulus_apply, contraction_lower_endpoint]
    obtain ⟨m, hm⟩ := ha.2 π
    rw [hm, Nat.mul_div_cancel_left _ (by have := ha.1; omega)]
    ring
  · exact Finset.prod_congr rfl fun i _ => substitution_right e a q i

theorem extension_bijective {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : e.AuxiliarySizeBounds a q)
    (wi : ℤ) : Function.Bijective (e.ex (q := q) a wi) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨coordinate_extension_injective_1 e ha wi, ?_⟩
  simp only [Fintype.card_pi, ZMod.card]
  exact prod_auxiliary_moduli_eq_prod e ha

end h_arg_7560

section h_arg_1254
variable {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_arg_11590]
  (e : endpoint_order_condition Pl h_arg_11590 σ)

theorem lifted_coordinate_update {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') (π : Pl) :
    single_variable_substitution e i c b (e.up π) = if (0 : Fin 2) = i then b (e.up π) + ((c π : ℤ) : ZMod (Q' (e.up π))) else b (e.up π) := by
  simp [single_variable_substitution, endpoint_order_condition.up]

theorem residue_update_at_lower_index {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') (π : Pl) :
    single_variable_substitution e i c b (e.lo π) = if (1 : Fin 2) = i then b (e.lo π) + ((c π : ℤ) : ZMod (Q' (e.lo π))) else b (e.lo π) := by
  simp [single_variable_substitution, endpoint_order_condition.lo]

theorem substitution_inr {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') (j : h_arg_11590) :
    single_variable_substitution e i c b (e (Sum.inr j)) = b (e (Sum.inr j)) := by
  simp [single_variable_substitution]

theorem substitution_add {Q' : σ → ℕ} (i : Fin 2) (c c' : Pl → ℤ) (b : Box Q') :
    single_variable_substitution e i c' (single_variable_substitution e i c b) = single_variable_substitution e i (c + c') b := by
  funext α
  obtain ⟨s, rfl⟩ := e.surjective α
  rcases s with ⟨π, j⟩ | j
  · simp only [single_variable_substitution, Equiv.symm_apply_apply]
    split_ifs <;> simp [add_assoc]
  · simp [single_variable_substitution]

theorem substitution_zero {Q' : σ → ℕ} (i : Fin 2) (b : Box Q') : single_variable_substitution e i 0 b = b := by
  funext α
  obtain ⟨s, rfl⟩ := e.surjective α
  rcases s with ⟨π, j⟩ | j
  · simp only [single_variable_substitution, Equiv.symm_apply_apply]
    split_ifs <;> simp
  · simp [single_variable_substitution]

theorem single_variable_substitution_injective {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) : Function.Injective (single_variable_substitution e (Q' := Q') i c) := by
  intro b b' h
  have := congrArg (single_variable_substitution e i (-c)) h
  rwa [substitution_add, substitution_add, add_neg_cancel, substitution_zero, substitution_zero] at this

theorem evaluate_single_substitution {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : 0 < a)
    (hq : ∀ π, q (e.up π) ≤ Q (e.up π)) (b : Box (e.skew_adjoint_of_hermitian_contraction a Q)) (c : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl) :
    box_place_difference e a (single_variable_substitution e 1 (box_place_coordinate e a b c) (combine_residue_families_1 b c)) c π = box_place_coordinate e a b c π := by
  unfold box_place_difference box_place_coordinate
  rw [lifted_coordinate_update]
  simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, if_false]
  unfold combine_residue_families_1
  have hN : e.skew_adjoint_of_hermitian_contraction a Q (e.up π) = a * Q (e.up π) := lifted_modulus_apply e a Q π
  have hc : (c (e.up π)).val < e.skew_adjoint_of_hermitian_contraction a Q (e.up π) := by
    have := (ZMod.val_lt (c (e.up π))).trans_eq (lifted_modulus_apply e a q π)
    rw [hN]
    exact lt_of_lt_of_le this (Nat.mul_le_mul_left _ (hq π))
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hc]
  have hdvd : (a : ℤ) ∣ (e.skew_adjoint_of_hermitian_contraction a Q (e.up π) : ℤ) := by rw [hN]; exact_mod_cast Dvd.intro _ rfl
  have key : ((((((b (e.up π)).val + (c (e.up π)).val) % e.skew_adjoint_of_hermitian_contraction a Q (e.up π) : ℕ) : ℤ) -
      ((c (e.up π)).val : ℤ)) % (a : ℤ)) = (((b (e.up π)).val % a : ℕ) : ℤ) := by
    rw [Int.natCast_mod, Int.sub_emod, Int.emod_emod_of_dvd _ hdvd, ← Int.sub_emod]
    push_cast
    ring_nf
  rw [key, ← Nat.cast_add, ← Int.natCast_div]

end h_arg_1254

section h_arg_11295
variable {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_arg_11590]
  (e : endpoint_order_condition Pl h_arg_11590 σ)

theorem substitution_neg_inverse {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : 0 < a)
    (hq : ∀ π, q (e.up π) ≤ Q (e.up π)) (b : Box (e.skew_adjoint_of_hermitian_contraction a Q)) (c : Box (e.skew_adjoint_of_hermitian_contraction a q)) :
    single_variable_substitution e 1 (fun π => -box_place_difference e a (single_variable_substitution e 1 (box_place_coordinate e a b c) (combine_residue_families_1 b c)) c π)
      (single_variable_substitution e 1 (box_place_coordinate e a b c) (combine_residue_families_1 b c)) = combine_residue_families_1 b c := by
  have h : (fun π => -box_place_difference e a (single_variable_substitution e 1 (box_place_coordinate e a b c) (combine_residue_families_1 b c)) c π) = -box_place_coordinate e a b c := by
    funext π
    rw [evaluate_single_substitution e ha hq]
    rfl
  rw [h, substitution_add, add_neg_cancel, substitution_zero]

theorem combine_residue_coordinates_bijective {Q q : σ → ℕ} [∀ α, NeZero (Q α)] (c : Box q) :
    Function.Bijective fun b : Box Q => combine_residue_families_1 b c := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun b b' h => ?_, rfl⟩
  funext α
  have := congrFun h α
  simpa [combine_residue_families_1] using this

theorem substitution_combine_residue {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (c : Box (e.skew_adjoint_of_hermitian_contraction a q)) :
    Function.Bijective fun b : Box (e.skew_adjoint_of_hermitian_contraction a Q) => single_variable_substitution e 1 (box_place_coordinate e a b c) (combine_residue_families_1 b c) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun b b' h => ?_, rfl⟩
  dsimp only at h
  have height_linear_forms_le : ∀ π, b (e.up π) = b' (e.up π) := by
    intro π
    have := congrFun h (e.up π)
    rw [lifted_coordinate_update, lifted_coordinate_update] at this
    simpa [combine_residue_families_1] using this
  have hκ : box_place_coordinate e a b c = box_place_coordinate e a b' c := by
    funext π
    simp [box_place_coordinate, height_linear_forms_le π]
  rw [hκ] at h
  exact (combine_residue_coordinates_bijective c).1 (single_variable_substitution_injective e 1 _ h)

theorem transform_box_add {Q q : σ → ℕ} {a : ℕ} (b : Box (e.skew_adjoint_of_hermitian_contraction a Q)) (c : Box (e.skew_adjoint_of_hermitian_contraction a q)) :
    e.transform_box (single_variable_substitution e 1 (box_place_coordinate e a b c) (combine_residue_families_1 b c)) = combine_residue_families_1 (e.transform_box b) (e.transform_box c) := by
  funext α
  obtain ⟨s, rfl⟩ := e.surjective α
  rcases s with ⟨π, j⟩ | j
  · fin_cases j
    · have hn : ¬ e.residue_index_condition_1 (e.up π) := by
        rintro ⟨π', h'⟩
        have := e.injective h'
        simp at this
      show e.transform_box (single_variable_substitution e 1 (box_place_coordinate e a b c) (combine_residue_families_1 b c)) (e.up π) =
        combine_residue_families_1 (e.transform_box b) (e.transform_box c) (e.up π)
      simp only [endpoint_order_condition.transform_box, hn, if_false, lifted_coordinate_update, combine_residue_families_1]
      simp
    · have hl : e.residue_index_condition_1 (e.lo π) := ⟨π, rfl⟩
      show e.transform_box (single_variable_substitution e 1 (box_place_coordinate e a b c) (combine_residue_families_1 b c)) (e.lo π) =
        combine_residue_families_1 (e.transform_box b) (e.transform_box c) (e.lo π)
      simp [endpoint_order_condition.transform_box, hl, combine_residue_families_1]
  · have hn : ¬ e.residue_index_condition_1 (e (Sum.inr j)) := by
      rintro ⟨π', h'⟩
      have := e.injective h'
      simp at this
    simp [endpoint_order_condition.transform_box, hn, substitution_inr, combine_residue_families_1]

theorem restrict_degree_combine_residues {Q q : σ → ℕ} (b : Box Q) (c : Box q) :
    e.restrict_series_degree (combine_residue_families_1 b c) = combine_residue_families_1 (e.restrict_series_degree b) (e.restrict_series_degree c) := by
  funext α
  by_cases h : e.residue_index_condition_1 α <;> simp [endpoint_order_condition.restrict_series_degree, h, combine_residue_families_1]

end h_arg_11295

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies
