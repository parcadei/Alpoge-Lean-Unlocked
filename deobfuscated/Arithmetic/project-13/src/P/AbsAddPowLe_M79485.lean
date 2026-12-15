import P.PolynomialHeightCondition_M25800
import P.LogResidueNormLe_M20621

noncomputable section
namespace w_arith.RelativeForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.exists_symplectic_action_with_shift.cartier_image_condition
open translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open AbcStatement_1 (ht)
open w_arith.V.is_adapted_family (specialize witt_homogeneous_certificate TwistedHolomorphicRepresentation IndependentTriple pol_104 CompatiblePolynomialPresentation)
open Fintype (card)

open w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1.polynomial_specialization_condition_4 w_arith.V.is_adapted_family.analytic_image_condition_3 in
theorem factorization_condition_holds : factorization_condition := by
  intro scale denominator γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e k' K B B' N den cof num δ C H r ρ ρ' hpres
    h_arg_14684 h_arg_14424 h_le_2714 h_arg_723 hquot hB' hBB' h_loc_1330 hkk' h_loc_10020 h_loc_20302 h_arg_665 h_arg_4465 h_lt_505 h_le_5827 h_le_462 h_arg_1885
  classical
  have house := w_arith.V.is_adapted_family.number_field_polynomial_bound_holds_6
  intro F _ _ J c t ϑ a b h_le_3117 hI hc h_loc_16547 theta_pos_1 hD scaled_root_bound hβ hfin hinf horder
  have hs1 : 1 ≤ number_field_bound B' F := ((scale F).2 B').1
  have hfE : logarithmic_field_height F ≤ number_field_bound B' F := by
    rw [← (scale F).1]; exact ((scale F).2 1).2.2 _ hB'
  have hsB : number_field_bound B F ≤ number_field_bound B' F := ((scale F).2 B).2.2 _ hBB'
  have h_loc_16021 : 0 < J := by
    by_contra h
    have : ρ * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_lt_505.le (not_lt.mp h)
    linarith only [this, h_le_3117, hs1]
  have h_loc_7538 : ρ * J ≤ J := mul_le_of_le_one_left h_loc_16021.le h_le_5827
  have hJ1 : 1 ≤ J := by linarith only [h_loc_7538, h_le_3117, hs1]
  have h_le_4063 : logarithmic_field_height F ≤ ρ * J := hfE.trans h_le_3117
  have h_le_7271 : logarithmic_field_height F ≤ J := h_le_4063.trans h_loc_7538
  have has_matrix_derivative_at_ratio : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have inj := IsFractionRing.injective (𝓞 F) F
  have matrix_comparison_of_local_data : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have h_loc_19848 : (card γ : ℝ) + 2 ≤ k' := by exact_mod_cast h_arg_665
  have h_loc_19003 : (N : ℝ) ≤ k' := by exact_mod_cast h_loc_10020
  have h_loc_8969 : ρ ≤ ρ' := by
    have : (0 : ℝ) ≤ (card γ + 1) * ρ := by positivity
    nlinarith only [h_le_462, this]
  have h_loc_21883 : 1 / (k' : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ matrix_comparison_of_local_data two_pos]
    nlinarith only [h_arg_4465]
  obtain ⟨hz, h_le_8096⟩ := hquot F J c t ϑ hJ1 (fun g => (hc g).trans h_loc_7538) h_loc_16547 theta_pos_1
  have h_ne_zero_376 : ∀ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D ≠ 0 ∧
      ht (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) ≤ H * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, h_le_8096 f⟩
  obtain ⟨com_124, derivation_expansion_with_integral_remainder, h_arg_13335, h_arg_12161, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, matrix_condition_of_principal_part, h_loc_1803, h_arg_13513, field_condition_of_dehomogenization_1⟩ := denominator F (σ ⊕ ν) Finset.univ t
  have hSc : ∑ g ∈ Finset.univ, ht (c g) ≤ card γ * (ρ * J) :=
    calc ∑ g ∈ Finset.univ, ht (c g) ≤ ∑ _g : γ, ρ * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card (σ ⊕ ν) * (C * J) :=
    calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : σ ⊕ ν, C * J := Finset.sum_le_sum fun l _ => h_loc_16547 l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_loc_13642 : ∑ g ∈ Finset.univ, ht (c g) + 2 * logarithmic_field_height F ≤ ρ' * J := by
    have := mul_le_mul_of_nonneg_right h_le_462 h_loc_16021.le
    nlinarith only [hSc, h_le_4063, this]
  have h_le_4959 : ∑ g ∈ Finset.univ, ht (c g) + 2 * logarithmic_field_height F ≤ k' * J := by
    have h1 := mul_le_mul_of_nonneg_right h_loc_19848 h_loc_16021.le
    have h2 : (card γ : ℝ) * (ρ * J) ≤ card γ * J :=
      mul_le_mul_of_nonneg_left h_loc_7538 (Nat.cast_nonneg _)
    nlinarith only [hSc, h_le_7271, h1, h2]
  have h_loc_9423 : ∑ l ∈ Finset.univ, ht (t l) + 2 * logarithmic_field_height F ≤ k' * J := by
    have := mul_le_mul_of_nonneg_right h_loc_20302 h_loc_16021.le
    nlinarith only [hSt, h_le_7271, this]
  obtain ⟨nn, ww, analytic_jet_coordinates, gg, U, M, μ, h_arg_11546, h_arg_10419, h_loc_16518, hyg, h_lt_461, h_arg_14643, h_loc_10578, h_le_3004, first_period_eq, h_loc_13404, h_loc_12434, hS0, local_valuation_transfer_of_variable_family,
      hnorm⟩ :=
    h_le_2714 F J (fun f i => eval_polynomial_mv_polynomial c t ϑ (𝒜.z f i) / eval_nested_mv_polynomial c t 𝒜.D)
      (fun f => eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) a b h_le_7271 hz h_ne_zero_376 hfin hinf
  obtain ⟨pair_eq_code_of_equality, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have h_loc_18220 : ∀ x : 𝓞 F, 0 ≤ lie_hom_of_commutator x := fun x => ((house F).2 x 0).2.2.2.1
  have h_loc_5653 : 0 ≤ h_arg_11546 := (h_loc_18220 _).trans (h_loc_16518 pair_eq_code_of_equality true).2.1
  let x : IndependentTriple (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim mt matrix_condition_of_principal_part)
    (Sum.elim (fun q => if q.2 = 2 then analytic_jet_coordinates q.1 else if q.2 = 3 then gg q.1
        else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : pol_104 ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let adjoint_conjugate_bracket_coordinates : IndependentTriple (σ ⊕ ν) φ ⊕ pol_104 ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim com_124 derivation_expansion_with_integral_remainder
  let τ : IndependentTriple (σ ⊕ ν) φ ⊕ pol_104 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (k' : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then h_arg_10419 / J else if q.2 = 3 then (k' : ℝ) else h_arg_11546 / J)
        (fun j => if j = 0 then (k' : ℝ) else lie_hom_of_commutator M / J)))
    (fun o => o.elim (k' : ℝ) fun _ => h_arg_11546 / J)
  have hxd : ∀ f s, x (IndependentTriple.exists_denominator_of_polynomial_relation f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = analytic_jet_coordinates f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (field_condition_of_dehomogenization_1 l (Finset.mem_univ _)).1) scaled_root_bound
  dsimp only at hP
  obtain ⟨h_arg_3665, -, h_arg_4236⟩ := hP
  have h_loc_8291 := fun j s => triple_coordinate_term_eq_sum (n * k) (fun v => algebraMap (𝓞 F) F (x v))
    (eval_nested_mv_polynomial c t 𝒜.D) (fun f => eval_polynomial_mv_polynomial c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ^ (n * k) /
        (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) =
      ∑ f, (analytic_jet_coordinates f : F) * nn f true ^ (n * k) / (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have root_relations : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (IndependentTriple.exists_denominator_of_polynomial_relation f false)) ^ (n * k) /
        (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have height_bound_prod : ∏ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have eva_108 : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (eval_nested_mv_polynomial (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h_arg_3665.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (eva_108 h_arg_13335)
    · exact isUnit_iff_ne_zero.mpr (eva_108 h_loc_1803)
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (eva_108 (h_loc_16518 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (eva_108 h_loc_10578)
      · exact isUnit_iff_ne_zero.mpr (eva_108 first_period_eq)
    · rw [h_loc_8291, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero height_bound_prod hS0)
  have hden : algebraMap (𝓞 F) F (eval_nested_mv_polynomial c' x den) =
      eval_nested_mv_polynomial (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    algebra_map_eval_nested_mv_polynomial _ _ _
  have hrel := (h_arg_4236 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change eval_nested_mv_polynomial c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (eval_polynomial_mv_polynomial c t ϑ (𝒜.z f i) / eval_nested_mv_polynomial c t 𝒜.D) := ((h_loc_16518 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_loc_8291, h_loc_8291, hS, root_relations]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f)) * local_valuation_transfer_of_variable_family⟩
  have h_loc_581 : (N : ℝ) * J ≤ k' * J := mul_le_mul_of_nonneg_right h_loc_19003 h_loc_16021.le
  have exists_ad_nilpotent_eigenvector_of_row_pairings : IntegralCoordinateHeightBounds den num k' B ρ' J c' adjoint_conjugate_bracket_coordinates τ com_124 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hsB.trans (h_le_3117.trans (mul_le_mul_of_nonneg_right h_loc_8969 h_loc_16021.le))
    · intro o
      cases o with
      | none => exact h_arg_12161.trans h_loc_13642
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans h_loc_13642
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none => exact ⟨h_arg_13513.trans h_loc_9423, le_rfl⟩
        | some l => exact ⟨(field_condition_of_dehomogenization_1 l (Finset.mem_univ _)).2.trans h_loc_9423, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change lie_hom_of_commutator (nn f false) ≤ h_arg_11546 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact (h_loc_16518 f false).2.1
          · change h_arg_11546 / J ≤ k'
            rw [div_le_iff₀ h_loc_16021]; exact h_lt_461.trans h_loc_581
        · refine ⟨?_, ?_⟩
          · change lie_hom_of_commutator (nn f true) ≤ h_arg_11546 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact (h_loc_16518 f true).2.1
          · change h_arg_11546 / J ≤ k'
            rw [div_le_iff₀ h_loc_16021]; exact h_lt_461.trans h_loc_581
        · refine ⟨?_, ?_⟩
          · change lie_hom_of_commutator (analytic_jet_coordinates f) ≤ h_arg_10419 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact (hyg f).1
          · change h_arg_10419 / J ≤ k'
            rw [div_le_iff₀ h_loc_16021]; exact h_arg_14643.trans h_loc_581
        · refine ⟨?_, le_rfl⟩
          change lie_hom_of_commutator (gg f) ≤ k' * J
          exact (hyg f).2.trans h_loc_581
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change lie_hom_of_commutator U ≤ k' * J
          exact h_le_3004.trans h_loc_581
        · refine ⟨?_, ?_⟩
          · change lie_hom_of_commutator M ≤ lie_hom_of_commutator M / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']
          · change lie_hom_of_commutator M / J ≤ k'
            rw [div_le_iff₀ h_loc_16021]
            exact (h_loc_13404.trans (mul_le_mul_of_nonneg_left h_le_7271 (Nat.cast_nonneg N))).trans h_loc_581
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change lie_hom_of_commutator μ ≤ k' * J
          exact h_loc_12434.trans h_loc_581
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change lie_hom_of_commutator (ww f s i) ≤ h_arg_11546 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact ((h_loc_16518 f s).2.2 i).2
          · change h_arg_11546 / J ≤ k'
            rw [div_le_iff₀ h_loc_16021]; exact h_lt_461.trans h_loc_581
    · intro h0
      have h_loc_23187 : eval_nested_mv_polynomial c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h_loc_23187, map_zero])
    · intro l
      change eval_nested_mv_polynomial c' x den * w' l = eval_nested_mv_polynomial c' x (num l)
      apply inj
      rw [map_mul, hden, algebra_map_eval_nested_mv_polynomial]
      exact hrel l
    · exact ⟨h_arg_13335, (log_residue_norm_le com_124).trans (h_arg_12161.trans h_le_4959)⟩
  have h_le_8437 : 0 ≤ lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J) := by
    have := h_loc_18220 M
    have := (h_loc_18220 _).trans (hyg pair_eq_code_of_equality).1
    positivity
  have h_loc_14545 : (lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J) + 1 / k') * J ≤
      log_residue_norm (adjoint_conjugate_bracket_coordinates (.inl (.inr (.inr 0)))) := by
    change _ ≤ log_residue_norm U
    have expand : (lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J) + 1 / k') * J =
        lie_hom_of_commutator M + (h_arg_10419 + ((n * k : ℕ) : ℝ) * h_arg_11546) + 1 / k' * J := by
      field_simp
      ring
    rw [expand]
    have finite_criterion_of_specialization : δ * J ≤
        place_selection_height (fun f => eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) a b / finrank ℚ F := by
      rw [le_div_iff₀ has_matrix_derivative_at_ratio]; linarith only [horder]
    have h_a : (N : ℝ) * logarithmic_field_height F ≤ N * (ρ * J) :=
      mul_le_mul_of_nonneg_left h_le_4063 (Nat.cast_nonneg N)
    have h_c : 4 * (N : ℝ) * ρ * J ≤ δ * J := mul_le_mul_of_nonneg_right h_arg_1885 h_loc_16021.le
    have h_e : 1 / (k' : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_loc_21883 h_loc_16021.le
    nlinarith only [hnorm, finite_criterion_of_specialization, h_loc_13404, h_a, h_c, h_e]
  have extended_function_family : ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_ring p), k' < p → IsUnit (s com_124) →
      witt_homogeneous_certificate p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) IndependentTriple.exists_torsion_scalar_translate
        (.inr (.inr 0)) τ (lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J)) e k' := by
    intro p _ s hp hsN
    have hu : s com_124 * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_exists_135 := clear_common_denominator hI com_124 derivation_expansion_with_integral_remainder (fun g => (hyc g (Finset.mem_univ _)).1) s _ hu
    have himp := h_arg_14684 p (by omega) _ h_exists_135
    have h_loc_17032 : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (derivation_expansion_with_integral_remainder g)) := fun g => by
      change s (derivation_expansion_with_integral_remainder g) = s com_124 * (↑hsN.unit⁻¹ * s (derivation_expansion_with_integral_remainder g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ≤ h_arg_11546 / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ h_arg_10419 / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ h_arg_11546 / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact h_arg_14424 ⟨pair_eq_code_of_equality⟩ p (s ∘ c') _ h_loc_17032 himp τ (h_arg_11546 / J) (h_arg_10419 / J) (div_nonneg h_loc_5653 h_loc_16021.le) hτ k' h_loc_1330
  have complex_function_pairing := h_arg_723 F J _ c' adjoint_conjugate_bracket_coordinates τ com_124 exists_ad_nilpotent_eigenvector_of_row_pairings h_le_8437 h_loc_14545 extended_function_family
  exact normalized_integral_coordinates house _ mt h_loc_1803 (fun l => matrix_condition_of_principal_part (.inl l)) (fun l => t (.inl l)) rfl
    (fun l => rfl) (fun l => (field_condition_of_dehomogenization_1 (.inl l) (Finset.mem_univ _)).1) complex_function_pairing

end w_arith.RelativeForm_1

end

namespace w_arith.RelativeForm_1
open w_arith.V.CoprimeSumHypotheses

section valuation_extension_condition_2
variable {M x y i j : ℕ}

private theorem abs_add_pow_le (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem pow_finrank_mul_le_place_prod (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

private theorem pow_le_pow_mul_2 (hx : x ≤ M ^ i) (j : ℕ) : x ^ j ≤ M ^ (i * j) :=
  (pow_mul M i j).symm ▸ Nat.pow_le_pow_left hx j

end valuation_extension_condition_2

section FiltrationBreakpoints
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem lem_100 (hG : is_monotone_majorant a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have h_loc_18083 : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans h_loc_18083)
    _ ≤ G b := hG.2 b

private theorem le_iterate_succ_of_le_pow (hG : is_monotone_majorant a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact lem_100 hG hE hx

private theorem iterate_upper_bound_mono (hG : is_monotone_majorant a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => le_iterate_succ_of_le_pow hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem majorant_le_iterate_succ_1 (hG : is_monotone_majorant a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem auxiliary_power_bounds {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem succ_le_iterate_bound {x i : ℕ} (hx : x ≤ G^[i] s) : x + 1 ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem le_iterate_sum_pow_one {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem small_le_iterate_square {x i : ℕ} (hx : x ≤ 4) : x ≤ (a + G^[i] s + 2) ^ 2 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 2
  norm_num at this
  omega

private theorem eight_le_shifted_iterate_cube {i : ℕ} : 8 ≤ (a + G^[i] s + 2) ^ 3 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 3
  norm_num at this
  exact this

end FiltrationBreakpoints

theorem polynomial_height_condition_holds_5 : polynomial_height_condition_64 := by
  intro a G G' hS s n k c N hn hk hc hN
  have hG : is_monotone_majorant a G := hS.1
  have mono := iterate_upper_bound_mono (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have matrix_comparison_of_local_data : k ≤ G^[0] s := hk
  have h_le_5219 : s + a ≤ G^[1] s :=
    le_iterate_succ_of_le_pow hG 0 (by norm_num) (abs_add_pow_le (by omega) (auxiliary_power_bounds hs0) (le_iterate_sum_pow_one le_rfl))
  have h_le_1476 : s + n * k ≤ G^[1] s :=
    le_iterate_succ_of_le_pow hG 0 (by norm_num) (abs_add_pow_le (by omega) (auxiliary_power_bounds hs0)
      (pow_finrank_mul_le_place_prod (le_iterate_sum_pow_one hn) (auxiliary_power_bounds matrix_comparison_of_local_data)))
  have h_le_2844 : G (s + a) ≤ G^[2] s := majorant_le_iterate_succ_1 hG h_le_5219
  have h_le_1867 : G (s + n * k) ≤ G^[2] s := majorant_le_iterate_succ_1 hG h_le_1476
  have h_le_6427 : s + a ≤ G^[2] s := h_le_5219.trans (mono (by norm_num))
  have valuation_condition_of_analytic_hypotheses : k ≤ G^[2] s := matrix_comparison_of_local_data.trans (mono (by norm_num))
  have differential_field_condition_11 : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := auxiliary_power_bounds (a := a) h_le_6427
  have h_loc_12086 := succ_le_iterate_bound (a := a) h_le_6427
  have coordinate_field_condition_reindex := auxiliary_power_bounds (a := a) h_le_2844
  have ta := pow_finrank_mul_le_place_prod coordinate_field_condition_reindex (pow_le_pow_mul_2 h_loc_12086 2)
  have scaled_matrix_product_expansion := abs_add_pow_le differential_field_condition_11 (abs_add_pow_le differential_field_condition_11 p1 ta) (pow_finrank_mul_le_place_prod pS h_loc_12086)
  have cartan_sum_bracket_generators := abs_add_pow_le differential_field_condition_11 (pow_finrank_mul_le_place_prod h_loc_12086 scaled_matrix_product_expansion) ta
  have hq3 : V.EffectiveForm_1.FiniteIndexData.polynomial_specialization_condition_4.polynomial_complexity_bound_3 G (s + a) + (s + a) + n * k ≤ G^[3] s :=
    le_iterate_succ_of_le_pow hG 2 (by norm_num) (abs_add_pow_le differential_field_condition_11 (abs_add_pow_le differential_field_condition_11 cartan_sum_bracket_generators pS)
      (pow_finrank_mul_le_place_prod (le_iterate_sum_pow_one hn) (auxiliary_power_bounds valuation_condition_of_analytic_hypotheses)))
  have h_le_5295 : G (s + n * k) + (s + a) ≤ G^[3] s :=
    le_iterate_succ_of_le_pow hG 2 (by norm_num) (abs_add_pow_le differential_field_condition_11 (auxiliary_power_bounds h_le_1867) pS)
  have polynomial_relations : N ≤ G^[4] s := hN.trans (majorant_le_iterate_succ_1 hG hq3)
  have h_le_4458 : G (G (s + n * k) + (s + a)) ≤ G^[4] s := majorant_le_iterate_succ_1 hG h_le_5295
  have h_le_176 : s + a ≤ G^[4] s := h_le_5219.trans (mono (by norm_num))
  have h_le_4000 : G (s + n * k) ≤ G^[4] s := h_le_1867.trans (mono (by norm_num))
  have h_le_1065 : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have hlo_110 : c ≤ G^[4] s := hc.trans (hs0.trans (mono (by norm_num)))
  have coordinate_norm_bound_1 : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have h_loc_23472 := succ_le_iterate_bound (a := a) h_le_176
  have height_degree_bound_3 := auxiliary_power_bounds (a := a) polynomial_relations
  have h_loc_12322 : G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) +
      8 * (s + a + 1) ^ 2 ≤ G^[5] s :=
    le_iterate_succ_of_le_pow hG 4 (by norm_num) (abs_add_pow_le coordinate_norm_bound_1 (abs_add_pow_le coordinate_norm_bound_1 (abs_add_pow_le coordinate_norm_bound_1
      (abs_add_pow_le coordinate_norm_bound_1 (auxiliary_power_bounds h_le_4458) height_degree_bound_3) (pow_le_pow_mul_2 h_loc_23472 4)) (auxiliary_power_bounds h_le_4000))
      (pow_finrank_mul_le_place_prod eight_le_shifted_iterate_cube (pow_le_pow_mul_2 h_loc_23472 2)))
  have h_le_5209 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[5] s :=
    le_iterate_succ_of_le_pow hG 4 (by norm_num) (abs_add_pow_le coordinate_norm_bound_1 (abs_add_pow_le coordinate_norm_bound_1 (abs_add_pow_le coordinate_norm_bound_1 (auxiliary_power_bounds hlo_110)
      (small_le_iterate_square (by norm_num))) (pow_finrank_mul_le_place_prod (abs_add_pow_le coordinate_norm_bound_1
        (pow_finrank_mul_le_place_prod (small_le_iterate_square (by norm_num)) height_degree_bound_3) r1) (auxiliary_power_bounds h_le_1065))) r1)
  have h_loc_20498 := majorant_le_iterate_succ_1 hG h_loc_12322
  have h_le_4966 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[6] s := h_le_5209.trans (mono (by norm_num))
  have h7 := le_iterate_succ_of_le_pow hG 6 (by norm_num) (abs_add_pow_le (by omega) (auxiliary_power_bounds h_loc_20498) (auxiliary_power_bounds h_le_4966))
  exact (h7.trans (mono (by norm_num : 7 ≤ 9))).trans (hS.2 s)

end w_arith.RelativeForm_1
