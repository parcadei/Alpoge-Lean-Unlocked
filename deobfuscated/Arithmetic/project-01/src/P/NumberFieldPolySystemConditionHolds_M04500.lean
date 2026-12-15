module
public import P.HeightMulLe_M26584

@[expose] public section

noncomputable section
namespace w_arith.V.is_adapted_family
open MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition Height
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

open analytic_image_condition_3 in
theorem number_field_poly_system_condition_holds : number_field_poly_system_condition := by
  intro exists_bihomogeneous_coordinates bounded_representation_of_valuation_tests merge presentation_relation input denominator h_arg_8081
  intro γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d hW hn h_arg_10366 h_loc_17562 δ hδ C0
  classical
  obtain ⟨den, cof, num, hpres⟩ := presentation_relation γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e hW
  obtain ⟨k', hk'⟩ := input γ σ ν ζ φ 𝒜 n k e den cof num hn hW hpres
  choose h_loc_4988 h_loc_18191 h_loc_7099 using fun f i => height_eval_le_1 (𝒜.z f i)
  choose h_loc_833 h_arg_14780 h_loc_15456 using fun f => height_eval_le_1 (𝒜.β f)
  obtain ⟨AnalyticDomainData, h_arg_2498, hAD⟩ := nested_polynomial_height_bound 𝒜.D
  have h_le_3007 : 0 ≤ ∑ f, ∑ i, h_loc_4988 f i := Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun i _ => h_loc_18191 f i
  have h_le_3104 : 0 ≤ ∑ f, h_loc_833 f := Finset.sum_nonneg fun f _ => h_arg_14780 f
  obtain ⟨FiniteReductionBounds, h_loc_13822⟩ : ∃ FiniteReductionBounds : ℝ, FiniteReductionBounds = (∑ f, ∑ i, h_loc_4988 f i + ∑ f, h_loc_833 f + AnalyticDomainData) * (|C0| + 2) := ⟨_, rfl⟩
  obtain ⟨NormalizedWeightCoordinates, h_loc_4948⟩ := merge ζ φ d (n * k) FiniteReductionBounds
  obtain ⟨km, global_bound_of_local_estimates_1⟩ : ∃ km : ℕ, km = max k' (max (k + 1) (max NormalizedWeightCoordinates (max ⌈2 * d * Fintype.card (σ ⊕ ν) * |C0|⌉₊
      (max (d * Fintype.card γ) ⌈2 / δ⌉₊)))) := ⟨_, rfl⟩
  have hkk' : k' ≤ km := by omega
  have h_le_515 : k + 1 ≤ km := by omega
  have h_lt_412 : 0 < km := by omega
  have h_loc_21313 : (NormalizedWeightCoordinates : ℝ) ≤ km := by exact_mod_cast (show NormalizedWeightCoordinates ≤ km by omega)
  have det_ne_zero_1 : 2 * d * Fintype.card (σ ⊕ ν) * |C0| ≤ (km : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 * d * Fintype.card (σ ⊕ ν) * |C0|⌉₊ ≤ km by omega))
  have h_loc_24560 : (d : ℝ) * Fintype.card γ ≤ km := by exact_mod_cast (show d * Fintype.card γ ≤ km by omega)
  have h_le_3415 : 2 / δ ≤ (km : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 / δ⌉₊ ≤ km by omega))
  have h_loc_21150 : (0 : ℝ) < km := by exact_mod_cast h_lt_412
  have h_loc_21883 : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ h_loc_21150 two_pos]
    have := (div_le_iff₀ hδ).mp h_le_3415
    linarith
  intro r hr
  obtain ⟨h_arg_8200, h_le_5234, h_arg_723⟩ := bounded_representation_of_valuation_tests (Option γ) (IndependentTriple (σ ⊕ ν) φ) (pol_104 ζ φ) (Option σ) den num
    IndependentTriple.exists_torsion_scalar_translate (.inr (.inr 0)) n km d e hn h_lt_412 r hr
  obtain ⟨family_projection_1, h_lt_505⟩ : ∃ family_projection_1 : ℝ,
      family_projection_1 = min 1 (min (h_arg_8200 / (2 * d * Fintype.card γ + 1)) (δ / (2 * (d + 1) * NormalizedWeightCoordinates + 1))) := ⟨_, rfl⟩
  have h_lt_546 : 0 < family_projection_1 := by rw [h_lt_505]; positivity
  have h_le_7990 : family_projection_1 ≤ 1 := by rw [h_lt_505]; exact min_le_left _ _
  have h_le_193 : family_projection_1 ≤ h_arg_8200 / (2 * d * Fintype.card γ + 1) := by
    rw [h_lt_505]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h_le_3403 : family_projection_1 ≤ δ / (2 * (d + 1) * NormalizedWeightCoordinates + 1) := by
    rw [h_lt_505]; exact (min_le_right _ _).trans (min_le_right _ _)
  have h_le_418 : 2 * d * Fintype.card γ * family_projection_1 ≤ h_arg_8200 := by
    have := (le_div_iff₀ (by positivity)).mp h_le_193
    linear_combination this + h_lt_546.le
  have h_loc_320 : ((d : ℝ) + 1) * NormalizedWeightCoordinates * family_projection_1 ≤ δ / 2 := by
    have := (le_div_iff₀ (by positivity)).mp h_le_3403
    linear_combination this / 2 + h_lt_546.le / 2
  refine ⟨family_projection_1, h_lt_546, ?_⟩
  intro F _ _ hd J c t ϑ a b hdisc hI hc h_loc_16547 theta_pos_1 hD scaled_root_bound hβ hfin hinf horder
  have h_le_2929 : number_field_log_bound F ≤ family_projection_1 * J := hdisc
  have h_le_1291 : 1 ≤ number_field_log_bound F := (exists_bihomogeneous_coordinates F).1
  have h_loc_16021 : 0 < J := by
    by_contra h
    have : family_projection_1 * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_lt_546.le (not_lt.mp h)
    linarith
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left h_loc_16021.le h_le_7990
    linarith
  have h_le_323 : number_field_log_bound F ≤ J := h_le_2929.trans (mul_le_of_le_one_left h_loc_16021.le h_le_7990)
  have h_loc_18220 : ∀ x : 𝓞 F, 0 ≤ lie_hom_of_commutator x := fun x => ((exists_bihomogeneous_coordinates F).2 x 0).2.2.2.1
  have h_loc_12947 : ∀ m : ℤ, lie_hom_of_commutator (m : 𝓞 F) = derivation_finset_prod m := fun m => ((exists_bihomogeneous_coordinates F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (|C0| + 1) * J := ⟨_, rfl⟩
  have h_lt_325 : 0 ≤ L := by rw [hL]; positivity
  have coefficient_norm_4 : L + 1 ≤ (|C0| + 2) * J := by rw [hL]; linear_combination hJ1
  have extension_size_le : ∀ g, ht (c g) ≤ L := fun g => (hc g).trans (by
    rw [hL]; exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C0]) h_loc_16021.le)
  have h_le_3681 : C0 * J ≤ |C0| * J := mul_le_mul_of_nonneg_right (le_abs_self C0) h_loc_16021.le
  have intermediate_field_matrix_2 : |C0| * J ≤ L := by rw [hL]; linear_combination h_loc_16021.le
  have h_le_2284 : ∀ l, ht (t l) ≤ L := fun l => ((h_loc_16547 l).trans h_le_3681).trans intermediate_field_matrix_2
  have h_le_6918 : ht ϑ ≤ L := (theta_pos_1.trans h_le_3681).trans intermediate_field_matrix_2
  have h_loc_17854 := hAD F c t L h_lt_325 extension_size_le h_le_2284
  have h_loc_15676 : ∀ A : ℝ, 0 ≤ A → A ≤ ∑ f, ∑ i, h_loc_4988 f i + ∑ f, h_loc_833 f → (A + AnalyticDomainData) * (L + 1) ≤ FiniteReductionBounds * J := by
    intro A h_ne_zero_861 hA
    rw [h_loc_13822]
    calc (A + AnalyticDomainData) * (L + 1) ≤ (∑ f, ∑ i, h_loc_4988 f i + ∑ f, h_loc_833 f + AnalyticDomainData) * ((|C0| + 2) * J) :=
          mul_le_mul (by linarith) coefficient_norm_4 (by linarith) (by positivity)
      _ = _ := by ring
  have hz : ∀ f i, ht (eval_polynomial_mv_polynomial c t ϑ (𝒜.z f i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ FiniteReductionBounds * J := by
    intro f i
    have h1 := h_loc_7099 f i F c t ϑ L h_lt_325 extension_size_le h_le_2284 h_le_6918
    have h2 := height_div_le_2 (eval_polynomial_mv_polynomial c t ϑ (𝒜.z f i)) (eval_nested_mv_polynomial c t 𝒜.D)
    have h3 : h_loc_4988 f i ≤ ∑ f, ∑ i, h_loc_4988 f i :=
      (Finset.single_le_sum (fun i _ => h_loc_18191 f i) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun f => ∑ i, h_loc_4988 f i) (fun f _ => Finset.sum_nonneg fun i _ => h_loc_18191 f i)
          (Finset.mem_univ f))
    have h4 := h_loc_15676 (h_loc_4988 f i) (h_loc_18191 f i) (by linarith)
    linear_combination h2 + h1 + h_loc_17854 + h4
  have h_ne_zero_376 : ∀ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D ≠ 0 ∧
      ht (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) ≤ FiniteReductionBounds * J := by
    intro f
    refine ⟨div_ne_zero (hβ f) hD, ?_⟩
    have h1 := h_loc_15456 f F c t ϑ L h_lt_325 extension_size_le h_le_2284 h_le_6918
    have h2 := height_div_le_2 (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f)) (eval_nested_mv_polynomial c t 𝒜.D)
    have h3 : h_loc_833 f ≤ ∑ f, h_loc_833 f := Finset.single_le_sum (fun f _ => h_arg_14780 f) (Finset.mem_univ f)
    have h4 := h_loc_15676 (h_loc_833 f) (h_arg_14780 f) (by linarith)
    linear_combination h2 + h1 + h_loc_17854 + h4
  obtain ⟨UnitRatioConditions, derivation_expansion_with_integral_remainder, h_arg_13163, h_arg_5703, hyc⟩ := denominator F γ c
  obtain ⟨GeometricallyPrimeLinearPresentation, matrix_condition_of_principal_part, h_arg_11125, h_arg_3687, field_condition_of_dehomogenization_1⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (family_projection_1 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, family_projection_1 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * (|C0| * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, |C0| * J := Finset.sum_le_sum fun l _ => (h_loc_16547 l).trans h_le_3681
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_le_3247 : Real.log UnitRatioConditions ≤ d * (Fintype.card γ * (family_projection_1 * J)) := by
    rw [← hdR]; exact h_arg_5703.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have h_le_3845 : ∀ g, lie_hom_of_commutator (derivation_expansion_with_integral_remainder g) ≤ 2 * d * (Fintype.card γ * (family_projection_1 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have h_le_6854 : Real.log GeometricallyPrimeLinearPresentation ≤ d * (Fintype.card (σ ⊕ ν) * (|C0| * J)) := by
    rw [← hdR]; exact h_arg_3687.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have h_le_5724 : ∀ l, lie_hom_of_commutator (matrix_condition_of_principal_part l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * (|C0| * J)) := fun l => by
    rw [← hdR]; exact (field_condition_of_dehomogenization_1 l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have h_loc_6633 : lie_hom_of_commutator (UnitRatioConditions : 𝓞 F) = Real.log UnitRatioConditions := by
    rw [← log_int_cast_nat UnitRatioConditions h_arg_13163, ← h_loc_12947]; norm_cast
  have h_loc_21725 : lie_hom_of_commutator (GeometricallyPrimeLinearPresentation : 𝓞 F) = Real.log GeometricallyPrimeLinearPresentation := by
    rw [← log_int_cast_nat GeometricallyPrimeLinearPresentation h_arg_11125, ← h_loc_12947]; norm_cast
  have h_le_6394 : 2 * d * (Fintype.card (σ ⊕ ν) * (|C0| * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right det_ne_zero_1 h_loc_16021.le
    linarith
  obtain ⟨nn, ww, analytic_jet_coordinates, gg, U, M, μ, h_arg_11546, h_arg_10419, h_loc_16518, hyg, h_lt_461, h_arg_14643, h_loc_10578, h_le_3004, first_period_eq, h_loc_13404, h_loc_12434, hS0, local_valuation_transfer_of_variable_family, hnorm⟩ :=
    h_loc_4948 F hd J (fun f i => eval_polynomial_mv_polynomial c t ϑ (𝒜.z f i) / eval_nested_mv_polynomial c t 𝒜.D)
      (fun f => eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) a b h_le_323 hz h_ne_zero_376 hfin hinf
  obtain ⟨pair_eq_code_of_equality, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have h_loc_5653 : 0 ≤ h_arg_11546 := (h_loc_18220 _).trans (h_loc_16518 pair_eq_code_of_equality true).2.1
  have h_le_7619 : 0 ≤ h_arg_10419 := (h_loc_18220 _).trans (hyg pair_eq_code_of_equality).1
  let x : IndependentTriple (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (GeometricallyPrimeLinearPresentation : 𝓞 F) matrix_condition_of_principal_part)
    (Sum.elim (fun q => if q.2 = 2 then analytic_jet_coordinates q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : pol_104 ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let adjoint_conjugate_bracket_coordinates : IndependentTriple (σ ⊕ ν) φ ⊕ pol_104 ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (UnitRatioConditions : 𝓞 F) derivation_expansion_with_integral_remainder
  let τ : IndependentTriple (σ ⊕ ν) φ ⊕ pol_104 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then h_arg_10419 / J else if q.2 = 3 then (km : ℝ) else h_arg_11546 / J)
        (fun j => if j = 0 then (km : ℝ) else lie_hom_of_commutator M / J)))
    (fun o => o.elim (km : ℝ) fun _ => h_arg_11546 / J)
  have hxd : ∀ f s, x (IndependentTriple.exists_denominator_of_polynomial_relation f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = analytic_jet_coordinates f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      show algebraMap (𝓞 F) F (derivation_expansion_with_integral_remainder g) = algebraMap (𝓞 F) F (UnitRatioConditions : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      show algebraMap (𝓞 F) F (matrix_condition_of_principal_part l) = algebraMap (𝓞 F) F (GeometricallyPrimeLinearPresentation : 𝓞 F) * t l
      rw [map_natCast]; exact (field_condition_of_dehomogenization_1 l).1) scaled_root_bound
  dsimp only at hP
  obtain ⟨h_arg_3665, -, h_arg_4236⟩ := hP
  have h_loc_8291 := fun j s => triple_coordinate_term_eq_sum (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (eval_nested_mv_polynomial c t 𝒜.D)
    (fun f => eval_polynomial_mv_polynomial c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) * algebraMap (𝓞 F) F (x (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ^ (n * k)
      / (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) =
      ∑ f, (analytic_jet_coordinates f : F) * nn f true ^ (n * k) / (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have root_relations : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) * algebraMap (𝓞 F) F (x (IndependentTriple.exists_denominator_of_polynomial_relation f false)) ^ (n * k)
      / (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have height_bound_prod : ∏ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have eva_108 : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (eval_nested_mv_polynomial (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h_arg_3665.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (eva_108 (Nat.cast_ne_zero.mpr h_arg_13163.ne'))
    · exact isUnit_iff_ne_zero.mpr (eva_108 (Nat.cast_ne_zero.mpr h_arg_11125.ne'))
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
      eval_nested_mv_polynomial (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den := algebra_map_eval_nested_mv_polynomial _ _ _
  have hrel := (h_arg_4236 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      show eval_nested_mv_polynomial c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (eval_polynomial_mv_polynomial c t ϑ (𝒜.z f i) / eval_nested_mv_polynomial c t 𝒜.D) := ((h_loc_16518 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_loc_8291, h_loc_8291, hS, root_relations]
      show algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f)) * local_valuation_transfer_of_variable_family⟩
  have h_loc_581 : (NormalizedWeightCoordinates : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right h_loc_21313 h_loc_16021.le
  have h_loc_7048 : 2 * ((d : ℝ) * (Fintype.card γ * (family_projection_1 * J))) ≤ h_arg_8200 * J := by
    have := mul_le_mul_of_nonneg_right h_le_418 h_loc_16021.le
    linear_combination this
  have h_le_5131 : 0 ≤ (d : ℝ) * (Fintype.card γ * (family_projection_1 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * (|C0| * J)) := by positivity
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ArithmeticCoordinateBounds den num km h_arg_8200 J c' adjoint_conjugate_bracket_coordinates τ (UnitRatioConditions : ℤ) := by
    refine ⟨h_le_2929.trans (mul_le_mul_of_nonneg_right ?_ h_loc_16021.le), ?_, ?_, ?_, ?_, ?_⟩
    · have : family_projection_1 ≤ h_arg_8200 := h_le_193.trans (div_le_self h_le_5234.le (by linarith [show (0 : ℝ) ≤ 2 * d * Fintype.card γ by positivity]))
      exact this
    · intro o
      cases o with
      | none =>
        show lie_hom_of_commutator (UnitRatioConditions : 𝓞 F) ≤ h_arg_8200 * J
        rw [h_loc_6633]
        linear_combination h_le_3247 + h_le_5131 + h_loc_7048
      | some g =>
        show lie_hom_of_commutator (derivation_expansion_with_integral_remainder g) ≤ h_arg_8200 * J
        linear_combination h_le_3845 g + h_loc_7048
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show lie_hom_of_commutator (GeometricallyPrimeLinearPresentation : 𝓞 F) ≤ km * J
          rw [h_loc_21725]
          linear_combination h_le_6854 + hpost + h_le_6394
        | some l =>
          exact ⟨(h_le_5724 l).trans h_le_6394, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · show lie_hom_of_commutator (nn f false) ≤ h_arg_11546 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact (h_loc_16518 f false).2.1
          · show h_arg_11546 / J ≤ km
            rw [div_le_iff₀ h_loc_16021]; exact h_lt_461.trans h_loc_581
        · refine ⟨?_, ?_⟩
          · show lie_hom_of_commutator (nn f true) ≤ h_arg_11546 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact (h_loc_16518 f true).2.1
          · show h_arg_11546 / J ≤ km
            rw [div_le_iff₀ h_loc_16021]; exact h_lt_461.trans h_loc_581
        · refine ⟨?_, ?_⟩
          · show lie_hom_of_commutator (analytic_jet_coordinates f) ≤ h_arg_10419 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact (hyg f).1
          · show h_arg_10419 / J ≤ km
            rw [div_le_iff₀ h_loc_16021]; exact h_arg_14643.trans h_loc_581
        · refine ⟨?_, le_rfl⟩
          show lie_hom_of_commutator (gg f) ≤ km * J
          exact (hyg f).2.trans h_loc_581
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          show lie_hom_of_commutator U ≤ km * J
          exact h_le_3004.trans h_loc_581
        · refine ⟨?_, ?_⟩
          · show lie_hom_of_commutator M ≤ lie_hom_of_commutator M / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']
          · show lie_hom_of_commutator M / J ≤ km
            rw [div_le_iff₀ h_loc_16021]
            exact (h_loc_13404.trans (mul_le_mul_of_nonneg_left h_le_323 (Nat.cast_nonneg NormalizedWeightCoordinates))).trans h_loc_581
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show lie_hom_of_commutator μ ≤ km * J
          exact h_loc_12434.trans h_loc_581
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · show lie_hom_of_commutator (ww f s i) ≤ h_arg_11546 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact ((h_loc_16518 f s).2.2 i).2
          · show h_arg_11546 / J ≤ km
            rw [div_le_iff₀ h_loc_16021]; exact h_lt_461.trans h_loc_581
    · intro h0
      have h_loc_23187 : eval_nested_mv_polynomial c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h_loc_23187, map_zero])
    · intro l
      show eval_nested_mv_polynomial c' x den * w' l = eval_nested_mv_polynomial c' x (num l)
      apply inj
      rw [map_mul, hden, algebra_map_eval_nested_mv_polynomial]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr h_arg_13163.ne', ?_⟩
      rw [log_int_cast_nat UnitRatioConditions h_arg_13163]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h_loc_16021.le h_le_7990)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right h_loc_24560 h_loc_16021.le
      linear_combination h_le_3247 + h1 + h2
  have h_le_8437 : 0 ≤ lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J) := by
    have := h_loc_18220 M
    positivity
  have h_loc_14545 : ((d : ℝ) * (lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J)) + 1 / km) * J ≤
      derivation_finset_prod (Algebra.norm ℤ (adjoint_conjugate_bracket_coordinates (.inl (.inr (.inr 0))))) := by
    show _ ≤ derivation_finset_prod (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J)) + 1 / km) * J =
        d * lie_hom_of_commutator M + d * (h_arg_10419 + ((n * k : ℕ) : ℝ) * h_arg_11546) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * lie_hom_of_commutator M ≤ d * (NormalizedWeightCoordinates * number_field_log_bound F) := mul_le_mul_of_nonneg_left h_loc_13404 (Nat.cast_nonneg d)
    have h_loc_24678 : ((d : ℝ) + 1) * NormalizedWeightCoordinates * number_field_log_bound F ≤ ((d : ℝ) + 1) * NormalizedWeightCoordinates * (family_projection_1 * J) :=
      mul_le_mul_of_nonneg_left h_le_2929 (by positivity)
    have h_c : ((d : ℝ) + 1) * NormalizedWeightCoordinates * family_projection_1 * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_loc_320 h_loc_16021.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_loc_21883 h_loc_16021.le
    linear_combination hnorm + horder + h_a + h_loc_24678 + h_c + h_e
  have extended_function_family : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (UnitRatioConditions : ℤ) → ∀ s : 𝓞 F →+* WittVector p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p),
      witt_homogeneous_certificate p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) IndependentTriple.exists_torsion_scalar_translate (.inr (.inr 0)) τ
        (lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J)) e km := by
    intro p _ hp h_loc_6042 s
    have h_loc_10833 : ¬ p ∣ UnitRatioConditions := fun h => h_loc_6042 (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (UnitRatioConditions : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (UnitRatioConditions : WittVector p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)).coeff 0 =
          WittVector.constantCoeff (UnitRatioConditions : WittVector p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => h_loc_10833 ((CharP.cast_eq_zero_iff (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) p UnitRatioConditions).mp h0)
    have hu : s (UnitRatioConditions : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_exists_135 := specialization_of_cleared_denominators hI UnitRatioConditions derivation_expansion_with_integral_remainder (fun g => (hyc g).1) s _ hu
    obtain ⟨m, Q, A, R, h, log_height_linear_family, h_le_6853, h_arg_12484, hQ⟩ := h_loc_17562 p (by omega) _ h_exists_135
    have h_loc_17032 : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (derivation_expansion_with_integral_remainder g)) := fun g => by
      show s (derivation_expansion_with_integral_remainder g) = s (UnitRatioConditions : 𝓞 F) * (↑hsN.unit⁻¹ * s (derivation_expansion_with_integral_remainder g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ≤ h_arg_11546 / J ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ h_arg_10419 / J ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ h_arg_11546 / J := fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ h_loc_17032 m Q A R h log_height_linear_family h_le_6853 h_arg_12484 hQ τ (h_arg_11546 / J) (h_arg_10419 / J) (div_nonneg h_loc_5653 h_loc_16021.le) hτ km hkk'
  have complex_function_pairing := h_arg_723 F hd J _ c' adjoint_conjugate_bracket_coordinates τ (UnitRatioConditions : ℤ) exists_ad_nilpotent_eigenvector_of_row_pairings h_le_8437 h_loc_14545 extended_function_family
  exact normalized_integral_coordinates exists_bihomogeneous_coordinates _ (GeometricallyPrimeLinearPresentation : 𝓞 F) (Nat.cast_ne_zero.mpr h_arg_11125.ne') (fun l => matrix_condition_of_principal_part (.inl l))
    (fun l => t (.inl l)) rfl (fun l => rfl) (fun l => by rw [map_natCast]; exact (field_condition_of_dehomogenization_1 (.inl l)).1) complex_function_pairing

end w_arith.V.is_adapted_family
