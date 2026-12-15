module
public import P.ExistsInvariantLeftIdentity_M93393

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.exists_symplectic_action_with_shift.Core

namespace NumberFieldIntegrality

theorem mem_binary_padic_weight_filtration_of_le {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ}
    {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω γ) (h : γ ≤ γ') : Q ∈ weight_filtration_1 p dep K ω γ' :=
  fun _ ha => le_trans (hQ ha) h

theorem integral_criterion_of_unit_scaling {σ : Type} {κ κ' m : ℕ} {J : ℝ} {t : σ → ℚ} (h : Bou_100 κ m J t) (hκ : κ ≤ κ') :
    Bou_100 κ' m J t := by
  obtain ⟨H, hH, ⟨exists_weighted_homogeneous_monic_relation, co_mul_vec_eq_map_of_real_mul_vec⟩, exi_115⟩ := h
  exact ⟨H, hH, ⟨exists_weighted_homogeneous_monic_relation.trans hκ, co_mul_vec_eq_map_of_real_mul_vec⟩, exi_115⟩

theorem normalized_residue_map_reindex {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (e : ι → ι') (x : ι' → S) :
    (normalized_residue_map c x).comp (rename (Sum.map id e) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ ι') ℤ).toRingHom =
      normalized_residue_map c (fun i => x (e i)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [normalized_residue_map]
  · rintro (g | i) <;> simp [normalized_residue_map]

theorem map_rename_sum_variables {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (e : ι → ι') (x : ι' → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    residue_weighted_subobject c x Θ (a.map (rename (Sum.map id e) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ ι') ℤ).toRingHom) =
      residue_weighted_subobject c (fun i => x (e i)) Θ a := by
  rw [residue_weighted_subobject, Polynomial.eval₂_map, normalized_residue_map_reindex, residue_weighted_subobject]

theorem weighted_residue_rename {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (e : ι → ι') (x : ι' → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (a.map (rename (Sum.map id e) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ ι') ℤ).toRingHom).map
      (normalized_residue_map c x) = a.map (normalized_residue_map c fun i => x (e i)) := by
  rw [Polynomial.map_map, normalized_residue_map_reindex]

theorem residue_weighted_zero {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S) : residue_weighted_subobject c x Θ 0 = 0 := by
  simp [residue_weighted_subobject]

theorem normalized_residue_map_cast {γ ι L : Type} [Field L] [CharZero L] (c : γ → ℤ) (t : ι → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : normalized_residue_map c (fun i => ((t i : ℚ) : L)) P = ((normalized_residue_map c t P : ℚ) : L) := by
  have h : (Rat.castHom L).comp (normalized_residue_map c t) = normalized_residue_map c (fun i => ((t i : ℚ) : L)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [normalized_residue_map]
    · rintro (g | i) <;> simp [normalized_residue_map]
  exact (RingHom.congr_fun h P).symm

theorem zpow_eq_nat_pow_div {L : Type} [Field L] {u : L} (hu : u ≠ 0) (z : ℤ) :
    u ^ z = u ^ z.toNat / u ^ (-z).toNat := by
  conv_lhs => rw [← Int.toNat_sub_toNat_neg z]
  rw [zpow_sub₀ hu, zpow_natCast, zpow_natCast]

theorem padic_val_nonneg_of_denominator_unit {q : ℕ} [Fact q.Prime] {v z : ℤ} {x : ℚ} (wed_100 : v ≠ 0)
    (hq : ¬ (q : ℤ) ∣ v) (hz : (z : ℚ) = v * x) : 0 ≤ padicValRat q x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h_loc_8439 : z ≠ 0 := by
    rintro rfl
    simp [wed_100, hx] at hz
  have hx' : x = z / v := by
    rw [hz]
    field_simp
  rw [hx', padicValRat.div (by exact_mod_cast h_loc_8439) (by exact_mod_cast wed_100), padicValRat.of_int,
    padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hq]
  simp

theorem sum_log_prime_divisors_le_2 (hM : number_field_integrality_condition_38) {v : ℤ} (wed_100 : v ≠ 0) {Ps : Finset Nat.Primes}
    (hPs : ∀ q : Nat.Primes, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) : ∑ q ∈ Ps, Real.log (q : ℕ) ≤ derivation_finset_prod v := by
  obtain ⟨Ps', -, h_loc_14481, hsum, -, -⟩ := hM Unit v (fun _ => ()) (fun _ => 0) wed_100 (fun _ _ => Nat.zero_le _)
  have hP : Ps' = Ps := Finset.ext fun q => (h_loc_14481 q).trans (hPs q).symm
  rw [← hP, ← hsum]
  refine Finset.sum_le_sum fun q hq => ?_
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  have h1 : 1 ≤ padicValInt q v :=
    one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr wed_100) (Int.natCast_dvd.mp ((h_loc_14481 q).mp hq))
  have exh_100 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  calc Real.log (q : ℕ) = 1 * Real.log (q : ℕ) := (one_mul _).symm
    _ ≤ (padicValInt q v : ℝ) * Real.log (q : ℕ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h1) exh_100

theorem polynomial_trace_realization_transfer {γ Φ B : Type} {s A l c W D₀ : ℕ} {𝓜 : ProjectiveImageCriterion γ s Φ B} {𝒜 : integral_parameter_family γ Φ B s A}
    (h : projective_image_bound_1 𝓜 l c W D₀ 𝒜) {cp : γ → ℤ} (hH : 𝓜.PolynomialTraceRealization cp) : 𝒜.PolynomialTraceRealization cp := by
  obtain ⟨-, hW, hnone, hsome, exi_115⟩ := h
  intro S _ x Θ hD h_ne_zero_699
  obtain ⟨hD', -⟩ := exi_115 cp S x Θ
  have hdl := (hD'.mp hD).1
  rw [hW, map_rename_sum_variables] at h_ne_zero_699
  obtain ⟨has_deriv_at_radial_eval, hinv, -⟩ := hH S (fun i => x (.inl i)) Θ
    (fun f => ↑hdl.unit⁻¹ * residue_weighted_subobject cp (fun i => x (.inl i)) Θ (𝓜.el f)) hdl h_ne_zero_699
    (fun f => by rw [← mul_assoc, hdl.mul_val_inv, one_mul])
  refine ⟨?_, ?_⟩
  · rw [hW, Polynomial.derivative_map, map_rename_sum_variables]
    exact has_deriv_at_radial_eval
  · rintro f (_ | i)
    · rw [(hnone f).1, (hnone f).2, residue_weighted_zero]
      simp [residue_weighted_subobject]
    · rw [(hsome f i).1, (hsome f i).2, map_rename_sum_variables, map_rename_sum_variables]
      exact (hinv _).2

theorem projective_image_specialization {γ Φ B : Type} {s A l c W D₀ : ℕ} {𝓜 : ProjectiveImageCriterion γ s Φ B} {𝒜 : integral_parameter_family γ Φ B s A}
    (h : projective_image_bound_1 𝓜 l c W D₀ 𝒜) (cp : γ → ℤ) (t : Fin s → ℚ) (a : FramedExponentData B s A × Bool → ℚ)
    {L : Type} [Field L] [NumberField L] (ϑ : L) (hdl : normalized_residue_map cp (fun i => ((t i : ℚ) : L)) 𝓜.dl ≠ 0)
    (ha : ∀ n, a n ≠ 0) (f : FramedExponentData B s A) :
    (∀ P : L → Prop, ((∀ y, P ((a (f, true) : L) * 𝓜.val cp t ϑ y)) ∧ P (a (f, true) : L) ∧
        P (a (f, false) : L) ∧ ∀ i, P ((a (f, false) : L) ^ (f.witt_root_ceiling_bounds i + f.exi_112) * 𝓜.val cp t ϑ (𝓜.inv (𝓜.fr f.1 i))) ∧
          P (𝓜.val cp t ϑ (𝓜.fr f.1 i) * (a (f, false) : L) ^ (-f.witt_root_ceiling_bounds i))) →
      (∀ i, P (𝒜.integer_constraint_entry cp (Sum.elim t a) ϑ f i)) ∧ ∀ i, P (𝒜.mixed_monomial_coordinate cp (Sum.elim t a) ϑ f i)) ∧
    𝒜.bilinear_map_mem_of_compatible cp (Sum.elim t a) ϑ f =
      𝓜.val cp t ϑ (𝓜.normalized_coordinate_ratio f.1) ^ l / ((a (f, true) : L) ^ D₀ * (a (f, false) : L) ^ f.framed_exponent_bound_1 l c W) ∧
    𝒜.definable_exists_coordinates cp (Sum.elim t a) ϑ f none = 0 ∧
    ∀ i, 𝒜.definable_exists_coordinates cp (Sum.elim t a) ϑ f (some i) = normalized_residue_map cp (fun i => ((t i : ℚ) : L)) 𝓜.dl * 𝓜.val cp t ϑ (𝓜.fr f.1 i) := by
  obtain ⟨-, -, hnone, hsome, exi_115⟩ := h
  obtain ⟨hD, hf⟩ := exi_115 cp L (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate (Sum.elim t a) L) ϑ
  obtain ⟨h1, h2, h3, h4, h5, abv_100⟩ := hf f
  have hu : ((a (f, false) : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.mpr (ha _)
  have hϖ : ((a (f, true) : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.mpr (ha _)
  have hD0 : normalized_residue_map cp (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate (Sum.elim t a) L) 𝒜.D ≠ 0 :=
    (hD.mpr ⟨isUnit_iff_ne_zero.mpr hdl, fun n => isUnit_iff_ne_zero.mpr (Rat.cast_ne_zero.mpr (ha n))⟩).ne_zero
  simp only [NaturalScalarFamilyCondition.field_range_le_of_ratios_generate, Sum.elim_inl, Sum.elim_inr] at h1 h2 h3 h4 h5 abv_100 hD0
  have hxi : ∀ i, 𝒜.definable_exists_coordinates cp (Sum.elim t a) ϑ f (some i) = residue_weighted_subobject cp (fun i => ((t i : ℚ) : L)) ϑ (𝓜.el (𝓜.fr f.1 i)) := by
    intro i
    rw [NaturalScalarFamilyCondition.definable_exists_coordinates, (hsome f i).2, map_rename_sum_variables]
    rfl
  have hy1 : ∀ y, 𝒜.integer_constraint_entry cp (Sum.elim t a) ϑ f (.inl y) = (a (f, true) : L) * 𝓜.val cp t ϑ y := by
    intro y
    simp only [NaturalScalarFamilyCondition.integer_constraint_entry, NaturalScalarFamilyCondition.field_range_le_of_ratios_generate, ProjectiveImageCriterion.val]
    rw [div_eq_iff hD0]
    field_simp
    linear_combination h1 y
  have hy2 : 𝒜.integer_constraint_entry cp (Sum.elim t a) ϑ f (.inr (.inl ())) = (a (f, true) : L) := by
    simp only [NaturalScalarFamilyCondition.integer_constraint_entry, NaturalScalarFamilyCondition.field_range_le_of_ratios_generate]
    rw [div_eq_iff hD0, h2]
    ring
  have h_loc_18248 : ∀ i, 𝒜.integer_constraint_entry cp (Sum.elim t a) ϑ f (.inr (.inr i)) =
      (a (f, false) : L) ^ (f.witt_root_ceiling_bounds i + f.exi_112) * 𝓜.val cp t ϑ (𝓜.inv (𝓜.fr f.1 i)) := by
    intro i
    simp only [NaturalScalarFamilyCondition.integer_constraint_entry, NaturalScalarFamilyCondition.field_range_le_of_ratios_generate, ProjectiveImageCriterion.val]
    rw [zpow_eq_nat_pow_div hu, div_eq_iff hD0]
    field_simp
    linear_combination h3 i
  have coordinate_height_bound_one : 𝒜.mixed_monomial_coordinate cp (Sum.elim t a) ϑ f none = (a (f, false) : L) := by
    simp only [NaturalScalarFamilyCondition.mixed_monomial_coordinate, NaturalScalarFamilyCondition.definable_exists_coordinates, (hnone f).2, residue_weighted_zero, NaturalScalarFamilyCondition.field_range_le_of_ratios_generate]
    rw [div_eq_iff hD0, h5]
    ring
  have hz2 : ∀ i, 𝒜.mixed_monomial_coordinate cp (Sum.elim t a) ϑ f (some i) =
      𝓜.val cp t ϑ (𝓜.fr f.1 i) * (a (f, false) : L) ^ (-f.witt_root_ceiling_bounds i) := by
    intro i
    rw [NaturalScalarFamilyCondition.mixed_monomial_coordinate, hxi]
    simp only [NaturalScalarFamilyCondition.field_range_le_of_ratios_generate, ProjectiveImageCriterion.val]
    rw [zpow_eq_nat_pow_div hu, neg_neg, div_eq_iff hD0]
    field_simp
    linear_combination abv_100 i (residue_weighted_subobject cp (fun i => ((t i : ℚ) : L)) ϑ (𝓜.el (𝓜.fr f.1 i)))
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, ?_, fun i => ?_⟩
  · rintro (y | ⟨⟩ | i)
    · rw [hy1]
      exact hP.1 y
    · rw [hy2]
      exact hP.2.1
    · rw [h_loc_18248]
      exact (hP.2.2.2 i).1
  · rintro (_ | i)
    · rw [coordinate_height_bound_one]
      exact hP.2.2.1
    · rw [hz2]
      exact (hP.2.2.2 i).2
  · simp only [NaturalScalarFamilyCondition.bilinear_map_mem_of_compatible, NaturalScalarFamilyCondition.field_range_le_of_ratios_generate, ProjectiveImageCriterion.val]
    rw [div_pow, div_div, eq_div_iff (mul_ne_zero (pow_ne_zero _ hdl) (mul_ne_zero (pow_ne_zero _ hϖ)
      (pow_ne_zero _ hu))), div_mul_eq_mul_div, div_eq_iff hD0]
    linear_combination h4
  · simp only [NaturalScalarFamilyCondition.definable_exists_coordinates, (hnone f).2, residue_weighted_zero]
  · rw [hxi, ProjectiveImageCriterion.val]
    field_simp

theorem height_bound_of_local_bounds (J X h_arg_3450 : ℝ) (k k' l D₀ c s C₁ W A dg : ℕ) (hk : 0 < k)
    (hl : l = k * ((2 * D₀ + c + s + 3) * C₁ + 3)) (hk' : 1 ≤ k') (h_loc_16021 : 0 ≤ J)
    (h_loc_15676 : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J) (hE : (A : ℝ) * h_arg_3450 ≤ J) (hX : J / k ≤ X) :
    J / k' ≤ l * X - (2 * (D₀ : ℝ) + c + s + 3) * ((C₁ : ℝ) * J) - D₀ - W - A * (h_arg_3450 + (dg : ℝ) ^ 2) := by
  have matrix_comparison_of_local_data : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h_loc_12468 : (k : ℝ) * (J / k) = J := by field_simp
  have h_diff_62 : (l : ℝ) * (J / k) ≤ l * X := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)
  have h_le_2706 : (l : ℝ) * (J / k) = (2 * (D₀ : ℝ) + c + s + 3) * ((C₁ : ℝ) * J) + 3 * J := by
    calc (l : ℝ) * (J / k) = ((2 * (D₀ : ℝ) + c + s + 3) * C₁ + 3) * ((k : ℝ) * (J / k)) := by
          rw [hl]
          push_cast
          ring
      _ = _ := by
          rw [h_loc_12468]
          ring
  have h_le_334 : J / k' ≤ J := div_le_self h_loc_16021 (by exact_mod_cast hk')
  have hA : (A : ℝ) * (h_arg_3450 + (dg : ℝ) ^ 2) = A * h_arg_3450 + A * dg ^ 2 := by ring
  linarith

end NumberFieldIntegrality

open NumberFieldIntegrality in
theorem number_field_integral_estimate_1 : integral_norm_condition := by
  intro h_loc_3018 hCF analytic_condition_12 h_loc_12429 hM h_arg_10355
  intro γ Φ B _ _ _ s 𝓜 k hs hk
  obtain ⟨c, D₀, hc, h_loc_2306⟩ := hCF γ Φ B s 𝓜 hs
  obtain ⟨C₁, J₁, h_arg_14732⟩ := analytic_condition_12 γ Φ B s 𝓜 k hk
  set l : ℕ := k * ((2 * D₀ + c + s + 3) * C₁ + 3) with hl
  set W : ℕ := 2 ^ l * s * (l + c) + c with hW
  set dg : ℕ := k + 1 + 𝓜.W.natDegree + ∑ f, (𝓜.mp f).natDegree with con_105
  obtain ⟨C, h_arg_3339⟩ := h_arg_10355 dg (2 ^ l + 1) (Nat.succ_pos _)
  set A : ℕ := W + C * (4 * W + 1) with hA
  set k' : ℕ := k + 2 * C₁ + 1 + 2 * 2 ^ l + A + D₀ + 4 * W with hk'
  have h_ne_zero_699 : 0 < W := Nat.lt_of_lt_of_le hc (Nat.le_add_left _ _)
  choose 𝒜 h_arg_14805 h𝒜 using fun group_action_of_lie_data : FramedExponentData B s A => h_loc_3018 γ Φ B s A l c W D₀ 𝓜 group_action_of_lie_data
  have h_loc_21782 : ∀ group_action_of_lie_data, (𝒜 group_action_of_lie_data).W.natDegree ≤ dg := by
    intro group_action_of_lie_data
    obtain ⟨-, h_loc_15393, -, -, -⟩ := h𝒜 group_action_of_lie_data
    rw [h_loc_15393]
    exact Polynomial.natDegree_map_le.trans (by omega)
  have h_loc_5693 : ∀ group_action_of_lie_data f i, ((𝒜 group_action_of_lie_data).prime_ideal_matrix_lift f i).natDegree ≤ dg := by
    intro group_action_of_lie_data f i
    obtain ⟨-, -, hnone, hsome, -⟩ := h𝒜 group_action_of_lie_data
    rcases i with _ | i
    · rw [(hnone f).1, Polynomial.natDegree_X]
      omega
    · rw [(hsome f i).1]
      refine Polynomial.natDegree_map_le.trans ?_
      have := Finset.single_le_sum (f := fun g => (𝓜.mp g).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (𝓜.fr f.1 i))
      omega
  choose h_arg_11993 h_arg_5826 using fun group_action_of_lie_data => h_arg_3339 γ (Fin s) (FramedExponentData B s A × Bool) (Φ ⊕ Unit ⊕ Fin s) (Option (Fin s))
    (FramedExponentData B s A) (𝒜 group_action_of_lie_data) (4 * W) k' (by omega) (h_loc_21782 group_action_of_lie_data) (h_loc_5693 group_action_of_lie_data)
  refine ⟨∑ group_action_of_lie_data, h_arg_11993 group_action_of_lie_data, fun m => ?_⟩
  choose h_arg_7291 ApproximateQuadraticForm h_loc_10616 using fun group_action_of_lie_data => h_arg_5826 group_action_of_lie_data m
  refine ⟨J₁ + D₀ + W + A * dg ^ 2 + 1 + ∑ group_action_of_lie_data, h_arg_7291 group_action_of_lie_data, A + 1 + ∑ group_action_of_lie_data, ApproximateQuadraticForm group_action_of_lie_data, ?_⟩
  intro J cp t E blo_104 hQ h_arg_197 ht hdl hsep hE h_le_784 L _ _ _ ϑ w β τ βi hcard h_arg_6041 h_arg_14221 h_ne_zero_73 hw h_loc_4271
  have mul_map_div_of_fixed : ∀ x : ℤ, 0 ≤ derivation_finset_prod x := fun x => Real.log_nonneg (le_max_left _ _)
  have h_le_7274 : ∀ group_action_of_lie_data, h_arg_7291 group_action_of_lie_data ≤ J₁ + D₀ + W + A * dg ^ 2 + 1 + ∑ group_action_of_lie_data, h_arg_7291 group_action_of_lie_data := fun group_action_of_lie_data =>
    (Finset.single_le_sum (f := h_arg_7291) (fun _ _ => Nat.zero_le _) (Finset.mem_univ group_action_of_lie_data)).trans (Nat.le_add_left _ _)
  have h_mem_608 : ∀ group_action_of_lie_data, ApproximateQuadraticForm group_action_of_lie_data ≤ A + 1 + ∑ group_action_of_lie_data, ApproximateQuadraticForm group_action_of_lie_data := fun group_action_of_lie_data =>
    (Finset.single_le_sum (f := ApproximateQuadraticForm) (fun _ _ => Nat.zero_le _) (Finset.mem_univ group_action_of_lie_data)).trans (Nat.le_add_left _ _)
  have hJ' : (D₀ : ℝ) + W + A * dg ^ 2 + J₁ + 1 ≤ J := by
    refine le_trans ?_ blo_104
    push_cast
    have : (0 : ℝ) ≤ ∑ group_action_of_lie_data, (h_arg_7291 group_action_of_lie_data : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have hpos : (0 : ℝ) ≤ D₀ + W + A * dg ^ 2 := by positivity
  have h_loc_590 : (0 : ℝ) ≤ J₁ := Nat.cast_nonneg _
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have h_loc_16021 : (0 : ℝ) ≤ J := by linarith
  have hJ₁ : (J₁ : ℝ) ≤ J := by linarith
  have h_loc_15676 : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J := by linarith
  have h_loc_3705 : (1 : ℝ) ≤ ((A + 1 + ∑ group_action_of_lie_data, ApproximateQuadraticForm group_action_of_lie_data : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ A + 1 + ∑ group_action_of_lie_data, ApproximateQuadraticForm group_action_of_lie_data by omega)
  have h_loc_19459 : (A : ℝ) ≤ ((A + 1 + ∑ group_action_of_lie_data, ApproximateQuadraticForm group_action_of_lie_data : ℕ) : ℝ) := by exact_mod_cast (show A ≤ A + 1 + ∑ group_action_of_lie_data, ApproximateQuadraticForm group_action_of_lie_data by omega)
  have h_le_1688 : ∀ g, derivation_finset_prod (cp g) ≤ J := fun g =>
    le_trans (by simpa using mul_le_mul_of_nonneg_right h_loc_3705 (mul_map_div_of_fixed (cp g))) (hQ g)
  have h_loc_3018 : (A : ℝ) * derivation_finset_prod E ≤ J := (mul_le_mul_of_nonneg_right h_loc_19459 (mul_map_div_of_fixed E)).trans h_le_784
  have hkk' : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  have h_loc_20302 : (C₁ : ℝ) ≤ k' := by exact_mod_cast (show C₁ ≤ k' by omega)
  have h_loc_9970 : 2 * (C₁ : ℝ) + 1 ≤ k' := by exact_mod_cast (show 2 * C₁ + 1 ≤ k' by omega)
  have h_loc_19976 : normalized_residue_map cp (fun i => ((t i : ℚ) : L)) 𝓜.dl ≠ 0 := by
    rw [normalized_residue_map_cast]
    exact_mod_cast hdl
  obtain ⟨-, hinv, scaled_root_bound, -, -⟩ := h_arg_197 L (fun i => ((t i : ℚ) : L)) ϑ (𝓜.val cp t ϑ)
    (isUnit_iff_ne_zero.mpr h_loc_19976) h_ne_zero_73 (fun f => by rw [ProjectiveImageCriterion.val]; field_simp)
  have h_ne_zero_68 : ∀ y, 𝓜.val cp t ϑ y ≠ 0 := fun y => left_ne_zero_of_mul_eq_one (hinv y).1
  obtain ⟨v, height_cons_one_le_sum, h_le_771, h_mem_1743⟩ := h_arg_14732 J cp t L ϑ hJ₁ h_le_1688 h_arg_197 ht hdl h_ne_zero_73
  obtain ⟨a, Ps, cls, group_action_of_lie_data, ha, hPs, h_mem_1036, hfi, hineq⟩ := h_loc_12429 Φ B s A l c W D₀ (C * (4 * W + 1)) dg L
    (𝓜.val cp t ϑ) 𝓜.inv 𝓜.fr 𝓜.normalized_coordinate_ratio w β τ βi v E ((C₁ : ℝ) * J) hs h_ne_zero_699 le_rfl height_cons_one_le_sum hE h_le_771
    (fun y => ⟨(hinv y).1, (h_mem_1743 y).1, (h_mem_1743 y).2 τ⟩) hw
  beta_reduce at h_mem_1036 hfi hineq
  obtain ⟨h_loc_16502, h_loc_15393, hnone, hsome, -⟩ := h𝒜 group_action_of_lie_data
  have h_ne_126 := fun f => projective_image_specialization (h𝒜 group_action_of_lie_data) cp t a ϑ h_loc_19976 (fun n => (ha n).1) f
  have hif : ∀ f : FramedExponentData B s A, (if (𝒜 group_action_of_lie_data).ideal_multiplicity_le f then (C : ℝ) * (((4 * W : ℕ) : ℝ) + 1) else 0) =
      if f.2.1 = 0 then 0 else ((C * (4 * W + 1) : ℕ) : ℝ) := by
    intro f
    cases hb : (𝒜 group_action_of_lie_data).ideal_multiplicity_le f
    · simp [(h_loc_16502 f).mp hb]
    · have : f.2.1 ≠ 0 := fun h0 => by simp [(h_loc_16502 f).mpr h0] at hb
      simp [this]
  refine integral_criterion_of_unit_scaling (h_loc_10616 group_action_of_lie_data J cp (Sum.elim t a) 1 ?_ ?_ (polynomial_trace_realization_transfer (h𝒜 group_action_of_lie_data) h_arg_197) ?_ ?_ ?_ one_ne_zero ?_
    L ϑ Ps cls w τ (hcard.trans (by omega)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    (Finset.single_le_sum (f := h_arg_11993) (fun _ _ => Nat.zero_le _) (Finset.mem_univ group_action_of_lie_data))
  · exact (by exact_mod_cast h_le_7274 group_action_of_lie_data : (h_arg_7291 group_action_of_lie_data : ℝ) ≤ _).trans blo_104
  · exact fun g => (mul_le_mul_of_nonneg_right (by exact_mod_cast h_mem_608 group_action_of_lie_data) (mul_map_div_of_fixed _)).trans (hQ g)
  · rintro (i | n)
    · exact (ht i).trans (mul_le_mul_of_nonneg_right hkk' h_loc_16021)
    · have h2 := (ha n).2
      have h3 := mul_le_mul_of_nonneg_right h_loc_9970 h_loc_16021
      simp only [Sum.elim_inr]
      linarith
  · obtain ⟨-, -, -, -, exi_115⟩ := h𝒜 group_action_of_lie_data
    obtain ⟨hD, -⟩ := exi_115 cp ℚ (Sum.elim t a) 0
    exact (hD.mpr ⟨isUnit_iff_ne_zero.mpr hdl, fun n => isUnit_iff_ne_zero.mpr (ha n).1⟩).ne_zero
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.separable_X
    · rw [(hsome f i).1, weighted_residue_rename]
      exact hsep _
  · exact (le_of_eq (by simp [derivation_finset_prod] : derivation_finset_prod 1 = 0)).trans (mul_nonneg (Nat.cast_nonneg _) h_loc_16021)
  · rw [h_loc_15393, weighted_residue_rename]
    exact h_arg_6041
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.Splits.X
    · rw [(hsome f i).1, weighted_residue_rename]
      exact h_arg_14221 _
  · rw [h_loc_15393, map_rename_sum_variables]
    exact h_ne_zero_73
  · intro f
    rw [(h_ne_126 f).2.1]
    exact div_ne_zero (pow_ne_zero _ (h_ne_zero_68 _))
      (mul_ne_zero (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)) (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)))
  · intro q hq i
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hint : IsIntegral ℤ ((((v : ℚ) * t i : ℚ)) : L) := by
      have := (h_mem_1743 (𝓜.fr 𝓜.root i)).1
      rw [scaled_root_bound i] at this
      rw [Rat.cast_mul, Rat.cast_intCast]
      exact this
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algHom_iff (x := (v : ℚ) * t i) ((Algebra.ofId ℚ L).restrictScalars ℤ)
        (algebraMap ℚ L).injective).mp (by simpa using hint))
    exact padic_val_nonneg_of_denominator_unit height_cons_one_le_sum (fun h => hq ((hPs q).mpr h)) (by simpa using hz)
  · exact (sum_log_prime_divisors_le_2 hM height_cons_one_le_sum hPs).trans (h_le_771.trans (mul_le_mul_of_nonneg_right h_loc_20302 h_loc_16021))
  · intro q hq
    obtain ⟨hβ, projective_residue_value_3, h_cont_47⟩ := h_mem_1036 q hq
    have hyz := (h_ne_126 (cls q)).1 (fun y => (w q).valuation L y ≤ 1) projective_residue_value_3
    refine ⟨(hw q).1, hyz.1, hyz.2, fun hc0 => ?_⟩
    obtain ⟨hδ, hle_121⟩ := h_cont_47 ((h_loc_16502 (cls q)).mp hc0)
    refine ⟨hδ, ?_⟩
    rintro (_ | j) g hg
    · rw [(h_ne_126 (cls q)).2.2.1, map_zero]
    · rw [(h_ne_126 (cls q)).2.2.2 j, hβ, normalized_residue_map_cast, map_mul, map_ratCast, (hw q).2 hle_121 j g hg]
  · rw [h_arg_14805 group_action_of_lie_data]
    intro i
    have hn := ((h_ne_126 group_action_of_lie_data).1 (fun y => ‖τ y‖ ≤ 1) hfi).1 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact h_loc_16021
  · rw [h_arg_14805 group_action_of_lie_data]
    intro i
    have hn := ((h_ne_126 group_action_of_lie_data).1 (fun y => ‖τ y‖ ≤ 1) hfi).2 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact h_loc_16021
  · rw [h_arg_14805 group_action_of_lie_data]
    simp only [fun f => (h_ne_126 f).2.1, hif]
    refine le_trans ?_ hineq
    exact height_bound_of_local_bounds J _ (derivation_finset_prod E) k k' l D₀ c s C₁ W A dg hk hl (by omega) h_loc_16021 h_loc_15676 h_loc_3018 h_loc_4271
  · intro p _ hp _
    obtain ⟨Q₀, R, h_ne_zero_368, h_le_3407, hR⟩ := h_loc_2306 l A (𝒜 group_action_of_lie_data) (h𝒜 group_action_of_lie_data) cp h_arg_197 p (by omega) (by omega)
    refine ⟨Q₀, R, h_ne_zero_368, mem_binary_padic_weight_filtration_of_le h_le_3407 (by exact_mod_cast (show 4 * W ≤ k' by omega)), fun f =>
      ⟨mem_binary_padic_weight_filtration_of_le (hR f).1 (by exact_mod_cast (show D₀ + 4 * W ≤ k' by omega)), (hR f).2.1, (hR f).2.2⟩⟩

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness
