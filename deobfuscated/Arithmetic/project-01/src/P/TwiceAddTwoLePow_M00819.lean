module
public import P.DerivationFrameCondition_M45383
public import P.ResidueCongrMul_M48751

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix w_arith.V.EffectiveForm_1
open Fintype (card)

private theorem arithmetic_scale_of_genus_bound {F : Type} [Field F] (𝒢 : Germ F) {a X L L₁ k k₁ : ℕ} (h : 𝒢.ArithmeticScaleConditions a X L k)
    (hL : L ≤ L₁) (hc : L₁ + submodule_dimension_bound_of_span a k₁ ≤ L + submodule_dimension_bound_of_span a k) : 𝒢.ArithmeticScaleConditions a X L₁ k₁ :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (projective_point_field_condition_mono_1 (by have := h.2.2.1; omega) le_rfl (polynomial_size_bounds_mono_2 hc) hs)⟩

private theorem le_valuation_exponent_bound (r a : ℕ) : a ≤ valuation_exponent_bound r a := by
  unfold valuation_exponent_bound
  refine (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a).le.trans
    (Nat.pow_le_pow_right (by norm_num) ?_)
  exact (by omega : Nat.log 2 a + 1 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))

private theorem twice_add_two_le_pow (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := n)
    omega

section h_arg_11986
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ) {q : ℕ}

private theorem int_cast_le_one_of_nonarchimedean (hw : IsNonarchimedean w) (n : ℤ) : w (n : F) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => by simp) 

private theorem abs_int_eq_one_of_not_dvd (hq : q.Prime) (hw : IsNonarchimedean w) (hwq : w q < 1)
    (m : ℤ) (hm : ¬ (q : ℤ) ∣ m) : w (m : F) = 1 := by
  have hp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  obtain ⟨x, y, hxy⟩ := (Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hm
  have h1 : ((x : F) * q + (y : F) * m) = 1 := by
    have := congrArg (Int.cast : ℤ → F) hxy
    push_cast at this
    exact this
  have h2 : (1 : ℝ) ≤ max (w ((x : F) * q)) (w ((y : F) * m)) := by
    have := hw ((x : F) * q) ((y : F) * m)
    rw [h1, map_one] at this
    exact this
  have h3 : w ((x : F) * q) < 1 := by
    rw [map_mul]
    calc w (x : F) * w q ≤ 1 * w q := by
          gcongr
          exact int_cast_le_one_of_nonarchimedean w hw x
      _ < 1 := by simpa using hwq
  have h4 : 1 ≤ w ((y : F) * m) := by
    rcases le_max_iff.mp h2 with h | h
    · exact absurd h (not_le.mpr h3)
    · exact h
  have h5 : w ((y : F) * m) ≤ w (m : F) := by
    rw [map_mul]
    calc w (y : F) * w m ≤ 1 * w m := by
          gcongr
          exact int_cast_le_one_of_nonarchimedean w hw y
      _ = w m := one_mul _
  exact le_antisymm (int_cast_le_one_of_nonarchimedean w hw m) (h4.trans h5)

private theorem exists_prime_pow_eq_abs_int (hq : q.Prime) (hw : IsNonarchimedean w) (hwq : w q < 1)
    (n : ℤ) (hn : n ≠ 0) : ∃ k : ℕ, w (n : F) = w q ^ k := by
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hn) q
    hq.one_lt.ne'
  refine ⟨k, ?_⟩
  have habs : w (n : F) = w ((n.natAbs : ℤ) : F) := by
    rcases Int.natAbs_eq n with h | h
    · rw [← h]
    · conv_lhs => rw [h]
      simp
  have hm' : ¬ (q : ℤ) ∣ (m : ℤ) := by exact_mod_cast hm
  rw [habs, he]
  push_cast
  have h1 := abs_int_eq_one_of_not_dvd w hq hw hwq m hm'
  push_cast at h1
  rw [map_mul, map_pow, h1, mul_one]

private theorem exists_abs_rat_eq_prime_zpow [CharZero F] (hq : q.Prime) (hw : IsNonarchimedean w)
    (hwq : w q < 1) (c : ℚ)
    (hc : c ≠ 0) : ∃ e : ℤ, w (c : F) = w q ^ e := by
  obtain ⟨k₁, h₁⟩ := exists_prime_pow_eq_abs_int w hq hw hwq c.num (Rat.num_ne_zero.mpr hc)
  obtain ⟨k₂, h₂⟩ := exists_prime_pow_eq_abs_int w hq hw hwq c.den (by exact_mod_cast c.den_nz)
  have tan_101 : w (q : F) ≠ 0 := by
    simp [hq.ne_zero]
  refine ⟨(k₁ : ℤ) - k₂, ?_⟩
  have hc' : (c : F) = (c.num : F) / ((c.den : ℤ) : F) := by
    push_cast
    exact_mod_cast (Rat.num_div_den c).symm
  rw [hc', map_div₀, h₁, h₂, zpow_sub₀ tan_101]
  simp

end h_arg_11986

private theorem inv_mem_and_val_inv_2 {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F)
    (hz : w_arith.V.EffectiveHeightBounds.ChartedDeformationData z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) :
    x⁻¹ ∈ z.A ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hi := hz x hx h
  have hx0 : x ≠ 0 := by rintro rfl; exact h (place_val_zero z)
  refine ⟨hi, ?_⟩
  have := residue_congr_mul z hx hi
  rw [mul_inv_cancel₀ hx0, val_100] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

private theorem rat_cast_mem_and_val {K F : Type} [Field K] [Field F] [CharZero F] (z : w_arith.V.FieldValuedPoint K F)
    (hz : w_arith.V.EffectiveHeightBounds.ChartedDeformationData z) (c : ℚ) : (c : K) ∈ z.A ∧ z.val (c : K) = c := by
  have hd : ((c.den : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have h_loc_17015 : z.val ((c.den : ℤ) : K) ≠ 0 := by
    rw [val_int_cast]; exact_mod_cast c.den_nz
  obtain ⟨hi, hiv⟩ := inv_mem_and_val_inv_2 z hz hd h_loc_17015
  have hn : ((c.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have e : (c : K) = ((c.num : ℤ) : K) * ((c.den : ℤ) : K)⁻¹ := by
    push_cast; rw [Rat.cast_def c, div_eq_mul_inv]
  rw [e]
  refine ⟨z.A.mul_mem hn hi, ?_⟩
  rw [residue_congr_mul z hn hi, hiv, val_int_cast, val_int_cast]
  push_cast; rw [Rat.cast_def c, div_eq_mul_inv]

private theorem det_nonzero_after_specialization {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F)
    (hz : w_arith.V.EffectiveHeightBounds.ChartedDeformationData z) {μ : Type} [Fintype μ] [DecidableEq μ] (M : Matrix μ μ K)
    (hM : ∀ i j, M i j ∈ z.A) (dif_105 : (M.map z.val).det ≠ 0) :
    (∀ i j, M⁻¹ i j ∈ z.A) ∧ M⁻¹.map z.val = (M.map z.val)⁻¹ := by
  set tensor_action_measure_and_linearity : Matrix μ μ z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩ with h_mem_252
  have hsub : tensor_action_measure_and_linearity.map z.A.subtype = M := by ext i j; rfl
  have h_loc_10227 : tensor_action_measure_and_linearity.map z.φ = M.map z.val := by
    ext i j; exact (val_eq_hom z ⟨M i j, hM i j⟩).symm
  have h_loc_3858 : z.φ tensor_action_measure_and_linearity.det ≠ 0 := by
    rw [RingHom.map_det]; exact (show (tensor_action_measure_and_linearity.map z.φ).det ≠ 0 by rw [h_loc_10227]; exact dif_105)
  have h_loc_1026 : (tensor_action_measure_and_linearity.det : K) ∈ z.A := tensor_action_measure_and_linearity.det.2
  have h_loc_17015 : z.val (tensor_action_measure_and_linearity.det : K) ≠ 0 := by rw [val_eq_hom]; exact h_loc_3858
  obtain ⟨hi, -⟩ := inv_mem_and_val_inv_2 z hz h_loc_1026 h_loc_17015
  have has_matrix_derivative_at_ratio : (tensor_action_measure_and_linearity.det : K) ≠ 0 := by intro h; apply h_loc_17015; rw [h]; exact place_val_zero z
  have hunit : IsUnit tensor_action_measure_and_linearity.det := by
    refine IsUnit.of_mul_eq_one (b := ⟨(tensor_action_measure_and_linearity.det : K)⁻¹, hi⟩) ?_
    apply Subtype.ext
    simp [mul_inv_cancel₀ has_matrix_derivative_at_ratio]
  have hmul : tensor_action_measure_and_linearity * tensor_action_measure_and_linearity⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have h1 : M * (tensor_action_measure_and_linearity⁻¹).map z.A.subtype = 1 := by
    rw [← hsub, ← Matrix.map_mul, hmul, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : M.map z.val * (tensor_action_measure_and_linearity⁻¹).map z.φ = 1 := by
    rw [← h_loc_10227, ← Matrix.map_mul, hmul, Matrix.map_one _ (map_zero _) (map_one _)]
  have e1 : M⁻¹ = (tensor_action_measure_and_linearity⁻¹).map z.A.subtype := Matrix.inv_eq_right_inv h1
  have e2 : (M.map z.val)⁻¹ = (tensor_action_measure_and_linearity⁻¹).map z.φ := Matrix.inv_eq_right_inv h2
  refine ⟨fun i j => by rw [e1]; exact (tensor_action_measure_and_linearity⁻¹ i j).2, ?_⟩
  rw [e1, e2]
  ext i j
  simp [val_eq_hom]

theorem nonarchimedean_valuation_criterion : absolute_value_valuation_condition_16 := by
  intro intermediate_field_matrix_2 automorphic_norm_condition_holds h_loc_1609 _ h_loc_6143 h_loc_19122 F _ _ 𝒢 a a' X L r N ι γ β _ _ _ ξ y I v u τ h_loc_4613 f _ hfU _ h_exists_135
  obtain ⟨hb2, -, h_le_2285, h_mem_729, hbasis, hγ, hy, h_loc_7422, -, h_loc_2086, -, -⟩ := h_loc_4613
  unfold Germ.valued_derivation_condition_2
  intro w C localize_at_element exists_approximation_of_norm_lt q hq hqa hw hwq ρ hρ hfe
  have h_le_7684 : 𝒢.s ≤ a' := h_le_2285.1
  have h_le_3904 : a' ≤ L := h_le_2285.2.1
  have hX : 2 ≤ X := h_le_2285.2.2.1
  set exists_subst_hom_preserving_constant := valuation_exponent_bound r a with qua_113
  have h_le_6927 : exists_subst_hom_preserving_constant ≤ exists_subst_hom_preserving_constant ^ 2 := Nat.le_self_pow (by norm_num) exists_subst_hom_preserving_constant
  have h_le_8769 : a ≤ a' := (le_valuation_exponent_bound r a).trans (h_le_6927.trans hb2)
  have hbq : exists_subst_hom_preserving_constant < q := by omega
  have hrs : r + card β = 𝒢.s := by simpa using hbasis.2
  have hz := 𝒢.isLocal
  have h_loc_17048 : ∀ i j, 𝒢.EquivariantDomainMap X L (v i (𝒢.T j)) := fun i j => hbasis.1.2 (Sum.inl i) j
  have h_loc_1774 : ∀ i j, 𝒢.EquivariantDomainMap X L (u i (𝒢.T j)) := fun i j => hbasis.1.2 (Sum.inr i) j
  have hle_128 : submodule_dimension_bound_of_span a' 1 ≤ submodule_dimension_bound_of_span a' 2 := genus_bound_mono a' (by norm_num)
  have h_le_4294 : 2 * submodule_dimension_bound_of_span a' 2 ≤ submodule_dimension_bound_of_span a' 3 := twice_genus_bound_le_succ a' 2
  have h_le_8299 : submodule_dimension_bound_of_span a' 3 ≤ submodule_dimension_bound_of_span a' 6 := genus_bound_mono a' (by norm_num)
  have c0 : submodule_dimension_bound_of_span a' 0 = 1 := by simp [submodule_dimension_bound_of_span]
  have h_lt_830 : 0 < submodule_dimension_bound_of_span a' 1 := genus_bound_pos a' 1
  have h_loc_20059 : 𝒢.ArithmeticScaleConditions a' X L 2 := arithmetic_scale_of_genus_bound 𝒢 h_le_2285 le_rfl (by omega)
  have h_loc_18035 : 𝒢.ArithmeticScaleConditions a' X (L + submodule_dimension_bound_of_span a' 1) 2 := arithmetic_scale_of_genus_bound 𝒢 h_le_2285 (by omega) (by omega)
  have h_loc_6477 : 𝒢.ArithmeticScaleConditions a' X (L + submodule_dimension_bound_of_span a' 1) 0 := arithmetic_scale_of_genus_bound 𝒢 h_le_2285 (by omega) (by rw [c0]; omega)
  have h_loc_696 : 𝒢.ArithmeticScaleConditions a' X L 3 := arithmetic_scale_of_genus_bound 𝒢 h_le_2285 le_rfl (by omega)
  have h_mem_2277 : ∀ l, ξ l ∈ 𝒢.z.A := fun l => (h_mem_729.2 l).1.1
  have h_ne_zero_49 : ∀ l, 𝒢.z.val (ξ l) ≠ 0 := fun l => (h_mem_729.2 l).2
  have hfA : ∀ l, f l ∈ 𝒢.z.A := fun l => (hfU.2 l).1.1
  have hfv : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (hfU.2 l).2
  have h_mem_844 : ∀ i l, v i (ξ l) ∈ 𝒢.z.A := fun i l =>
    ((h_loc_1609 F 𝒢 a' X L).2.2.2.2.2.1 (ξ l) (v i) h_loc_20059 (h_mem_729.2 l).1 (h_loc_17048 i)).1
  have h_mem_483 : ∀ i l, u i (ξ l) ∈ 𝒢.z.A := fun i l =>
    ((h_loc_1609 F 𝒢 a' X L).2.2.2.2.2.1 (ξ l) (u i) h_loc_20059 (h_mem_729.2 l).1 (h_loc_1774 i)).1
  have h_mem_2278 : ∀ i l, u i (f l) ∈ 𝒢.z.A := fun i l =>
    ((h_loc_1609 F 𝒢 a' X (L + submodule_dimension_bound_of_span a' 1)).2.2.2.2.2.1 (f l) (u i) h_loc_18035 (hfU.2 l).1
      (fun j => 𝒢.equivariant_domain_map_mono_1 (by omega) le_rfl (by omega) (h_loc_1774 i j))).1
  have h_loc_21905 : ∀ c : ℚ, (c : 𝒢.K) ∈ 𝒢.z.A := fun c => (rat_cast_mem_and_val 𝒢.z hz c).1
  have h_loc_22561 : ∀ c : ℚ, 𝒢.z.val (c : 𝒢.K) = c := fun c => (rat_cast_mem_and_val 𝒢.z hz c).2
  have h_mem_2142 : ∀ l, (ξ l)⁻¹ ∈ 𝒢.z.A ∧ 𝒢.z.val (ξ l)⁻¹ = (𝒢.z.val (ξ l))⁻¹ := fun l =>
    inv_mem_and_val_inv_2 𝒢.z hz (h_mem_2277 l) (h_ne_zero_49 l)
  have hfi : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A ∧ 𝒢.z.val (f l)⁻¹ = (𝒢.z.val (f l))⁻¹ := fun l =>
    inv_mem_and_val_inv_2 𝒢.z hz (hfA l) (hfv l)
  have hlo_100 : ((q : ℕ) : 𝒢.K) ∈ 𝒢.z.A := natCast_mem 𝒢.z.A q
  have tan_101 : (q : F) ≠ 0 := by exact_mod_cast hq.ne_zero
  have h_loc_17569 : w (((q * ρ : ℚ)) : F) ≤ 1 := by push_cast; exact hρ
  obtain ⟨O, 𝒲, h_arg_10244, hO⟩ := h_loc_19122 𝒢.K F 𝒢.z exists_subst_hom_preserving_constant q (q * ρ) w hz hq hbq hw hwq h_loc_17569
  set ι' := algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) with hι'
  set d : Derivation ℚ 𝒢.K 𝒢.K := ∑ b, ((C b : ℚ) : 𝒢.K) • u b with hd
  have h_loc_3627 : ∀ g, d g = ∑ b, ((C b : ℚ) : 𝒢.K) * u b g := fun g => by simp [hd]
  obtain ⟨D₀, h_loc_8654⟩ := intermediate_field_matrix_2 𝒢.K d
  choose v' hv' using fun i => intermediate_field_matrix_2 𝒢.K (v i)
  have h_loc_23723 : ∀ k, 𝒢.EquivariantDomainMap X L (Sum.elim y (ξ ∘ I) k) := by
    rintro (k | k)
    · exact (hy k).1
    · exact (h_mem_729.2 (I k)).1
  have h_exists_169 : ∀ k, ∃ c : ℚ, 𝒢.z.val (Sum.elim y (ξ ∘ I) k) = c := by
    rintro (k | k)
    · exact (hy k).2
    · exact h_loc_7422 k
  choose weierstrass_coordinate_data h_le_7130 using h_exists_169
  have hcard : card (γ ⊕ Fin r) ≤ 2 ^ a' := by
    rw [Fintype.card_sum, Fintype.card_fin]
    have := twice_add_two_le_pow a'
    omega
  have h_loc_18716 : ∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, Bounded_1 exists_subst_hom_preserving_constant P →
      w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.projective_point_field_condition X (size L) P := by
    intro P hP
    have h_le_3332 : exists_subst_hom_preserving_constant ≤ size L := (h_le_6927.trans hb2).trans (h_le_3904.trans (one_add_sum_pos_and_ge L))
    refine ⟨hP.1.trans h_le_3332, ?_⟩
    calc w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height P ≤ 2 ^ exists_subst_hom_preserving_constant := hP.2
      _ ≤ X ^ exists_subst_hom_preserving_constant := Nat.pow_le_pow_left (by omega) _
      _ ≤ X ^ size L := Nat.pow_le_pow_right (by omega) h_le_3332
  have h_loc_14008 : ∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, Bounded_1 exists_subst_hom_preserving_constant P →
      ι' (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) = 0 ∨
        ι' (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) ∈ 𝒲.H := by
    intro P hP
    have hreg := (h_loc_1609 F 𝒢 a' X L).2.2.2.1 (γ ⊕ Fin r) (Sum.elim y (ξ ∘ I)) P h_le_7684 h_le_3904 hX hcard
      h_loc_23723 (h_loc_18716 P hP)
    by_cases h0 : MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P = 0
    · left; rw [h0, map_zero]
    right
    have height_cons_one_le_sum := ((h_loc_1609 F 𝒢 a' X (L + submodule_dimension_bound_of_span a' 1)).2.2.2.2.1 _ h_loc_6477 hreg).1 h0
    have com_102 : 𝒢.z.val (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) =
        ((MvPolynomial.aeval weierstrass_coordinate_data P : ℚ) : F) := by
      rw [(place_aeval 𝒢.z _ (fun k => (h_loc_23723 k).1) P).2]
      have : 𝒢.z.val ∘ Sum.elim y (ξ ∘ I) = (algebraMap ℚ F).toIntAlgHom ∘ weierstrass_coordinate_data := by
        ext k; simp [h_le_7130 k]
      rw [this]
      exact (MvPolynomial.comp_aeval_apply weierstrass_coordinate_data (algebraMap ℚ F).toIntAlgHom P).symm
    have hc0 : MvPolynomial.aeval weierstrass_coordinate_data P ≠ 0 := by
      intro h; apply height_cons_one_le_sum; rw [com_102, h, Rat.cast_zero]
    obtain ⟨e, he⟩ := exists_abs_rat_eq_prime_zpow w hq hw hwq _ hc0
    exact ((hO _ hreg.1).2.2 e (by rw [com_102]; exact he)).1
  have h_le_1791 : 0 ≤ w q := by positivity
  have h_loc_23878 : ∀ l, 𝒲.SquareCornerBounds ((q : AlgebraicClosure 𝒢.K) • D₀) (ι' (f l)) := by
    intro l
    right
    obtain ⟨e, he, hae⟩ := hfe l
    obtain ⟨hH, hch⟩ := (hO (f l) (hfA l)).2.2 e he
    refine ⟨hH, ?_⟩
    have h_mem_754 : d (f l) ∈ 𝒢.z.A ∧
        𝒢.z.val (d (f l)) = ∑ b, (C b : F) * 𝒢.z.val (u b (f l)) := by
      rw [h_loc_3627]
      have := place_val_linear_combination 𝒢.z Finset.univ (fun b => ((C b : ℚ) : 𝒢.K) * u b (f l))
        (fun b _ => 𝒢.z.A.mul_mem (h_loc_21905 _) (h_mem_2278 b l))
      refine ⟨this.1, this.2.trans ?_⟩
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [residue_congr_mul 𝒢.z (h_loc_21905 _) (h_mem_2278 b l), h_loc_22561]
    have hm1 : d (f l) * (f l)⁻¹ ∈ 𝒢.z.A := 𝒢.z.A.mul_mem h_mem_754.1 (hfi l).1
    have par_101 : d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K) ∈ 𝒢.z.A := 𝒢.z.A.sub_mem hm1 (h_loc_21905 _)
    have hgA : (q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K)) ∈ 𝒢.z.A :=
      𝒢.z.A.mul_mem hlo_100 par_101
    have h_loc_6259 : 𝒢.z.val ((q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K))) =
        q * (localize_at_element l - ρ * e) := by
      rw [residue_congr_mul 𝒢.z hlo_100 par_101, val_nat_cast, val_sub_1 𝒢.z hm1 (h_loc_21905 _), residue_congr_mul 𝒢.z h_mem_754.1 (hfi l).1,
        h_mem_754.2, (hfi l).2, h_loc_22561]
      simp only [localize_at_element, Matrix.vecMul, dotProduct, Germ.exists_complementary_rank_minor, Matrix.of_apply, Function.comp_apply]
      push_cast
      ring
    have hlt : O.valuation (ι' ((q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K)))) < 1 := by
      rw [← (hO _ hgA).2.1, h_loc_6259, map_mul]
      calc w q * w (localize_at_element l - ρ * e) ≤ w q * 1 := by gcongr
        _ < 1 := by simpa using hwq
    have eq_zero_of_rat_mul_integral : ι' (f l) ≠ 0 := by
      rw [map_ne_zero]
      intro h; apply hfv l; rw [h, place_val_zero]
    convert hlt using 2
    rw [hch, Derivation.smul_apply, h_loc_8654]
    simp only [map_mul, map_sub, map_inv₀, map_natCast, map_ratCast, smul_eq_mul]
    push_cast
    field_simp
    rfl
  obtain ⟨c, hc⟩ := h_exists_135 v' hv' O 𝒲 ((q : AlgebraicClosure 𝒢.K) • D₀) h_loc_14008 h_loc_23878
  have h_loc_12955 : 𝒢.IndependentTriple X L v := ⟨hbasis.1.1.comp Sum.inl Sum.inl_injective, fun i j => h_loc_17048 i j⟩
  have h_le_308 : r ≤ a' := by omega
  have hUt : 𝒢.ScaleSeparationBounds a' X L (ξ ∘ I) := ⟨by simpa using h_le_308, fun k => h_mem_729.2 (I k)⟩
  obtain ⟨P₀, hP₀⟩ := h_loc_6143 F 𝒢 a' X L (Fin r) (ξ ∘ I) v h_loc_696 hUt h_loc_12955 h_loc_2086
  have h_loc_1705 := hP₀.2.2.1
  have h_linIndep_31 : LinearIndependent F (𝒢.exists_complementary_rank_minor v ξ).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g ᵥ* jacobian_minor (𝒢.z.val ∘ (ξ ∘ I)) (𝒢.exists_complementary_rank_minor v (ξ ∘ I)) id = 0 := by
      ext k
      have := congrFun hg (I k)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row,
        Germ.exists_complementary_rank_minor, Matrix.of_apply] at this
      simp only [Matrix.vecMul, dotProduct, jacobian_minor, Matrix.of_apply, Germ.exists_complementary_rank_minor,
        Function.comp_apply,
        id, Pi.zero_apply]
      simp_rw [mul_div_assoc']
      rw [← Finset.sum_div, this, zero_div]
    exact fun i => congrFun (Matrix.eq_zero_of_vecMul_eq_zero h_loc_1705 h0) i
  obtain ⟨J, h_arg_9288, h_arg_13701⟩ := automorphic_norm_condition_holds F ι (Fin r) w (fun l => 𝒢.z.val (ξ l)) (𝒢.exists_complementary_rank_minor v ξ) h_ne_zero_49 h_linIndep_31
  set AffineLieDomainMap : Matrix (Fin r) ι 𝒢.K := Matrix.of fun i l => v i (ξ l) * (ξ l)⁻¹ with h_loc_23711
  have h_mem_517 : ∀ i l, AffineLieDomainMap i l ∈ 𝒢.z.A := fun i l => 𝒢.z.A.mul_mem (h_mem_844 i l) (h_mem_2142 l).1
  have h_loc_4625 : ∀ i l, 𝒢.z.val (AffineLieDomainMap i l) = 𝒢.exists_complementary_rank_minor v ξ i l / 𝒢.z.val (ξ l) := by
    intro i l
    simp only [h_loc_23711, Matrix.of_apply]
    rw [residue_congr_mul 𝒢.z (h_mem_844 i l) (h_mem_2142 l).1, (h_mem_2142 l).2, div_eq_mul_inv]
    rfl
  set M : Matrix (Fin r) (Fin r) 𝒢.K := AffineLieDomainMap.submatrix id J with hM
  have h_mem_252 : ∀ i k, M i k ∈ 𝒢.z.A := fun i k => h_mem_517 i (J k)
  have h_loc_6033 : M.map 𝒢.z.val = jacobian_minor (fun l => 𝒢.z.val (ξ l)) (𝒢.exists_complementary_rank_minor v ξ) J := by
    ext i k
    simp only [hM, Matrix.map_apply, Matrix.submatrix_apply, id, jacobian_minor, Matrix.of_apply]
    exact h_loc_4625 i (J k)
  have h_ne_zero_436 : (M.map 𝒢.z.val).det ≠ 0 := h_loc_6033 ▸ h_arg_9288
  obtain ⟨h_arg_13592, h_arg_2615⟩ := det_nonzero_after_specialization 𝒢.z hz M h_mem_252 h_ne_zero_436
  have h_ne_zero_546 : M.det ≠ 0 := by
    intro h
    have := (det_mem_and_map_1 𝒢.z M h_mem_252).2
    rw [h, place_val_zero] at this
    exact h_ne_zero_436 this.symm
  have h_loc_8730 : IsUnit M.det := isUnit_iff_ne_zero.mpr h_ne_zero_546
  have h_mem_1699 : ∀ l, d (ξ l) ∈ 𝒢.z.A ∧
      𝒢.z.val (d (ξ l)) = ∑ b, (C b : F) * 𝒢.z.val (u b (ξ l)) := by
    intro l
    rw [h_loc_3627]
    have := place_val_linear_combination 𝒢.z Finset.univ (fun b => ((C b : ℚ) : 𝒢.K) * u b (ξ l))
      (fun b _ => 𝒢.z.A.mul_mem (h_loc_21905 _) (h_mem_483 b l))
    refine ⟨this.1, this.2.trans ?_⟩
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [residue_congr_mul 𝒢.z (h_loc_21905 _) (h_mem_483 b l), h_loc_22561]
  have h_mem_2317 : ∀ l, d (ξ l) * (ξ l)⁻¹ ∈ 𝒢.z.A := fun l => 𝒢.z.A.mul_mem (h_mem_1699 l).1 (h_mem_2142 l).1
  choose invariant_forms_comparison h_arg_11417 using fun l => h_arg_10244 (ι' (ξ l))
  set g : Fin r → 𝒢.K := fun k => ((invariant_forms_comparison (J k) : ℚ) : 𝒢.K) - q * (d (ξ (J k)) * (ξ (J k))⁻¹) with hg
  set c₀ : Fin r → 𝒢.K := g ᵥ* M⁻¹ with hc₀
  set G : ι → 𝒢.K := fun l => q * (d (ξ l) * (ξ l)⁻¹) + ∑ i, c₀ i * AffineLieDomainMap i l with hG
  set NormalizedWeightCoordinates : Matrix (Fin r) ι 𝒢.K := M⁻¹ * AffineLieDomainMap with h_loc_4948
  have hgA : ∀ k, g k ∈ 𝒢.z.A := fun k => 𝒢.z.A.sub_mem (h_loc_21905 _) (𝒢.z.A.mul_mem hlo_100 (h_mem_2317 _))
  have h_mem_320 : ∀ i, c₀ i ∈ 𝒢.z.A := fun i => by
    simp only [hc₀, Matrix.vecMul, dotProduct]
    exact 𝒢.z.A.sum_mem fun k _ => 𝒢.z.A.mul_mem (hgA k) (h_arg_13592 k i)
  have h_mem_251 : ∀ l, G l ∈ 𝒢.z.A := fun l => 𝒢.z.A.add_mem (𝒢.z.A.mul_mem hlo_100 (h_mem_2317 l))
    (𝒢.z.A.sum_mem fun i _ => 𝒢.z.A.mul_mem (h_mem_320 i) (h_mem_517 i l))
  have h_mem_1609 : ∀ k l, NormalizedWeightCoordinates k l ∈ 𝒢.z.A := fun k l => by
    rw [h_loc_4948, Matrix.mul_apply]
    exact 𝒢.z.A.sum_mem fun i _ => 𝒢.z.A.mul_mem (h_arg_13592 k i) (h_mem_517 i l)
  have h_loc_15339 : ∀ k l, 𝒢.z.val (NormalizedWeightCoordinates k l) =
      ((jacobian_minor (fun l => 𝒢.z.val (ξ l)) (𝒢.exists_complementary_rank_minor v ξ) J)⁻¹ * 𝒢.exists_complementary_rank_minor v ξ) k l / 𝒢.z.val (ξ l) := by
    intro k l
    have hs := place_val_linear_combination 𝒢.z Finset.univ (fun i => M⁻¹ k i * AffineLieDomainMap i l)
      (fun i _ => 𝒢.z.A.mul_mem (h_arg_13592 k i) (h_mem_517 i l))
    rw [h_loc_4948, Matrix.mul_apply, hs.2, Matrix.mul_apply, Finset.sum_div, ← h_loc_6033, ← h_arg_2615]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [residue_congr_mul 𝒢.z (h_arg_13592 k i) (h_mem_517 i l), h_loc_4625, Matrix.map_apply, mul_div_assoc]
  have hNO : ∀ k l, ι' (NormalizedWeightCoordinates k l) ∈ O := fun k l =>
    ((hO _ (h_mem_1609 k l)).1).mp (by rw [h_loc_15339]; exact h_arg_13701 k l)
  have analytic_condition_9 : AffineLieDomainMap = M * NormalizedWeightCoordinates := by
    rw [h_loc_4948, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h_loc_8730, Matrix.one_mul]
  have h_loc_112 : c₀ ᵥ* M = g := by
    rw [hc₀, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ h_loc_8730, Matrix.vecMul_one]
  have h_loc_21509 : ∀ k, G (J k) = ((invariant_forms_comparison (J k) : ℚ) : 𝒢.K) := by
    intro k
    have h1 : ∑ i, c₀ i * AffineLieDomainMap i (J k) = (c₀ ᵥ* M) k := rfl
    simp only [hG]
    rw [h1, h_loc_112, hg]
    ring
  set C' : Fin r → F := fun i => 𝒢.z.val (c₀ i) / q with hC'
  have h_loc_10308 : ∀ l, 𝒢.z.val (G l) = q * exists_approximation_of_norm_lt C' l := by
    intro l
    have hs := place_val_linear_combination 𝒢.z Finset.univ (fun i => c₀ i * AffineLieDomainMap i l)
      (fun i _ => 𝒢.z.A.mul_mem (h_mem_320 i) (h_mem_517 i l))
    have e1 : 𝒢.z.val (G l) = q * (𝒢.z.val (d (ξ l)) * (𝒢.z.val (ξ l))⁻¹) +
        ∑ i, 𝒢.z.val (c₀ i) * (𝒢.exists_complementary_rank_minor v ξ i l / 𝒢.z.val (ξ l)) := by
      simp only [hG]
      rw [has_value_at_add 𝒢.z (𝒢.z.A.mul_mem hlo_100 (h_mem_2317 l)) hs.1, residue_congr_mul 𝒢.z hlo_100 (h_mem_2317 l), val_nat_cast,
        residue_congr_mul 𝒢.z (h_mem_1699 l).1 (h_mem_2142 l).1, (h_mem_2142 l).2, hs.2]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [residue_congr_mul 𝒢.z (h_mem_320 i) (h_mem_517 i l), h_loc_4625]
    rw [e1, (h_mem_1699 l).2]
    simp only [exists_approximation_of_norm_lt, hC', Matrix.vecMul, dotProduct, Pi.add_apply, Germ.exists_complementary_rank_minor, Matrix.of_apply,
      Function.comp_apply]
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have h_ne_zero_564 : ∀ l, ι' (ξ l) ≠ 0 := fun l => by
    rw [map_ne_zero]
    intro h; apply h_ne_zero_49 l; rw [h, place_val_zero]
  set E : Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K) :=
    (q : AlgebraicClosure 𝒢.K) • D₀ + ∑ i, c i • v' i with hE
  have nonvanishing_on_closed_ball_of_frequently : ∀ l, ι' (ξ l) ∈ 𝒲.H ∧
      O.valuation (E (ι' (ξ l)) / ι' (ξ l) - 𝒲.ch (ι' (ξ l))) < 1 := fun l =>
    (hc l).resolve_left (h_ne_zero_564 l)
  set η : ι → AlgebraicClosure 𝒢.K := fun l => E (ι' (ξ l)) / ι' (ξ l) - 𝒲.ch (ι' (ξ l)) with hη
  have h_loc_6132 : ∀ l, E (ι' (ξ l)) / ι' (ξ l) =
      q * ι' (d (ξ l) * (ξ l)⁻¹) + ∑ i, c i * ι' (AffineLieDomainMap i l) := by
    intro l
    have h1 : E (ι' (ξ l)) = q * ι' (d (ξ l)) + ∑ i, c i * ι' (v i (ξ l)) := by
      simp only [hE, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
      simp [hι', h_loc_8654, hv']
    rw [h1, add_div, Finset.sum_div]
    simp only [h_loc_23711, Matrix.of_apply, map_mul, map_inv₀]
    congr 1
    · field_simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
  have h_loc_6204 : ∀ l, ι' (G l) = q * ι' (d (ξ l) * (ξ l)⁻¹) + ∑ i, ι' (c₀ i) * ι' (AffineLieDomainMap i l) := by
    intro l
    simp only [hG, map_add, map_mul, map_sum, map_natCast]
  set Δ : Fin r → AlgebraicClosure 𝒢.K := fun i => c i - ι' (c₀ i) with hΔ
  have hdiff : ∀ l, E (ι' (ξ l)) / ι' (ξ l) - ι' (G l) = ∑ i, Δ i * ι' (AffineLieDomainMap i l) := by
    intro l
    rw [h_loc_6132, h_loc_6204]
    simp only [hΔ, sub_mul, Finset.sum_sub_distrib]
    ring
  have h_loc_19723 : ∀ k, ∑ i, Δ i * ι' (M i k) = η (J k) := by
    intro k
    have h1 : ∀ i, M i k = AffineLieDomainMap i (J k) := fun i => rfl
    simp only [h1]
    rw [← hdiff (J k), h_loc_21509 k, map_ratCast, ← h_arg_11417 (J k)]
  have hsplit : ∀ l, ∑ i, Δ i * ι' (AffineLieDomainMap i l) = ∑ k, η (J k) * ι' (NormalizedWeightCoordinates k l) := by
    intro l
    have h1 : ∀ i, AffineLieDomainMap i l = ∑ k, M i k * NormalizedWeightCoordinates k l := fun i => by
      rw [analytic_condition_9, Matrix.mul_apply]
    simp only [h1, map_sum, map_mul, ← h_loc_19723, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have h_loc_3471 : ∀ l, ι' (G l) = 𝒲.ch (ι' (ξ l)) + (η l - ∑ k, η (J k) * ι' (NormalizedWeightCoordinates k l)) := by
    intro l
    rw [← hsplit, ← hdiff]
    simp only [hη]
    ring
  have eval2_smul_of_is_homogeneous : ∀ l, O.valuation (η l - ∑ k, η (J k) * ι' (NormalizedWeightCoordinates k l)) < 1 := by
    intro l
    have h1 : ∀ k, O.valuation (η (J k) * ι' (NormalizedWeightCoordinates k l)) < 1 := fun k => by
      rw [map_mul]
      calc O.valuation (η (J k)) * O.valuation (ι' (NormalizedWeightCoordinates k l)) ≤ O.valuation (η (J k)) * 1 := by
            gcongr
            exact O.valuation_le_one ⟨_, hNO k l⟩
        _ < 1 := by rw [mul_one]; exact (nonvanishing_on_closed_ball_of_frequently (J k)).2
    have h2 := Valuation.map_sum_lt O.valuation one_ne_zero (s := Finset.univ) (fun k _ => h1 k)
    calc O.valuation (η l - ∑ k, η (J k) * ι' (NormalizedWeightCoordinates k l))
        ≤ max (O.valuation (η l)) (O.valuation (∑ k, η (J k) * ι' (NormalizedWeightCoordinates k l))) :=
          Valuation.map_sub _ _ _
      _ < 1 := max_lt (nonvanishing_on_closed_ball_of_frequently l).2 h2
  refine ⟨C', fun l => ⟨?_, ?_⟩⟩
  · rw [← h_loc_10308 l, (hO _ (h_mem_251 l)).1, h_loc_3471 l]
    exact O.add_mem _ _ (𝒲.integral _ (nonvanishing_on_closed_ball_of_frequently l).1) (O.mem_of_valuation_le_one _ (eval2_smul_of_is_homogeneous l).le)
  · intro e he
    have hch := ((hO (ξ l) (h_mem_2277 l)).2.2 e he).2
    have hA2 : G l - (((q * ρ * e : ℚ)) : 𝒢.K) ∈ 𝒢.z.A := 𝒢.z.A.sub_mem (h_mem_251 l) (h_loc_21905 _)
    have polynomial_span_condition_holds : 𝒢.z.val (G l - (((q * ρ * e : ℚ)) : 𝒢.K)) = q * (exists_approximation_of_norm_lt C' l - ρ * e) := by
      rw [val_sub_1 𝒢.z (h_mem_251 l) (h_loc_21905 _), h_loc_10308, h_loc_22561]
      push_cast
      ring
    rw [← polynomial_span_condition_holds, (hO _ hA2).2.1, map_sub, map_ratCast, ← hch, h_loc_3471 l]
    simpa using eval2_smul_of_is_homogeneous l

end w_arith.V.number_field_polynomial_2
