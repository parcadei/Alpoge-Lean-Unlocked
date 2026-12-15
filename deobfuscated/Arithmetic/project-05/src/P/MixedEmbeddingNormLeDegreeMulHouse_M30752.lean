module
public import P.AuxiliaryCondition_M10469
public import P.ValuationNatEqPowPadicVal_M20082

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc.CommonModulusApproximation_1
open Polynomial NumberField IsDedekindDomain w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.Loc

section Eval
variable {γ ι L : Type} [Field L] [CharZero L] (c : γ → ℤ) (t : ι → ℚ)

theorem algebra_map_comp_residue_map : (algebraMap ℚ L).comp (normalized_residue_map c t) = normalized_residue_map c (fun l => (t l : L)) := by
  refine MvPolynomial.ringHom_ext (fun r => by simp [normalized_residue_map]) (fun i => ?_)
  cases i <;> simp [normalized_residue_map]

theorem normalized_residue_map_cast (p : MvPolynomial (γ ⊕ ι) ℤ) : normalized_residue_map c (fun l => (t l : L)) p = ((normalized_residue_map c t p : ℚ) : L) := by
  rw [← algebra_map_comp_residue_map c t, RingHom.comp_apply, eq_ratCast]

theorem normalized_residue_map_base_change (p : (MvPolynomial (γ ⊕ ι) ℤ)[X]) :
    (p.map (normalized_residue_map c t)).map (algebraMap ℚ L) = p.map (normalized_residue_map c (fun l => (t l : L))) := by
  rw [Polynomial.map_map, algebra_map_comp_residue_map]

theorem evaluation_residue_compatibility (p : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (y : L) :
    (p.map (normalized_residue_map c t)).eval₂ (algebraMap ℚ L) y = residue_weighted_subobject c (fun l => (t l : L)) y p := by
  rw [eval₂_map, algebra_map_comp_residue_map]; rfl

theorem map_residue_weighted_subobject_1 (p : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (y : L) :
    aeval y (p.map (normalized_residue_map c t)) = residue_weighted_subobject c (fun l => (t l : L)) y p := by
  rw [aeval_def, evaluation_residue_compatibility]
end Eval

section Roots
variable {L : Type} [Field L] [DecidableEq L]

theorem eq_prod_linear_of_roots_nodup {p : L[X]} (hm : p.Monic) (hs : p.Splits) (hn : p.roots.Nodup) :
    p = ∏ a : p.roots.toFinset, (X - C (a : L)) := by
  have e : (∏ a : p.roots.toFinset, (X - C (a : L))) = ∏ a ∈ p.roots.toFinset, (X - C a) :=
    Finset.prod_coe_sort p.roots.toFinset (fun a : L => (X - C a : L[X]))
  rw [e, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hn]
  exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (splits_iff_card_roots.1 hs)).symm

theorem roots_nodup_of_derivative_ne_zero {p : L[X]} (hp : p ≠ 0) (h : ∀ a, p.IsRoot a → (derivative p).eval a ≠ 0) :
    p.roots.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  rw [count_roots]
  by_contra hlt
  obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot hp).1 (not_le.1 hlt)
  exact h a h1 h2

theorem distinct_roots_card_le_nat_degree (p : L[X]) : p.roots.toFinset.card ≤ p.natDegree :=
  (Multiset.toFinset_card_le _).trans (card_roots' p)
end Roots

section Val
variable {L : Type} [Field L] [NumberField L]

theorem valuation_le_one_of_is_integral_of_bounded (w : IntegralFieldRealization L) {x : L} (hx : IsIntegral ℤ x) : w.valuation L x ≤ 1 :=
  w.valuation_le_one (⟨x, hx⟩ : 𝓞 L)

theorem is_integral_mul_of_dvd {K V : ℕ} (h : K ∣ V) {x : L} (hx : IsIntegral ℤ ((K : L) * x)) :
    IsIntegral ℤ ((V : L) * x) := by
  obtain ⟨m, rfl⟩ := h
  have := (isIntegral_natCast m : IsIntegral ℤ (m : L)).mul hx
  rw [Nat.cast_mul]
  convert this using 1
  ring

theorem integral_scaled_quotient {K N U : ℕ} (hU : 0 < U) {b d : L} (hd : d ≠ 0) (hb : IsIntegral ℤ ((K : L) * b))
    (hN : IsIntegral ℤ ((N : L) / ((U : L) * d))) : IsIntegral ℤ (((K * N : ℕ) : L) * (b / d)) := by
  have hU' : (U : L) ≠ 0 := Nat.cast_ne_zero.2 hU.ne'
  have := ((isIntegral_natCast U : IsIntegral ℤ (U : L)).mul hb).mul hN
  convert this using 1
  push_cast
  field_simp

theorem valuation_prime_pow_le {w : IntegralFieldRealization L} {q N V : ℕ} (hw : Over w q) (hN : 0 < N) (hV : 0 < V) (h_loc_19944 : N ∣ V)
    {x : L} (hx : x ≠ 0) (h_le_3333 : IsIntegral ℤ ((N : L) / x)) :
    w.valuation L ((q : L) ^ padicValNat q V) ≤ w.valuation L x := by
  have hle : padicValNat q N ≤ padicValNat q V := by
    rw [← Nat.factorization_def N hw.1, ← Nat.factorization_def V hw.1]
    exact (Nat.factorization_le_iff_dvd hN.ne' hV.ne').2 h_loc_19944 q
  have tangent_size_one_of_height_axioms : w.valuation L (q : L) ≤ 1 := valuation_le_one_of_is_integral_of_bounded w (isIntegral_natCast q : IsIntegral ℤ (q : L))
  calc w.valuation L ((q : L) ^ padicValNat q V) = w.valuation L (q : L) ^ padicValNat q V := map_pow _ _ _
    _ ≤ w.valuation L (q : L) ^ padicValNat q N := pow_le_pow_right_of_le_one' tangent_size_one_of_height_axioms hle
    _ = w.valuation L (N : L) := (valuation_nat_eq_pow_padic_val hw hN.ne').symm
    _ = w.valuation L x * w.valuation L ((N : L) / x) := by rw [← map_mul, mul_div_cancel₀ _ hx]
    _ ≤ w.valuation L x := mul_le_of_le_one_right' (valuation_le_one_of_is_integral_of_bounded w h_le_3333)

theorem valuation_mul_le_of_mem {w : IntegralFieldRealization L} {u : L} (hu : IsIntegral ℤ u) (y : L) :
    w.valuation L (u * y) ≤ w.valuation L y := by
  rw [map_mul]; exact mul_le_of_le_one_left' (valuation_le_one_of_is_integral_of_bounded w hu)
end Val

section House
variable {L : Type} [Field L] [NumberField L]

theorem mixed_embedding_norm_le_degree_mul_house (x : L) (φ : L →+* ℂ) : ‖φ x‖ ≤ house x := norm_le_pi_norm (canonicalEmbedding L x) φ

theorem house_le_of_forall_norm_le {x : L} {B : ℝ} (hB : 0 ≤ B) (h : ∀ φ : L →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun φ => h φ

theorem norm_embedding_nat_mul (V : ℕ) (x : L) (φ : L →+* ℂ) : ‖φ ((V : L) * x)‖ = V * ‖φ x‖ := by
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]

theorem norm_embedding_le_of_house_mul_le {V : ℕ} (hV : 0 < V) {x : L} {B : ℝ} (h : house ((V : L) * x) ≤ B)
    (φ : L →+* ℂ) : ‖φ x‖ ≤ B := by
  have h1 : ‖φ ((V : L) * x)‖ ≤ B := (mixed_embedding_norm_le_degree_mul_house _ φ).trans h
  rw [norm_embedding_nat_mul] at h1
  have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast hV
  nlinarith [norm_nonneg (φ x)]

theorem exp_lower_bound_of_scaled {V : ℕ} {a b : ℝ} (polynomial_degree_condition_holds_11 : (V : ℝ) ≤ Real.exp a) {y : L} (φ : L →+* ℂ)
    (h : Real.exp (-b) ≤ ‖φ ((V : L) * y)‖) : Real.exp (-(b + a)) ≤ ‖φ y‖ := by
  rw [norm_embedding_nat_mul] at h
  have h2 : Real.exp (-b) ≤ Real.exp a * ‖φ y‖ := h.trans (mul_le_mul_of_nonneg_right polynomial_degree_condition_holds_11 (norm_nonneg _))
  rw [neg_add, Real.exp_add]
  calc Real.exp (-b) * Real.exp (-a) ≤ Real.exp a * ‖φ y‖ * Real.exp (-a) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = ‖φ y‖ := by rw [mul_comm (Real.exp a), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
end House

section Real

theorem le_exp_of_log_le_2 {V : ℕ} (hV : 0 < V) {a : ℝ} (h : Real.log V ≤ a) : (V : ℝ) ≤ Real.exp a := by
  rw [← Real.exp_log (Nat.cast_pos.2 hV)]; exact Real.exp_le_exp.2 h

theorem div_le_exp_add {u v a b : ℝ} (hu : u ≤ Real.exp a) (wed_100 : Real.exp (-b) ≤ v) : u / v ≤ Real.exp (a + b) := by
  have height_cons_one_le_sum : 0 < v := (Real.exp_pos _).trans_le wed_100
  calc u / v ≤ Real.exp a / v := div_le_div_of_nonneg_right hu height_cons_one_le_sum.le
    _ ≤ Real.exp a / Real.exp (-b) := div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) wed_100
    _ = Real.exp (a + b) := by rw [← Real.exp_sub, sub_neg_eq_add]

theorem exp_neg_add_le_div {u v a b : ℝ} (hu : Real.exp (-a) ≤ u) (height_cons_one_le_sum : 0 < v) (wed_100 : v ≤ Real.exp b) :
    Real.exp (-(a + b)) ≤ u / v := by
  calc Real.exp (-(a + b)) = Real.exp (-a) / Real.exp b := by rw [neg_add, Real.exp_add, Real.exp_neg b, div_eq_mul_inv]
    _ ≤ Real.exp (-a) / v := div_le_div_of_nonneg_left (Real.exp_pos _).le height_cons_one_le_sum wed_100
    _ ≤ u / v := div_le_div_of_nonneg_right hu height_cons_one_le_sum.le

theorem log_mul_le_add_log {a b : ℕ} {x y : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : Real.log a ≤ x) (h2 : Real.log b ≤ y) :
    Real.log ((a * b : ℕ) : ℝ) ≤ x + y := by
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 ha.ne') (Nat.cast_ne_zero.2 hb.ne')]; linarith

theorem log_prod_nat_le_sum {ι : Type} (s : Finset ι) {f : ι → ℕ} {b : ι → ℝ} (hf : ∀ i, 0 < f i)
    (h : ∀ i, Real.log (f i) ≤ b i) : Real.log ((∏ i ∈ s, f i : ℕ) : ℝ) ≤ ∑ i ∈ s, b i := by
  rw [Nat.cast_prod, Real.log_prod (fun i _ => Nat.cast_ne_zero.2 (hf i).ne')]
  exact Finset.sum_le_sum fun i _ => h i
end Real

end w_arith.exists_symplectic_action_with_shift.Loc.CommonModulusApproximation_1

namespace w_arith.exists_symplectic_action_with_shift.Loc
open Polynomial NumberField IsDedekindDomain w_arith.exists_symplectic_action_with_shift.Core CommonModulusApproximation_1

theorem dedekind_auxiliary_result : effective_bound_condition_1 := by
  intro h_loc_15771 hNB h_arg_187 γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k g
  classical
  obtain ⟨residue_coordinate_1, hX⟩ := h_loc_15771 γ (σ ⊕ ν) 𝒜.W X k 𝒜.monic.1
  obtain ⟨lie_derivation_defects, hD⟩ := h_loc_15771 γ (σ ⊕ ν) 𝒜.W (C 𝒜.D) k 𝒜.monic.1
  obtain ⟨eB, hB⟩ := h_loc_15771 γ (σ ⊕ ν) 𝒜.W (𝒜.be g) k 𝒜.monic.1
  choose split_variable_equiv hY using fun j => h_loc_15771 γ (σ ⊕ ν) 𝒜.W (𝒜.y g j) k 𝒜.monic.1
  choose projection_relations_vanish hR using fun i => h_loc_15771 γ (σ ⊕ ν) (𝒜.prime_ideal_matrix_lift g i) X k (𝒜.monic.2 g i)
  choose eZ int_109 using fun i => h_loc_15771 γ (σ ⊕ ν) (𝒜.prime_ideal_matrix_lift g i) (𝒜.adjoint_conjugate_bracket_coordinates g i) k (𝒜.monic.2 g i)
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = residue_coordinate_1 + lie_derivation_defects + eB + ∑ j, split_variable_equiv j + ∑ i, projection_relations_vanish i + ∑ i, eZ i := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = E + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * δ * (E + 1) := ⟨_, rfl⟩
  refine ⟨e, ?_⟩
  intro J c t L _ _ _ ϑ exists_ad_nilpotent_eigenvector_of_row_pairings
  obtain ⟨blo_104, hc, ht⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings.size
  obtain ⟨h_arg_6804, hWs, h_arg_5096, theta_pos_1⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings.field
  obtain ⟨h_arg_197, hD0, hsep⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings.statement_proved_2
  have hfin : Module.finrank ℚ L ≤ δ := by rw [← IsGalois.card_aut_eq_finrank ℚ L]; exact h_arg_6804
  have h_loc_16021 : (0 : ℝ) ≤ J := by linarith
  obtain ⟨VX, h_arg_14726, h_arg_7108, h_le_6203⟩ := hX J c t blo_104 hc ht
  obtain ⟨vector_field_derivation_commutator, h_ne_zero_378, h_arg_10859, h_loc_10553⟩ := hD J c t blo_104 hc ht
  obtain ⟨fiber_reduction_term, h_arg_803, h_arg_8168, h_loc_5647⟩ := hB J c t blo_104 hc ht
  choose h_arg_7383 h_arg_7609 h_arg_9151 h_le_924 using fun j => hY j J c t blo_104 hc ht
  choose h_loc_12788 h_arg_13207 h_arg_9877 h_loc_18732 using fun i => hR i J c t blo_104 hc ht
  choose h_loc_14942 h_arg_6538 h_arg_10040 h_le_6061 using fun i => int_109 i J c t blo_104 hc ht
  have h_le_6417 : normalized_residue_map c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) 𝒜.D = ((normalized_residue_map c t 𝒜.D : ℚ) : L) := normalized_residue_map_cast c t 𝒜.D
  have h_loc_985 : ((normalized_residue_map c t 𝒜.D : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.2 hD0
  have iX : ∀ y : L, residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) y 𝒜.W = 0 →
      IsIntegral ℤ ((VX : L) * y) ∧ house ((VX : L) * y) ≤ Real.exp (residue_coordinate_1 * J) := by
    intro y hy
    have h := h_le_6203 L y hy
    rwa [show residue_weighted_subobject c (fun l => (t l : L)) y (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) = y from eval₂_X _ _] at h
  have iR : ∀ i (y : L), residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) y (𝒜.prime_ideal_matrix_lift g i) = 0 →
      IsIntegral ℤ ((h_loc_12788 i : L) * y) ∧ house ((h_loc_12788 i : L) * y) ≤ Real.exp (projection_relations_vanish i * J) := by
    intro i y hy
    have h := h_loc_18732 i L y hy
    rwa [show residue_weighted_subobject c (fun l => (t l : L)) y (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) = y from eval₂_X _ _] at h
  have finite_configuration_data : IsIntegral ℤ ((vector_field_derivation_commutator : L) * ((normalized_residue_map c t 𝒜.D : ℚ) : L)) ∧
      house ((vector_field_derivation_commutator : L) * ((normalized_residue_map c t 𝒜.D : ℚ) : L)) ≤ Real.exp (lie_derivation_defects * J) := by
    have h := h_loc_10553 L ϑ theta_pos_1
    rwa [show residue_weighted_subobject c (fun l => (t l : L)) ϑ (C 𝒜.D) = ((normalized_residue_map c t 𝒜.D : ℚ) : L) from
      (eval₂_C _ _).trans (normalized_residue_map_cast c t 𝒜.D)] at h
  obtain ⟨auxiliary_coefficient_polynomial, h_loc_19122⟩ : ∃ P : L[X], P = 𝒜.W.map (normalized_residue_map c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L)) := ⟨_, rfl⟩
  obtain ⟨theta_conjugation_relation, h_loc_14038⟩ : ∃ P : ζ → L[X], P = fun i => (𝒜.prime_ideal_matrix_lift g i).map (normalized_residue_map c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L)) := ⟨_, rfl⟩
  have h_monic_24 : auxiliary_coefficient_polynomial.Monic := by rw [h_loc_19122]; exact 𝒜.monic.1.map _
  have h_monic_6 : ∀ i, (theta_conjugation_relation i).Monic := fun i => by rw [h_loc_14038]; exact (𝒜.monic.2 g i).map _
  have h_loc_14172 : auxiliary_coefficient_polynomial.Splits := by rw [h_loc_19122]; exact hWs
  have h_loc_14591 : ∀ i, (theta_conjugation_relation i).Splits := fun i => by rw [h_loc_14038]; exact h_arg_5096 g i
  have h_iff_33 : ∀ y, y ∈ auxiliary_coefficient_polynomial.roots ↔ residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) y 𝒜.W = 0 := by
    intro y; rw [mem_roots h_monic_24.ne_zero, IsRoot.def, h_loc_19122, eval_map]; rfl
  have h_iff_16 : ∀ i y, y ∈ (theta_conjugation_relation i).roots ↔ residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) y (𝒜.prime_ideal_matrix_lift g i) = 0 := by
    intro i y; rw [mem_roots (h_monic_6 i).ne_zero, IsRoot.def, h_loc_14038, eval_map]; rfl
  have h_loc_7797 : IsUnit (normalized_residue_map c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) 𝒜.D) := by rw [h_le_6417]; exact isUnit_iff_ne_zero.2 h_loc_985
  have h_loc_9501 : auxiliary_coefficient_polynomial.roots.Nodup := by
    refine roots_nodup_of_derivative_ne_zero h_monic_24.ne_zero fun y hy => ?_
    have hy' : residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) y 𝒜.W = 0 := (h_iff_33 y).1 ((mem_roots h_monic_24.ne_zero).2 hy)
    rw [h_loc_19122, derivative_map, eval_map]
    exact ((h_arg_197 L (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) y h_loc_7797 hy').1).ne_zero
  have h_loc_11056 : ∀ i, (theta_conjugation_relation i).roots.Nodup := by
    intro i
    refine nodup_roots ?_
    have h := Polynomial.Separable.map (f := algebraMap ℚ L) (hsep g i)
    rw [normalized_residue_map_base_change] at h
    rw [h_loc_14038]; exact h
  obtain ⟨A, hA⟩ : ∃ s : Finset L, s = auxiliary_coefficient_polynomial.roots.toFinset := ⟨_, rfl⟩
  obtain ⟨adjoin_complex_parameters, h_mem_2178⟩ : ∃ s : ζ → Finset L, s = fun i => (theta_conjugation_relation i).roots.toFinset := ⟨_, rfl⟩
  have h_iff_13 : ∀ y, y ∈ A ↔ residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) y 𝒜.W = 0 := by
    intro y; simp only [hA, Multiset.mem_toFinset, h_iff_33]
  have h_loc_12020 : ∀ i y, y ∈ adjoin_complex_parameters i ↔ residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) y (𝒜.prime_ideal_matrix_lift g i) = 0 := by
    intro i y; simp only [h_mem_2178, Multiset.mem_toFinset, h_iff_16]
  have h_loc_7619 : Fintype.card A ≤ δ := by
    rw [Fintype.card_coe, hA]
    refine (distinct_roots_card_le_nat_degree auxiliary_coefficient_polynomial).trans ?_
    rw [h_loc_19122]; exact natDegree_map_le.trans exists_ad_nilpotent_eigenvector_of_row_pairings.deg.1
  have h_loc_22474 : ∀ i, Fintype.card (adjoin_complex_parameters i) ≤ δ := by
    intro i
    rw [Fintype.card_coe, h_mem_2178]
    refine (distinct_roots_card_le_nat_degree (theta_conjugation_relation i)).trans ?_
    rw [h_loc_14038]; exact natDegree_map_le.trans (exists_ad_nilpotent_eigenvector_of_row_pairings.deg.2 g i)
  have h_le_6582 : ∀ i (a : A), residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) (a : L) (𝒜.exists_rational_intertwiner_of_weight_vanishing g i) ∈ adjoin_complex_parameters i := fun i a =>
    (h_loc_12020 i _).2 ((h_arg_197 L (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) a h_loc_7797 ((h_iff_13 a).1 a.2)).2 g i)
  obtain ⟨S, h_loc_9853, h_arg_5523⟩ : ∃ S : (exists_finite_lie_representatives 𝒜 g c t).WeightFiltrationSplitting (algebraMap ℚ L) A (fun i => adjoin_complex_parameters i),
      (∀ a, S.Θ a = a) ∧ (∀ i σ', S.ρ i σ' = σ') := by
    refine ⟨⟨(fun a => (a : L)), (fun i σ' => (σ' : L)), (fun i a => ⟨_, h_le_6582 i a⟩),
      ⟨Subtype.val_injective, fun i => Subtype.val_injective⟩, ⟨?_, fun i => ?_⟩,
      (fun i a => evaluation_residue_compatibility c t (𝒜.exists_rational_intertwiner_of_weight_vanishing g i) (a : L))⟩, fun _ => rfl, fun _ _ => rfl⟩
    · exact ((normalized_residue_map_base_change c t 𝒜.W).trans h_loc_19122.symm).trans (by subst hA; exact eq_prod_linear_of_roots_nodup h_monic_24 h_loc_14172 h_loc_9501)
    · exact ((normalized_residue_map_base_change c t (𝒜.prime_ideal_matrix_lift g i)).trans (congrFun h_loc_14038 i).symm).trans
        (by subst h_mem_2178; exact eq_prod_linear_of_roots_nodup (h_monic_6 i) (h_loc_14591 i) (h_loc_11056 i))
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((E : ℝ) + 1) * J := ⟨_, rfl⟩
  have h_ne_zero_173 : 0 ≤ H := by rw [hH]; exact mul_nonneg (by positivity) h_loc_16021
  have hK0 : 0 ≤ (δ : ℝ) * H := mul_nonneg (Nat.cast_nonneg _) h_ne_zero_173
  have h_le_6873 : ∀ a : ℕ, a ≤ E → (a : ℝ) * J ≤ E * J := fun a ha =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast ha) h_loc_16021
  have h_loc_21137 : ∀ a : ℕ, a ≤ E → Real.exp (a * J) + Real.exp (a * J) ≤ Real.exp H := by
    intro a ha
    have h2 : (2 : ℝ) ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
    have h3 : Real.exp (a * J) * Real.exp J ≤ Real.exp H := by
      rw [← Real.exp_add, Real.exp_le_exp, hH]; linarith [h_le_6873 a ha]
    nlinarith [Real.exp_pos (a * J)]
  have h_loc_13055 : ∀ a : ℕ, a ≤ E → Real.exp (a * J) ≤ Real.exp H := fun a ha =>
    le_trans (by linarith [Real.exp_pos (a * J)]) (h_loc_21137 a ha)
  have hYE : ∀ j, split_variable_equiv j + lie_derivation_defects ≤ E := fun j => by
    have h : split_variable_equiv j ≤ ∑ j, split_variable_equiv j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hRE : ∀ i, projection_relations_vanish i ≤ E := fun i => by
    have h : projection_relations_vanish i ≤ ∑ i, projection_relations_vanish i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have h_loc_11651 : ∀ i, eZ i + lie_derivation_defects ≤ E := fun i => by
    have h : eZ i ≤ ∑ i, eZ i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have h_mem_1609 : ∀ p : A × A, ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ (p.1 ≠ p.2 →
      IsIntegral ℤ ((N : L) / ((VX : L) * ((p.1 : L) - p.2))) ∧
      ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ ((VX : L) * ((p.1 : L) - p.2))‖) := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, by rw [Nat.cast_one, Real.log_one]; exact hK0, fun h => absurd hp h⟩
    · have h1 := iX p.1 ((h_iff_13 _).1 p.1.2)
      have h2 := iX p.2 ((h_iff_13 _).1 p.2.2)
      have hint : IsIntegral ℤ ((VX : L) * ((p.1 : L) - p.2)) := by rw [mul_sub]; exact h1.1.sub h2.1
      have eva_108 : (VX : L) * ((p.1 : L) - p.2) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 h_arg_14726.ne') (sub_ne_zero.2 fun h => hp (Subtype.ext h))
      have h_loc_2362 : house ((VX : L) * ((p.1 : L) - p.2)) ≤ Real.exp H := by
        refine house_le_of_forall_norm_le (Real.exp_pos _).le fun φ => ?_
        rw [mul_sub, map_sub]
        refine (norm_sub_le _ _).trans ((add_le_add ((mixed_embedding_norm_le_degree_mul_house _ φ).trans h1.2)
          ((mixed_embedding_norm_le_degree_mul_house _ φ).trans h2.2)).trans (h_loc_21137 residue_coordinate_1 (by omega)))
      obtain ⟨N, lie_103, h_loc_6076, h_loc_11437, h_lt_1106⟩ := hNB L δ _ H hfin hint eva_108 h_ne_zero_173 h_loc_2362
      exact ⟨N, lie_103, h_loc_6076, fun _ => ⟨h_loc_11437, h_lt_1106⟩⟩
  choose is_double_indexing h_ne_zero_411 h_arg_4279 h_mem_1609 using h_mem_1609
  have h_loc_19003 : ∀ i (p : adjoin_complex_parameters i × adjoin_complex_parameters i), ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ (p.1 ≠ p.2 →
      IsIntegral ℤ ((N : L) / ((h_loc_12788 i : L) * ((p.1 : L) - p.2))) ∧
      ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ ((h_loc_12788 i : L) * ((p.1 : L) - p.2))‖) := by
    intro i p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, by rw [Nat.cast_one, Real.log_one]; exact hK0, fun h => absurd hp h⟩
    · have h1 := iR i p.1 ((h_loc_12020 i _).1 p.1.2)
      have h2 := iR i p.2 ((h_loc_12020 i _).1 p.2.2)
      have hint : IsIntegral ℤ ((h_loc_12788 i : L) * ((p.1 : L) - p.2)) := by rw [mul_sub]; exact h1.1.sub h2.1
      have eva_108 : (h_loc_12788 i : L) * ((p.1 : L) - p.2) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 (h_arg_13207 i).ne') (sub_ne_zero.2 fun h => hp (Subtype.ext h))
      have h_loc_2362 : house ((h_loc_12788 i : L) * ((p.1 : L) - p.2)) ≤ Real.exp H := by
        refine house_le_of_forall_norm_le (Real.exp_pos _).le fun φ => ?_
        rw [mul_sub, map_sub]
        refine (norm_sub_le _ _).trans ((add_le_add ((mixed_embedding_norm_le_degree_mul_house _ φ).trans h1.2)
          ((mixed_embedding_norm_le_degree_mul_house _ φ).trans h2.2)).trans (h_loc_21137 (projection_relations_vanish i) (hRE i)))
      obtain ⟨N, lie_103, h_loc_6076, h_loc_11437, h_lt_1106⟩ := hNB L δ _ H hfin hint eva_108 h_ne_zero_173 h_loc_2362
      exact ⟨N, lie_103, h_loc_6076, fun _ => ⟨h_loc_11437, h_lt_1106⟩⟩
  choose analytic_function_subring h_le_4224 h_arg_10263 h_loc_19003 using h_loc_19003
  obtain ⟨polynomial_witness_bound, h_arg_6210, h_arg_6880, h_arg_1910, h_arg_6276⟩ := hNB L δ _ H hfin finite_configuration_data.1
    (mul_ne_zero (Nat.cast_ne_zero.2 h_ne_zero_378.ne') h_loc_985) h_ne_zero_173 (finite_configuration_data.2.trans (h_loc_13055 lie_derivation_defects (by omega)))
  have mem_period_index_set := h_loc_5647 L ϑ theta_pos_1
  have h_ne_zero_1175 : residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) ϑ (𝒜.be g) ≠ 0 := fun h => exists_ad_nilpotent_eigenvector_of_row_pairings.ne g (by
    show residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) ϑ (𝒜.be g) / normalized_residue_map c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) 𝒜.D = 0
    rw [h, zero_div])
  have h_loc_768 : (vector_field_derivation_commutator : ℝ) ≤ Real.exp (lie_derivation_defects * J) := le_exp_of_log_le_2 h_ne_zero_378 h_arg_10859
  have h_loc_11823 : (fiber_reduction_term : ℝ) ≤ Real.exp (eB * J) := le_exp_of_log_le_2 h_arg_803 h_arg_8168
  have h_loc_16744 : ∀ φ : L →+* ℂ, ‖φ ((vector_field_derivation_commutator : L) * ((fiber_reduction_term : L) * residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) ϑ (𝒜.be g)))‖ ≤
      Real.exp ((lie_derivation_defects + eB : ℕ) * J) := by
    intro φ
    rw [norm_embedding_nat_mul, Nat.cast_add, add_mul, Real.exp_add]
    exact mul_le_mul h_loc_768 ((mixed_embedding_norm_le_degree_mul_house _ φ).trans mem_period_index_set.2) (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨mul_pair_matrix_eq_mul_single, h_le_5380, h_arg_13814, h_arg_1038, h_arg_7852⟩ := hNB L δ _ H hfin ((isIntegral_natCast vector_field_derivation_commutator : IsIntegral ℤ (vector_field_derivation_commutator : L)).mul mem_period_index_set.1)
    (mul_ne_zero (Nat.cast_ne_zero.2 h_ne_zero_378.ne') (mul_ne_zero (Nat.cast_ne_zero.2 h_arg_803.ne') h_ne_zero_1175)) h_ne_zero_173
    (house_le_of_forall_norm_le (Real.exp_pos _).le fun φ => (h_loc_16744 φ).trans (h_loc_13055 _ (by omega)))
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = VX * vector_field_derivation_commutator * fiber_reduction_term * (∏ j, h_arg_7383 j) * (∏ i, h_loc_12788 i) * (∏ i, h_loc_14942 i) *
      (polynomial_witness_bound * mul_pair_matrix_eq_mul_single * (∏ p, is_double_indexing p) * ∏ i, ∏ p, analytic_function_subring i p) := ⟨_, rfl⟩
  have self_adjoint_lie_projection_reindex : 0 < ∏ j, h_arg_7383 j := Finset.prod_pos fun j _ => h_arg_7609 j
  have exists_bounded_power_majorant : 0 < ∏ i, h_loc_12788 i := Finset.prod_pos fun i _ => h_arg_13207 i
  have h_lt_1165 : 0 < ∏ i, h_loc_14942 i := Finset.prod_pos fun i _ => h_arg_6538 i
  have is_term_of_coordinate_selection : 0 < ∏ p, is_double_indexing p := Finset.prod_pos fun p _ => h_ne_zero_411 p
  have h_lt_166 : ∀ i, 0 < ∏ p, analytic_function_subring i p := fun i => Finset.prod_pos fun p _ => h_le_4224 i p
  have h_lt_1194 : 0 < ∏ i, ∏ p, analytic_function_subring i p := Finset.prod_pos fun i _ => h_lt_166 i
  have p1 : 0 < VX * vector_field_derivation_commutator := Nat.mul_pos h_arg_14726 h_ne_zero_378
  have p2 : 0 < VX * vector_field_derivation_commutator * fiber_reduction_term := Nat.mul_pos p1 h_arg_803
  have projection_eq_of_bracket_eq_zero : 0 < VX * vector_field_derivation_commutator * fiber_reduction_term * (∏ j, h_arg_7383 j) := Nat.mul_pos p2 self_adjoint_lie_projection_reindex
  have transpose_mul_form_eq_form_mul : 0 < VX * vector_field_derivation_commutator * fiber_reduction_term * (∏ j, h_arg_7383 j) * (∏ i, h_loc_12788 i) := Nat.mul_pos projection_eq_of_bracket_eq_zero exists_bounded_power_majorant
  have closed_pair_orbit_bound : 0 < VX * vector_field_derivation_commutator * fiber_reduction_term * (∏ j, h_arg_7383 j) * (∏ i, h_loc_12788 i) * (∏ i, h_loc_14942 i) := Nat.mul_pos transpose_mul_form_eq_form_mul h_lt_1165
  have bracket_quadratic_form_le : 0 < polynomial_witness_bound * mul_pair_matrix_eq_mul_single := Nat.mul_pos h_arg_6210 h_le_5380
  have definable_formula_exists_arrays : 0 < polynomial_witness_bound * mul_pair_matrix_eq_mul_single * (∏ p, is_double_indexing p) := Nat.mul_pos bracket_quadratic_form_le is_term_of_coordinate_selection
  have eva_104 : 0 < polynomial_witness_bound * mul_pair_matrix_eq_mul_single * (∏ p, is_double_indexing p) * ∏ i, ∏ p, analytic_function_subring i p := Nat.mul_pos definable_formula_exists_arrays h_lt_1194
  have hV0 : 0 < V := by rw [hV]; exact Nat.mul_pos closed_pair_orbit_bound eva_104
  have dX : VX ∣ V := ⟨vector_field_derivation_commutator * fiber_reduction_term * (∏ j, h_arg_7383 j) * (∏ i, h_loc_12788 i) * (∏ i, h_loc_14942 i) *
      (polynomial_witness_bound * mul_pair_matrix_eq_mul_single * (∏ p, is_double_indexing p) * ∏ i, ∏ p, analytic_function_subring i p), by rw [hV]; ring⟩
  have h_le_1636 : fiber_reduction_term * polynomial_witness_bound ∣ V := ⟨VX * vector_field_derivation_commutator * (∏ j, h_arg_7383 j) * (∏ i, h_loc_12788 i) * (∏ i, h_loc_14942 i) *
      (mul_pair_matrix_eq_mul_single * (∏ p, is_double_indexing p) * ∏ i, ∏ p, analytic_function_subring i p), by rw [hV]; ring⟩
  have h_loc_18577 : mul_pair_matrix_eq_mul_single ∣ V := ⟨VX * vector_field_derivation_commutator * fiber_reduction_term * (∏ j, h_arg_7383 j) * (∏ i, h_loc_12788 i) * (∏ i, h_loc_14942 i) *
      (polynomial_witness_bound * (∏ p, is_double_indexing p) * ∏ i, ∏ p, analytic_function_subring i p), by rw [hV]; ring⟩
  have lift_radius : ∀ j, h_arg_7383 j * polynomial_witness_bound ∣ V := fun j => by
    obtain ⟨m, hm⟩ : h_arg_7383 j ∣ ∏ j, h_arg_7383 j := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    exact ⟨VX * vector_field_derivation_commutator * fiber_reduction_term * m * (∏ i, h_loc_12788 i) * (∏ i, h_loc_14942 i) * (mul_pair_matrix_eq_mul_single * (∏ p, is_double_indexing p) * ∏ i, ∏ p, analytic_function_subring i p),
      by rw [hV, hm]; ring⟩
  have hypersurface_presentation_inr : ∀ i, h_loc_12788 i ∣ V := fun i => by
    obtain ⟨m, hm⟩ : h_loc_12788 i ∣ ∏ i, h_loc_12788 i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨VX * vector_field_derivation_commutator * fiber_reduction_term * (∏ j, h_arg_7383 j) * m * (∏ i, h_loc_14942 i) * (polynomial_witness_bound * mul_pair_matrix_eq_mul_single * (∏ p, is_double_indexing p) * ∏ i, ∏ p, analytic_function_subring i p),
      by rw [hV, hm]; ring⟩
  have hermitian_coordinate_derivation : ∀ i, h_loc_14942 i * polynomial_witness_bound ∣ V := fun i => by
    obtain ⟨m, hm⟩ : h_loc_14942 i ∣ ∏ i, h_loc_14942 i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨VX * vector_field_derivation_commutator * fiber_reduction_term * (∏ j, h_arg_7383 j) * (∏ i, h_loc_12788 i) * m * (mul_pair_matrix_eq_mul_single * (∏ p, is_double_indexing p) * ∏ i, ∏ p, analytic_function_subring i p),
      by rw [hV, hm]; ring⟩
  have h_loc_24185 : ∀ p, is_double_indexing p ∣ V := fun p => by
    obtain ⟨m, hm⟩ : is_double_indexing p ∣ ∏ p, is_double_indexing p := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    exact ⟨VX * vector_field_derivation_commutator * fiber_reduction_term * (∏ j, h_arg_7383 j) * (∏ i, h_loc_12788 i) * (∏ i, h_loc_14942 i) * (polynomial_witness_bound * mul_pair_matrix_eq_mul_single * m * ∏ i, ∏ p, analytic_function_subring i p),
      by rw [hV, hm]; ring⟩
  have h_loc_10265 : ∀ i p, analytic_function_subring i p ∣ V := fun i p => by
    obtain ⟨m₁, hm₁⟩ : (∏ p, analytic_function_subring i p) ∣ ∏ i, ∏ p, analytic_function_subring i p := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨m₂, hm₂⟩ : analytic_function_subring i p ∣ ∏ p, analytic_function_subring i p := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    exact ⟨VX * vector_field_derivation_commutator * fiber_reduction_term * (∏ j, h_arg_7383 j) * (∏ i, h_loc_12788 i) * (∏ i, h_loc_14942 i) * (polynomial_witness_bound * mul_pair_matrix_eq_mul_single * (∏ p, is_double_indexing p) * (m₂ * m₁)),
      by rw [hV, hm₁, hm₂]; ring⟩
  have hsq : ∀ s : Finset L, Fintype.card s ≤ δ → ∑ _p : s × s, (δ : ℝ) * H ≤ δ ^ 2 * (δ * H) := by
    intro s hs
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hK0
    rw [sq]; exact_mod_cast Nat.mul_le_mul hs hs
  have submodule_independence : ∑ i, ∑ _p : adjoin_complex_parameters i × adjoin_complex_parameters i, (δ : ℝ) * H ≤ Fintype.card ζ * δ ^ 2 * (δ * H) := by
    calc ∑ i, ∑ _p : adjoin_complex_parameters i × adjoin_complex_parameters i, (δ : ℝ) * H ≤ ∑ _i : ζ, (δ : ℝ) ^ 2 * (δ * H) :=
          Finset.sum_le_sum fun i _ => hsq (adjoin_complex_parameters i) (h_loc_22474 i)
      _ = Fintype.card ζ * δ ^ 2 * (δ * H) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_loc_23715 : (E : ℝ) * J = residue_coordinate_1 * J + lie_derivation_defects * J + eB * J + ∑ j, (split_variable_equiv j : ℝ) * J + ∑ i, (projection_relations_vanish i : ℝ) * J +
      ∑ i, (eZ i : ℝ) * J := by
    rw [hE, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]; push_cast; ring
  have h_le_4389 : Real.log V ≤ E * J + (2 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * (δ * H) := by
    have l1 := log_mul_le_add_log transpose_mul_form_eq_form_mul h_lt_1165 (log_mul_le_add_log projection_eq_of_bracket_eq_zero exists_bounded_power_majorant (log_mul_le_add_log p2 self_adjoint_lie_projection_reindex (log_mul_le_add_log p1 h_arg_803
      (log_mul_le_add_log h_arg_14726 h_ne_zero_378 h_arg_7108 h_arg_10859) h_arg_8168) (log_prod_nat_le_sum Finset.univ h_arg_7609 h_arg_9151))
      (log_prod_nat_le_sum Finset.univ h_arg_13207 h_arg_9877)) (log_prod_nat_le_sum Finset.univ h_arg_6538 h_arg_10040)
    have exists_square_decomposition_of_quartic := log_mul_le_add_log definable_formula_exists_arrays h_lt_1194 (log_mul_le_add_log bracket_quadratic_form_le is_term_of_coordinate_selection (log_mul_le_add_log h_arg_6210 h_le_5380 h_arg_6880 h_arg_13814)
      (log_prod_nat_le_sum Finset.univ h_ne_zero_411 h_arg_4279))
      (log_prod_nat_le_sum Finset.univ h_lt_166 fun i => log_prod_nat_le_sum Finset.univ (h_le_4224 i) (h_arg_10263 i))
    have l := log_mul_le_add_log closed_pair_orbit_bound eva_104 l1 exists_square_decomposition_of_quartic
    rw [← hV] at l
    have hA2 := hsq A h_loc_7619
    linarith
  have h_loc_991 : (e : ℝ) * J = E * J + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * (δ * H) := by
    rw [he, hH]; push_cast; ring
  have h_loc_16179 : (1 : ℝ) ≤ 3 + δ ^ 2 + Fintype.card ζ * δ ^ 2 := by
    have h1 : (0 : ℝ) ≤ Fintype.card ζ * δ ^ 2 := by positivity
    nlinarith [sq_nonneg (δ : ℝ)]
  have h_loc_3471 : ∀ a : ℕ, a ≤ E → (a : ℝ) * J + δ * H ≤ e * J := by
    intro a ha
    rw [h_loc_991]
    have := mul_le_mul_of_nonneg_right h_loc_16179 hK0
    linarith [h_le_6873 a ha]
  have h_loc_10070 : ∀ τ : L →+* ℂ, Real.exp (-(δ * H + lie_derivation_defects * J)) ≤ ‖τ ((normalized_residue_map c t 𝒜.D : ℚ) : L)‖ :=
    fun τ => exp_lower_bound_of_scaled h_loc_768 τ (h_arg_6276 τ)
  refine ⟨A, fun i => adjoin_complex_parameters i, inferInstance, fun i => inferInstance, fun i => inferInstance, S,
    ⟨ϑ, (h_iff_13 ϑ).2 theta_pos_1⟩, V, h_loc_9853 _, h_loc_7619, h_loc_22474, hV0, ?_, ?_, ?_⟩
  · rw [h_loc_991]; linarith [h_le_4389]
  · intro w q hw
    dsimp only [exists_finite_lie_representatives, Bounded_1]
    simp only [h_loc_9853, h_arg_5523, map_residue_weighted_subobject_1]
    refine ⟨⟨fun a => ?_, fun a a' h_le_8769 => ?_⟩, fun i => ⟨fun σ' => ?_, fun σ' σ'' hσ => ?_⟩,
      fun a => ⟨?_, fun j => ?_⟩, fun i σ' => ?_, ?_⟩
    · exact h_arg_187 L w q V _ hw hV0 (is_integral_mul_of_dvd dX (iX a ((h_iff_13 _).1 a.2)).1)
    · exact (valuation_prime_pow_le hw (h_ne_zero_411 (a, a')) hV0 (h_loc_24185 (a, a'))
        (mul_ne_zero (Nat.cast_ne_zero.2 h_arg_14726.ne') (sub_ne_zero.2 fun h => h_le_8769 (Subtype.ext h)))
        (h_mem_1609 (a, a') h_le_8769).1).trans (valuation_mul_le_of_mem (isIntegral_natCast VX : IsIntegral ℤ (VX : L)) _)
    · exact h_arg_187 L w q V _ hw hV0 (is_integral_mul_of_dvd (hypersurface_presentation_inr i) (iR i σ' ((h_loc_12020 i _).1 σ'.2)).1)
    · exact (valuation_prime_pow_le hw (h_le_4224 i (σ', σ'')) hV0 (h_loc_10265 i (σ', σ''))
        (mul_ne_zero (Nat.cast_ne_zero.2 (h_arg_13207 i).ne') (sub_ne_zero.2 fun h => hσ (Subtype.ext h)))
        (h_loc_19003 i (σ', σ'') hσ).1).trans
        (valuation_mul_le_of_mem (isIntegral_natCast (h_loc_12788 i) : IsIntegral ℤ (h_loc_12788 i : L)) _)
    · exact h_arg_187 L w q V _ hw hV0 (is_integral_mul_of_dvd h_le_1636
        (integral_scaled_quotient h_ne_zero_378 h_loc_985 (h_loc_5647 L a ((h_iff_13 _).1 a.2)).1 h_arg_1910))
    · exact h_arg_187 L w q V _ hw hV0 (is_integral_mul_of_dvd (lift_radius j)
        (integral_scaled_quotient h_ne_zero_378 h_loc_985 (h_le_924 j L a ((h_iff_13 _).1 a.2)).1 h_arg_1910))
    · exact h_arg_187 L w q V _ hw hV0 (is_integral_mul_of_dvd (hermitian_coordinate_derivation i)
        (integral_scaled_quotient h_ne_zero_378 h_loc_985 (h_le_6061 i L σ' ((h_loc_12020 i _).1 σ'.2)).1 h_arg_1910))
    · have h := valuation_prime_pow_le hw h_le_5380 hV0 h_loc_18577
        (mul_ne_zero (Nat.cast_ne_zero.2 h_ne_zero_378.ne') (mul_ne_zero (Nat.cast_ne_zero.2 h_arg_803.ne') h_ne_zero_1175)) h_arg_1038
      have e1 : (vector_field_derivation_commutator : L) * ((fiber_reduction_term : L) * residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) ϑ (𝒜.be g)) =
          ((fiber_reduction_term : L) * ((vector_field_derivation_commutator : L) * ((normalized_residue_map c t 𝒜.D : ℚ) : L))) *
            (residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) ϑ (𝒜.be g) / ((normalized_residue_map c t 𝒜.D : ℚ) : L)) := by
        rw [mul_div_assoc', eq_div_iff h_loc_985]; ring
      rw [e1] at h
      exact h.trans (valuation_mul_le_of_mem ((isIntegral_natCast fiber_reduction_term : IsIntegral ℤ (fiber_reduction_term : L)).mul finite_configuration_data.1) _)
  · intro τ
    dsimp only [exists_finite_lie_representatives]
    simp only [h_loc_9853, h_arg_5523, map_residue_weighted_subobject_1]
    refine ⟨fun a => ⟨?_, ?_, fun j => ?_, fun a' ha' => ?_⟩, fun i σ' => ⟨?_, ?_, fun σ'' hσ => ?_⟩, ?_⟩
    · exact (norm_embedding_le_of_house_mul_le h_arg_14726 (iX a ((h_iff_13 _).1 a.2)).2 τ).trans
        (Real.exp_le_exp.2 ((le_add_of_nonneg_right hK0).trans (h_loc_3471 residue_coordinate_1 (by omega))))
    · rw [map_div₀, norm_div]
      refine (div_le_exp_add (norm_embedding_le_of_house_mul_le h_arg_803 (h_loc_5647 L a ((h_iff_13 _).1 a.2)).2 τ) (h_loc_10070 τ)).trans
        (Real.exp_le_exp.2 ?_)
      have := h_loc_3471 (eB + lie_derivation_defects) (by omega); push_cast at this; linarith
    · rw [map_div₀, norm_div]
      refine (div_le_exp_add (norm_embedding_le_of_house_mul_le (h_arg_7609 j) (h_le_924 j L a ((h_iff_13 _).1 a.2)).2 τ)
        (h_loc_10070 τ)).trans (Real.exp_le_exp.2 ?_)
      have := h_loc_3471 (split_variable_equiv j + lie_derivation_defects) (hYE j); push_cast at this; linarith
    · have eva_108 : a ≠ a' := fun h => ha' h.symm
      refine le_trans (Real.exp_le_exp.2 ?_)
        (exp_lower_bound_of_scaled (le_exp_of_log_le_2 h_arg_14726 h_arg_7108) τ ((h_mem_1609 (a, a') eva_108).2 τ))
      have := h_loc_3471 residue_coordinate_1 (by omega); linarith
    · exact (norm_embedding_le_of_house_mul_le (h_arg_13207 i) (iR i σ' ((h_loc_12020 i _).1 σ'.2)).2 τ).trans
        (Real.exp_le_exp.2 ((le_add_of_nonneg_right hK0).trans (h_loc_3471 (projection_relations_vanish i) (hRE i))))
    · rw [map_div₀, norm_div]
      refine (div_le_exp_add (norm_embedding_le_of_house_mul_le (h_arg_6538 i) (h_le_6061 i L σ' ((h_loc_12020 i _).1 σ'.2)).2 τ)
        (h_loc_10070 τ)).trans (Real.exp_le_exp.2 ?_)
      have := h_loc_3471 (eZ i + lie_derivation_defects) (h_loc_11651 i); push_cast at this; linarith
    · have eva_108 : σ' ≠ σ'' := fun h => hσ h.symm
      refine le_trans (Real.exp_le_exp.2 ?_)
        (exp_lower_bound_of_scaled (le_exp_of_log_le_2 (h_arg_13207 i) (h_arg_9877 i)) τ ((h_loc_19003 i (σ', σ'') eva_108).2 τ))
      have := h_loc_3471 (projection_relations_vanish i) (hRE i); linarith
    · have hden : (fiber_reduction_term : L) * ((vector_field_derivation_commutator : L) * ((normalized_residue_map c t 𝒜.D : ℚ) : L)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 h_arg_803.ne') (mul_ne_zero (Nat.cast_ne_zero.2 h_ne_zero_378.ne') h_loc_985)
      have height_cons_one_le_sum : 0 < ‖τ ((fiber_reduction_term : L) * ((vector_field_derivation_commutator : L) * ((normalized_residue_map c t 𝒜.D : ℚ) : L)))‖ :=
        norm_pos_iff.2 ((map_ne_zero τ).2 hden)
      have wed_100 : ‖τ ((fiber_reduction_term : L) * ((vector_field_derivation_commutator : L) * ((normalized_residue_map c t 𝒜.D : ℚ) : L)))‖ ≤ Real.exp ((eB + lie_derivation_defects : ℕ) * J) := by
        rw [norm_embedding_nat_mul, Nat.cast_add, add_mul, Real.exp_add]
        exact mul_le_mul h_loc_11823 ((mixed_embedding_norm_le_degree_mul_house _ τ).trans finite_configuration_data.2) (norm_nonneg _) (Real.exp_pos _).le
      have e2 : residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) ϑ (𝒜.be g) / ((normalized_residue_map c t 𝒜.D : ℚ) : L) =
          (vector_field_derivation_commutator : L) * ((fiber_reduction_term : L) * residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) ϑ (𝒜.be g)) /
            ((fiber_reduction_term : L) * ((vector_field_derivation_commutator : L) * ((normalized_residue_map c t 𝒜.D : ℚ) : L))) := by
        rw [div_eq_div_iff h_loc_985 hden]; ring
      show Real.exp (-(e * J)) ≤ ‖τ (residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) ϑ (𝒜.be g) / ((normalized_residue_map c t 𝒜.D : ℚ) : L))‖
      rw [e2, map_div₀, norm_div]
      refine le_trans (Real.exp_le_exp.2 ?_) (exp_neg_add_le_div (h_arg_7852 τ) height_cons_one_le_sum wed_100)
      have := h_loc_3471 (eB + lie_derivation_defects) (by omega); push_cast at this ⊢; linarith

end w_arith.exists_symplectic_action_with_shift.Loc
