import P.AdmissibleHeightIndexOfAdaptedBasis_M21329
import P.ResidueCongrMul_M48751
import P.PlaceNormPowerEstimate_M02668

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial NumberField Module Height w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.MonotoneChainCompleteness
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)

private theorem one_le_valuation_of_inv_mem {K : Type} [Field K] (O : ValuationSubring K) {c : K}
    (hc : c ≠ 0) (h : c⁻¹ ∈ O) : 1 ≤ O.valuation c := by
  have h1 := (O.valuation_le_one_iff _).2 h
  have h2 : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := h2.symm
    _ ≤ O.valuation c * 1 := by gcongr
    _ = O.valuation c := mul_one _

private theorem point_val_pow_1 {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) {x : K}
    (hx : x ∈ z.A) (m : ℕ) : z.val (x ^ m) = z.val x ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, val_100]
  | succ k ih => rw [pow_succ, residue_congr_mul z (pow_mem hx k) hx, ih, pow_succ]

private theorem valuation_inv_and_ne_zero {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) {x : K}
    (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ ∧ z.val x ≠ 0 := by
  have h : z.val x * z.val x⁻¹ = 1 := by rw [← residue_congr_mul z hx hx', mul_inv_cancel₀ h0, val_100]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

private theorem place_bound_mono_of_dvd_1 {F : Type} [Field F] [NumberField F] (hl : AbsoluteValueExtensionLaws)
    (w : Place_1 F) {N N' : ℕ+} (h : N ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨-, h2, -⟩ := hl F
  rw [(h2 w N k).2.1]
  have h1 := (h2 w N k).1
  have hk := (h2 w k N).1
  nlinarith

private theorem local_log_height_dvd (N : ℕ+) {S S' : ℕ} (h : S ≤ S') : local_log_height N S ∣ local_log_height N S' := by
  unfold local_log_height
  have h1 : counting_profile_condition_factorial (2 ^ S) ∣ counting_profile_condition_factorial (2 ^ S') :=
    PNat.dvd_iff.2 (Nat.factorial_dvd_factorial (Nat.pow_le_pow_right (by norm_num) h))
  exact (pow_dvd_pow_of_dvd (mul_dvd_mul_left N h1) S).trans (pow_dvd_pow _ h)

private theorem arithmetic_scale_mono {F : Type} [Field F] (𝒢 : Germ F) {a X L L' k k' : ℕ}
    (h : 𝒢.ArithmeticScaleConditions a X L k) (hL : L ≤ L') (hle : L' + submodule_dimension_bound_of_span a k' ≤ L + submodule_dimension_bound_of_span a k) :
    𝒢.ArithmeticScaleConditions a X L' k' :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs => h.2.2.2 H hH
    (projective_point_field_condition_mono_1 (by have := h.2.2.1; omega) le_rfl (polynomial_size_bounds_mono_2 hle) hs)⟩

private theorem size_polynomial_dimension_bound_gt (L : ℕ) : L < size L :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)

private theorem absolute_value_extension_scale_bound (hl : AbsoluteValueExtensionLaws) (h_loc_1609 : absolute_value_integral_condition) (hT : number_field_valuation_condition_174)
    {F : Type} [Field F] [NumberField F] (𝒢 : Germ F) {a L s m : ℕ} {t : Fin s → 𝒢.K}
    {f σ : 𝒢.K} (hP : 𝒢.ArithmeticScaleConditions a 2 L 3) (hs : s < a) (parabolic_automorphism_of_scale : m ≤ a) (ht : ∀ j, 𝒢.EquivariantDomainMap 2 L (t j))
    (hf : 𝒢.EquivariantDomainMap 2 L f) (hσ : 𝒢.EquivariantDomainMap 2 L σ)
    (h_loc_2874 : ∀ O : ValuationSubring 𝒢.K, rationals_and_tuple_mem_valuation_subring O t → σ * f ^ m ∈ O) (w : Place_1 F) (N : ℕ+)
    (hw : ∀ j, w.norm (𝒢.z.val (t j)) ≤ w.bound N) :
    w.norm (𝒢.z.val σ * 𝒢.z.val f ^ m) ≤ w.bound (local_log_height N (size (L + submodule_dimension_bound_of_span a 5))) := by
  classical
  obtain ⟨hN, hB, -⟩ := hl F
  have ha : 0 < a := by omega
  have h_ne_zero_72 : a ≤ L := hP.2.1
  have hsa : 𝒢.s ≤ a := hP.1
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 m
  have hd : (d.sum fun _ e => e) = m + 1 := by
    simp only [d]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    omega
  have h_loc_18716 : projective_point_field_condition 2 (size L) (monomial d (1 : ℤ)) := by
    refine ⟨?_, ?_⟩
    · rw [totalDegree_monomial d one_ne_zero, hd]
      have := size_polynomial_dimension_bound_gt L
      omega
    · simp only [coefficient_height, support_monomial, one_ne_zero, ite_false, Finset.sum_singleton,
        coeff_monomial, ite_true, Int.natAbs_one]
      exact Nat.one_le_two_pow
  have hden : aeval ![σ, f] (monomial d (1 : ℤ)) = σ * f ^ m := by
    simp [d, aeval_monomial, Finsupp.prod_add_index', pow_add, Finsupp.prod_single_index]
  have hb : 𝒢.EquivariantDomainMap 2 (L + submodule_dimension_bound_of_span a 1) (σ * f ^ m) := by
    have h := (h_loc_1609 F 𝒢 a 2 L).2.2.2.1 (Fin 2) ![σ, f] (monomial d 1) hsa h_ne_zero_72 le_rfl
      (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
      (fun l => by fin_cases l <;> simpa) h_loc_18716
    rwa [hden] at h
  have com_102 : 𝒢.z.val (σ * f ^ m) = 𝒢.z.val σ * 𝒢.z.val f ^ m := by
    rw [residue_congr_mul 𝒢.z hσ.1 (pow_mem hf.1 m), point_val_pow_1 𝒢.z hf.1]
  rw [← com_102]
  by_cases analytic_polynomial_condition_of_special_linear : σ * f ^ m = 0
  · rw [analytic_polynomial_condition_of_special_linear, place_val_zero, ((hN w 0 0).2.2.2.1).2 rfl]
    exact zero_le_one.trans (hB w _ 1).1
  have hc1 := genus_bound_pos a 1
  have h_le_3098 : 2 * submodule_dimension_bound_of_span a 1 ≤ submodule_dimension_bound_of_span a 2 := twice_genus_bound_le_succ a 1
  have h_le_5097 : 2 * submodule_dimension_bound_of_span a 2 ≤ submodule_dimension_bound_of_span a 3 := twice_genus_bound_le_succ a 2
  have h_le_4922 : 2 * submodule_dimension_bound_of_span a 3 ≤ submodule_dimension_bound_of_span a 4 := twice_genus_bound_le_succ a 3
  have h_le_3805 : 2 * submodule_dimension_bound_of_span a 4 ≤ submodule_dimension_bound_of_span a 5 := twice_genus_bound_le_succ a 4
  have hR1 : 𝒢.ArithmeticScaleConditions a 2 (L + submodule_dimension_bound_of_span a 1) 0 := arithmetic_scale_mono 𝒢 hP (by omega) (by rw [genus_bound_zero]; omega)
  have h_le_7192 : 𝒢.EquivariantDomainMap 2 (L + submodule_dimension_bound_of_span a 1 + 1) (σ * f ^ m)⁻¹ :=
    ((h_loc_1609 F 𝒢 a 2 (L + submodule_dimension_bound_of_span a 1)).2.2.2.2.1 _ hR1 hb).2
  have h_le_389 : 𝒢.ArithmeticScaleConditions a 2 (L + submodule_dimension_bound_of_span a 1 + 1) 0 :=
    arithmetic_scale_mono 𝒢 hP (by omega) (by rw [genus_bound_zero]; omega)
  obtain ⟨-, -, hT'⟩ := hT F (Fin s) (Fin 1) 𝒢 a (L + submodule_dimension_bound_of_span a 1 + 1) t (fun _ => (σ * f ^ m)⁻¹) h_le_389
    (by simp only [Fintype.card_fin]; omega)
    (fun j => 𝒢.equivariant_domain_map_mono_1 (by norm_num) le_rfl (by omega) (ht j)) (fun _ => h_le_7192)
    (fun O hO => ⟨0, one_le_valuation_of_inv_mem O (inv_ne_zero analytic_polynomial_condition_of_special_linear)
      (by rw [inv_inv]; exact h_loc_2874 O hO)⟩) w N hw
  obtain ⟨hinv, eva_108⟩ := valuation_inv_and_ne_zero 𝒢.z hb.1 h_le_7192.1 analytic_polynomial_condition_of_special_linear
  rw [hinv, (hN w _ 0).2.1] at hT'
  have hpos : 0 < w.norm (𝒢.z.val (σ * f ^ m)) :=
    lt_of_le_of_ne (hN w _ 0).2.2.1 fun h => eva_108 (((hN w _ 0).2.2.2.1).1 h.symm)
  rw [← div_eq_mul_inv, one_le_div hpos] at hT'
  exact hT'.trans (place_bound_mono_of_dvd_1 hl w (local_log_height_dvd N
    (polynomial_size_bounds_mono_2 (show L + submodule_dimension_bound_of_span a 1 + 1 + submodule_dimension_bound_of_span a 4 ≤ L + submodule_dimension_bound_of_span a 5 by omega))))

private theorem option_equiv_partial_derivative {σ : Type} (P : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none P) = Polynomial.derivative (optionEquivLeft ℤ σ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [Derivation.leibniz, hp, Polynomial.derivative_mul, optionEquivLeft_X_none,
      optionEquivLeft_X_some] <;> ring

private theorem eval_two_option_equiv_left_eq_aeval_1 {σ F : Type} [Field F] (w : σ → F) (y : F)
    (P : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ P).eval₂ (aeval w).toRingHom y = aeval (fun o => o.elim y w) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    congr 1
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem arithmetic_scale_estimate (h_loc_1609 : absolute_value_integral_condition) (hlo_138 : pol_104) (h_le_2249 : bombieri_lang_height_conjecture_1)
    {G : ℕ → ℕ} (hR : Lang_1.specialized_root_height_bound G) {F : Type} [Field F] [NumberField F] (𝒢 : Germ F)
    {a L : ℕ} (hP : 𝒢.ArithmeticScaleConditions a 2 L 3) (ha : 0 < a) {σ : Fin (𝒢.s + 1) → 𝒢.K}
    (hσ : ∀ l, 𝒢.EquivariantDomainMap 2 L (σ l)) (h0 : σ 0 ≠ 0)
    (hind : AlgebraicIndependent ℚ fun l : Fin 𝒢.s => σ l.succ / σ 0) (i : Fin 𝒢.s) :
    logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      G (size (L + 1 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 2)) *
        (finrank ℚ F + 𝒢.s * logHeight (𝒢.z.val ∘ σ)) := by
  classical
  set r : Fin 𝒢.s → 𝒢.K := fun l => σ l.succ / σ 0 with h_arg_5195
  have h_ne_zero_72 : a ≤ L := hP.2.1
  have hsa : 𝒢.s ≤ a := hP.1
  have hc1 := genus_bound_pos a 1
  have h_le_3098 : 2 * submodule_dimension_bound_of_span a 1 ≤ submodule_dimension_bound_of_span a 2 := twice_genus_bound_le_succ a 1
  have h_le_5097 : 2 * submodule_dimension_bound_of_span a 2 ≤ submodule_dimension_bound_of_span a 3 := twice_genus_bound_le_succ a 2
  have hlo_118 : 𝒢.ArithmeticScaleConditions a 2 L 0 := 𝒢.arithmetic_scale_of_bound_le (by norm_num) hP
  have h_loc_2861 := (h_loc_1609 F 𝒢 a 2 L).2.2.2.2.1 (σ 0) hlo_118 (hσ 0)
  have hr : ∀ l, 𝒢.EquivariantDomainMap 2 (L + 1 + submodule_dimension_bound_of_span a 1) (r l) := fun l => by
    have h := domain_mul 𝒢 (h_loc_1609 F 𝒢 a 2 (L + 1)).2.2.2.1 hsa ha (by omega) le_rfl
      (𝒢.equivariant_domain_map_mono_1 (by norm_num) le_rfl (by omega) (hσ l.succ)) h_loc_2861.2
    simpa [h_arg_5195, div_eq_mul_inv] using h
  have h_loc_21996 : 𝒢.ArithmeticScaleConditions a 2 (L + 1 + submodule_dimension_bound_of_span a 1) 2 := arithmetic_scale_mono 𝒢 hP (by omega) (by omega)
  have h_loc_7190 : 𝒢.EquivariantDomainMap 2 (L + 1 + submodule_dimension_bound_of_span a 1) (𝒢.T i) :=
    𝒢.equivariant_domain_map_mono_1 (by norm_num) le_rfl (by omega) (((h_loc_1609 F 𝒢 a 2 L).2.1 le_rfl).2 i)
  have has_deriv_at_radial_eval : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (r b) = 0) → d (𝒢.T i) = 0 := by
    intro d hd
    have hli : LinearIndependent 𝒢.K fun b j => 𝒢.D j (r b) := ((hlo_138 F 𝒢 (Fin 𝒢.s) r).1).1 hind
    let M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b j => 𝒢.D j (r b)
    have hM : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.1 hli
    have hinj := Matrix.mulVec_injective_iff_isUnit.2 hM
    have hsum := (h_loc_1609 F 𝒢 a 2 L).2.2.1 d
    have wed_100 : M.mulVec (fun j => d (𝒢.T j)) = M.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext b
      have h : d (r b) = ∑ j, d (𝒢.T j) * 𝒢.D j (r b) := by
        have h1 : ⇑(∑ j, d (𝒢.T j) • 𝒢.D j) = ∑ j, ⇑(d (𝒢.T j) • 𝒢.D j) :=
          map_sum Derivation.coeFnAddMonoidHom _ _
        calc d (r b) = (∑ j, d (𝒢.T j) • 𝒢.D j) (r b) := by rw [← hsum]
          _ = ∑ j, d (𝒢.T j) * 𝒢.D j (r b) := by
            rw [h1, Finset.sum_apply]
            simp [Derivation.smul_apply]
      rw [hd b] at h
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
      rw [h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact congrFun (hinj wed_100) i
  obtain ⟨P, hPs, hPe, h_loc_13041⟩ := (hlo_138 F 𝒢 (Fin 𝒢.s) r).2 a 2 (L + 1 + submodule_dimension_bound_of_span a 1) (𝒢.T i) h_loc_21996 hind hr
    h_loc_7190 has_deriv_at_radial_eval
  set g₀ := size (L + 1 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 2) with hg₀
  have hbdd : Bounded_1 g₀ P := ⟨hPs.1, hPs.2⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_loc_20420, -⟩ :=
    h_le_2249 (Fin 𝒢.s) (Fin 𝒢.s) g₀ g₀ 0 0
  set R := optionEquivLeft ℤ (Fin 𝒢.s) P
  set w : Fin 𝒢.s → F := 𝒢.z.val ∘ r with h_arg_5646
  set x := 𝒢.z.val (𝒢.T i)
  have hmem : ∀ o : Option (Fin 𝒢.s), o.elim (𝒢.T i) r ∈ 𝒢.z.A := by
    rintro (_ | l)
    · exact 𝒢.mem i
    · exact (hr l).1
  have h_loc_24996 : (fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (𝒢.T i) r)) = fun o => o.elim x w := by
    funext o
    cases o <;> rfl
  have scaled_root_bound : R.eval₂ (aeval w).toRingHom x = 0 := by
    rw [eval_two_option_equiv_left_eq_aeval_1, ← h_loc_24996]
    have h := (place_aeval 𝒢.z _ hmem P).2
    rw [hPe, place_val_zero] at h
    exact h.symm
  have h_loc_16179 : ∃ k, aeval w (R.coeff k) ≠ 0 := by
    by_contra szp_100
    push Not at szp_100
    apply h_loc_13041
    rw [h_loc_24996, ← eval_two_option_equiv_left_eq_aeval_1, option_equiv_partial_derivative, Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := szp_100 (k + 1)
    rw [Polynomial.coeff_derivative]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    rw [hk, zero_mul, zero_mul]
  have h := hR g₀ F (Fin 𝒢.s) w x R (h_loc_20420 P hbdd) h_loc_16179 scaled_root_bound
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hG : (0 : ℝ) ≤ G g₀ := Nat.cast_nonneg _
  simp only [AbcStatement_1.ht, ← Finset.sum_div] at h
  have h' : logHeight₁ x ≤ G g₀ * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
    have h2 := mul_le_mul_of_nonneg_right h hd.le
    rw [div_mul_cancel₀ _ hd.ne'] at h2
    calc logHeight₁ x ≤ G g₀ * (1 + (∑ l, logHeight₁ (w l)) / finrank ℚ F) * finrank ℚ F := h2
      _ = G g₀ * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by field_simp
  have hw : ∀ l, logHeight₁ (w l) ≤ logHeight (𝒢.z.val ∘ σ) := fun l => by
    have hq : w l = 𝒢.z.val (σ l.succ) / 𝒢.z.val (σ 0) := by
      simp only [h_arg_5646, h_arg_5195, Function.comp_apply, div_eq_mul_inv]
      rw [residue_congr_mul 𝒢.z (hσ l.succ).1 h_loc_2861.2.1, (valuation_inv_and_ne_zero 𝒢.z (hσ 0).1 h_loc_2861.2.1 h0).1]
    rw [hq, logHeight₁_div_eq_logHeight]
    have he : ![𝒢.z.val (σ l.succ), 𝒢.z.val (σ 0)] = (𝒢.z.val ∘ σ) ∘ ![l.succ, 0] := by
      funext k
      fin_cases k <;> rfl
    rw [he]
    exact logHeight_comp_le _ _
  have hsum : ∑ l, logHeight₁ (w l) ≤ 𝒢.s * logHeight (𝒢.z.val ∘ σ) := by
    calc ∑ l, logHeight₁ (w l) ≤ ∑ _l : Fin 𝒢.s, logHeight (𝒢.z.val ∘ σ) :=
          Finset.sum_le_sum fun l _ => hw l
      _ = 𝒢.s * logHeight (𝒢.z.val ∘ σ) := by simp
  exact h'.trans (mul_le_mul_of_nonneg_left (by linarith) hG)

private theorem parameter_power_bounds {a L n m k : ℕ} (h_ne_zero_72 : a ≤ L) (hn : n ≤ a) (hm : m ≤ a)
    (hk : k ≤ (size (L + 1 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 2) + 2) ^ 11 ^ 18) :
    n * k * (n * m + 1) ≤ size (L + submodule_dimension_bound_of_span a 3) := by
  set M := L + 1 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 2 with h_arg_5284
  have h_ne_209 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have hE : size M + 2 ≤ 2 ^ (2 ^ M + 1) := by
    have h2 : 2 ≤ 2 ^ 2 ^ M := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ M := Nat.pow_le_pow_right (by norm_num) h_ne_209
    unfold size
    rw [pow_succ]
    omega
  have h_loc_5274 : 11 ^ 18 ≤ 2 ^ 63 := by norm_num
  have hk' : k ≤ 2 ^ 2 ^ (M + 64) := by
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (2 ^ M + 1) * 11 ^ 18 ≤ 2 ^ (M + 64) := by
      calc (2 ^ M + 1) * 11 ^ 18 ≤ 2 ^ (M + 1) * 2 ^ 63 :=
            Nat.mul_le_mul (by rw [pow_succ]; omega) h_loc_5274
        _ = 2 ^ (M + 64) := by rw [← pow_add]
    calc k ≤ (2 ^ (2 ^ M + 1)) ^ 11 ^ 18 := hk.trans (Nat.pow_le_pow_left hE _)
      _ = 2 ^ ((2 ^ M + 1) * 11 ^ 18) := by rw [← pow_mul]
      _ ≤ 2 ^ 2 ^ (M + 64) := Nat.pow_le_pow_right (by norm_num) parabolic_lie_automorphism_exp_of_nilpotent_ad
  have hnm : n * (n * m + 1) ≤ 2 ^ (3 * a) := by
    have polynomial_differentiation : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
    calc n * (n * m + 1) ≤ (a + 1) * ((a + 1) * (a + 1)) :=
          Nat.mul_le_mul (by omega) (by nlinarith)
      _ = (a + 1) ^ 3 := by ring
      _ ≤ (2 ^ a) ^ 3 := Nat.pow_le_pow_left polynomial_differentiation 3
      _ = 2 ^ (3 * a) := by rw [← pow_mul, mul_comm]
  have h3a : 3 * a ≤ 2 ^ (M + 64) := by
    have haM : a ≤ M := by omega
    have hM2 : M < 2 ^ M := Nat.lt_two_pow_self
    have h4 : 2 ^ M * 4 ≤ 2 ^ (M + 64) := by
      calc 2 ^ M * 4 = 2 ^ (M + 2) := by rw [pow_add 2 M 2]; norm_num
        _ ≤ 2 ^ (M + 64) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hM : M + 65 ≤ L + submodule_dimension_bound_of_span a 3 := by
    have h_le_3098 : 2 * submodule_dimension_bound_of_span a 1 ≤ submodule_dimension_bound_of_span a 2 := twice_genus_bound_le_succ a 1
    have h_le_5097 : 2 * submodule_dimension_bound_of_span a 2 ≤ submodule_dimension_bound_of_span a 3 := twice_genus_bound_le_succ a 2
    have hc1 : 1000 ≤ submodule_dimension_bound_of_span a 1 := by
      simp only [submodule_dimension_bound_of_span, pow_one]
      omega
    omega
  calc n * k * (n * m + 1) = n * (n * m + 1) * k := by ring
    _ ≤ 2 ^ (3 * a) * 2 ^ 2 ^ (M + 64) := Nat.mul_le_mul hnm hk'
    _ = 2 ^ (3 * a + 2 ^ (M + 64)) := by rw [← pow_add]
    _ ≤ 2 ^ 2 ^ (M + 65) := by
        have h_loc_2044 : 2 ^ (M + 65) = 2 ^ (M + 64) * 2 := pow_succ 2 (M + 64)
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = size (M + 65) := rfl
    _ ≤ size (L + submodule_dimension_bound_of_span a 3) := polynomial_size_bounds_mono_2 hM

private theorem auxiliary_product_estimate {A H Λ d ℓ m s Q S : ℝ} (hsum : A ≤ s * (Q * (d + s * H)))
    (h₁ : H ≤ m * Λ + 2 * d * ℓ) (h₂ : -(2 * d * ℓ) ≤ m * Λ) (hm : 1 ≤ m) (hd : 0 ≤ d)
    (hℓ : 0 ≤ ℓ) (hs : 0 ≤ s) (hQ : 0 ≤ Q) (hS : s * Q * (s * m + 1) ≤ S) :
    A ≤ S * (Λ + d * (1 + 2 * ℓ)) := by
  have h_loc_416 : 0 ≤ d * ℓ := mul_nonneg hd hℓ
  have hu : 0 ≤ Λ + 2 * d * ℓ := by
    rcases le_or_gt 0 Λ with hΛ | hΛ
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hm) (neg_nonneg.2 hΛ.le)]
  have hH : H ≤ m * (Λ + 2 * d * ℓ) := by nlinarith [mul_nonneg h_loc_416 (sub_nonneg.2 hm)]
  have h_le_313 : 0 ≤ s * Q := mul_nonneg hs hQ
  have eval2_smul_of_is_homogeneous : 0 ≤ s * m := mul_nonneg hs (by linarith)
  have h_lt_508 : s * Q ≤ S := by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 ≤ s * m + 1) h_le_313]
  have h_le_6237 : s * Q * (s * m) ≤ S := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : s * m ≤ s * m + 1) h_le_313]
  calc A ≤ s * (Q * (d + s * H)) := hsum
    _ = s * Q * d + s * Q * s * H := by ring
    _ ≤ s * Q * d + s * Q * s * (m * (Λ + 2 * d * ℓ)) := by
        nlinarith [mul_le_mul_of_nonneg_left hH (mul_nonneg h_le_313 hs)]
    _ = s * Q * d + s * Q * (s * m) * (Λ + 2 * d * ℓ) := by ring
    _ ≤ S * d + S * (Λ + 2 * d * ℓ) := by
        nlinarith [mul_le_mul_of_nonneg_right h_lt_508 hd, mul_le_mul_of_nonneg_right h_le_6237 hu]
    _ = S * (Λ + d * (1 + 2 * ℓ)) := by ring

theorem valuation_height_bound_holds : adapted_basis_valuation_height_bound := by
  intro hl hF h_le_2249 hR h_loc_1609 hlo_138 hT F _ _ 𝒢 a L q s m t f σ hP hs hm₀ parabolic_automorphism_of_scale ht hf hσ h_le_6533 hind h_loc_2874 c N
    hc
  classical
  have ha : 0 < a := by omega
  have hb : ∀ (w : Place_1 F) l, w.norm ((𝒢.z.val ∘ σ) l * (fun i => 𝒢.z.val (f i)) (c w) ^ m) ≤
      w.bound (local_log_height N (size (L + submodule_dimension_bound_of_span a 5))) := fun w l =>
    absolute_value_extension_scale_bound hl h_loc_1609 hT 𝒢 hP hs parabolic_automorphism_of_scale (ht (c w)) (hf (c w)).2 (hσ l)
      (fun O hO => h_loc_2874 (c w) O hO l) w N (hc w)
  have hlo_118 : 𝒢.ArithmeticScaleConditions a 2 L 0 := 𝒢.arithmetic_scale_of_bound_le (by norm_num) hP
  have h_ne_zero_89 : 𝒢.z.val (σ 0) ≠ 0 := ((h_loc_1609 F 𝒢 a 2 L).2.2.2.2.1 (σ 0) hlo_118 (hσ 0)).1 h_le_6533
  have hβ : ∀ i, 𝒢.z.val (f i) ≠ 0 := fun i =>
    ((h_loc_1609 F 𝒢 a 2 L).2.2.2.2.1 (f i) hlo_118 (hf i).2).1 (hf i).1
  obtain ⟨h₁, h₂⟩ := w_arith.MonotoneChainCompleteness.adapted_basis_valuation_height_bound.place_norm_power_estimate hl (𝒢.z.val ∘ σ)
    (fun i => 𝒢.z.val (f i)) c _ h_ne_zero_89 hβ hb
  have h_loc_22470 : Lang_1.specialized_root_height_bound (power_growth_bound 0)^[9] := hR 0 (power_growth_bound 0) (power_growth_bound 0)^[9] ⟨(hF 0).1, fun _ => le_rfl⟩
  have h_loc_18213 := fun i => arithmetic_scale_estimate h_loc_1609 hlo_138 h_le_2249 h_loc_22470 𝒢 hP ha hσ h_le_6533 hind i
  have hk := (hF 0).2.1 9 (size (L + 1 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 2))
  rw [zero_add, zero_add, show 2 * 9 = 18 from rfl] at hk
  have hnum := parameter_power_bounds (n := 𝒢.s) hP.2.1 hP.1 parabolic_automorphism_of_scale hk
  have h_loc_4039 := (Nat.cast_le (α := ℝ)).2 hnum
  push_cast at h_loc_4039
  generalize (power_growth_bound 0)^[9] (size (L + 1 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 2)) = Q at h_loc_18213 h_loc_4039
  clear hk hnum h_loc_22470 hb
  have hsum : ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      𝒢.s * ((Q : ℝ) * (finrank ℚ F + 𝒢.s * logHeight (𝒢.z.val ∘ σ))) := by
    calc ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
          ∑ _i : Fin 𝒢.s, (Q : ℝ) * (finrank ℚ F + 𝒢.s * logHeight (𝒢.z.val ∘ σ)) :=
          Finset.sum_le_sum fun i _ => h_loc_18213 i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact auxiliary_product_estimate hsum h₁ h₂ (by exact_mod_cast hm₀) (Nat.cast_nonneg _)
    (Real.log_natCast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_loc_4039

end w_arith.V.number_field_polynomial_2
