module
public import P.ExistsInvariantLeftIdentity_M93393
public import P.Bounded_M62184

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness
open MvPolynomial w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.four_term_bounds

namespace NumberFieldIntegralClosure

theorem map_normalized_residue {γ ι S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (c : γ → ℤ) (x : ι → S)
    (F : MvPolynomial (γ ⊕ ι) ℤ) : φ (normalized_residue_map c x F) = normalized_residue_map c (fun i => φ (x i)) F := by
  simp only [normalized_residue_map, coe_eval₂Hom]
  rw [eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext v
    cases v <;> simp

theorem normalized_residue_map_cast {γ ι K : Type} [Field K] [CharZero K] (c : γ → ℤ) (t : ι → ℚ) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    normalized_residue_map c (fun i => (t i : K)) F = ((normalized_residue_map c t F : ℚ) : K) := by
  have h := map_normalized_residue (Rat.castHom K) c t F
  simp only [Rat.coe_castHom] at h
  exact h.symm

theorem eval_residue_specialization {γ ι K : Type} [Field K] [CharZero K] (c : γ → ℤ) (t : ι → ℚ)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (y : K) :
    residue_weighted_subobject c (fun i => (t i : K)) y P = (P.map (normalized_residue_map c t)).eval₂ (Rat.castHom K) y := by
  rw [residue_weighted_subobject, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun F => by simp only [RingHom.comp_apply, Rat.coe_castHom]; exact normalized_residue_map_cast c t F

theorem abs_eval_le_of_bounded_coordinates {ι : Type} (F : MvPolynomial ι ℤ) (x : ι → ℝ) {V : ℝ} (hV : 1 ≤ V) (hx : ∀ i, |x i| ≤ V)
    {g : ℕ} (hg : F.totalDegree ≤ g) :
    |eval₂ (Int.castRingHom ℝ) x F| ≤ (∑ a ∈ F.support, ((F.coeff a).natAbs : ℝ)) * V ^ g := by
  rw [MvPolynomial.eval₂_eq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [abs_mul, Finset.abs_prod]
  have h1 : |(Int.castRingHom ℝ) (F.coeff a)| = ((F.coeff a).natAbs : ℝ) := by
    simp only [eq_intCast, Nat.cast_natAbs, Int.cast_abs]
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hle : ∑ i ∈ a.support, a i ≤ g := (le_totalDegree ha).trans hg
  calc ∏ i ∈ a.support, |x i ^ a i| ≤ ∏ i ∈ a.support, V ^ a i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
    _ = V ^ ∑ i ∈ a.support, a i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ V ^ g := pow_le_pow_right₀ hV hle

theorem clear_eval_denominators {ι : Type} (F : MvPolynomial ι ℤ) (x : ι → ℚ) (d : ℕ)
    (hx : ∀ i, ∃ z : ℤ, (d : ℚ) * x i = z) {g : ℕ} (hg : F.totalDegree ≤ g) :
    ∃ z : ℤ, (d : ℚ) ^ g * eval₂ (Int.castRingHom ℚ) x F = z := by
  suffices h : (d : ℚ) ^ g * eval₂ (Int.castRingHom ℚ) x F ∈ (Int.castRingHom ℚ).range by
    obtain ⟨z, hz⟩ := RingHom.mem_range.1 h
    exact ⟨z, by rw [← hz]; simp⟩
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Subring.sum_mem _ fun a ha => ?_
  have hle : ∑ i ∈ a.support, a i ≤ g := (le_totalDegree ha).trans hg
  have key : (d : ℚ) ^ g * ((Int.castRingHom ℚ) (F.coeff a) * ∏ i ∈ a.support, x i ^ a i) =
      (F.coeff a : ℚ) * (d : ℚ) ^ (g - ∑ i ∈ a.support, a i) * ∏ i ∈ a.support, ((d : ℚ) * x i) ^ a i := by
    rw [Finset.prod_congr rfl fun i _ => mul_pow (d : ℚ) (x i) (a i), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add]
    simp only [eq_intCast]
    ring
  rw [key]
  refine Subring.mul_mem _ (Subring.mul_mem _ (RingHom.mem_range.2 ⟨F.coeff a, by simp⟩)
    (Subring.pow_mem _ (RingHom.mem_range.2 ⟨(d : ℤ), by simp⟩) _)) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  obtain ⟨z, hz⟩ := hx i
  exact RingHom.mem_range.2 ⟨z, by simp [hz]⟩

theorem scaled_monic_root_integral {L : Type} [Field L] [CharZero L] (P : Polynomial ℚ) (hP : P.Monic) (D : ℕ)
    (hD : ∀ j < P.natDegree, ∃ z : ℤ, (D : ℚ) * P.coeff j = z) (ϑ : L)
    (theta_pos_1 : P.eval₂ (Rat.castHom L) ϑ = 0) : IsIntegral ℤ ((D : L) * ϑ) := by
  have hlift : Polynomial.scaleRoots P (D : ℚ) ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_trichotomy j P.natDegree with hj | hj | hj
    · obtain ⟨z, hz⟩ := hD j hj
      obtain ⟨m, hm⟩ : ∃ m, P.natDegree - j = m + 1 := ⟨P.natDegree - j - 1, by omega⟩
      refine ⟨z * (D : ℤ) ^ m, ?_⟩
      rw [hm, pow_succ]
      simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      rw [← hz]
      ring
    · subst hj
      rw [Polynomial.coeff_natDegree, hP.leadingCoeff]
      exact ⟨1, by simp⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj]
      exact ⟨0, by simp⟩
  obtain ⟨Q, hQ, -, h_monic_31⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hlift ((Polynomial.monic_scaleRoots_iff _).2 hP)
  refine ⟨Q, h_monic_31, ?_⟩
  have h1 : algebraMap ℤ L = (Rat.castHom L).comp (Int.castRingHom ℚ) := RingHom.ext_int _ _
  rw [h1, ← Polynomial.eval₂_map, hQ]
  have h2 := Polynomial.scaleRoots_eval₂_mul (p := P) (Rat.castHom L) ϑ (D : ℚ)
  rw [theta_pos_1, mul_zero] at h2
  have h3 : (Rat.castHom L) (D : ℚ) = (D : L) := by simp
  rwa [h3] at h2

theorem scaled_polynomial_eval_integral {L : Type} [Field L] [CharZero L] (P : Polynomial ℚ) {b : ℕ}
    (hP : P.natDegree ≤ b) (D : ℕ) (hc : ∀ j, ∃ z : ℤ, (D : ℚ) * P.coeff j = z) (ϑ : L)
    (theta_pos_1 : IsIntegral ℤ ((D : L) * ϑ)) : IsIntegral ℤ ((D : L) ^ (b + 1) * P.eval₂ (Rat.castHom L) ϑ) := by
  rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine IsIntegral.sum _ fun j hj => ?_
  have h_loc_6251 : j ≤ b := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hP
  obtain ⟨z, hz⟩ := hc j
  have hz' : (D : L) * (P.coeff j : L) = (z : L) := by
    have := congrArg (fun q : ℚ => (q : L)) hz
    push_cast at this
    exact this
  have key : (D : L) ^ (b + 1) * ((Rat.castHom L) (P.coeff j) * ϑ ^ j) =
      (z : L) * (D : L) ^ (b - j) * ((D : L) * ϑ) ^ j := by
    rw [← hz', mul_pow]
    conv_lhs => rw [show b + 1 = 1 + (b - j) + j by omega, pow_add, pow_add]
    simp only [Rat.coe_castHom]
    ring
  rw [key]
  have hzI : IsIntegral ℤ (z : L) := by simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L z))
  have h_loc_11879 : IsIntegral ℤ (D : L) := by
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L (D : ℤ)))
  exact (hzI.mul (h_loc_11879.pow _)).mul (theta_pos_1.pow _)

theorem norm_root_le_degree_mul (P : Polynomial ℚ) (hP : P.Monic) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ j < P.natDegree, |(P.coeff j : ℝ)| ≤ M) (θ : ℂ) (hθ : P.eval₂ (Rat.castHom ℂ) θ = 0) :
    ‖θ‖ ≤ M + 1 := by
  have hQ : (P.map (Rat.castHom ℂ)).Monic := hP.map _
  have scaled_root_bound : (P.map (Rat.castHom ℂ)).IsRoot θ := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact hθ
  have h := Polynomial.IsRoot.norm_lt_cauchyBound hQ.ne_zero scaled_root_bound
  have hsup : (Finset.range (P.map (Rat.castHom ℂ)).natDegree).sup (fun j => ‖(P.map (Rat.castHom ℂ)).coeff j‖₊) ≤
      M.toNNReal := by
    refine Finset.sup_le fun j hj => ?_
    rw [hP.natDegree_map, Finset.mem_range] at hj
    rw [Real.le_toNNReal_iff_coe_le hM, coe_nnnorm, Polynomial.coeff_map, Rat.coe_castHom, Complex.norm_ratCast]
    exact hc j hj
  have hb : Polynomial.cauchyBound (P.map (Rat.castHom ℂ)) ≤ M.toNNReal + 1 := by
    unfold Polynomial.cauchyBound
    rw [hQ.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add hsup le_rfl
  have h2 := NNReal.coe_lt_coe.2 (h.trans_le hb)
  push_cast [Real.coe_toNNReal _ hM] at h2
  exact h2.le

theorem norm_eval_le_of_unit_polydisc (P : Polynomial ℚ) {M R : ℝ} (hR : 1 ≤ R) (hc : ∀ j, |(P.coeff j : ℝ)| ≤ M) (θ : ℂ)
    (hθ : ‖θ‖ ≤ R) : ‖P.eval₂ (Rat.castHom ℂ) θ‖ ≤ (P.natDegree + 1) * (M * R ^ P.natDegree) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  have h_loc_5629 : ∀ i ∈ Finset.range (P.natDegree + 1),
      ‖(Rat.castHom ℂ) (P.coeff i) * θ ^ i‖ ≤ M * R ^ P.natDegree := by
    intro i hi
    rw [norm_mul, norm_pow, Rat.coe_castHom, Complex.norm_ratCast]
    have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    exact mul_le_mul (hc i) ((pow_le_pow_left₀ (norm_nonneg _) hθ i).trans (pow_le_pow_right₀ hR hi'))
      (by positivity) ((abs_nonneg _).trans (hc i))
  refine (Finset.sum_le_sum h_loc_5629).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact le_rfl

theorem abs_le_exp_of_log_bound {x : ℤ} {J : ℝ} (h : derivation_finset_prod x ≤ J) : |(x : ℝ)| ≤ Real.exp J := by
  simp only [derivation_finset_prod] at h
  have hpos : (0 : ℝ) < max 1 |(x : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact (le_max_right _ _).trans ((Real.log_le_iff_le_exp hpos).1 h)

theorem abs_and_den_le_exp_height {q : ℚ} {B : ℝ} (h : Height.logHeight₁ q ≤ B) :
    |(q : ℝ)| ≤ Real.exp B ∧ (q.den : ℝ) ≤ Real.exp B := by
  rw [Rat.logHeight₁_eq_log_max] at h
  have hpos : (0 : ℝ) < ((max q.num.natAbs q.den : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le q.den_pos (le_max_right _ _))
  have hmax := (Real.log_le_iff_le_exp hpos).1 h
  rw [Nat.cast_max, max_le_iff] at hmax
  refine ⟨le_trans ?_ hmax.1, hmax.2⟩
  rw [Rat.cast_def, abs_div, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]
  exact div_le_self (abs_nonneg _) (Nat.one_le_cast.2 q.den_pos)

end NumberFieldIntegralClosure

open NumberFieldIntegralClosure

def integral_degree_bound_1 (b : ℕ) : ℕ :=
  (b * b * b + (b + b * b) + b * b * b * b) + (b + ((b + b * b) + (b + b * b + 1) * b) + b * b * b)

theorem presentation_specialization_bound {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) {k b : ℕ} (hk : 0 < k) (residue_matrix_finset_property : k ≤ b)
    (qua_113 : s ≤ b) (hdl : Bounded_1 b 𝓜.dl) (hW : height_polynomial_bound b 𝓜.W) (h_le_2620 : ∀ f, height_polynomial_bound b (𝓜.el f))
    {J : ℝ} {κ : γ → ℤ} {t : Fin s → ℚ} {L : Type} [Field L] [NumberField L] {ϑ : L} (blo_104 : 1 ≤ J)
    (hκ : ∀ g, derivation_finset_prod (κ g) ≤ J) (ht : ∀ i, Height.logHeight₁ (t i) ≤ k * J) (h_loc_12342 : normalized_residue_map κ t 𝓜.dl ≠ 0)
    (theta_pos_1 : residue_weighted_subobject κ (fun i => (t i : L)) ϑ 𝓜.W = 0) :
    ∃ v : ℤ, v ≠ 0 ∧ derivation_finset_prod v ≤ integral_degree_bound_1 b * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val κ t ϑ a) ∧
      ∀ τ : L →+* ℂ, ‖τ (𝓜.val κ t ϑ a)‖ ≤ Real.exp (integral_degree_bound_1 b * J) := by
  have double_block_equiv_1 : 2 ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
  have number_field_polynomial_4 : 1 ≤ Real.exp J := by linarith
  have h_loc_13547 : ∀ g, |((κ g : ℤ) : ℝ)| ≤ Real.exp J ^ b := fun g =>
    (abs_le_exp_of_log_bound (hκ g)).trans (le_self_pow₀ number_field_polynomial_4 (by omega))
  have denominator_mul_height_le_prod : ∀ i, |((t i : ℚ) : ℝ)| ≤ Real.exp J ^ b ∧ ((t i).den : ℝ) ≤ Real.exp J ^ k := by
    intro i
    have h := abs_and_den_le_exp_height (ht i)
    rw [Real.exp_nat_mul] at h
    exact ⟨h.1.trans (pow_le_pow_right₀ number_field_polynomial_4 residue_matrix_finset_property), h.2⟩
  have hx : ∀ v, |Sum.elim (fun g => ((κ g : ℤ) : ℝ)) (fun i => ((t i : ℚ) : ℝ)) v| ≤ Real.exp J ^ b := by
    rintro (g | i)
    · exact h_loc_13547 g
    · exact (denominator_mul_height_le_prod i).1
  have noe_100 : ∀ F : MvPolynomial (γ ⊕ Fin s) ℤ, Bounded_1 b F →
      |((normalized_residue_map κ t F : ℚ) : ℝ)| ≤ Real.exp J ^ (b + b * b) := by
    intro F hF
    rw [← normalized_residue_map_cast]
    simp only [normalized_residue_map, coe_eval₂Hom]
    refine (abs_eval_le_of_bounded_coordinates F _ (one_le_pow₀ number_field_polynomial_4) hx hF.1).trans ?_
    rw [pow_add, ← pow_mul]
    gcongr
    have h2 : ((∑ a ∈ F.support, (F.coeff a).natAbs : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := Nat.cast_le.2 hF.2
    push_cast at h2
    exact h2.trans (pow_le_pow_left₀ (by norm_num) double_block_equiv_1 b)
  set Non_101 : ℕ := ∏ i, (t i).den with h_arg_4949
  have h_ne_zero_101 : Non_101 ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (t i).den_nz
  have h_loc_1758 : (Non_101 : ℝ) ≤ Real.exp J ^ (b * b) := by
    rw [h_arg_4949, Nat.cast_prod]
    calc ∏ i, ((t i).den : ℝ) ≤ ∏ _i : Fin s, Real.exp J ^ k :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => (denominator_mul_height_le_prod i).2
      _ = Real.exp J ^ (k * s) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      _ ≤ Real.exp J ^ (b * b) := pow_le_pow_right₀ number_field_polynomial_4 (Nat.mul_le_mul residue_matrix_finset_property qua_113)
  have hxq : ∀ v, ∃ z : ℤ, (Non_101 : ℚ) * Sum.elim (fun g => ((κ g : ℤ) : ℚ)) t v = z := by
    rintro (g | i)
    · exact ⟨Non_101 * κ g, by push_cast; rfl⟩
    · obtain ⟨r, hr⟩ : (t i).den ∣ Non_101 := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      refine ⟨r * (t i).num, ?_⟩
      simp only [Sum.elim_inr]
      rw [hr]
      push_cast
      rw [← Rat.mul_den_eq_num (t i)]
      ring
  have h_loc_21302 : ∀ F : MvPolynomial (γ ⊕ Fin s) ℤ, F.totalDegree ≤ b →
      ∃ z : ℤ, ((Non_101 ^ b : ℕ) : ℚ) * normalized_residue_map κ t F = z := by
    intro F hF
    obtain ⟨z, hz⟩ := clear_eval_denominators F _ Non_101 hxq hF
    exact ⟨z, by push_cast; simpa [normalized_residue_map] using hz⟩
  have hD : ((Non_101 ^ b : ℕ) : ℝ) ≤ Real.exp J ^ (b * b * b) := by
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_1758 b
  obtain ⟨z, hz⟩ := h_loc_21302 𝓜.dl hdl.1
  have h_loc_8439 : z ≠ 0 := by
    rintro rfl
    have hD0 : ((Non_101 ^ b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ h_ne_zero_101)
    exact mul_ne_zero hD0 h_loc_12342 (by simpa using hz)
  have h_mem_1236 : (z : ℝ) = ((Non_101 ^ b : ℕ) : ℝ) * ((normalized_residue_map κ t 𝓜.dl : ℚ) : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hz
    push_cast at this ⊢
    linarith
  have coordinate_height_bound_one : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs h_loc_8439
  have hzb : |(z : ℝ)| ≤ Real.exp J ^ (b * b * b) * Real.exp J ^ (b + b * b) := by
    rw [h_mem_1236, abs_mul, Nat.abs_cast]
    exact mul_le_mul hD (noe_100 _ hdl) (abs_nonneg _) (by positivity)
  have h_monic_24 : (𝓜.W.map (normalized_residue_map κ t)).Monic := 𝓜.monic.1.map _
  have h_loc_5316 : (𝓜.W.map (normalized_residue_map κ t)).eval₂ (Rat.castHom L) ϑ = 0 := by rw [← eval_residue_specialization]; exact theta_pos_1
  have h_loc_16179 : ∀ P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), height_polynomial_bound b P → ∀ j,
      |(((P.map (normalized_residue_map κ t)).coeff j : ℚ) : ℝ)| ≤ Real.exp J ^ (b + b * b) := fun P hP j => by
    rw [Polynomial.coeff_map]
    exact noe_100 _ (hP.2 j)
  have h_loc_8570 : ∀ P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), height_polynomial_bound b P → ∀ j,
      ∃ z : ℤ, ((Non_101 ^ b : ℕ) : ℚ) * (P.map (normalized_residue_map κ t)).coeff j = z := fun P hP j => by
    rw [Polynomial.coeff_map]
    exact h_loc_21302 _ (hP.2 j).1
  have h_loc_11631 : IsIntegral ℤ (((Non_101 ^ b : ℕ) : L) * ϑ) :=
    scaled_monic_root_integral _ h_monic_24 _ (fun j _ => h_loc_8570 _ hW j) ϑ h_loc_5316
  have h_loc_19976 : ((normalized_residue_map κ t 𝓜.dl : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.2 h_loc_12342
  have com_102 : ∀ a, 𝓜.val κ t ϑ a =
      ((𝓜.el a).map (normalized_residue_map κ t)).eval₂ (Rat.castHom L) ϑ / ((normalized_residue_map κ t 𝓜.dl : ℚ) : L) := fun a => by
    simp only [ProjectiveImageCriterion.val]
    rw [eval_residue_specialization, normalized_residue_map_cast]
  set v : ℤ := z * ((Non_101 ^ b : ℕ) : ℤ) ^ b with h_arg_13349
  have height_cons_one_le_sum : v ≠ 0 := mul_ne_zero h_loc_8439 (pow_ne_zero _ (by exact_mod_cast pow_ne_zero _ h_ne_zero_101))
  have hvb : |(v : ℝ)| ≤ Real.exp J ^ integral_degree_bound_1 b := by
    rw [h_arg_13349]
    push_cast
    rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Non_101 : ℝ) ^ b)]
    have hD' : ((Non_101 : ℝ) ^ b) ≤ Real.exp J ^ (b * b * b) := by exact_mod_cast hD
    calc |(z : ℝ)| * ((Non_101 : ℝ) ^ b) ^ b ≤
          (Real.exp J ^ (b * b * b) * Real.exp J ^ (b + b * b)) * (Real.exp J ^ (b * b * b)) ^ b := by
          gcongr
      _ = Real.exp J ^ (b * b * b + (b + b * b) + b * b * b * b) := by ring
      _ ≤ Real.exp J ^ integral_degree_bound_1 b := pow_le_pow_right₀ number_field_polynomial_4 (by unfold integral_degree_bound_1; exact Nat.le_add_right _ _)
  refine ⟨v, height_cons_one_le_sum, ?_, fun a => ⟨?_, fun τ => ?_⟩⟩
  ·
    simp only [derivation_finset_prod]
    have h1 : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast Int.one_le_abs height_cons_one_le_sum
    rw [max_eq_right h1]
    calc Real.log |(v : ℝ)| ≤ Real.log (Real.exp J ^ integral_degree_bound_1 b) := Real.log_le_log (by linarith) hvb
      _ = integral_degree_bound_1 b * J := by rw [Real.log_pow, Real.log_exp]
  ·
    have heq : (v : L) * 𝓜.val κ t ϑ a =
        ((Non_101 ^ b : ℕ) : L) ^ (b + 1) * ((𝓜.el a).map (normalized_residue_map κ t)).eval₂ (Rat.castHom L) ϑ := by
      have h_mem_2075 : (z : L) = ((Non_101 ^ b : ℕ) : L) * ((normalized_residue_map κ t 𝓜.dl : ℚ) : L) := by
        have := congrArg (fun q : ℚ => (q : L)) hz
        push_cast at this ⊢
        exact this.symm
      rw [com_102, h_arg_13349]
      push_cast
      push_cast at h_mem_2075
      rw [h_mem_2075]
      field_simp
      ring
    rw [heq]
    exact scaled_polynomial_eval_integral _ ((Polynomial.natDegree_map_le).trans (h_le_2620 a).1) _ (h_loc_8570 _ (h_le_2620 a)) ϑ h_loc_11631
  ·
    have hτ : τ.comp (Rat.castHom L) = Rat.castHom ℂ := RingHom.ext_rat _ _
    have hθ : (𝓜.W.map (normalized_residue_map κ t)).eval₂ (Rat.castHom ℂ) (τ ϑ) = 0 := by
      have := congrArg τ h_loc_5316
      rw [Polynomial.hom_eval₂, map_zero, hτ] at this
      exact this
    have hM : (0 : ℝ) ≤ Real.exp J ^ (b + b * b) := by positivity
    have hM1 : (1 : ℝ) ≤ Real.exp J ^ (b + b * b) := one_le_pow₀ number_field_polynomial_4
    have h_loc_12994 := norm_root_le_degree_mul _ h_monic_24 hM (fun j _ => h_loc_16179 _ hW j) (τ ϑ) hθ
    have hR : Real.exp J ^ (b + b * b) + 1 ≤ Real.exp J ^ (b + b * b + 1) := by
      rw [pow_succ]
      nlinarith
    have exists_weighted_homogeneous_monic_relation : ((𝓜.el a).map (normalized_residue_map κ t)).natDegree ≤ b := (Polynomial.natDegree_map_le).trans (h_le_2620 a).1
    have h_loc_4986 := norm_eval_le_of_unit_polydisc ((𝓜.el a).map (normalized_residue_map κ t)) (by linarith) (h_loc_16179 _ (h_le_2620 a)) (τ ϑ) h_loc_12994
    have hb1 : ((b : ℝ) + 1) ≤ Real.exp J ^ b := by
      have h2b : ((b + 1 : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := Nat.cast_le.2 Nat.lt_two_pow_self
      push_cast at h2b
      exact h2b.trans (pow_le_pow_left₀ (by norm_num) double_block_equiv_1 b)
    set Int_100 : ℝ := Real.exp J ^ b * (Real.exp J ^ (b + b * b) * (Real.exp J ^ (b + b * b + 1)) ^ b) with h_arg_7511
    have hPb : ‖((𝓜.el a).map (normalized_residue_map κ t)).eval₂ (Rat.castHom ℂ) (τ ϑ)‖ ≤ Int_100 := by
      refine h_loc_4986.trans ?_
      have exists_normalized_moment_derivative : (((𝓜.el a).map (normalized_residue_map κ t)).natDegree : ℝ) + 1 ≤ (b : ℝ) + 1 := by
        have : (((𝓜.el a).map (normalized_residue_map κ t)).natDegree : ℝ) ≤ b := by exact_mod_cast exists_weighted_homogeneous_monic_relation
        linarith
      have h_le_4187 : (Real.exp J ^ (b + b * b) + 1) ^ ((𝓜.el a).map (normalized_residue_map κ t)).natDegree ≤
          (Real.exp J ^ (b + b * b + 1)) ^ b :=
        (pow_le_pow_right₀ (by linarith) exists_weighted_homogeneous_monic_relation).trans (pow_le_pow_left₀ (by positivity) hR b)
      rw [h_arg_7511]
      gcongr
      exact exists_normalized_moment_derivative.trans hb1
    have h_loc_10140 : ‖(((normalized_residue_map κ t 𝓜.dl : ℚ) : ℂ))‖ = |((normalized_residue_map κ t 𝓜.dl : ℚ) : ℝ)| := Complex.norm_ratCast _
    have h_lt_1261 : 0 < |((normalized_residue_map κ t 𝓜.dl : ℚ) : ℝ)| := abs_pos.2 (Rat.cast_ne_zero.2 h_loc_12342)
    have h_loc_1608 : |(z : ℝ)| = ((Non_101 ^ b : ℕ) : ℝ) * |((normalized_residue_map κ t 𝓜.dl : ℚ) : ℝ)| := by
      rw [h_mem_1236, abs_mul, Nat.abs_cast]
    rw [com_102, map_div₀, Polynomial.hom_eval₂, hτ, map_ratCast, norm_div, h_loc_10140, div_le_iff₀ h_lt_1261,
      Real.exp_nat_mul]
    have h_le_6880 : 0 ≤ Int_100 := by positivity
    calc ‖((𝓜.el a).map (normalized_residue_map κ t)).eval₂ (Rat.castHom ℂ) (τ ϑ)‖ ≤ Int_100 := hPb
      _ ≤ Int_100 * |(z : ℝ)| := le_mul_of_one_le_right h_le_6880 coordinate_height_bound_one
      _ = (Int_100 * ((Non_101 ^ b : ℕ) : ℝ)) * |((normalized_residue_map κ t 𝓜.dl : ℚ) : ℝ)| := by rw [h_loc_1608]; ring
      _ ≤ Real.exp J ^ integral_degree_bound_1 b * |((normalized_residue_map κ t 𝓜.dl : ℚ) : ℝ)| := by
        gcongr
        calc Int_100 * ((Non_101 ^ b : ℕ) : ℝ) ≤ Int_100 * Real.exp J ^ (b * b * b) := by gcongr
          _ = Real.exp J ^ (b + ((b + b * b) + (b + b * b + 1) * b) + b * b                * b) := by rw [h_arg_7511]; ring
          _ ≤ Real.exp J ^ integral_degree_bound_1 b := pow_le_pow_right₀ number_field_polynomial_4 (by unfold               integral_degree_bound_1; exact Nat.le_add_left _ _)

theorem polynomial_absolute_value_bound_holds : companion_polynomial_absolute_value_bound := by
  intro γ Φ B _ _ s 𝓜 k hk
  obtain ⟨b, hsk, hdl, hW, h_le_2620⟩ := ((Filter.eventually_ge_atTop (s + k)).and ((eventually_bounded_polynomial 𝓜.dl).and
    ((eventually_polynomial_height_bound 𝓜.W).and (Filter.eventually_all.2 fun f => eventually_polynomial_height_bound (𝓜.el f))))).exists
  refine ⟨integral_degree_bound_1 b, 1, fun J κ t L _ _ ϑ blo_104 hκ _ ht h_loc_12342 theta_pos_1 => ?_⟩
  exact presentation_specialization_bound 𝓜 hk (by omega) (by omega) hdl hW h_le_2620 (by exact_mod_cast blo_104) hκ ht h_loc_12342 theta_pos_1

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness
