import P.ResidueBasisLifts_M39371
import P.Place_M37035
import P.BombieriLangHeightConjectureHolds_M88644

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open MvPolynomial NumberField w_arith.V.EffectiveForm_1

section Values
variable {K E : Type} [Field K] [Field E] (z : AbsoluteValueExtensionPoint K E)

private lemma val_eq_hom_of_mem {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by simp [AbsoluteValueExtensionPoint.val, h]

private lemma place_val_zero : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z z.A.zero_mem]; exact map_zero z.φ

private lemma residue_congr_mul {y y' : K} (h : y ∈ z.A) (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [val_eq_hom_of_mem z h, val_eq_hom_of_mem z h', val_eq_hom_of_mem z (z.A.mul_mem h h')]; exact map_mul z.φ ⟨y, h⟩ ⟨y', h'⟩

private lemma valuation_bound_of_curve_expansion {y : K} (h : y ∈ z.A) (k : ℕ) : z.val (y ^ k) = z.val y ^ k := by
  rw [val_eq_hom_of_mem z h, val_eq_hom_of_mem z (z.A.pow_mem h k)]; exact map_pow z.φ ⟨y, h⟩ k

private lemma map_inv_of_mem {y : K} (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y⁻¹ = (z.val y)⁻¹ ∧ z.val y ≠ 0 := by
  have h1 : z.val y * z.val y⁻¹ = 1 := by
    rw [← residue_congr_mul z h h', mul_inv_cancel₀ h0, val_eq_hom_of_mem z z.A.one_mem]; exact map_one z.φ
  exact ⟨eq_inv_of_mul_eq_one_right h1, left_ne_zero_of_mul_eq_one h1⟩

private lemma zpow_mem_and_val {y : K} (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) (k : ℤ) :
    y ^ k ∈ z.A ∧ z.val (y ^ k) = z.val y ^ k := by
  obtain ⟨wed_100, -⟩ := map_inv_of_mem z h h' h0
  cases k with
  | ofNat k => simpa using ⟨z.A.pow_mem h k, valuation_bound_of_curve_expansion z h k⟩
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, ← wed_100]
    exact ⟨z.A.pow_mem h' _, valuation_bound_of_curve_expansion z h' _⟩

private lemma place_aeval {σ : Type} (w : σ → K) (hw : ∀ i, w i ∈ z.A) (P : MvPolynomial σ ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (z.val ∘ w) P := by
  have hsub : aeval w P = z.A.subtype.toIntAlgHom (aeval (fun i => (⟨w i, hw i⟩ : z.A)) P) := by
    rw [MvPolynomial.comp_aeval_apply]; rfl
  refine ⟨hsub ▸ Subtype.prop _, ?_⟩
  have com_102 : z.val ∘ w = fun i => z.φ.toIntAlgHom ⟨w i, hw i⟩ := funext fun i => val_eq_hom_of_mem z (hw i)
  rw [com_102, ← MvPolynomial.comp_aeval_apply, val_eq_hom_of_mem z (hsub ▸ Subtype.prop _)]
  exact congrArg z.φ (Subtype.ext (hsub.trans rfl))

end Values

private lemma map_aeval_int {K L σ : Type} [Field K] [Field L] (ι : K →+* L) (w : σ → K) (P : MvPolynomial σ ℤ) :
    ι (aeval w P) = aeval (ι ∘ w) P :=
  MvPolynomial.comp_aeval_apply w ι.toIntAlgHom P

private lemma alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (h : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, (bombieri_lang_height_conjecture_holds_1 _ Unit g g' H H).1 hg hb, hx⟩


private def Mie_100.reconstruction_field {n : ℕ} (X : Mie_100 n) : FinitelyIndexedField := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }

section Growth
variable {G G' : ℕ → ℕ}

private lemma prime_window_strictly_increases (hG : Num_100 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le ((by omega : b < b + 2).trans_le (Nat.le_self_pow (by omega) _)) (hG.2 b)

private lemma iterate_mono_of_prime_power_window_1 (hG : Num_100 G) {i k b b' : ℕ} (hik : i ≤ k) (hb : b ≤ b') : G^[i] b ≤ G^[k] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
  rw [Function.iterate_add_apply]
  refine hG.1.iterate i (hb.trans ?_)
  clear hik
  induction d with
  | zero => exact le_rfl
  | succ d ih => rw [Function.iterate_succ_apply']; exact ih.trans (prime_window_strictly_increases hG _).le

private lemma le_lift_of_le_iterate_1 (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b :=
  (hx.trans (iterate_mono_of_prime_power_window_1 h.1 hi le_rfl)).trans (h.2 b)

end Growth

section Bounds
variable {σ : Type}

private lemma effective_form_bound_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ Unit g g' P P).1 h hP

private lemma bounded_const_one (g : ℕ) : Bounded_1 g (C 1 : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ Unit g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

private lemma degree_coeff_bound_variable (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ Unit 1 1 0 0).2.2.1 i

private lemma bounded_var_pow (i : σ) (k : ℕ) : Bounded_1 k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using (bombieri_lang_height_conjecture_holds_1 σ Unit 1 1 (X i) 0).2.2.2.2.2.2.2.1 (degree_coeff_bound_variable i) k

private lemma mv_polynomial_mul_bounded_add {g g' : ℕ} {P P' : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hP' : Bounded_1 g' P') :
    Bounded_1 (g + g') (P * P') :=
  (bombieri_lang_height_conjecture_holds_1 σ Unit g g' P P').2.2.2.2.2.2.1 hP hP'

end Bounds

section CommonModulusApproximation_1
variable {G : ℕ → ℕ} {n : ℕ} (X : Mie_100 n)

private lemma aeval_quotient_bound (hR : Pol_100.is_adapted_family G) {ι : Type} {g : ℕ} (w : ι → X.K)
    (hw : ∀ l, Alg_102 g X.τ (w l)) (P P' : MvPolynomial ι ℤ) (hP : Bounded_1 g P) (hP' : Bounded_1 g P')
    (h0 : aeval w P' ≠ 0) {y : X.K} (hy : aeval w P' * y = aeval w P) : Alg_102 (G g) X.τ y :=
  (hR X.reconstruction_field g ι).1 w y hw ⟨P, P', hP, hP', h0, hy⟩

private lemma alg_of_size_inv_1 (hA : Pol_100.integral_subfield_condition_1 G) {g : ℕ} {y : X.K} (hy : Alg_102 g X.τ y) :
    Alg_102 (G g) X.τ y⁻¹ :=
  (hA X.reconstruction_field g y y hy hy).2.2.2.1

private lemma size_zpow_mul (hR : Pol_100.is_adapted_family G) {g : ℕ} {a u : X.K} (ha : Alg_102 g X.τ a)
    (hu : Alg_102 g X.τ u) (ha0 : a ≠ 0) (k : ℤ) (hk : k.natAbs + 1 ≤ g) :
    Alg_102 (G g) X.τ (a ^ k * u) := by
  have hw : ∀ l, Alg_102 g X.τ (![a, u] l) := by intro l; fin_cases l <;> assumption
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · refine aeval_quotient_bound X hR ![a, u] hw (MvPolynomial.X 0 ^ k * MvPolynomial.X 1) (C 1)
      (effective_form_bound_mono (by simp at hk; omega) (mv_polynomial_mul_bounded_add (bounded_var_pow 0 k) (degree_coeff_bound_variable 1))) (bounded_const_one g)
      (by simp) ?_
    simp
  · refine aeval_quotient_bound X hR ![a, u] hw (MvPolynomial.X 1) (MvPolynomial.X 0 ^ k) (effective_form_bound_mono (by omega) (degree_coeff_bound_variable 1))
      (effective_form_bound_mono (by simp at hk; omega) (bounded_var_pow 0 k)) (by simpa using pow_ne_zero k ha0) ?_
    simp [zpow_neg, zpow_natCast, pow_ne_zero k ha0]

end CommonModulusApproximation_1

private lemma scaled_coordinate_mem_and_valuation {K E : Type} [Field K] [Field E] (Q : System) (z : AbsoluteValueExtensionPoint K E) {a : K} (ha : a ∈ z.A)
    (ha' : a⁻¹ ∈ z.A) (ha0 : a ≠ 0) {u : Fin Q.N → K} (hu : ∀ i, u i ∈ z.A) (i : Fin Q.N) :
    Q.eval_weighted_homogeneous_scale a⁻¹ u i ∈ z.A ∧ z.val (Q.eval_weighted_homogeneous_scale a⁻¹ u i) = Q.eval_weighted_homogeneous_scale (z.val a)⁻¹ (z.val ∘ u) i := by
  obtain ⟨hm, wed_100⟩ := zpow_mem_and_val z ha ha' ha0 (-Q.wt i)
  have he : Q.eval_weighted_homogeneous_scale a⁻¹ u i = a ^ (-Q.wt i) * u i := by simp [System.eval_weighted_homogeneous_scale, inv_zpow']
  rw [he]
  refine ⟨z.A.mul_mem hm (hu i), ?_⟩
  rw [residue_congr_mul z hm (hu i), wed_100]
  simp [System.eval_weighted_homogeneous_scale, inv_zpow']

theorem number_field_polynomial_estimate_20 : polynomial_height_estimate_1 := by
  intro hML G G' h_le_8207 special_linear _ h_loc_22355 s
  obtain ⟨hA, hR, -⟩ := special_linear
  have hG : Num_100 G := h_le_8207.1
  refine ⟨G s, (prime_window_strictly_increases hG s).le, le_lift_of_le_iterate_1 h_le_8207 (i := 1) le_rfl (by norm_num), ?_⟩
  intro s₂ n m j L Q X F E _ _ _ _ _ z x f p hQ h_arg_11099 h_loc_3106 hs₂ eq_zero_of_rat_mul_integral pairing_sub_left hgen h_loc_17562 hp
  have h_loc_14632 := h_arg_11099
  obtain ⟨hQs, hSp, h_loc_7240, h_loc_22674⟩ := h_loc_14632
  have hxs : ∀ q, Alg_102 s X.τ (x q) := (h_loc_22674 _ (hQ.point X.K x h_loc_7240.1).1).1.2
  have h_le_8659 : s ≤ s₂ := by have := prime_window_strictly_increases hG s; omega
  have hmem : ∀ {g : ℕ} {k : ℕ} {y : X.K}, g ≤ G^[k] s₂ → k ≤ 99 → Alg_102 g X.τ y → y ∈ z.A :=
    fun hg hk hy => hgen _ (alg_111 (le_lift_of_le_iterate_1 h_le_8207 hg hk) hy)
  have h_le_3485 : G s ≤ G^[1] s₂ := hG.1 h_le_8659
  have hwp : 0 < Q.wt p := by
    by_contra h
    exact hp (by simp [System.pow, h])
  have ten_101 : Q.pow x p = x p ^ (Q.W / (Q.wt p).toNat) := by simp [System.pow, hwp]
  have he : Q.W / (Q.wt p).toNat ≤ s₂ := (Nat.div_le_self _ _).trans (by have := hQs.1; omega)
  have hL : L ≤ s₂ := by omega
  have hj : j ≤ s₂ := by omega
  have hsq : (s₂ + 1) ^ 2 ≤ G^[1] s₂ := (Nat.pow_le_pow_left (by omega) 2).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 s₂))
  have h_loc_7402 : ∀ a, Alg_102 s X.τ a → Alg_102 (G' s₂) X.τ (Q.pow x p ^ L * a ^ j * f) := by
    intro a ha
    have hw : ∀ l, Alg_102 ((s₂ + 1) ^ 2) X.τ (![x p, a, f] l) := by
      intro l
      fin_cases l
      · exact alg_111 (by nlinarith) (hxs p)
      · exact alg_111 (by nlinarith) ha
      · exact alg_111 (by nlinarith) pairing_sub_left
    have hb := aeval_quotient_bound X hR ![x p, a, f] hw
      (MvPolynomial.X 0 ^ (Q.W / (Q.wt p).toNat * L) * MvPolynomial.X 1 ^ j * MvPolynomial.X 2) (C 1)
      (effective_form_bound_mono (by nlinarith) (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (bounded_var_pow 0 _) (bounded_var_pow 1 j)) (degree_coeff_bound_variable 2)))
      (bounded_const_one _) (by simp) (y := Q.pow x p ^ L * a ^ j * f) (by simp [ten_101, pow_mul])
    exact alg_111 (le_lift_of_le_iterate_1 h_le_8207 (show G ((s₂ + 1) ^ 2) ≤ G^[2] s₂ from hG.1 hsq) (by norm_num)) hb
  have analytic_polynomial_condition_of_special_linear : ∀ a : X.K, a ≠ 0 → Q.pow x p ^ L * a ^ j * f ≠ 0 := fun a ha0 =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ ha0)) eq_zero_of_rat_mul_integral
  have exh_100 : ∀ (measure_estimate_of_continuous_graph : AbsoluteValue E ℝ) (w : Place_1 E), (∀ y, measure_estimate_of_continuous_graph y ≤ 1 → w.norm y ≤ 1) →
      ∃ a, Alg_102 s X.τ a ∧ Q.UniformSectionFrameBounds (z.val ∘ x) measure_estimate_of_continuous_graph (z.val a) ∧
        X.EtaleSolution X.valuation_subring_derivation_condition z.val w (G' s₂) m (Q.pow x p ^ L * a ^ j * f) := by
    intro measure_estimate_of_continuous_graph w hw
    obtain ⟨a, r, c, ha0, is_unit_of_invertible_change, hcs, h_arg_1841, hc, hbelow, adjoint_conjugate_bracket_coordinates, h_loc_20426, hroots⟩ :=
      h_loc_22355 s n Q X x ℝ (fun y => measure_estimate_of_continuous_graph (z.val y)) hQ h_arg_11099
    have ham : a ∈ z.A := hmem (k := 0) h_le_8659 (by norm_num) is_unit_of_invertible_change
    have h_mem_1722 : a⁻¹ ∈ z.A := hmem h_le_3485 (by norm_num) (alg_of_size_inv_1 X hA is_unit_of_invertible_change)
    have h_ne_zero_97 : z.val a ≠ 0 := (map_inv_of_mem z ham h_mem_1722 ha0).2
    have commute_adjoin_of_commute_pow : ∀ i, c i ∈ z.A := fun i => hmem (k := 0) h_le_8659 (by norm_num) (hcs.2 i)
    have h_mem_613 : ∀ i, (c i)⁻¹ ∈ z.A := fun i => hmem h_le_3485 (by norm_num) (alg_of_size_inv_1 X hA (hcs.2 i))
    have h_mem_96 : ∀ i, a / c i ∈ z.A := fun i => hmem h_le_3485 (by norm_num) (h_arg_1841.2 i)
    have h_loc_16219 : ∀ i, z.val (a / c i) = z.val a / z.val (c i) := by
      intro i
      have hvc := (map_inv_of_mem z (commute_adjoin_of_commute_pow i) (h_mem_613 i) (hc i).1).2
      rw [eq_div_iff hvc, ← residue_congr_mul z (h_mem_96 i) (commute_adjoin_of_commute_pow i), div_mul_cancel₀ _ (hc i).1]
    refine ⟨a, is_unit_of_invertible_change, ⟨h_ne_zero_97, (adjoint_conjugate_bracket_coordinates.1, z.val ∘ adjoint_conjugate_bracket_coordinates.2), by rw [h_loc_17562]; exact ⟨adjoint_conjugate_bracket_coordinates, h_loc_20426, rfl⟩, ?_⟩, analytic_polynomial_condition_of_special_linear a ha0,
      h_loc_7402 a is_unit_of_invertible_change, r, fun i => a / c i, ⟨h_arg_1841.1.trans (le_lift_of_le_iterate_1 h_le_8207 h_le_3485 (by norm_num)),
        fun i => alg_111 (le_lift_of_le_iterate_1 h_le_8207 h_le_3485 (by norm_num)) (h_arg_1841.2 i)⟩, ?_,
      (h_loc_3106 p a ha0 hp (alg_111 (prime_window_strictly_increases hG s).le is_unit_of_invertible_change)).1 r (fun i => a / c i) h_arg_1841 hbelow⟩
    · intro q hq
      rcases hroots q hq with h0 | ⟨a', h_arg_4404, h_arg_10720, h_arg_10783⟩
      · simp only [Function.comp_apply, h0, place_val_zero, map_zero]
        exact AbsoluteValue.nonneg _ _
      · have h_mem_1718 : a' ∈ z.A := hmem (k := 0) h_le_8659 (by norm_num) h_arg_4404
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (hQ.weights.2.2 q hq).le
        rw [hk] at h_arg_10720 ⊢
        show measure_estimate_of_continuous_graph (z.val (adjoint_conjugate_bracket_coordinates.2 q)) ≤ _
        rw [← h_arg_10720, zpow_natCast, zpow_natCast, valuation_bound_of_curve_expansion z h_mem_1718, map_pow, map_pow]
        exact pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) h_arg_10783 _
    · intro i
      apply hw
      rw [h_loc_16219 i, map_div₀]
      exact div_le_one_of_le₀ (hc i).2 (AbsoluteValue.nonneg _ _)
  have hreg : ∀ v : FinitePlace E, Q.iterated_derivative_bound F (z.val ∘ x) v → ∃ a, Alg_102 s X.τ a ∧
      Q.UniformSectionFrameBounds (z.val ∘ x) v.1 (z.val a) ∧ X.local_vojta_condition z F v (G' s₂) m (Q.pow x p ^ L * a ^ j * f) := by
    intro v wed_100
    obtain ⟨mixed_monomial_coordinate, bounded_specialize_integer_variables, q, hq, h_loc_22856, hlo_168⟩ := wed_100
    rw [h_loc_17562] at bounded_specialize_integer_variables
    obtain ⟨adjoint_conjugate_bracket_coordinates, h_loc_20426, rfl⟩ := bounded_specialize_integer_variables
    obtain ⟨⟨h_mem_1729, h_arg_9473⟩, hroots⟩ := h_loc_22674 adjoint_conjugate_bracket_coordinates h_loc_20426
    obtain ⟨a, is_unit_of_invertible_change, hae⟩ := hroots q hq
    have hwq : 0 < Q.wt q := hQ.weights.2.2 q hq
    have h_loc_3417 : z.val (adjoint_conjugate_bracket_coordinates.2 q) ≠ 0 := h_loc_22856
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_zpow _ hwq.ne', eq_comm] at hae
      exact h_loc_3417 (by rw [hae, place_val_zero])
    have ham : a ∈ z.A := hmem (k := 0) h_le_8659 (by norm_num) is_unit_of_invertible_change
    have h_mem_1722 : a⁻¹ ∈ z.A := hmem h_le_3485 (by norm_num) (alg_of_size_inv_1 X hA is_unit_of_invertible_change)
    have h_ne_zero_97 : z.val a ≠ 0 := (map_inv_of_mem z ham h_mem_1722 ha0).2
    have h_mem_720 : ∀ i, adjoint_conjugate_bracket_coordinates.2 i ∈ z.A := fun i => hmem (k := 0) h_le_8659 (by norm_num) (h_arg_9473 i)
    have hxm : ∀ i, x i ∈ z.A := fun i => hmem (k := 0) h_le_8659 (by norm_num) (hxs i)
    have h_loc_19945 : z.val a ^ Q.wt q = z.val (adjoint_conjugate_bracket_coordinates.2 q) := by
      rw [← (zpow_mem_and_val z ham h_mem_1722 ha0 _).2, hae]
    obtain ⟨hint, ⟨l, hl⟩, h_loc_19963⟩ := hlo_168 (z.val a) h_loc_19945
    have log_height_le_of_size_bound : ∀ i, (Q.eval_weighted_homogeneous_scale a⁻¹ adjoint_conjugate_bracket_coordinates.2 i) ∈ z.A ∧ z.val (Q.eval_weighted_homogeneous_scale a⁻¹ adjoint_conjugate_bracket_coordinates.2 i) = Q.eval_weighted_homogeneous_scale (z.val a)⁻¹ (z.val ∘ adjoint_conjugate_bracket_coordinates.2) i :=
      scaled_coordinate_mem_and_valuation Q z ham h_mem_1722 ha0 h_mem_720
    have hsx : ∀ i, (Q.eval_weighted_homogeneous_scale a⁻¹ x i) ∈ z.A ∧ z.val (Q.eval_weighted_homogeneous_scale a⁻¹ x i) = Q.eval_weighted_homogeneous_scale (z.val a)⁻¹ (z.val ∘ x) i :=
      scaled_coordinate_mem_and_valuation Q z ham h_mem_1722 ha0 hxm
    have hvs : z.val ∘ Q.eval_weighted_homogeneous_scale a⁻¹ adjoint_conjugate_bracket_coordinates.2 = Q.eval_weighted_homogeneous_scale (z.val a)⁻¹ (z.val ∘ adjoint_conjugate_bracket_coordinates.2) := funext fun i => (log_height_le_of_size_bound i).2
    obtain ⟨hdm, h_loc_17015⟩ := place_aeval z (Q.eval_weighted_homogeneous_scale a⁻¹ adjoint_conjugate_bracket_coordinates.2) (fun i => (log_height_le_of_size_bound i).1) (Q.δ adjoint_conjugate_bracket_coordinates.1 l)
    rw [hvs] at h_loc_17015
    have has_matrix_derivative_at_ratio : aeval (Q.eval_weighted_homogeneous_scale a⁻¹ adjoint_conjugate_bracket_coordinates.2) (Q.δ adjoint_conjugate_bracket_coordinates.1 l) ≠ 0 := by
      intro h
      have : v (z.val (aeval (Q.eval_weighted_homogeneous_scale a⁻¹ adjoint_conjugate_bracket_coordinates.2) (Q.δ adjoint_conjugate_bracket_coordinates.1 l))) = 1 := by rw [h_loc_17015]; exact hl
      rw [h, place_val_zero, map_zero] at this
      exact zero_ne_one this
    have hWs : ∀ i, (Q.wt i).natAbs ≤ s := by
      intro i
      by_cases h : Q.wt i = 0
      · simp [h]
      · have hd : (Q.wt i).natAbs ∣ Q.W := by
          simpa using Int.natAbs_dvd_natAbs.mpr (hQ.weights.2.1 i h)
        exact (Nat.le_of_dvd hQ.weights.1 hd).trans (by have := hQs.1; omega)
    have eval_weighted_homogeneous_smul_1 : ∀ (u : Fin Q.N → X.K), (∀ i, Alg_102 s X.τ (u i)) → ∀ i,
        Alg_102 (G (s + 1)) X.τ (Q.eval_weighted_homogeneous_scale a⁻¹ u i) := by
      intro u hu i
      have h := size_zpow_mul X hR (alg_111 (Nat.le_succ s) is_unit_of_invertible_change) (alg_111 (Nat.le_succ s) (hu i))
        ha0 (-Q.wt i) (by simpa using hWs i)
      simpa [System.eval_weighted_homogeneous_scale, inv_zpow'] using h
    have hd := aeval_quotient_bound X hR (Q.eval_weighted_homogeneous_scale a⁻¹ adjoint_conjugate_bracket_coordinates.2) (eval_weighted_homogeneous_smul_1 _ h_arg_9473) (Q.δ adjoint_conjugate_bracket_coordinates.1 l) (C 1)
      (effective_form_bound_mono ((Nat.le_succ s).trans (prime_window_strictly_increases hG _).le) ((hQs.2 l).2 adjoint_conjugate_bracket_coordinates.1).2) (bounded_const_one _) (by simp)
      (y := aeval (Q.eval_weighted_homogeneous_scale a⁻¹ adjoint_conjugate_bracket_coordinates.2) (Q.δ adjoint_conjugate_bracket_coordinates.1 l)) (by simp)
    have hdi := alg_of_size_inv_1 X hA hd
    have h1 : s + 1 ≤ G^[1] s₂ := by have := prime_window_strictly_increases hG s₂; simp; omega
    have h_loc_9611 : ∀ k ≤ 3, G^[k] (s + 1) ≤ G^[4] s₂ := fun k hk =>
      (iterate_mono_of_prime_power_window_1 hG hk le_rfl).trans (show G^[3] (s + 1) ≤ G^[4] s₂ from hG.1.iterate 3 h1)
    have hdim : (aeval (Q.eval_weighted_homogeneous_scale a⁻¹ adjoint_conjugate_bracket_coordinates.2) (Q.δ adjoint_conjugate_bracket_coordinates.1 l))⁻¹ ∈ z.A := hmem (h_loc_9611 3 le_rfl) (by norm_num) hdi
    have integral_extension_eq : ∀ k ≤ 3, G^[k] (s + 1) ≤ G' s₂ := fun k hk => le_lift_of_le_iterate_1 h_le_8207 (h_loc_9611 k hk) (by norm_num)
    obtain ⟨Y, ι, x', z', b', hch, h_loc_18451, h_ne_zero_569, h_arg_14637⟩ :=
      (h_loc_3106 p a ha0 hp (alg_111 (prime_window_strictly_increases hG s).le is_unit_of_invertible_change)).2 adjoint_conjugate_bracket_coordinates h_loc_20426 l has_matrix_derivative_at_ratio
    obtain ⟨h_arg_7925, -, -, h_loc_4304, h_loc_9577, -⟩ := hch
    have is_unit_of_matrix_base_change := ((hML n X).1 Y ι h_arg_7925).2.2.1
    have h_mem_2168 : ∀ {g : ℕ} {y : Y.K} {y' : X.K}, ι y = y' → Alg_102 g X.τ y' → Alg_102 g Y.τ y :=
      fun h hy => (is_unit_of_matrix_base_change _ _).1 (h ▸ hy)
    have h_loc_922 : ∀ i, ι (x' i) = Q.eval_weighted_homogeneous_scale a⁻¹ x i := fun i => congrFun h_loc_4304 i
    have h_loc_11275 : ∀ i, ι (z' i) = Q.eval_weighted_homogeneous_scale a⁻¹ adjoint_conjugate_bracket_coordinates.2 i := fun i => congrFun h_loc_9577 i
    have h_loc_18889 : ι (aeval z' (Q.δ adjoint_conjugate_bracket_coordinates.1 l))⁻¹ = (aeval (Q.eval_weighted_homogeneous_scale a⁻¹ adjoint_conjugate_bracket_coordinates.2) (Q.δ adjoint_conjugate_bracket_coordinates.1 l))⁻¹ := by
      rw [map_inv₀, map_aeval_int, h_loc_9577]
    have h_loc_18399 : Q.N + Q.N ≤ G' s₂ := by
      have := hQs.1
      have := integral_extension_eq 0 (by norm_num)
      simp at this
      omega
    refine ⟨a, is_unit_of_invertible_change, ⟨h_ne_zero_97, (adjoint_conjugate_bracket_coordinates.1, z.val ∘ adjoint_conjugate_bracket_coordinates.2), by rw [h_loc_17562]; exact ⟨adjoint_conjugate_bracket_coordinates, h_loc_20426, rfl⟩, ?_⟩, Y, ι, Q.N + Q.N,
      Fin.append x' z', b', h_arg_7925, ⟨h_loc_18399, ?_⟩, h_loc_18451, ?_, h_ne_zero_569, ?_, h_mem_2168 h_ne_zero_569 (h_loc_7402 a is_unit_of_invertible_change), Q.N + 1,
      Fin.cons (aeval z' (Q.δ adjoint_conjugate_bracket_coordinates.1 l))⁻¹ z', ⟨by have := integral_extension_eq 0 (by norm_num); simp at this; omega, ?_⟩, ?_, h_arg_14637⟩
    · intro p' _
      have h := hint p'
      change v (Q.eval_weighted_homogeneous_scale (z.val a)⁻¹ (z.val ∘ adjoint_conjugate_bracket_coordinates.2) p') ≤ 1 at h
      change v (z.val (adjoint_conjugate_bracket_coordinates.2 p')) ≤ v (z.val a ^ Q.wt p')
      have hpos : 0 < v (z.val a ^ Q.wt p') := (AbsoluteValue.pos_iff _).2 (zpow_ne_zero _ h_ne_zero_97)
      simp only [System.eval_weighted_homogeneous_scale, Function.comp_apply, inv_zpow', map_mul, zpow_neg, map_inv₀] at h
      rwa [inv_mul_le_iff₀ hpos, mul_one] at h
    · intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        exact h_mem_2168 (h_loc_922 i) (alg_111 (integral_extension_eq 1 (by norm_num)) (eval_weighted_homogeneous_smul_1 x hxs i))
      · rw [Fin.append_right]
        exact h_mem_2168 (h_loc_11275 i) (alg_111 (integral_extension_eq 1 (by norm_num)) (eval_weighted_homogeneous_smul_1 adjoint_conjugate_bracket_coordinates.2 h_arg_9473 i))
    · convert h_loc_19963 using 3
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Function.comp_apply, Fin.append_left, h_loc_922, (hsx i).2]
      · simp only [Function.comp_apply, Fin.append_right, h_loc_11275, (log_height_le_of_size_bound i).2]
    · intro h
      exact analytic_polynomial_condition_of_special_linear a ha0 (by rw [← h_ne_zero_569, h, map_zero])
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [Fin.cons_zero]
        exact h_mem_2168 h_loc_18889 (alg_111 (integral_extension_eq 3 le_rfl) hdi)
      · rw [Fin.cons_succ]
        exact h_mem_2168 (h_loc_11275 i) (alg_111 (integral_extension_eq 1 (by norm_num)) (eval_weighted_homogeneous_smul_1 adjoint_conjugate_bracket_coordinates.2 h_arg_9473 i))
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · change v (z.val (ι ((Fin.cons (aeval z' (Q.δ adjoint_conjugate_bracket_coordinates.1 l))⁻¹ z' : Fin (Q.N + 1) → Y.K) 0))) ≤ 1
        rw [Fin.cons_zero, h_loc_18889, (map_inv_of_mem z hdm hdim has_matrix_derivative_at_ratio).1, map_inv₀, h_loc_17015, hl, inv_one]
      · change v (z.val (ι ((Fin.cons (aeval z' (Q.δ adjoint_conjugate_bracket_coordinates.1 l))⁻¹ z' : Fin (Q.N + 1) → Y.K) i.succ))) ≤ 1
        rw [Fin.cons_succ, h_loc_11275, (log_height_le_of_size_bound i).2]
        exact hint i
  refine ⟨fun v => exh_100 v.1 (.inl v) ?_, fun v => ⟨exh_100 v.1 (.inr v) (fun y hy => hy), hreg v⟩⟩
  intro y hy
  exact pow_le_one₀ (AbsoluteValue.nonneg _ _) hy

end w_arith.PolynomialLinearAlgebra_1.Cone
