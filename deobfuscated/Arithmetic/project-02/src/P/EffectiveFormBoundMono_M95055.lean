module
public import P.AdmissibleMultiIndex_M34581

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V.EffectiveForm_1.Field w_arith.V.AffineRatioCover
open Fintype (card)

variable {G G' : ℕ → ℕ}

private theorem lt_prime_power_window (hG : Num_100 G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private theorem maj_100 (hG : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') :=
      Function.id_le_iterate_of_id_le (f := G) (fun x => (lt_prime_power_window hG x).le) k (G^[i] b')
    _ = G^[i + k] b' := by rw [add_comm i k, Function.iterate_add_apply]

private theorem add_mul_le_later_iterate_1 (hG : Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h2 : (G^[i] b + 2) ^ 2 ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h_le_2568 := hG.2 (G^[i] b)
  have hxy : x * y ≤ G^[i] b * G^[i] b := Nat.mul_le_mul hx hy
  constructor <;> nlinarith

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional_1 e t) : Exceptional_1 e' t :=
  let ⟨H, hH, hb, hz⟩ := ht
  ⟨H, hH, effective_form_bound_mono h hb, hz⟩

private theorem quot_of_size_mono {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K}
    (h : g ≤ g') (hx : Quo_100 g w x) : Quo_100 g' w x :=
  let ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := hx
  ⟨a, b, effective_form_bound_mono h ha, effective_form_bound_mono h hb, analytic_polynomial_condition_of_special_linear, hab⟩

private theorem pair_bound_mono {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {g g' : ℕ} (h : g ≤ g')
    (hP : height_index_condition g P T) : height_index_condition g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => exceptional_mono_1 h (hP.2.2.1 b),
    fun j => effective_form_bound_mono h (hP.2.2.2 j)⟩

private theorem has_value_at_add {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {a b : K} (ha : a ∈ z.A)
    (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  simp only [FieldValuedPoint.val, ha, hb, add_mem ha hb, ↓reduceDIte]
  exact map_add z.φ ⟨a, ha⟩ ⟨b, hb⟩

private theorem residue_congr_mul {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {a b : K} (ha : a ∈ z.A)
    (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  simp only [FieldValuedPoint.val, ha, hb, mul_mem ha hb, ↓reduceDIte]
  exact map_mul z.φ ⟨a, ha⟩ ⟨b, hb⟩

private theorem place_aeval {K F ι : Type} [Field K] [Field F] (z : FieldValuedPoint K F) (x : ι → K)
    (hx : ∀ l, x l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval x p ∈ z.A ∧ z.val (aeval x p) = aeval (fun l => z.val (x l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have ha : (a : K) ∈ z.A := intCast_mem z.A a
    rw [show aeval x (C a) = (a : K) by simp,
      show aeval (fun l => z.val (x l)) (C a) = (a : F) by simp]
    refine ⟨ha, ?_⟩
    simp only [FieldValuedPoint.val, ha, ↓reduceDIte]
    rw [show (⟨(a : K), ha⟩ : z.A) = (a : z.A) by ext; simp, map_intCast]
  | add p p' hp hp' =>
    rw [map_add, map_add, has_value_at_add z hp.1 hp'.1, hp.2, hp'.2]
    exact ⟨add_mem hp.1 hp'.1, rfl⟩
  | mul_X p l hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, residue_congr_mul z hp.1 (hx l), hp.2]
    exact ⟨mul_mem hp.1 (hx l), rfl⟩

private theorem pol_103 (hGG' : Lift G G') {g d m R : ℕ} (hm : m ≤ g) (hR : R ≤ G g) :
    m * G (G g + d) + (m + 2) * R ≤ G' (g + d) := by
  have hG := hGG'.1
  have h1 : G g ≤ G^[1] (g + d) := maj_100 hG (i := 1) (j := 1) le_rfl (by omega)
  have h0 : g + d ≤ G^[1] (g + d) := maj_100 hG (i := 0) (by omega) le_rfl
  have h3 := (add_mul_le_later_iterate_1 hG h1 (show d ≤ G^[1] (g + d) by omega)).1
  have h4 : G (G g + d) ≤ G^[3] (g + d) := by
    rw [Function.iterate_succ_apply']; exact hG.1 h3
  have h5 : m ≤ G^[3] (g + d) :=
    (show m ≤ G^[0] (g + d) by simp; omega).trans (maj_100 hG (by omega) le_rfl)
  have abv_100 := (add_mul_le_later_iterate_1 hG h5 h4).2
  have h7 : m + 2 ≤ G^[1] (g + d) := by
    have := hG.2 (g + d)
    have : g + d + 2 ≤ (g + d + 2) ^ (g + d + 2) := Nat.le_self_pow (by omega) _
    simp only [Function.iterate_one]; omega
  have h_loc_9582 := (add_mul_le_later_iterate_1 hG h7 (hR.trans h1)).2
  have h_loc_102 := (add_mul_le_later_iterate_1 hG abv_100
    (h_loc_9582.trans (maj_100 hG (show 1 + 1 ≤ 4 by omega) le_rfl))).1
  exact h_loc_102.trans ((maj_100 hG (show 4 + 1 ≤ 99 by omega) le_rfl).trans (hGG'.2 _))

private theorem mul_rpow_neg_le (hG : Num_100 G) {g m : ℕ} (hm : m ≤ g) :
    (m : ℝ) * (1 / (G g + 1)) ≤ 1 / (g + 1) := by
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h : m * (g + 1) ≤ G g + 1 := by nlinarith [hG.2 g]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

theorem equivariant_estimate_lift : lift_equivariant_estimates := by
  intro hsum h_loc_18314 G G' hGG' h_loc_23921 h_loc_7363 hcover hframe g P T m k N f 𝒞 p q h_loc_16134 h_loc_24806 h𝒞 hp
    hpq F _ _ y hy
  classical
  have hG := hGG'.1
  obtain ⟨h_arg_5863, h_loc_12541, -, -, -, -, -, -, h_loc_23042, -⟩ := h_loc_23921
  have hm : m ≤ g := by have := h𝒞.1; omega
  have hlift : ∀ i, i ≤ 99 → ∀ e, e ≤ G^[i] g → e ≤ G' g := fun i hi e he =>
    he.trans ((maj_100 hG hi le_rfl).trans (hGG'.2 g))
  obtain ⟨trace_bound_of_entry_bounds, h_le_5602, hfin⟩ := h_loc_18314 P F y
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hh := logHeight_nonneg y
  have house_zero_2 : (fun i => aeval y (p i)) = 0 → logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
      m * P.projective_height_1 y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
        G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := fun h0 => by
    rw [h0, logHeight_zero, zero_div]
    have := mul_nonneg (Nat.cast_nonneg m) h_le_5602
    have : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) := by positivity
    have : (0 : ℝ) ≤ G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by positivity
    linarith
  by_cases h0 : ∀ i, aeval P.x (p i) = 0
  · exact .inr (house_zero_2 (funext fun i => hy _ (h0 i)))
  push Not at h0
  obtain ⟨i₀, hi₀⟩ := h0
  have hf₀ : f i₀ ≠ 0 := fun h => hi₀ (by rw [← hpq, h, mul_zero])
  obtain ⟨n, R, u, h_loc_2025, hnR, h_arg_247, h_arg_14570, hR, hu, blo_104, hb⟩ :=
    hcover g P T m k N f 𝒞 (fun h => hf₀ (congrFun h i₀)) h_loc_24806 h_loc_16134 h𝒞
  have h_le_7478 : g ≤ G g := (lt_prime_power_window hG g).le
  obtain ⟨h_arg_1104, h_arg_1732, hfr⟩ := hframe (G g) P T (Fin n) u (pair_bound_mono h_le_7478 h_loc_24806) h_loc_16134
    (by simp only [Fintype.card_fin]; omega) (fun β i => quot_of_size_mono h_le_7478 (hu β i)) blo_104
  let E : FinitelyIndexedField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_loc_24806.2.1 }
  have h_loc_6446 : ∀ l, Alg_102 g E.y (P.x l) := h_loc_24806.2.2.1
  have hpx : Alg_102 (G g) E.y (aeval P.x (p i₀)) :=
    (h_loc_12541 E g (Fin (P.M + 1))).1 P.x _ h_loc_6446
      ⟨p i₀, 1, hp i₀, by simp [Bounded_1, Nat.one_le_two_pow], by simp, by simp⟩
  have h_loc_12530 : Alg_102 (G^[2] g) E.y (f i₀)⁻¹ :=
    (h_arg_5863 E (G g) _ _ (h_arg_247.2 _ (h_arg_14570 i₀)) (h_arg_247.2 _ (h_arg_14570 i₀))).2.2.2.1
  have hqs : Alg_102 (G^[3] g) E.y q := by
    rw [(eq_div_iff hf₀).2 (hpq i₀), div_eq_mul_inv]
    exact (h_arg_5863 E (G^[2] g) _ _
      (exceptional_mono_1 (maj_100 hG (i := 1) (by omega) le_rfl) hpx) h_loc_12530).2.1
  set 𝒢 := insert q (h_loc_2025 ∪ h_arg_1104) with h𝒢
  have h_loc_15553 : subgroup_growth_condition (G^[5] g) E.y 𝒢 := by
    refine ⟨?_, ?_⟩
    · have a1 : h_loc_2025.card ≤ G^[2] g :=
        h_arg_247.1.trans (maj_100 hG (i := 1) (by omega) le_rfl)
      have a2 : h_arg_1104.card ≤ G^[2] g := h_arg_1732.1
      have a3 : 1 ≤ G^[3] g := (Nat.zero_le g).trans_lt (lt_prime_power_window hG g) |>.trans_le
        (maj_100 hG (i := 1) (by omega) le_rfl)
      have le_one_sub_inv_mul : _ ≤ G^[3] g := (add_mul_le_later_iterate_1 hG a1 a2).1
      have iterate_two_pow_le_ack : _ ≤ G^[4] g := (add_mul_le_later_iterate_1 hG le_one_sub_inv_mul a3).1
      calc 𝒢.card ≤ (h_loc_2025 ∪ h_arg_1104).card + 1 := Finset.card_insert_le _ _
        _ ≤ h_loc_2025.card + h_arg_1104.card + 1 := by gcongr; exact Finset.card_union_le _ _
        _ ≤ G^[4] g := iterate_two_pow_le_ack
        _ ≤ G^[5] g := maj_100 hG (by omega) le_rfl
    · intro x hx
      simp only [h𝒢, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | hx | hx
      · exact exceptional_mono_1 (maj_100 hG (by omega) le_rfl) hqs
      · exact exceptional_mono_1 (maj_100 hG (i := 1) (by omega) le_rfl) (h_arg_247.2 x hx)
      · exact exceptional_mono_1 (maj_100 hG (i := 2) (by omega) le_rfl) (h_arg_1732.2 x hx)
  have map_product_le_add_degree_1 : E.Inv_100 (G^[5] g) P.x := by
    have hT : P.n ≤ P.M + 1 := by
      simpa using Fintype.card_le_of_injective T (Function.Injective.of_comp h_loc_24806.2.1.injective)
    have : P.M + 1 ≤ G^[5] g :=
      (show P.M + 1 ≤ G^[1] g by have := lt_prime_power_window hG g; have := h_loc_24806.1; simp; omega).trans
        (maj_100 hG (by omega) le_rfl)
    refine ⟨by simp only [E, Fintype.card_fin]; omega, by simp only [Fintype.card_fin]; omega,
      fun l => exceptional_mono_1 ((lt_prime_power_window hG g).le.trans ?_) (h_loc_6446 l)⟩
    exact maj_100 hG (i := 1) (by omega) le_rfl
  obtain ⟨h, h_loc_13043, hxh, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := h_loc_7363 E (G^[5] g) (Fin (P.M + 1)) P.x 𝒢 map_product_le_add_degree_1 P.integral_comparison_eq h_loc_15553
  by_cases hyh : aeval y h = 0
  ·
    obtain ⟨H, hH, h_loc_24104, h_mem_1209⟩ := h_loc_23042 E (G (G^[5] g)) (Fin (P.M + 1)) P.x T h rfl
      (fun l => exceptional_mono_1 (h_le_7478.trans (maj_100 hG (i := 1) (by omega) le_rfl
        |>.trans (le_of_lt (lt_prime_power_window hG _)))) (h_loc_6446 l)) h_loc_13043 hxh
    refine .inl ⟨H, hH, effective_form_bound_mono (hlift 7 (by omega) _ ?_) h_loc_24104, h_mem_1209 F y hy hyh⟩
    simp only [← Function.iterate_succ_apply' G]; exact le_rfl
  obtain ⟨z, h_loc_22566, hzx⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings F y hy hyh
  have hzy : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  have hz₁ : ∀ x ∈ h_loc_2025, x ∈ z.A := fun x hx => h_loc_22566 x (by simp [h𝒢, hx])
  have hz₂ : ∀ x ∈ h_arg_1104, x ∈ z.A := fun x hx => h_loc_22566 x (by simp [h𝒢, hx])
  rcases hfr F z hz₂ with hex | hfr
  · refine .inl (exceptional_mono_1 (hlift 2 (by omega) _ le_rfl) ?_)
    rwa [show (fun i => z.val (P.x (T i))) = y ∘ T from funext fun i => (hzx (T i)).2] at hex
  obtain ⟨hy0, h_loc_7022, h_loc_19454, hg, local_derivative, h_arg_5162, hloc⟩ := hb F z hz₁
  rw [hzy] at hg hloc
  refine .inr ?_
  have com_102 : (fun i => aeval y (p i)) = z.val q • fun i => z.val (f i) := by
    funext i
    have := (place_aeval z P.x (fun l => (hzx l).1) (p i)).2
    rw [hzy] at this
    rw [← this, ← hpq, residue_congr_mul z (h_loc_22566 q (by simp [h𝒢])) (hz₁ _ (h_arg_14570 i))]
    rfl
  by_cases h_loc_22856 : z.val q = 0
  · exact house_zero_2 (by rw [com_102, h_loc_22856, zero_smul])
  rw [com_102, logHeight_smul_eq_logHeight _ h_loc_22856]
  have hy1 : y 0 = 1 := by
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simpa [sub_eq_zero] using this
  have hS := hsum F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i)) y
    (fun a => z.val (P.der_117 (u a))) (fun a i => z.val (u a i)) (finite_place_point_condition_1 P y) local_derivative h_arg_5162
    hR hy0 (fun h => one_ne_zero (hy1.symm.trans (congrFun h 0))) h_loc_7022 h_loc_19454 (hfin hg) hloc
  have pairing_sub_left : ∑ l : Fin m, adelic_height (fun β => z.val (P.der_117 (u β)))
      (fun β i => z.val (u β i)) (local_derivative l) (h_arg_5162 l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y +
        G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) := by
    calc _ ≤ ∑ _l : Fin m, ((1 / (G g + 1) : ℝ) * logHeight y +
          G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) :=
          Finset.sum_le_sum fun l _ => by simpa [hzy] using hfr (local_derivative l) (h_arg_5162 l)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε := mul_le_mul_of_nonneg_right (mul_rpow_neg_le hG hm) hh
  have hC : ((m * G (G g + finrank ℚ F) + (m + 2) * R : ℕ) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast pol_103 hGG' hm (hnR.trans' (by omega))
  push_cast at hC
  have h_loc_15062 : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans
    (by linarith)
  have hD1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hco_100 : (0 : ℝ) ≤ m * G (G g + finrank ℚ F) := by positivity
  have ha : (m : ℝ) * G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
      m * G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F :=
    le_mul_of_one_le_right (mul_nonneg hco_100 (by linarith)) hD1
  have hb : ((m : ℝ) + 2) * finrank ℚ F * Real.log R ≤
      ((m : ℝ) + 2) * R * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F := by
    have : Real.log R ≤ R * (1 + Real.log |(discr F : ℝ)|) :=
      h_loc_15062.trans (le_mul_of_one_le_right (by positivity) hL)
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (m + 2) * finrank ℚ F)]
  have hc := mul_le_mul_of_nonneg_right hC
    (by positivity : (0 : ℝ) ≤ (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F)
  rw [trace_bound_of_entry_bounds, div_le_iff₀ hD]
  have e : ∀ S : ℝ, (m * (S / finrank ℚ F) + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
      G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) * finrank ℚ F = m * S +
      (k + 1 / (g + 1) : ℝ) * logHeight y +
        G' (g + finrank ℚ F) * ((1 + Real.log |(discr F : ℝ)|) * finrank ℚ F) := fun S => by
    field_simp
  rw [e]
  nlinarith

end w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
