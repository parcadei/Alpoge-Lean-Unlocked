module
public import P.UniformTestBounds_M41613
public import P.Jump_M35996
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.EffectiveFormBoundMono_M83746

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.MonotoneChainCompleteness w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition

namespace integral_derivation_condition

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem aeval_mem_of_integral_coeffs {ι : Type} {O : ValuationSubring K} {z : ι → K} (hz : rationals_and_tuple_mem_valuation_subring O z) (c : MvPolynomial ι ℤ) :
    aeval z c ∈ O := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz.2 j)

theorem mem_valuation_ring_of_mem_generated {O : ValuationSubring K} {z : Fin n → K} (hz : rationals_and_tuple_mem_valuation_subring O z) {s : K} (hs : s ∈ ring z) :
    s ∈ O := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hz.2 j
  | algebraMap q => rw [eq_ratCast]; exact hz.1 q
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem monic_root_mem_valuation_ring {R : Type} [CommRing R] {O : ValuationSubring K} (φ : R →+* K) (hφ : ∀ r, φ r ∈ O)
    {p : Polynomial R} (hp : p.Monic) {b : K} (he : p.eval₂ φ b = 0) : b ∈ O := by
  let f : R →+* O := φ.codRestrict O hφ
  have hf : (algebraMap O K).comp f = φ := RingHom.ext fun _ => rfl
  have hint : IsIntegral O b := ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map, hf]; exact he⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact y.2

theorem mem_of_integral_fraction {O : ValuationSubring K} {z : Fin n → K} (hz : rationals_and_tuple_mem_valuation_subring O z) {b : K}
    (hb : IsIntegral (ring z) b) : b ∈ O := by
  obtain ⟨p, hp, he⟩ := hb
  exact monic_root_mem_valuation_ring (algebraMap (ring z) K) (fun r => mem_valuation_ring_of_mem_generated hz r.2) hp he

theorem eval₂_mem {R : Type} [CommRing R] {O : ValuationSubring K} (φ : R →+* K) (hφ : ∀ r, φ r ∈ O)
    (p : Polynomial R) {b : K} (hb : b ∈ O) : p.eval₂ φ b ∈ O := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact sum_mem fun k _ => mul_mem (hφ _) (pow_mem hb _)

theorem valuation_mul_lt_one_of_lt_one_of_mem {O : ValuationSubring K} {a b : K} (ha : O.valuation a < 1) (hb : b ∈ O) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff b).2 hb)).trans_lt ha

theorem derivation_aeval_option {D : Fin n → Derivation ℚ K K} {z : Fin n → K} (hD : rational_derivation_coordinate_condition D z) (j : Fin n)
    (p : MvPolynomial (Fin n) ℤ) : D j (aeval z p) = aeval z (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    have h1 : pderiv j (p * X k) = p * pderiv j (X k) + X k * pderiv j p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h1, map_mul, aeval_X, Derivation.leibniz, hp, hD j k, smul_eq_mul, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp [pderiv_X_self]
    · simp [pderiv_X_of_ne (Ne.symm hjk), hjk]

theorem bounded_mod_monomial {h : ℕ} {c : MvPolynomial (Fin n) ℤ} (i : Fin n) (hc : Bounded_1 h c) :
    Bounded_1 h (modMonomial c (Finsupp.single i 1)) := by
  have hcoeff : ∀ m ∈ (modMonomial c (Finsupp.single i 1)).support,
      (modMonomial c (Finsupp.single i 1)).coeff m = c.coeff m := by
    intro m hm
    rw [mem_support_iff] at hm
    by_cases hle : Finsupp.single i 1 ≤ m
    · exact absurd (coeff_modMonomial_of_le _ hle) hm
    · exact coeff_modMonomial_of_not_le _ hle
  have hsub : (modMonomial c (Finsupp.single i 1)).support ⊆ c.support := by
    intro m hm
    have := hcoeff m hm
    rw [mem_support_iff] at hm ⊢
    rwa [← this]
  refine ⟨(Finset.sup_mono hsub).trans hc.1, le_trans ?_ hc.2⟩
  rw [Finset.sum_congr rfl fun m hm => congrArg Int.natAbs (hcoeff m hm)]
  exact Finset.sum_le_sum_of_subset hsub

theorem not_mem_vars_mod_variable (c : MvPolynomial (Fin n) ℤ) (i : Fin n) :
    i ∉ (modMonomial c (Finsupp.single i 1)).vars := by
  rw [mem_vars]
  rintro ⟨d, hd, hi⟩
  rw [mem_support_iff] at hd
  apply hd
  apply coeff_modMonomial_of_le
  rw [Finsupp.single_le_iff]
  exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

def reconstruction_field (z : Fin n → K) (hz : AlgebraicIndependent ℚ z) : FinitelyIndexedField :=
  { K := K, τ := Fin n, y := z, indep := hz }

theorem alg_of_size_coordinate (z : Fin n → K) (l : Fin n) : Alg_102 2 z (z l) := by
  obtain ⟨-, -, hX, -, hneg, -⟩ :=
    bombieri_lang_height_conjecture_holds_1 (Option (Fin n)) (Option (Fin n)) 1 1 (X (some l)) (0 : MvPolynomial (Option (Fin n)) ℤ)
  obtain ⟨-, -, -, -, -, log_height_add_le_of_finrank_le, -⟩ :=
    bombieri_lang_height_conjecture_holds_1 (Option (Fin n)) (Option (Fin n)) 1 1 (-X (some l)) (X none)
  refine ⟨-X (some l) + X none, ?_, log_height_add_le_of_finrank_le (hneg (hX _)) (hX _), by simp⟩
  rw [Ne, neg_add_eq_zero]
  exact fun h => Option.some_ne_none l (X_injective h)

variable {G : ℕ → ℕ}

theorem alg_of_size_aeval (hL : Pol_100.EquivariantRadialContraction G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) {b : ℕ} (hb : 2 ≤ b)
    {c : MvPolynomial (Fin n) ℤ} (hc : Bounded_1 b c) : Alg_102 (G b) z (aeval z c) := by
  obtain ⟨-, -, -, hC, -⟩ := bombieri_lang_height_conjecture_holds_1 (Fin n) (Fin n) b b 0 0
  have h1 : Bounded_1 b (1 : MvPolynomial (Fin n) ℤ) := by
    simpa using hC 1 (by simpa using Nat.one_le_two_pow)
  exact (hL.2.1 (reconstruction_field z hz) b (Fin n)).1 z (aeval z c) (fun l => alg_111 hb (alg_of_size_coordinate z l))
    ⟨c, 1, hc, h1, by simp, by rw [map_one]; exact one_mul _⟩

theorem alg_of_size_of_quotient_extension (hL : Pol_100.EquivariantRadialContraction G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) {B : ℕ} (hB : 2 ≤ B) {y x : K}
    (hy : Alg_102 B z y) (hx : Quo_100 B (fun o : Option (Fin n) => o.elim y z) x) : Alg_102 (G B) z x := by
  refine (hL.2.1 (reconstruction_field z hz) B (Option (Fin n))).1 _ x (fun l => ?_) hx
  cases l with
  | none => exact hy
  | some j => exact alg_111 hB (alg_of_size_coordinate z j)

theorem alg_of_size_div_generator (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) (i : Fin n)
    {b : ℕ} {x : K} (hx : Alg_102 b z x) : Alg_102 (G^[3] b) z (x / z i) := by
  obtain ⟨-, -, -, -, uniform_points_of_torsion_orbit_sum, -⟩ := hL.1 (reconstruction_field z hz) b x x hx hx
  obtain ⟨-, -, -, hinv, -⟩ := hL.1 (reconstruction_field z hz) (G b) (z i) (z i) (uniform_points_of_torsion_orbit_sum i) (uniform_points_of_torsion_orbit_sum i)
  have hb : b ≤ G (G b) := (hG.weight_lt_of_boundary_bound b).le.trans (hG.1 (hG.weight_lt_of_boundary_bound b).le)
  obtain ⟨-, hmul, -⟩ := hL.1 (reconstruction_field z hz) (G (G b)) x (z i)⁻¹ (alg_111 hb hx) hinv
  rw [div_eq_mul_inv]
  exact hmul

theorem alg_of_size_coord_div (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z)
    (i : Fin n) {b : ℕ} {x : K} (hx : Alg_102 b z x) : Alg_102 (G^[3] b) z (z i / x) := by
  obtain ⟨-, -, -, hinv, uniform_points_of_torsion_orbit_sum, -⟩ := hL.1 (reconstruction_field z hz) b x x hx hx
  obtain ⟨-, hmul, -⟩ := hL.1 (reconstruction_field z hz) (G b) (z i) x⁻¹ (uniform_points_of_torsion_orbit_sum i) hinv
  rw [div_eq_mul_inv]
  exact alg_111 (hG.1 (hG.weight_lt_of_boundary_bound (G b)).le) hmul

variable {O : ValuationSubring K} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n}

theorem small_valuation_of_integral_derivatives (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) (hz : AlgebraicIndependent ℚ z) (hD : rational_derivation_coordinate_condition D z) {b : ℕ}
    (h_loc_6437 : ∀ x ∈ O, Alg_102 (G^[3] b) z x → ∀ j, D j x ∈ O) {x : K} (hxv : O.valuation x < 1)
    (hx : Alg_102 b z x) : x / z i ∈ O := by
  by_contra hq
  have hx0 : x ≠ 0 := by rintro rfl; simp at hq
  have hu : z i / x ∈ O := by
    rcases O.mem_or_inv_mem (x / z i) with h | h
    · exact absurd h hq
    · rwa [inv_div] at h
  have hu1 : O.valuation (z i / x) < 1 := by
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hu) fun h1 => hq ?_
    rw [← O.valuation_le_one_iff, ← inv_div, map_inv₀, h1, inv_one]
  have h_loc_13692 : x ∈ O := (O.valuation_le_one_iff x).1 hxv.le
  have h1 : D i (x * (z i / x)) = x * D i (z i / x) + z i / x * D i x := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hxz : x * (z i / x) = z i := by field_simp
  rw [hxz, hD i i, if_pos rfl] at h1
  have hlt : O.valuation (x * D i (z i / x) + z i / x * D i x) < 1 :=
    Valuation.map_add_lt _ (valuation_mul_lt_one_of_lt_one_of_mem hxv (h_loc_6437 _ hu (alg_of_size_coord_div hG hL hz i hx) i))
      (valuation_mul_lt_one_of_lt_one_of_mem hu1 (h_loc_6437 x h_loc_13692 (alg_111 (hG.le_iterate_of_growth 3 b) hx) i))
  rw [← h1, map_one] at hlt
  exact lt_irrefl _ hlt

theorem valuation_derivation_size_bound (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) (h_mem_130 : exists_simple_residue_equation) (hz : AlgebraicIndependent ℚ z)
    (hD : rational_derivation_coordinate_condition D z) (hc : rationals_and_tuple_mem_valuation_subring O z) (hi : O.valuation (z i) < 1) {h : ℕ}
    (h_loc_6437 : ∀ x ∈ O, Alg_102 (G^[3] (G (h * h + h + 2))) z x → ∀ j, D j x ∈ O) : coordinate_valuation_condition h O z i := by
  refine ⟨hc, hi, fun c hbc hdvd => ?_⟩
  have hzi : z i ≠ 0 := hz.ne_zero i
  have hsplit : aeval z c = z i * aeval z (divMonomial c (Finsupp.single i 1)) +
      aeval z (modMonomial c (Finsupp.single i 1)) := by
    conv_lhs => rw [← divMonomial_add_modMonomial_single c i]
    rw [map_add, map_mul, aeval_X]
  have hr1 : O.valuation (aeval z (modMonomial c (Finsupp.single i 1))) = 1 := by
    by_contra eva_108
    have hlt := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs hc (modMonomial c (Finsupp.single i 1)))) eva_108
    have hr0 : modMonomial c (Finsupp.single i 1) ≠ 0 := fun h0 => hdvd (X_dvd_iff_modMonomial_eq_zero.2 h0)
    obtain ⟨p, j, hp, hj, h_loc_17970, hpd⟩ := h_mem_130 K O n h z _ hc hr0 (bounded_mod_monomial i hbc) hlt
    have hji : j ≠ i := by rintro rfl; exact not_mem_vars_mod_variable c j hj
    have hx : Alg_102 (G (h * h + h + 2)) z (aeval z p) :=
      alg_of_size_aeval hL hz (by omega) (effective_form_bound_mono (by omega) hp)
    have hq := small_valuation_of_integral_derivatives (i := i) hG hL hz hD h_loc_6437 h_loc_17970 hx
    have hd := h_loc_6437 _ hq (alg_of_size_div_generator hG hL hz i hx) j
    have heq : D j (aeval z p) = z i * D j (aeval z p / z i) := by
      have hp' : aeval z p = z i * (aeval z p / z i) := by field_simp
      conv_lhs => rw [hp']
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD j i, if_neg hji, mul_zero, add_zero]
    rw [← derivation_aeval_option hD j p, heq] at hpd
    exact (valuation_mul_lt_one_of_lt_one_of_mem hi hd).ne hpd
  rw [hsplit, (O.valuation).map_add_eq_of_lt_right (by rw [hr1]; exact valuation_mul_lt_one_of_lt_one_of_mem hi (aeval_mem_of_integral_coeffs hc _)), hr1]

theorem integral_unit_transfer (h_le_5518 : exists_integral_denominator) {O' : ValuationSubring K} (hz : AlgebraicIndependent ℚ z) {h : ℕ}
    (h_loc_23366 : coordinate_valuation_condition h O z i) (hc' : rationals_and_tuple_mem_valuation_subring O' z)
    (h_loc_12522 : ∀ b, IsIntegral (ring z) b → O.valuation b = 1 → O'.valuation b = 1) {a : K} (ha : a ∈ O)
    (hsize : Alg_102 h z a) : a ∈ O' := by
  obtain ⟨b, hb, hba, hb1⟩ := h_le_5518 K O n h z i a hz h_loc_23366 hsize ha
  have h_loc_12395 := h_loc_12522 b hb hb1
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by rintro rfl; simp at hb1
  have h_le_7192 : b⁻¹ ∈ O' := by rw [← O'.valuation_le_one_iff, map_inv₀, h_loc_12395, inv_one]
  have hab : a = b * a * b⁻¹ := by field_simp
  rw [hab]
  exact mul_mem (mem_of_integral_fraction hc' hba) h_le_7192

end integral_derivation_condition

open integral_derivation_condition in
theorem integral_derivation_condition_holds : integral_derivation_condition := by
  intro h_arg_14732 h_mem_130 h_le_5518 h_loc_5865 h_loc_3740 hAD h_arg_9594 h_loc_9541 G G' h_le_8207 hL h_loc_8050 g K _ _ O n z D i hlo_136 hD hc hi h_loc_6437
  have hG : Num_100 G := h_le_8207.1
  have hz : AlgebraicIndependent ℚ z := hlo_136.1
  have hzi : z i ≠ 0 := hz.ne_zero i
  have algebraic_relation_of_cofinite_specializations : ∀ {c m : ℕ}, c ≤ 1000 → 2 ≤ m → c ≤ G^[m] g := fun hc hm =>
    hG.up (hc.trans (hG.thousand_le_majorant g)) hm
  have exists_bounded_nonvanishing_multiplier : ∀ {m m' : ℕ}, m ≤ m' → G^[m] g ≤ G^[m'] g := fun hm => hG.iterate_le_size_add_mul hm le_rfl
  have star : ∀ m ≤ 99, ∀ x ∈ O, Alg_102 (G^[m] g) z x → ∀ j, D j x ∈ O :=
    fun m hm x hx hs => h_loc_6437 x hx (alg_111 (h_le_8207.le le_rfl hm) hs)
  obtain ⟨y, W, hgen, hW, hy⟩ := h_loc_8050 g K n z hlo_136
  have h_loc_9519 := fun k => h_loc_9541 K n (G g) k z D i y W hD hgen hW
  have differential_eq : 2 ≤ G g := (hG.add_two_le_majorant_1 g).trans' (by omega)
  have h4 : 4 * G g ≤ G^[5] g := hG.mat_101 (algebraic_relation_of_cofinite_specializations (by norm_num) (by norm_num)) (exists_bounded_nonvanishing_multiplier (m := 1) (m' := 4) (by norm_num))
  have hN : G (4 * G g) ≤ G^[6] g := hG.apply_le_iterate_succ h4
  have hde : Alg_102 (G (4 * G g)) z (eval_section_at_point z y W.derivative) :=
    alg_of_size_of_quotient_extension hL hz (by omega) (alg_111 (by omega) hy) (h_loc_9519 0).2
  have has_deriv_at_radial_eval : ∀ k ≤ G (4 * G g) + 1, Alg_102 (G^[11] g) z ((D i)^[k] y) := by
    intro k hk
    have h2 : G (4 * G g) + 2 ≤ G^[7] g := hG.lev_100 hN (algebraic_relation_of_cofinite_specializations (by norm_num) (by norm_num))
    have ha : G g + (k + 1) ≤ G^[8] g := hG.lev_100 (exists_bounded_nonvanishing_multiplier (m := 1) (m' := 7) (by norm_num)) (by omega)
    have analytic_germ_condition_holds : (G g + k + 1) ^ 3 ≤ G^[9] g := hG.pow_le_span_bounded_monomials (by omega) (algebraic_relation_of_cofinite_specializations (by norm_num) (by norm_num))
    have hB : 30 * (G g + k + 1) ^ 3 ≤ G^[10] g := hG.mat_101 (algebraic_relation_of_cofinite_specializations (by norm_num) (by norm_num)) analytic_germ_condition_holds
    have hle : G g + k + 1 ≤ (G g + k + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    exact alg_111 (hG.apply_le_iterate_succ hB)
      (alg_of_size_of_quotient_extension hL hz (by omega) (alg_111 (by omega) hy) (h_loc_9519 k).1)
  have h_loc_9611 : G^[3] (G (G^[11] g * G^[11] g + G^[11] g + 2)) ≤ G^[17] g := by
    have h1 : G^[11] g * G^[11] g ≤ G^[12] g := hG.mat_101 le_rfl le_rfl
    have h2 : G^[11] g + 2 ≤ G^[12] g := hG.lev_100 le_rfl (algebraic_relation_of_cofinite_specializations (by norm_num) (by norm_num))
    have h3 : G^[11] g * G^[11] g + (G^[11] g + 2) ≤ G^[13] g := hG.lev_100 h1 h2
    have h5 : G^[11] g * G^[11] g + G^[11] g + 2 ≤ G^[13] g := by omega
    exact hG.iterate_le_iterate_add_1 3 (hG.apply_le_iterate_succ h5)
  have h_loc_18936 : coordinate_valuation_condition (G^[11] g) O z i :=
    valuation_derivation_size_bound hG hL h_mem_130 hz hD hc hi fun x hx hs => star 17 (by norm_num) x hx (alg_111 h_loc_9611 hs)
  obtain ⟨O', h_arg_9938, hunit⟩ := h_loc_3740 K O n z i hz hc hi
  have hc' : rationals_and_tuple_mem_valuation_subring O' z := (h_arg_9938 0).1
  have step : ∀ a ∈ O, Alg_102 (G^[11] g) z a → a ∈ O' := fun a ha hs =>
    integral_unit_transfer h_le_5518 hz h_loc_18936 hc' hunit ha hs
  have h_mem_1530 : y ∈ O := monic_root_mem_valuation_ring (aeval z).toRingHom (fun r => aeval_mem_of_integral_coeffs hc r) hgen.1
    (show W.eval₂ (aeval z).toRingHom y = 0 from hgen.2.1)
  have h_le_806 : ∀ k ≤ G (4 * G g) + 1, (D i)^[k] y ∈ O := by
    intro k hk
    induction k with
    | zero => exact h_mem_1530
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact star 11 (by norm_num) _ (ih (by omega)) (has_deriv_at_radial_eval k (by omega)) i
  have h_mem_2010 : y ∈ O' := step y h_mem_1530 (alg_111 (exists_bounded_nonvanishing_multiplier (m := 1) (by norm_num)) hy)
  have h_mem_2428 : W.derivative.eval₂ (aeval z).toRingHom y ∈ O' :=
    integral_derivation_condition.eval₂_mem (aeval z).toRingHom (fun r => aeval_mem_of_integral_coeffs hc' r) W.derivative h_mem_2010
  have hquot := (h_loc_5865 K O' n (G (4 * G g)) z i _ hz (h_arg_9938 _) hde hgen.2.2.1).1 h_mem_2428
  refine ⟨O', hAD K O' n z i hzi h_arg_9938,
    h_arg_9594 K O' n (G (4 * G g)) z D i y W ((h_arg_14732 K n z).1 g hlo_136) hD h_arg_9938 hgen hquot
      (fun k hk => step _ (h_le_806 k hk) (has_deriv_at_radial_eval k hk)),
    fun x hx => ⟨fun h_loc_13692 => step x h_loc_13692 (alg_111 (hG.le_iterate_of_growth 11 g) hx), fun hxv => ?_⟩⟩
  have hq : x / z i ∈ O := small_valuation_of_integral_derivatives hG hL hz hD (fun x hx hs => star 3 (by norm_num) x hx hs) hxv hx
  have hq' : x / z i ∈ O' := step _ hq (alg_111 (exists_bounded_nonvanishing_multiplier (by norm_num)) (alg_of_size_div_generator hG hL hz i hx))
  have hxz : x = z i * (x / z i) := by field_simp
  rw [hxz]
  exact valuation_mul_lt_one_of_lt_one_of_mem (h_arg_9938 0).2.1 hq'

end w_arith.polynomial_submodule_integrality_condition
