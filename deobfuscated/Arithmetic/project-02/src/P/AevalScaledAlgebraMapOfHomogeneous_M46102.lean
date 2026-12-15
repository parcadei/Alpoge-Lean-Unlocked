module
public import P.IntegralDifferentialBasis_M66931
public import P.EffectiveFormBoundMono_M83746

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness w_arith.NumberFieldProjectiveHeights w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition Real

private theorem point_val_pow_1 {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {a : K} (ha : a ∈ z.A) (e : ℕ) :
    z.val (a ^ e) = z.val a ^ e := by
  rw [val_eq_hom_of_mem z ha, val_eq_hom_of_mem z (z.A.pow_mem ha e)]
  exact map_pow z.φ ⟨a, ha⟩ e

private theorem point_val_zero_1 {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z z.A.zero_mem]
  exact map_zero z.φ

private theorem val_one_3 {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z z.A.one_mem]
  exact map_one z.φ

private theorem valuation_inv_and_ne_zero {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {a : K} (ha : a ∈ z.A)
    (hi : a⁻¹ ∈ z.A) (h0 : a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ := by
  have h := residue_congr_mul z ha hi
  rw [mul_inv_cancel₀ h0, val_one_3] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem place_norm_pow_1 (hPL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 := (hl 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [mul_one] at h1
    rw [pow_zero, pow_zero]
    exact (mul_right_eq_self₀.mp h1.symm).resolve_right h0
  | succ k ih => rw [pow_succ, (hl _ _).1, ih, pow_succ]

private theorem factorial_growth_bound_mono (hPL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F) {a c : ℕ}
    (h : a ≤ c) : w.bound (counting_profile_condition_factorial a) ≤ w.bound (counting_profile_condition_factorial c) := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : counting_profile_condition_factorial c = counting_profile_condition_factorial a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (hPL F).2.1 w
  rw [he, (hl (counting_profile_condition_factorial a) ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (hl (counting_profile_condition_factorial a) 1).1) (hl ⟨m, hm0⟩ 1).1

private theorem aeval_scaled_algebra_map_of_homogeneous {σ F : Type} [Field F] {p : MvPolynomial σ ℤ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : F) (x : σ → F) : aeval (fun i => c * x i) p = c ^ d * aeval x p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hp (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

private theorem bounded_var_pow {σ : Type} (s : σ) {k g : ℕ} (h : k ≤ g) : Bounded_1 g (X s ^ k : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X_pow]; exact h, ?_⟩
  rw [support_X_pow]
  simp [X_pow_eq_monomial, Nat.one_le_two_pow]

private theorem aeval_mem_valuation_subring_of_coeffs_mem {K ι : Type} [Field K] (O : ValuationSubring K) (w : ι → K) (hw : ∀ l, w l ∈ O)
    (p : MvPolynomial ι ℤ) : aeval w p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hw i)

private theorem one_le_valuation_inv {K : Type} [Field K] (O : ValuationSubring K) {c : K} (hc : c ∈ O)
    (h0 : c ≠ 0) : 1 ≤ O.valuation c⁻¹ := by
  have h1 := (O.valuation_le_one_iff c).2 hc
  have hm : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := hm.symm
    _ ≤ 1 * O.valuation c⁻¹ := by gcongr
    _ = O.valuation c⁻¹ := one_mul _

private theorem valuation_eq_one_of_off_boundary {K : Type} [Field K] (O : ValuationSubring K) {c : K} (hc : c ∈ O) (hi : c⁻¹ ∈ O)
    (h0 : c ≠ 0) : O.valuation c = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff c).2 hc) ?_
  simpa using one_le_valuation_inv O hi (inv_ne_zero h0)

private theorem exists_nonvanishing_jacobian {P : Pair} {m k : ℕ} {f : P.K} (hf : height_pair_condition P m k f) (eq_zero_of_rat_mul_integral : f ≠ 0)
    (b : Fin (P.M + 1)) (O : ValuationSubring P.K) (hO : IsDivisorial_1 ℚ P.n O) (ht : ∀ i, P.x i / P.x b ∈ O) :
    ∃ u : Fin P.n → P.K, P.der_117 u ≠ 0 ∧ 1 ≤ O.valuation (P.x b ^ k / f * P.der_117 u ^ m) ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1) := by
  obtain ⟨u, blo_104, hc, hu⟩ := hf O b hO ht
  refine ⟨u, blo_104, ?_, hu⟩
  have hc0 : f / (P.x b ^ k * P.der_117 u ^ m) ≠ 0 :=
    div_ne_zero eq_zero_of_rat_mul_integral (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ blo_104))
  have he : P.x b ^ k / f * P.der_117 u ^ m = (f / (P.x b ^ k * P.der_117 u ^ m))⁻¹ := by
    rw [inv_div]; ring
  rw [he]
  exact one_le_valuation_inv O hc hc0

private theorem local_height_le_coordinate_height (hPL : AbsoluteValueExtensionLaws) (P : Pair) {F ι : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (c : ι → F) (w : Place_1 F) (h : ¬ ∃ v, w = .inr v ∧ ¬ AffineRatioCover.finite_place_point_condition_1 P y v) :
    local_height_1 w c ≤ local_coordinate_height_1 P y w := by
  have hn : 0 ≤ w.log_residue_norm := ((hPL F).2.1 w 1 1).2.2.1
  have hc : local_height_1 w c ≤ w.log_residue_norm := by
    unfold local_height_1; split_ifs
    · exact le_rfl
    · exact hn
  rcases w with v | v
  · have h0 : local_coordinate_height_1 P y (.inl v) ≥ 0 := by
      unfold local_coordinate_height_1; split_ifs
      · exact hn
      · exact le_rfl
    exact hc.trans ((show Place_1.log_residue_norm (Sum.inl v : Place_1 F) = 0 from rfl).le.trans h0)
  · have hm : AffineRatioCover.finite_place_point_condition_1 P y v := by
      by_contra hm; exact h ⟨v, rfl, hm⟩
    unfold local_coordinate_height_1
    rw [if_pos ⟨v, rfl, hm⟩]
    exact hc

theorem logarithmic_valuation_property : local_valuation_bound_of_finite_place_bound := by
  intro hPL G G' h_le_8207 hS h_loc_14536 h_loc_6447 h_loc_1609 g P T m k N f h_le_6850 hT hDiv eq_zero_of_rat_mul_integral F _ _ z w hz
  have hG := h_le_8207.1
  have h_loc_24806 := h_le_6850.1
  have h_loc_19137 := h_le_6850.2.1
  have pairing_sub_left := (h_loc_14536 g P T m k N f h_le_6850 hT).1
  let E : FinitelyIndexedField := ⟨P.K, Fin P.n, P.x ∘ T, h_loc_24806.2.1⟩
  have h_mem_1466 := hS.1
  have h_loc_22492 := hS.2.1
  have h_le_1706 : g + 2 ≤ G g := add_two_le_majorant_1 hG g
  have c0 : g ≤ G g := (Nat.le_add_right g 2).trans h_le_1706
  have c1 : G g ≤ G (G g) := hG.1 c0
  have c2 : G (G g) ≤ G (G (G g)) := hG.1 c1
  have curve_point_vanishing_of_fiber_hypotheses : G (G (G g)) ≤ G (G (G (G g))) := hG.1 c2
  have hfin : G (G (G (G g))) ≤ G' g :=
    (maj_100 hG (show 4 ≤ 99 by norm_num) g).trans (h_le_8207.2 g)
  have hA : ∀ {s : ℕ} {x : P.K}, s ≤ G (G (G (G g))) → Alg_102 s (P.x ∘ T) x → x ∈ z.A :=
    fun hs hx => hz _ (alg_111 (hs.trans hfin) hx)
  have hgen : point_complexity_bound (G (G (G (G g)))) (P.x ∘ T) z := fun x hx => hz x (alg_111 hfin hx)
  have hM : P.M + 1 + 1 ≤ G (G (G g)) := by
    have := add_two_le_majorant_1 hG g
    have := h_loc_24806.1
    omega
  have hm1 : m ≤ G (G (G g)) := by have := h_loc_19137; omega
  have hxs : ∀ b, Alg_102 g (P.x ∘ T) (P.x b) := h_loc_24806.2.2.1
  have h_mem_2192 : ∀ b, Alg_102 (G g) (P.x ∘ T) (P.x b)⁻¹ := fun b => (h_mem_1466 E g _ _ (hxs b) (hxs b)).2.2.2.1
  have polynomial_criterion_of_level_bounds : ∀ b j, Alg_102 (G (G g)) (P.x ∘ T) (P.x j / P.x b) := fun b j => by
    rw [div_eq_mul_inv]; exact (h_mem_1466 E (G g) _ _ (alg_111 c0 (hxs j)) (h_mem_2192 b)).2.1
  have h_loc_12530 : ∀ i, Alg_102 (G (G g)) (P.x ∘ T) (f i)⁻¹ := fun i => (h_mem_1466 E (G g) _ _ (pairing_sub_left i) (pairing_sub_left i)).2.2.2.1
  have hbs : ∀ b i, f i ≠ 0 → Alg_102 (G (G g)) (P.x ∘ T) (P.x b ^ k / f i) := by
    intro b i hi
    refine (h_loc_22492 E (G g) (Option (Fin (P.M + 1)))).1 (fun o => o.elim (f i) P.x) _ ?_ ?_
    · intro o; cases o with
      | none => exact pairing_sub_left i
      | some c => exact alg_111 c0 (hxs c)
    · refine ⟨X (some b) ^ k, X none ^ 1, bounded_var_pow _ (by omega), bounded_var_pow _ (by omega), ?_, ?_⟩
      · simpa using hi
      · simp only [map_pow, aeval_X, Option.elim, pow_one]; field_simp
  have hxA : ∀ b, P.x b ∈ z.A := fun b => hA (by omega) (hxs b)
  have h_mem_452 : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => hA (by omega) (h_mem_2192 b)
  have hfA : ∀ i, f i ∈ z.A := fun i => hA (by omega) (pairing_sub_left i)
  have h_mem_2019 : ∀ i, (f i)⁻¹ ∈ z.A := fun i => hA (by omega) (h_loc_12530 i)
  have hl := (hPL F).1 w
  have noe_100 := (hPL F).2.1 w
  have h_loc_12976 : ∀ x : F, 0 ≤ w.norm x := fun x => (hl x x).2.2.1
  have h_loc_24316 : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (h_loc_12976 x) (fun h => hx ((hl x x).2.2.2.1.1 h.symm))
  obtain ⟨exi_122, analytic_polynomial_condition_of_special_linear⟩ := exists_eq_ciSup_of_finite (f := fun b => w.norm (z.val (P.x b)))
  have hle : ∀ b, w.norm (z.val (P.x b)) ≤ w.norm (z.val (P.x exi_122)) := fun b => by
    rw [analytic_polynomial_condition_of_special_linear]; exact le_ciSup (f := fun b => w.norm (z.val (P.x b))) (Finite.bddAbove_range _) b
  have hb01 : 1 ≤ w.norm (z.val (P.x exi_122)) := by
    have := hle 0
    rwa [P.x_zero, val_one_3, ← pow_zero (1 : F), place_norm_pow_1 hPL, pow_zero] at this
  have h_lt_670 : 0 < w.norm (z.val (P.x exi_122)) := zero_lt_one.trans_le hb01
  obtain ⟨ist_101, hi1⟩ : ∃ i, f i ≠ 0 := by
    by_contra h; push_neg at h; exact eq_zero_of_rat_mul_integral (funext h)
  haveI : Nonempty (Fin N) := ⟨ist_101⟩
  obtain ⟨i0, mul_vec_mem_kernel⟩ := exists_eq_ciSup_of_finite (f := fun i => w.norm (z.val (f i)))
  have h_le_7658 : ∀ i, w.norm (z.val (f i)) ≤ w.norm (z.val (f i0)) := fun i => by
    rw [mul_vec_mem_kernel]; exact le_ciSup (f := fun i => w.norm (z.val (f i))) (Finite.bddAbove_range _) i
  have h_ne_zero_461 : z.val (f ist_101) ≠ 0 := by
    have h := residue_congr_mul z (hfA ist_101) (h_mem_2019 ist_101)
    rw [mul_inv_cancel₀ hi1, val_one_3] at h
    exact left_ne_zero_of_mul_eq_one h.symm
  have h_lt_308 : 0 < w.norm (z.val (f i0)) := (h_loc_24316 _ h_ne_zero_461).trans_le (h_le_7658 ist_101)
  have h_ne_zero_503 : z.val (f i0) ≠ 0 := fun h => by rw [h, (hl 0 0).2.2.2.1.2 rfl] at h_lt_308; exact lt_irrefl _ h_lt_308
  have h_ne_zero_1 : f i0 ≠ 0 := fun h => h_ne_zero_503 (by rw [h, point_val_zero_1])
  obtain ⟨map_polynomial_family_comp, h_ne_zero_1195⟩ : ∃ map_polynomial_family_comp, map_polynomial_family_comp = P.x exi_122 ^ k / f i0 := ⟨_, rfl⟩
  have h_ne_zero_1275 : map_polynomial_family_comp ≠ 0 := by rw [h_ne_zero_1195]; exact div_ne_zero (pow_ne_zero _ (P.x_ne exi_122)) h_ne_zero_1
  have h_loc_19402 : Alg_102 (G (G g)) (P.x ∘ T) map_polynomial_family_comp := h_ne_zero_1195 ▸ hbs exi_122 i0 h_ne_zero_1
  have h_loc_6231 : z.val map_polynomial_family_comp = z.val (P.x exi_122) ^ k * (z.val (f i0))⁻¹ := by
    rw [h_ne_zero_1195, div_eq_mul_inv, residue_congr_mul z (z.A.pow_mem (hxA exi_122) k) (h_mem_2019 i0), point_val_pow_1 z (hxA exi_122),
      valuation_inv_and_ne_zero z (hfA i0) (h_mem_2019 i0) h_ne_zero_1]
  have h_loc_20736 : w.norm (z.val map_polynomial_family_comp) = w.norm (z.val (P.x exi_122)) ^ k * (w.norm (z.val (f i0)))⁻¹ := by
    rw [h_loc_6231, (hl _ _).1, place_norm_pow_1 hPL, (hl _ 1).2.1]
  have h_lt_1199 : 0 < w.norm (z.val map_polynomial_family_comp) := by rw [h_loc_20736]; positivity
  have hlo_102 : log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) =
      -log (w.norm (z.val map_polynomial_family_comp)) := by
    rw [← analytic_polynomial_condition_of_special_linear, ← mul_vec_mem_kernel, h_loc_20736, log_mul (pow_ne_zero _ h_lt_670.ne') (inv_ne_zero h_lt_308.ne'), log_pow, log_inv]
    ring
  obtain ⟨t, htd⟩ : ∃ t : Fin (P.M + 1) → P.K, t = fun j => P.x j / P.x exi_122 := ⟨_, rfl⟩
  have integral_polynomial_relation_holds : ∀ j, t j = P.x j / P.x exi_122 := fun j => by rw [htd]
  have htA : ∀ j, t j ∈ z.A := fun j => integral_polynomial_relation_holds j ▸ hA (by omega) (polynomial_criterion_of_level_bounds exi_122 j)
  have hvt : ∀ j, z.val (t j) = z.val (P.x j) * (z.val (P.x exi_122))⁻¹ := fun j => by
    rw [integral_polynomial_relation_holds, div_eq_mul_inv, residue_congr_mul z (hxA j) (h_mem_452 exi_122), valuation_inv_and_ne_zero z (hxA exi_122) (h_mem_452 exi_122) (P.x_ne exi_122)]
  have hnt : ∀ j, w.norm (z.val (t j)) ≤ 1 := fun j => by
    rw [hvt, (hl _ _).1, (hl _ 1).2.1, ← div_eq_mul_inv, div_le_one h_lt_670]
    exact hle j
  have height_ratio_le := fun O hO (h_loc_12522 : ∀ j, t j ∈ O) =>
    exists_nonvanishing_jacobian (hDiv i0) h_ne_zero_1 exi_122 O hO (fun j => integral_polynomial_relation_holds j ▸ h_loc_12522 j)
  have hB : log (w.bound (counting_profile_condition_factorial (G (G (G (G g)))))) ≤ log (w.bound (counting_profile_condition_factorial (G' g))) :=
    log_le_log (zero_lt_one.trans_le (noe_100 _ 1).1) (factorial_growth_bound_mono hPL w hfin)
  have h_le_4045 : 0 ≤ ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) :=
    add_nonneg (Finset.sum_nonneg fun i _ => posLog_nonneg)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => posLog_nonneg))
  have h_lt_325 : 0 ≤ (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) /
      ((g : ℝ) + 1) := div_nonneg h_le_4045 (by positivity)
  by_cases h_mem_2233 : ∃ v, w = .inr v ∧ ¬ AffineRatioCover.finite_place_point_condition_1 P (z.val ∘ P.x) v
  ·
    obtain ⟨v, hwv, hnm⟩ := h_mem_2233
    have h_loc_14297 : local_coordinate_height_1 P (z.val ∘ P.x) w = 0 := by
      unfold local_coordinate_height_1
      rw [if_neg]
      rintro ⟨v', hv', hm⟩
      rw [hwv] at hv'
      obtain rfl := Sum.inr_injective hv'
      exact hnm hm
    simp only [AffineRatioCover.finite_place_point_condition_1, not_forall, not_exists, not_lt] at hnm
    obtain ⟨j, hj⟩ := hnm
    obtain ⟨h, h_le_545⟩ : ∃ h, h = aeval t (P.g j) := ⟨_, rfl⟩
    have weighted_polynomial_element_1 := specialize_mv_polynomial z t htA (P.g j)
    rw [← h_le_545] at weighted_polynomial_element_1
    have h_loc_18591 : z.val h = (z.val (P.x exi_122))⁻¹ ^ P.deg j * aeval (fun b => z.val (P.x b)) (P.g j) := by
      rw [weighted_polynomial_element_1.2, ← aeval_scaled_algebra_map_of_homogeneous (P.homogeneous j)]
      have h_loc_24996 : (fun l => z.val (t l)) = fun i => (z.val (P.x exi_122))⁻¹ * z.val (P.x i) :=
        funext fun l => by rw [hvt, mul_comm]
      rw [h_loc_24996]
    have h_loc_6109 : 1 ≤ w.norm (z.val h) := by
      rw [h_loc_18591, (hl _ _).1, place_norm_pow_1 hPL, (hl _ 1).2.1, inv_pow, ← div_eq_inv_mul,
        one_le_div (pow_pos h_lt_670 _), hwv]
      simp only [Place_1.norm]
      exact hj exi_122
    have log_height_linear_family : h ≠ 0 := fun h0 => by
      rw [h0, point_val_zero_1, (hl 0 0).2.2.2.1.2 rfl] at h_loc_6109; exact absurd h_loc_6109 (by norm_num)
    have h_loc_18246 : Alg_102 (G (G (G g))) (P.x ∘ T) h⁻¹ := by
      refine (h_loc_22492 E (G (G g)) (Fin (P.M + 1))).1 t h⁻¹ (fun l => integral_polynomial_relation_holds l ▸ polynomial_criterion_of_level_bounds exi_122 l) ⟨X 0 ^ 0, P.g j,
        bounded_var_pow _ (Nat.zero_le _), effective_form_bound_mono (c0.trans c1) (h_loc_24806.2.2.2 j), h_le_545 ▸ log_height_linear_family, ?_⟩
      rw [← h_le_545, mul_inv_cancel₀ log_height_linear_family]; simp
    have h_mem_1031 : h⁻¹ ∈ z.A := hA (by omega) h_loc_18246
    have h_le_4110 : w.norm (z.val h⁻¹) ≤ 1 := by
      rw [valuation_inv_and_ne_zero z weighted_polynomial_element_1.1 h_mem_1031 log_height_linear_family, (hl _ 1).2.1]; exact inv_le_one_of_one_le₀ h_loc_6109
    obtain ⟨t', h_ne_zero_978, ht's⟩ : ∃ t' : Fin (P.M + 1 + 1) → P.K, t' 0 = h⁻¹ ∧ ∀ j, t' j.succ = t j :=
      ⟨Fin.cons h⁻¹ t, rfl, fun j => rfl⟩
    have h_loc_7541 : bounded_parameter_specialization (G (G (G g))) P T m t' map_polynomial_family_comp := by
      refine ⟨pair_bound_mono (c0.trans (c1.trans c2)) h_loc_24806, hT, hM, hm1, Fin.forall_fin_succ.2 ⟨?_, fun l => ?_⟩,
        alg_111 c2 h_loc_19402, h_ne_zero_1275, ?_⟩
      · rw [h_ne_zero_978]; exact h_loc_18246
      · rw [ht's, integral_polynomial_relation_holds]; exact alg_111 c2 (polynomial_criterion_of_level_bounds exi_122 l)
      · intro O hO hC
        have h_loc_20009 : ∀ l, t l ∈ O := fun l => ht's l ▸ hC.2 l.succ
        obtain ⟨u, -, h1, hu⟩ := height_ratio_le O hO h_loc_20009
        refine ⟨u, hu ⟨j, ?_⟩, h_ne_zero_1195 ▸ h1⟩
        have hm : aeval (fun i => P.x i / P.x exi_122) (P.g j) = h := by rw [h_le_545, htd]
        rw [hm]
        exact valuation_eq_one_of_off_boundary O (h_le_545 ▸ aeval_mem_valuation_subring_of_coeffs_mem O t h_loc_20009 (P.g j)) (h_ne_zero_978 ▸ hC.2 0) log_height_linear_family
    obtain ⟨u, hu, hineq⟩ := h_loc_1609 (G (G (G g))) P T m (P.M + 1 + 1) t' map_polynomial_family_comp h_loc_7541 F z w hgen
      (Fin.forall_fin_succ.2 ⟨by rw [h_ne_zero_978]; exact h_le_4110, fun l => by rw [ht's]; exact hnt l⟩)
    refine ⟨u, ⟨fun l => alg_111 hfin (hu.1 l), hu.2⟩, ?_⟩
    rw [hlo_102, h_loc_14297, add_zero]
    have hinv : log⁺ (w.norm (z.val map_polynomial_family_comp))⁻¹ ≤ ∑ i, log⁺ (w.norm (z.val (f i))) := by
      refine (posLog_le_posLog (by linarith [inv_nonneg.2 (h_loc_12976 (z.val map_polynomial_family_comp))]) ?_).trans
        (Finset.single_le_sum (f := fun i => log⁺ (w.norm (z.val (f i)))) (fun i _ => posLog_nonneg)
          (Finset.mem_univ i0))
      rw [h_loc_20736, mul_inv, inv_inv]
      exact mul_le_of_le_one_left (h_loc_12976 _) (inv_le_one_of_one_le₀ (one_le_pow₀ hb01))
    have hgg : (g : ℝ) + 1 ≤ (G (G (G g)) : ℕ) + 1 := by
      have : g ≤ G (G (G g)) := c0.trans (c1.trans c2)
      exact_mod_cast Nat.add_le_add_right this 1
    have hdl : (log⁺ (w.norm (z.val map_polynomial_family_comp))⁻¹ + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) /
        ((G (G (G g)) : ℕ) + 1 : ℝ) ≤
        (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / ((g : ℝ) + 1) :=
      (div_le_div_of_nonneg_right (by linarith [hinv]) (by positivity)).trans
        (div_le_div_of_nonneg_left h_le_4045 (by positivity) hgg)
    linarith
  ·
    obtain ⟨u, i, hu, blo_104, hineq⟩ := h_loc_6447 (G (G (G g))) P T (P.M + 1) 1 m t (fun _ => map_polynomial_family_comp)
      (pair_bound_mono (c0.trans (c1.trans c2)) h_loc_24806) hT (by omega) (by omega) hm1
      (fun l => by rw [integral_polynomial_relation_holds]; exact alg_111 c2 (polynomial_criterion_of_level_bounds exi_122 l)) (fun _ => alg_111 c2 h_loc_19402) ⟨0, h_ne_zero_1275⟩
      (fun O hO hC => by obtain ⟨u, -, h1, -⟩ := height_ratio_le O hO hC.2; exact ⟨u, 0, h_ne_zero_1195 ▸ h1⟩) F z w hgen
      (fun l => (hnt l).trans (noe_100 _ 1).1)
    beta_reduce at hineq
    refine ⟨u, ⟨fun l => alg_111 hfin (hu l), blo_104⟩, ?_⟩
    rw [hlo_102]
    have commute_adjoin_of_commute_pow := local_height_le_coordinate_height hPL P (z.val ∘ P.x) (z.val ∘ u) w h_mem_2233
    have hB1 : 0 < w.bound (counting_profile_condition_factorial (G (G (G (G g))))) := zero_lt_one.trans_le (noe_100 _ 1).1
    have h_mem_2078 : 0 < w.norm (z.val (P.der_117 u)) ^ m := by
      refine lt_of_le_of_ne (pow_nonneg (h_loc_12976 _) _) fun h0 => ?_
      rw [← h0, mul_zero, mul_zero] at hineq
      exact absurd hineq (by norm_num)
    have exh_100 := log_le_log one_pos hineq
    rw [log_one, log_mul hB1.ne' (mul_pos h_lt_1199 h_mem_2078).ne', log_mul h_lt_1199.ne' h_mem_2078.ne', log_pow] at exh_100
    have parabolic_automorphism_and_mul_inv : 0 ≤ (m : ℝ) * (local_coordinate_height_1 P (z.val ∘ P.x) w - local_height_1 w (z.val ∘ u)) :=
      mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.2 commute_adjoin_of_commute_pow)
    have he : (m : ℝ) * (log (w.norm (z.val (P.der_117 u))) - local_height_1 w (z.val ∘ u) +
        local_coordinate_height_1 P (z.val ∘ P.x) w) = m * log (w.norm (z.val (P.der_117 u))) +
        m * (local_coordinate_height_1 P (z.val ∘ P.x) w - local_height_1 w (z.val ∘ u)) := by ring
    rw [he]
    linarith

end w_arith.polynomial_submodule_integrality_condition
