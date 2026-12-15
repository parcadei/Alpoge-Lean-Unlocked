import Mathlib
import P.PadicComplexValuation_M53575
import P.AevalPderivPolynomialAeval_M59265
import P.ExistsMonicDivisionDegreeBound_M61512
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.indexed_polynomial_row
open Matrix Filter Topology finite_scale_index.L finite_scale_index.E.comm_ring_condition NormedSpace IsUltrametricDist
open scoped Nat

variable {l : ℕ} [Fact l.Prime] {n : ℕ}

def padic_matrix_submonoid (l : ℕ) [Fact l.Prime] (n : ℕ) : Submonoid (transform_compatible n ℚ_[l]) where
  carrier := {x | ‖x‖ ≤ 1 ∧ ∃ x', ‖x'‖ ≤ 1 ∧ x * x' = 1 ∧ x' * x = 1}
  mul_mem' := by
    rintro a b ⟨ha, a', ha', e1, e2⟩ ⟨hb, b', hb', f1, f2⟩
    refine ⟨(norm_mul_entry_le a b).trans (mul_le_one₀ ha (norm_nonneg _) hb), b' * a', (norm_mul_entry_le b' a').trans
      (mul_le_one₀ hb' (norm_nonneg _) ha'), ?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc b, f1, one_mul, e1]
    · rw [mul_assoc, ← mul_assoc a', e2, one_mul, f2]
  one_mem' := ⟨pow_le_pow_of_exponent_bound, 1, pow_le_pow_of_exponent_bound, one_mul 1, one_mul 1⟩

theorem prime_data_has_normalized_inverse : has_normalized_inverse_data (padic_matrix_submonoid l n) := fun x ⟨h, x', h', e1, e2⟩ => ⟨h, x', ⟨h', x, h, e2, e1⟩, e1, e2⟩

theorem parabolic_lie_automorphism_pow_1 {L : IntegralLieBracket n} {g : transform_compatible n ℚ_[l]} (h : SurjectiveParabolicLieEndomorphism L g) (k : ℕ) : SurjectiveParabolicLieEndomorphism L (g ^ k) := by
  induction k with
  | zero => intro x; simp
  | succ k ih => rw [pow_succ]; exact ih.mul h

theorem normalized_powers_tendsto {δ : transform_compatible n ℚ_[l]} (h : ‖δ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) :
    ∃ X, Tendsto (fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (δ ^ (l ^ j) - 1)) atTop (𝓝 X) := by
  obtain ⟨a, X, ha, hX, -⟩ := eta_100 h
  refine ⟨X, hX.congr fun j => ?_⟩
  rw [← ha j, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ analytic_at_of_local_condition), one_smul]

theorem exists_power_close_to_one {L : IntegralLieBracket n} {g : transform_compatible n ℚ_[l]} (hK : local_bracket_compatibility L g) :
    ∃ m : ℕ, 0 < m ∧ ‖g ^ m - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := by
  have hu : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hK.1.1
  have mem : g ∈ padic_matrix_submonoid l n := ⟨(padic_inv_norm_le_of_dvd zero_le_one).2 hK.2.1, g⁻¹, (padic_inv_norm_le_of_dvd zero_le_one).2 hK.2.2,
    Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu⟩
  have e : (0 : ℝ) < ‖(l : ℚ_[l])‖ ^ 2 := pow_pos tendsto_inv_pow_at_top_zero 2
  obtain ⟨j, hj, d⟩ := exists_uniform_valuation_bound_of_is_algebraic prime_data_has_normalized_inverse mem e
  exact ⟨j, hj, d.le⟩

theorem exists_rational_matrix_family_bounds {L : IntegralLieBracket n} {J : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) {g : transform_compatible n ℚ_[l]} (hK : local_bracket_compatibility L g) : ∃ a, RationalMatrixFamilyBounds L g a := by
  obtain ⟨m, hm, hd⟩ := exists_power_close_to_one hK
  obtain ⟨a, X, ha, hX, -⟩ := eta_100 hd
  have hg : SurjectiveParabolicLieEndomorphism L g := hK.1.2
  obtain ⟨y, hy⟩ := finite_scale_index.E.ContinuousPrimeFamilies.aev_100 blo_104 X (fun k => (l : ℚ_[l]) ^ k) a
    (fun k => ⟨pow_ne_zero _ analytic_at_of_local_condition, by rw [ha k]; exact parabolic_lie_automorphism_pow_1 (parabolic_lie_automorphism_pow_1 hg m) _⟩) weight_lt_of_forall_direction_lt hX
  refine ⟨y, m, hm, ?_⟩
  rw [← hy]
  refine hX.congr fun j => ?_
  rw [pow_mul, ← ha j, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ analytic_at_of_local_condition), one_smul]

theorem normalized_power_multiple_tendsto {h Y : transform_compatible n ℚ_[l]}
    (hY : Tendsto (fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (h ^ (l ^ j) - 1)) atTop (𝓝 Y)) (k : ℕ) :
    Tendsto (fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (h ^ (k * l ^ j) - 1)) atTop (𝓝 ((k : ℚ_[l]) • Y)) := by
  set A := fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (h ^ (l ^ j) - 1) with hA
  set x := fun j : ℕ => ((l : ℚ_[l]) ^ j) • A j with hx
  have hxe : ∀ j, h ^ (l ^ j) = 1 + x j := fun j => by
    simp only [hx, hA, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (analytic_at_of_local_condition (l := l))), one_smul, add_sub_cancel]
  have x0 : Tendsto x atTop (𝓝 0) := by simpa using (weight_lt_of_forall_direction_lt (l := l)).smul hY
  have h_loc_19981 : Tendsto (fun j => ‖x j‖) atTop (𝓝 0) := by simpa using x0.norm
  have ev : ∀ᶠ j in atTop, ‖x j‖ ≤ 1 := h_loc_19981.eventually (Iic_mem_nhds zero_lt_one)
  have : ∀ j, ∃ c : transform_compatible n ℚ_[l], ‖x j‖ ≤ 1 → ‖c‖ ≤ ‖x j‖ ∧ (1 + x j) ^ k = 1 + k • x j + c * x j := fun j => by
    by_cases hj : ‖x j‖ ≤ 1
    · obtain ⟨c, hc⟩ := exists_binomial_remainder hj k
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' hj⟩
  choose c hc using this
  have c0 : Tendsto c atTop (𝓝 0) := squeeze_zero_norm' (ev.mono fun j hj => (hc j hj).1) h_loc_19981
  have lim := (hY.const_smul (k : ℚ_[l])).add (c0.mul hY)
  rw [zero_mul, add_zero] at lim
  clear_value x A
  refine lim.congr' (ev.mono fun j hj => ?_)
  have e2 := (hc j hj).2
  show (k : ℚ_[l]) • A j + c j * A j = ((l : ℚ_[l]) ^ j)⁻¹ • (h ^ (k * l ^ j) - 1)
  have hl : ((l : ℚ_[l]) ^ j) ≠ 0 := pow_ne_zero _ analytic_at_of_local_condition
  have ex : x j = (l : ℚ_[l]) ^ j • A j := by rw [hx]
  rw [mul_comm k, pow_mul, hxe, e2, add_assoc, add_sub_cancel_left, ex, mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ_[l]]
  simp only [smul_add, smul_smul]
  rw [inv_mul_cancel₀ hl, one_smul, mul_left_comm, inv_mul_cancel₀ hl, mul_one]

theorem unique_up_to_positive_rational_smul {L : IntegralLieBracket n} {J : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) {g : transform_compatible n ℚ_[l]} {a a' : complex_coordinate_condition n ℚ_[l]}
    (ha : RationalMatrixFamilyBounds L g a) (ha' : RationalMatrixFamilyBounds L g a') : ∃ q : ℚ, 0 < q ∧ a' = (q : ℚ_[l]) • a := by
  obtain ⟨m, hm, ta⟩ := ha
  obtain ⟨m', hm', h_loc_5229⟩ := ha'
  have t1 := normalized_power_multiple_tendsto (h := g ^ m) (ta.congr fun j => by rw [pow_mul]) m'
  have t2 := normalized_power_multiple_tendsto (h := g ^ m') (h_loc_5229.congr fun j => by rw [pow_mul]) m
  have e : (m' : ℚ_[l]) • ad L ℚ_[l] a = (m : ℚ_[l]) • ad L ℚ_[l] a' := by
    refine tendsto_nhds_unique t1 (t2.congr fun j => ?_)
    rw [← pow_mul, ← pow_mul, ← mul_assoc, ← mul_assoc, mul_comm m m']
  have hm0 : (m : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  refine ⟨(m' : ℚ) / m, by positivity, ad_injective_1 blo_104 ?_⟩
  rw [ad_smul_of_comm_ring, show ad L ℚ_[l] a' = (m : ℚ_[l])⁻¹ • ((m : ℚ_[l]) • ad L ℚ_[l] a') by
    rw [smul_smul, inv_mul_cancel₀ hm0, one_smul], ← e, smul_smul]
  congr 1
  push_cast
  rw [div_eq_mul_inv, mul_comm]

theorem ad_mem_adjoin_matrix {L : IntegralLieBracket n} {g : transform_compatible n ℚ_[l]} {a : complex_coordinate_condition n ℚ_[l]} (ha : RationalMatrixFamilyBounds L g a) :
    ad L ℚ_[l] a ∈ Algebra.adjoin ℚ_[l] {g} := by
  obtain ⟨m, -, ta⟩ := ha
  have hc : IsClosed ((Algebra.adjoin ℚ_[l] {g}).toSubmodule : Set (transform_compatible n ℚ_[l])) :=
    Submodule.closed_of_finiteDimensional _
  refine hc.mem_of_tendsto ta (Eventually.of_forall fun j => ?_)
  show _ ∈ Algebra.adjoin ℚ_[l] {g}
  exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Subalgebra.pow_mem _
    (Algebra.self_mem_adjoin_singleton _ _) _) (Subalgebra.one_mem _)) _


theorem prime_norm_pow_le_factorial_norm (m : ℕ) (hm : m ≠ 0) : ‖(l : ℚ_[l])‖ ^ (m - 1) ≤ ‖((m ! : ℕ) : ℚ_[l])‖ := by
  have wed_100 := padicValNat_factorial_lt_of_ne_zero (p := l) hm
  have level_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have nd : ¬ ((l : ℤ) ^ (padicValNat l m ! + 1) ∣ (m ! : ℤ)) := fun h =>
    pow_succ_padicValNat_not_dvd (Nat.factorial_ne_zero m) (by exact_mod_cast h)
  have h1 : ¬ ‖((m ! : ℤ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-((padicValNat l m ! + 1 : ℕ) : ℤ)) := fun h =>
    nd ((Padic.norm_int_le_pow_iff_dvd _ _).1 h)
  rw [Padic.norm_le_pow_iff_norm_lt_pow_add_one] at h1
  push_neg at h1
  have e : (-((padicValNat l m ! + 1 : ℕ) : ℤ) + 1) = -((padicValNat l m ! : ℕ) : ℤ) := by push_cast; ring
  rw [e, _root_.zpow_neg, zpow_natCast] at h1
  rw [Padic.norm_p, inv_pow]
  calc ((l : ℝ) ^ (m - 1))⁻¹ ≤ ((l : ℝ) ^ (padicValNat l m !))⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ level_ne_one (by omega))
    _ ≤ _ := by simpa using h1

theorem norm_exp_series_term_le {x : transform_compatible n ℚ_[l]} (m : ℕ) (hm : m ≠ 0) :
    ‖((m ! : ℚ_[l]))⁻¹ • x ^ m‖ ≤ ‖x‖ * (‖x‖ / ‖(l : ℚ_[l])‖) ^ (m - 1) := by
  have p0 := tendsto_inv_pow_at_top_zero (l := l)
  rw [norm_smul, norm_inv]
  have f := prime_norm_pow_le_factorial_norm (l := l) m hm
  have fpos : 0 < ‖((m ! : ℕ) : ℚ_[l])‖ := lt_of_lt_of_le (by positivity) f
  have summand_witt_lift : ‖x ^ m‖ ≤ ‖x‖ * ‖x‖ ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm)]
    exact norm_pow_le' x (Nat.pos_of_ne_zero hm)
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm, ← mul_assoc]
  calc ‖(l : ℚ_[l])‖ ^ (m - 1) * ‖((m ! : ℕ) : ℚ_[l])‖⁻¹ * ‖x ^ m‖
      ≤ ‖((m ! : ℕ) : ℚ_[l])‖ * ‖((m ! : ℕ) : ℚ_[l])‖⁻¹ * ‖x ^ m‖ := by gcongr
    _ = ‖x ^ m‖ := by rw [mul_inv_cancel₀ fpos.ne', one_mul]
    _ ≤ _ := summand_witt_lift


theorem norm_sub_one_le_prime_norm_sq {g : transform_compatible n ℚ_[l]} (h : E.rational_matrix_point_condition (l : ℝ)⁻¹ g 1) : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := by
  have p2 : (0 : ℝ) ≤ ‖(l : ℚ_[l])‖ ^ 2 := by positivity
  refine (padic_inv_norm_le_of_dvd p2).2 fun i j => ?_
  have hij := h i j
  rw [Padic.norm_p, inv_pow, ← zpow_natCast, ← _root_.zpow_neg, Padic.norm_le_pow_iff_norm_lt_pow_add_one]
  convert hij using 1
  rw [show (-((2 : ℕ) : ℤ) + 1) = -1 by norm_num, _root_.zpow_neg, zpow_one]

theorem norm_prime_power_sub_one_le {g : transform_compatible n ℚ_[l]} (h : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) (k : ℕ) :
    ‖g ^ (l ^ k) - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (k + 2) := by
  have p0 := tendsto_inv_pow_at_top_zero (l := l)
  have p1 := intertwine_and_conjugate_hom (l := l)
  induction k with
  | zero => simpa using h
  | succ k ih =>
    obtain ⟨y, hy⟩ : ∃ y, y = g ^ l ^ k - 1 := ⟨_, rfl⟩
    have hg : g ^ l ^ k = 1 + y := by rw [hy]; abel
    rw [← hy] at ih
    have hx1 : ‖y‖ ≤ 1 := ih.trans (pow_le_one₀ p0.le p1.le)
    obtain ⟨c, hc, e⟩ := exists_binomial_remainder hx1 l
    have eq : g ^ l ^ (k + 1) - 1 = (l : ℚ_[l]) • y + c * y := by
      rw [pow_succ, pow_mul, hg, e, ← Nat.cast_smul_eq_nsmul ℚ_[l]]
      abel
    rw [eq]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · calc ‖(l : ℚ_[l]) • y‖ = ‖y‖ * ‖(l : ℚ_[l])‖ := by rw [norm_smul, mul_comm]
        _ ≤ ‖(l : ℚ_[l])‖ ^ (k + 2) * ‖(l : ℚ_[l])‖ := mul_le_mul_of_nonneg_right ih p0.le
        _ = _ := by ring
    · calc ‖c * y‖ ≤ ‖c‖ * ‖y‖ := norm_mul_le _ _
        _ ≤ ‖y‖ * ‖y‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
        _ ≤ ‖(l : ℚ_[l])‖ ^ (k + 2) * ‖(l : ℚ_[l])‖ ^ (k + 2) := mul_le_mul ih ih (norm_nonneg _) (by positivity)
        _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_of_le_one p0.le p1.le (by omega)

theorem norm_limit_le_prime_norm_sq {g X : transform_compatible n ℚ_[l]} {b : ℕ → transform_compatible n ℚ_[l]} (h : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2)
    (hb : ∀ k, 1 + (l : ℚ_[l]) ^ k • b k = g ^ l ^ k) (hX : Tendsto b atTop (𝓝 X)) : ‖X‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := by
  have p0 := tendsto_inv_pow_at_top_zero (l := l)
  have bilinear_operation_bound : ∀ k, ‖b k‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := fun k => by
    have e : b k = ((l : ℚ_[l]) ^ k)⁻¹ • (g ^ l ^ k - 1) := by
      rw [← hb k, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ analytic_at_of_local_condition), one_smul]
    rw [e, norm_smul, norm_inv, norm_pow, inv_mul_le_iff₀ (by positivity), ← pow_add]
    exact norm_prime_power_sub_one_le h k
  exact le_of_tendsto' hX.norm bilinear_operation_bound

theorem prime_norm_le_exp_series_radius {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℚ_[l] 𝔸] :
    ((‖(l : ℚ_[l])‖₊ : NNReal) : ENNReal) ≤ (expSeries ℚ_[l] 𝔸).radius :=
  (expSeries ℚ_[l] 𝔸).le_radius_of_bound (‖(l : ℚ_[l])‖⁻¹ * max 1 ‖(1 : 𝔸)‖) fun m => by
    have h : ‖expSeries ℚ_[l] 𝔸 m‖ ≤ ‖((m ! : ℚ_[l]))⁻¹‖ * max 1 ‖(1 : 𝔸)‖ :=
      (norm_smul_le _ (ContinuousMultilinearMap.mkPiAlgebraFin ℚ_[l] m 𝔸)).trans
        (mul_le_mul_of_nonneg_left ContinuousMultilinearMap.norm_mkPiAlgebraFin_le (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (factorial_mem_prime_of_log_norm_bound m) (by positivity)

theorem mem_padic_exp_ball {x : transform_compatible n ℚ_[l]} (h : ‖x‖ < ‖(l : ℚ_[l])‖) :
    x ∈ Metric.eball (0 : transform_compatible n ℚ_[l]) (expSeries ℚ_[l] (transform_compatible n ℚ_[l])).radius := by
  rw [Metric.mem_eball, edist_zero_right]
  exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2 (NNReal.coe_lt_coe.1 (by simpa using h))) prime_norm_le_exp_series_radius

theorem summable_padic_exp_terms {x : transform_compatible n ℚ_[l]} (h : ‖x‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) :
    Summable fun m : ℕ => ((m ! : ℚ_[l]))⁻¹ • x ^ m := (summable_norm_exp_terms h).of_norm

theorem matrix_exp_eq_tsum (x : transform_compatible n ℚ_[l]) : exp x = ∑' m : ℕ, ((m ! : ℚ_[l]))⁻¹ • x ^ m :=
  congrFun (exp_eq_tsum (𝕂 := ℚ_[l])) x

theorem norm_tsum_le_uniform_bound {f : ℕ → transform_compatible n ℚ_[l]} (hf : Summable f) {C : ℝ} (hC : 0 ≤ C) (h : ∀ m, ‖f m‖ ≤ C) :
    ‖∑' m, f m‖ ≤ C :=
  le_of_tendsto' hf.hasSum.tendsto_sum_nat.norm fun k =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun m _ => h m

theorem norm_exp_sub_one_sub_le {x : transform_compatible n ℚ_[l]} (h : ‖x‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) :
    ‖exp x - 1 - x‖ ≤ ‖x‖ * (‖x‖ / ‖(l : ℚ_[l])‖) := by
  have p0 := tendsto_inv_pow_at_top_zero (l := l)
  have p1 := intertwine_and_conjugate_hom (l := l)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → transform_compatible n ℚ_[l], f = fun m => ((m ! : ℚ_[l]))⁻¹ • x ^ m := ⟨_, rfl⟩
  have s : Summable f := by rw [hf]; exact summable_padic_exp_terms h
  have s1 : Summable fun m => f (m + 1) := (summable_nat_add_iff 1).2 s
  have s2 : Summable fun m => f (m + 1 + 1) := (summable_nat_add_iff 1).2 s1
  have pair_eq_code_of_equality : f 0 = 1 := by rw [hf]; simp
  have f1 : f (0 + 1) = x := by rw [hf]; simp
  have h_loc_1158 : ‖x‖ / ‖(l : ℚ_[l])‖ ≤ 1 := by
    rw [div_le_one p0]
    exact h.trans (pow_le_of_le_one p0.le p1.le two_ne_zero)
  have ex : exp x = ∑' m, f m := by rw [matrix_exp_eq_tsum, hf]
  rw [ex, s.tsum_eq_zero_add, s1.tsum_eq_zero_add, pair_eq_code_of_equality, f1]
  have norm_bound_operator_action : ∀ T : transform_compatible n ℚ_[l], 1 + (x + T) - 1 - x = T := fun T => by abel
  rw [norm_bound_operator_action]
  refine norm_tsum_le_uniform_bound s2 (by positivity) fun m => ?_
  have tm : f (m + 1 + 1) = ((((m + 1 + 1) ! : ℕ) : ℚ_[l]))⁻¹ • x ^ (m + 1 + 1) := by rw [hf]
  rw [tm]
  refine (norm_exp_series_term_le (m + 1 + 1) (by omega)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [show m + 1 + 1 - 1 = m + 1 by omega]
  exact pow_le_of_le_one (by positivity) h_loc_1158 (by omega)

theorem norm_exp_sub_one_le_1 {x : transform_compatible n ℚ_[l]} (h : ‖x‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : ‖exp x - 1‖ ≤ ‖x‖ := by
  have p0 := tendsto_inv_pow_at_top_zero (l := l)
  have p1 := intertwine_and_conjugate_hom (l := l)
  have h_loc_1158 : ‖x‖ / ‖(l : ℚ_[l])‖ ≤ 1 := by
    rw [div_le_one p0]
    exact h.trans (pow_le_of_le_one p0.le p1.le two_ne_zero)
  have := norm_add_le_max (exp x - 1 - x) x
  rw [sub_add_cancel] at this
  exact this.trans (max_le ((norm_exp_sub_one_sub_le h).trans (mul_le_of_le_one_right (norm_nonneg _) h_loc_1158)) le_rfl)

theorem exp_nsmul_eq_pow {x : transform_compatible n ℚ_[l]} (h : ‖x‖ < ‖(l : ℚ_[l])‖) (N : ℕ) : exp (N • x) = exp x ^ N := by
  induction N with
  | zero => simp [exp_zero]
  | succ N ih =>
    rw [succ_nsmul]
    have cm : Commute (N • x) x := by simp only [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm]
    refine (exp_add_of_commute_of_mem_ball (𝕂 := ℚ_[l]) cm
      (mem_padic_exp_ball ((IsUltrametricDist.norm_nsmul_le x N).trans_lt h)) (mem_padic_exp_ball h)).trans ?_
    exact (congrArg (· * exp x) ih).trans (pow_succ _ _).symm

theorem exp_mem_adjoin (y : transform_compatible n ℚ_[l]) : exp y ∈ Algebra.adjoin ℚ_[l] {y} := by
  rw [matrix_exp_eq_tsum]
  by_cases hs : Summable fun m : ℕ => ((m ! : ℚ_[l]))⁻¹ • y ^ m
  · have hc : IsClosed ((Algebra.adjoin ℚ_[l] {y}).toSubmodule : Set (transform_compatible n ℚ_[l])) :=
      Submodule.closed_of_finiteDimensional _
    refine hc.mem_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall fun k => ?_)
    show _ ∈ Algebra.adjoin ℚ_[l] {y}
    exact Subalgebra.sum_mem _ fun m _ => Subalgebra.smul_mem _ (Subalgebra.pow_mem _
      (Algebra.self_mem_adjoin_singleton _ _) _) _
  · rw [tsum_eq_zero_of_not_summable hs]
    exact Subalgebra.zero_mem _

theorem commute_of_mem_adjoin_singleton {g y : transform_compatible n ℚ_[l]} (hy : y ∈ Algebra.adjoin ℚ_[l] {g}) : Commute y g := by
  have h := Algebra.adjoin_le_centralizer_centralizer ℚ_[l] ({g} : Set (transform_compatible n ℚ_[l])) hy
  rw [Subalgebra.mem_centralizer_iff] at h
  have hg : g ∈ (Subalgebra.centralizer ℚ_[l] ({g} : Set (transform_compatible n ℚ_[l])) : Set (transform_compatible n ℚ_[l])) :=
    (Subalgebra.mem_centralizer_iff _).2 fun z hz => by rw [Set.mem_singleton_iff.1 hz]
  exact (h g hg).symm

theorem matrix_mem_adjoin_ad {L : IntegralLieBracket n} {J : complex_coordinate_condition n ℝ} {g : transform_compatible n ℚ_[l]} {a : complex_coordinate_condition n ℚ_[l]} (ha : RationalMatrixFamilyBounds L g a)
    (hN : E.rational_matrix_point_condition (l : ℝ)⁻¹ g 1) : g ∈ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a} := by
  have p0 := tendsto_inv_pow_at_top_zero (l := l)
  have p1 := intertwine_and_conjugate_hom (l := l)
  have hg := norm_sub_one_le_prime_norm_sq hN
  obtain ⟨b, X, hb, hX, -⟩ := eta_100 hg
  have h_le_6741 := norm_limit_le_prime_norm_sq hg hb hX
  have exc_100 : ‖(l : ℚ_[l])‖ ^ 2 < ‖(l : ℚ_[l])‖ := by nlinarith
  have h_loc_4242 : ‖X‖ < ‖(l : ℚ_[l])‖ := h_le_6741.trans_lt exc_100
  have h_le_6745 : ‖-X‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := by rwa [norm_neg]
  have tX : Tendsto (fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (g ^ (l ^ j) - 1)) atTop (𝓝 X) :=
    hX.congr fun j => by rw [← hb j, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ analytic_at_of_local_condition), one_smul]
  obtain ⟨m, hm, ta⟩ := ha
  have h_loc_7353 : ad L ℚ_[l] a = (m : ℚ_[l]) • X := tendsto_nhds_unique ta (normalized_power_multiple_tendsto tX m)
  have h_loc_2332 : X ∈ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a} := by
    have hm0 : (m : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    rw [show X = (m : ℚ_[l])⁻¹ • ad L ℚ_[l] a by rw [h_loc_7353, smul_smul, inv_mul_cancel₀ hm0, one_smul]]
    exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
  have sub : Algebra.adjoin ℚ_[l] {X} ≤ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a} :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 h_loc_2332)
  have h_loc_108 : exp X * exp (-X) = 1 := by
    have := exp_add_of_commute_of_mem_ball (𝕂 := ℚ_[l]) (Commute.neg_right (Commute.refl X)) (mem_padic_exp_ball h_loc_4242)
      (mem_padic_exp_ball (by rwa [norm_neg]))
    rw [add_neg_cancel, exp_zero] at this
    exact this.symm
  have h_loc_9987 : X ∈ Algebra.adjoin ℚ_[l] {g} := by
    have hc : IsClosed ((Algebra.adjoin ℚ_[l] {g}).toSubmodule : Set (transform_compatible n ℚ_[l])) :=
      Submodule.closed_of_finiteDimensional _
    refine hc.mem_of_tendsto tX (Eventually.of_forall fun j => ?_)
    show _ ∈ Algebra.adjoin ℚ_[l] {g}
    exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Subalgebra.pow_mem _
      (Algebra.self_mem_adjoin_singleton _ _) _) (Subalgebra.one_mem _)) _
  have h_loc_14611 : exp (-X) ∈ Algebra.adjoin ℚ_[l] {g} :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (Subalgebra.neg_mem _ h_loc_9987)) (exp_mem_adjoin (-X))
  have h_loc_16512 : Commute (exp (-X)) g := commute_of_mem_adjoin_singleton h_loc_14611
  obtain ⟨u, hu⟩ : ∃ u, u = exp (-X) * g := ⟨_, rfl⟩
  have h_loc_20173 : ‖exp (-X) - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := (norm_exp_sub_one_le_1 h_le_6745).trans h_le_6745
  have h_le_8484 : ‖exp (-X)‖ ≤ 1 := by
    have := norm_add_le_max (exp (-X) - 1) 1
    rw [sub_add_cancel] at this
    exact this.trans (max_le (h_loc_20173.trans (pow_le_one₀ p0.le p1.le)) pow_le_pow_of_exponent_bound)
  have hu1 : ‖u - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := by
    have e : u - 1 = exp (-X) * (g - 1) + (exp (-X) - 1) := by rw [hu]; noncomm_ring
    rw [e]
    exact (norm_add_le_max _ _).trans (max_le ((padic_value_prime_zpow h_le_8484 _).trans hg) h_loc_20173)
  have e1 : ∀ k : ℕ, u ^ (l ^ k) = exp (-((l : ℚ_[l]) ^ k • X)) * (1 + (l : ℚ_[l]) ^ k • b k) := fun k => by
    rw [hu, h_loc_16512.mul_pow, hb k, ← exp_nsmul_eq_pow (by rwa [norm_neg]) (l ^ k), ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_neg]
    push_cast
    rfl
  have key : ∀ k : ℕ, ((l : ℚ_[l]) ^ k)⁻¹ • (u ^ (l ^ k) - 1) =
      ((l : ℚ_[l]) ^ k)⁻¹ • (exp (-((l : ℚ_[l]) ^ k • X)) - 1 - -((l : ℚ_[l]) ^ k • X)) + -X +
        exp (-((l : ℚ_[l]) ^ k • X)) * b k := fun k => by
    have hl : ((l : ℚ_[l]) ^ k) ≠ 0 := pow_ne_zero _ analytic_at_of_local_condition
    rw [e1 k]
    simp only [smul_sub, smul_add, smul_neg, smul_smul, inv_mul_cancel₀ hl, one_smul, mul_add, mul_one, mul_smul_comm]
    abel
  have ny : ∀ k : ℕ, ‖-((l : ℚ_[l]) ^ k • X)‖ = ‖(l : ℚ_[l])‖ ^ k * ‖X‖ := fun k => by
    rw [norm_neg, norm_smul, norm_pow]
  have h_loc_4540 : ∀ k : ℕ, ‖-((l : ℚ_[l]) ^ k • X)‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := fun k => by
    rw [ny]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ p0.le p1.le)).trans h_le_6741
  have finite_evaluation_comparison : Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (exp (-((l : ℚ_[l]) ^ k • X)) - 1 - -((l : ℚ_[l]) ^ k • X)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) (((definable_coordinate_bounds (l := l)).mul_const (‖X‖ * ‖X‖ / ‖(l : ℚ_[l])‖)).trans_eq (by simp) :
      Tendsto (fun k : ℕ => ‖(l : ℚ_[l])‖ ^ k * (‖X‖ * ‖X‖ / ‖(l : ℚ_[l])‖)) atTop (𝓝 0))
    have exists_integral_regular_representation : 0 < ‖(l : ℚ_[l])‖ ^ k := by positivity
    rw [norm_smul, norm_inv, norm_pow, inv_mul_le_iff₀ exists_integral_regular_representation]
    refine (norm_exp_sub_one_sub_le (h_loc_4540 k)).trans (le_of_eq ?_)
    rw [ny]
    field_simp
  have ek1 : Tendsto (fun k : ℕ => exp (-((l : ℚ_[l]) ^ k • X))) atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => (norm_exp_sub_one_le_1 (h_loc_4540 k)).trans_eq (ny k)) ?_
    simpa using (definable_coordinate_bounds (l := l)).mul_const ‖X‖
  have local_condition_of_not_dvd : Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (u ^ (l ^ k) - 1)) atTop (𝓝 0) := by
    have := (finite_evaluation_comparison.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => -X) atTop (𝓝 (-X)))).add (ek1.mul hX)
    rw [zero_add, one_mul, neg_add_cancel] at this
    exact this.congr fun k => (key k).symm
  obtain ⟨b', X', hb', hX', exists_det_difference_representation⟩ := eta_100 hu1
  have h_loc_16790 : Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (u ^ (l ^ k) - 1)) atTop (𝓝 X') :=
    hX'.congr fun k => by rw [← hb' k, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ analytic_at_of_local_condition), one_smul]
  have h_loc_6714 : X' = 0 := tendsto_nhds_unique h_loc_16790 local_condition_of_not_dvd
  have u1 : u = 1 := by
    have := exists_det_difference_representation 1 (by rw [h_loc_6714, zero_mul])
    rwa [mul_one, sub_eq_zero] at this
  have pow_mul_pow_mem : g = exp X := by
    have : exp X * u = g := by rw [hu, ← mul_assoc, h_loc_108, one_mul]
    rw [← this, u1, mul_one]
  rw [pow_mul_pow_mem]
  exact sub (exp_mem_adjoin X)
theorem polynomial_relation_condition_holds_9 : polynomial_relation_condition_18 := by
  intro n L l _ g ⟨J, blo_104⟩ hK
  refine ⟨exists_rational_matrix_family_bounds blo_104 hK, fun a ha => ⟨ad_mem_adjoin_matrix ha, fun a' ha' => unique_up_to_positive_rational_smul blo_104 ha ha', fun hN => matrix_mem_adjoin_ad (J := J) ha hN⟩⟩

end finite_scale_index.indexed_polynomial_row
