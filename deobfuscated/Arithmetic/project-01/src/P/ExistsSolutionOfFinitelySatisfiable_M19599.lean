import P.PrimeQuotientSubstitutionRelations_M38588

namespace ind_102.PolynomialValuation_2

open Polynomial

variable {K K' : Type} [Field K] [Field K'] {p : ℕ} [hp : Fact p.Prime] {O : ValuationSubring K}
  {O' : ValuationSubring K'} {k : Type} [Field k] [Algebra k K] [Algebra k K']

local notation "v" => ValuationSubring.valuation O
local notation "v'" => ValuationSubring.valuation O'
local notation "ι" => algebraMap k K
local notation "ι'" => algebraMap k K'

theorem exists_solution_of_finitely_satisfiable (hr : RootedValuationFamily O) {I : Type} [Countable I] [Nonempty I] (g h : I → K[X]) (n : I → ℕ)
    (c : I → K) (H : ∀ S : Finset I, ∃ x, ∀ i ∈ S, v ((g i).eval x) < v ((h i).eval x) ∧
      ∃ y, y ^ n i = c i * x) :
    ∃ x, ∀ i, v ((g i).eval x) < v ((h i).eval x) ∧ ∃ y, y ^ n i = c i * x := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat I
  obtain ⟨x, hx⟩ := hr (g ∘ e) (h ∘ e) (n ∘ e) (c ∘ e) fun m => (H ((Finset.range m).image e)).imp
    fun x hx i hi => hx _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi))
  exact ⟨x, he.forall.2 hx⟩

variable (h : PadicValuationRingConditions p O) (h' : PadicValuationRingConditions p O')
  (hs : ∀ c : k, SamePowerClasses (algebraMap k K c) (algebraMap k K' c))
  (hmax : ∀ (y : K) (y' : K'), IsAlgebraic k y →
    (∀ g : k[X], SamePowerClasses (aeval y g) (aeval y' g)) → y ∈ Set.range (algebraMap k K))
  (hr : RootedValuationFamily O') [Countable k]
include h h' hs hmax hr

theorem sum_shift_disagreement {y : K} (hy : ∀ c, v y ≠ v (ι c)) (h1 : v (ι 1) < v y) : ∃ y', SamePowerClasses y y' ∧
    ∀ c, (v (ι c) < v y → v' (ι' c) < v' y') ∧ (v y < v (ι c) → v' y' < v' (ι' c)) := by
  classical
  have frame_residual := ne_zero_of_valuation_lt h1
  choose d t d0 e using fun N : ℕ => exists_limit_model_of_coprime_sequences h (Nat.add_one_ne_zero N) y
  obtain ⟨y', H⟩ := exists_solution_of_finitely_satisfiable hr (I := k × ℕ) (fun i => if v (ι i.1) < v y then C (ι' i.1) else X)
    (fun i => if v (ι i.1) < v y then X else C (ι' i.1)) (fun i => i.2 + 1)
    (fun i => (d i.2 : K')⁻¹) fun S => by
      have M0 : ∏ i ∈ S, (i.2 + 1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => Nat.succ_ne_zero _
      obtain ⟨c, s, c0, eval_sum_smul_basis⟩ := exists_limit_model_of_coprime_sequences h M0 y
      obtain ⟨α, h_loc_8021, h_loc_8104⟩ := Finset.exists_max_image
        ((insert 1 (S.image Prod.fst)).filter fun c => v (ι c) < v y) (fun c => v (ι c))
        ⟨1, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, h1⟩⟩
      have α0 : ι α ≠ 0 := fun e => by
        simpa [e] using h_loc_8104 1 (Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, h1⟩)
      obtain ⟨j, -, w, hw⟩ := exists_valuation_power_representative h h' hs hmax M0 (α / (c * p))
      obtain ⟨b, hb⟩ : ∃ b, b = c * w ^ ∏ i ∈ S, (i.2 + 1) := ⟨_, rfl⟩
      have evr_100 : v (ι α) = v (p ^ (j + 1) * ι b) := by
        rw [map_div₀, map_div₀, div_eq_iff ((v).ne_zero_iff.2 (by
          simpa using ⟨zmod_cast_ne_of_lt_seven h c0, prime_cast_ne_zero h⟩)), ← map_mul] at hw
        rw [hw, hb]
        congr 1
        simp only [map_mul, map_pow, map_natCast]
        ring
      have blm_100 : v (ι α) < v (ι b) := by
        have := right_ne_zero_of_mul ((v).ne_zero_iff.1 (evr_100 ▸ (v).ne_zero_iff.2 α0))
        rw [evr_100, pow_succ, mul_assoc]
        exact (support_exponent_le_of_total_degree_le (valuation_nat_cast_pow_le_one _ _ _) _).trans_lt (valuation_prime_mul_lt h this)
      have def_100 : v (ι b) < v y := by
        by_contra h2
        obtain ⟨i, hi⟩ := exists_nonzero_valuation_between_bounds h (evr_100 ▸ (Finset.mem_filter.1 h_loc_8021).2.le) (not_lt.1 h2)
        exact hy (p ^ i * b) (by rw [hi, map_mul ι, map_pow, map_natCast])
      refine ⟨ι' b, fun i hi => ⟨?_, ?_⟩⟩
      · split_ifs with h2
        · rw [eval_C, eval_X, ← norm_lt_one_iff_mem_of_fraction h h' hs]
          exact (h_loc_8104 _ (Finset.mem_filter.2
            ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi), h2⟩)).trans_lt blm_100
        · rw [eval_C, eval_X, ← norm_lt_one_iff_mem_of_fraction h h' hs]
          exact def_100.trans_le (not_lt.1 h2)
      · obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun i : k × ℕ => i.2 + 1) hi
        have := (hs ((d i.2 : k)⁻¹ * b)).coordinate_derivative_of_simple_root h h' i.2.succ_ne_zero ⟨t i.2 * (ι w / s) ^ q, by
          have s0 := right_ne_zero_of_mul (eval_sum_smul_basis ▸ frame_residual)
          have := zmod_cast_ne_of_lt_seven h (d0 i.2)
          rw [mul_pow, ← pow_mul, mul_comm q, Nat.succ_eq_add_one, ← hq, hb, div_pow]
          simp only [map_mul, map_pow, map_natCast, map_inv₀]
          field_simp
          linear_combination ι w ^ (∏ i ∈ S, (i.2 + 1)) * ((e i.2).symm.trans eval_sum_smul_basis)⟩
        simpa using this
  have cut : ∀ c, (v (ι c) < v y → v' (ι' c) < v' y') ∧ (v y < v (ι c) → v' y' < v' (ι' c)) :=
    fun c => ⟨fun h2 => by simpa [h2] using (H (c, 0)).1,
      fun h2 => by simpa [h2.not_gt] using (H (c, 0)).1⟩
  refine ⟨y', ⟨iff_of_false frame_residual (ne_zero_of_valuation_lt ((cut 1).1 h1)), fun n hn => ?_⟩, cut⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨z, hz⟩ := (H (0, n)).2
  exact ⟨d n, t n, z, d0 n, e n, by rw [hz, mul_inv_cancel_left₀ (zmod_cast_ne_of_lt_seven h' (d0 n))]⟩

omit hp h h' hs hmax hr in
theorem valuation_inv_lt_inv_iff {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : w a⁻¹ < w b⁻¹ ↔ w b < w a := by
  rw [map_inv₀, map_inv₀,
    inv_lt_inv₀ (zero_lt_iff.2 (w.ne_zero_iff.2 ha)) (zero_lt_iff.2 (w.ne_zero_iff.2 hb))]

theorem exists_matching_valuation_cut {y : K} (hy : ∀ c, v y ≠ v (ι c)) : ∃ y', SamePowerClasses y y' ∧
    ∀ c, (v (ι c) < v y → v' (ι' c) < v' y') ∧ (v y < v (ι c) → v' y' < v' (ι' c)) := by
  have frame_residual : y ≠ 0 := by rintro rfl; simpa using hy 0
  rcases (hy 1).lt_or_gt with h1 | h1
  swap
  · exact sum_shift_disagreement h h' hs hmax hr hy h1
  obtain ⟨z, s, cut⟩ := sum_shift_disagreement h h' hs hmax hr (y := y⁻¹)
    (fun c e => hy c⁻¹ (by rw [map_inv₀, map_inv₀, ← e, map_inv₀, inv_inv]))
    (by rwa [← inv_one, map_inv₀ ι, valuation_inv_lt_inv_iff _ (by simp) frame_residual])
  obtain ⟨z, rfl⟩ : ∃ w, z = w⁻¹ := ⟨z⁻¹, (inv_inv z).symm⟩
  have s' : SamePowerClasses y z := by simpa using s.exi_104 h h'
  have z0 := mt s'.1.2 frame_residual
  refine ⟨z, s', fun c => ?_⟩
  rcases eq_or_ne c 0 with rfl | c0
  · simp [zero_lt_iff, z0]
  have c1 := (_root_.map_ne_zero ι).2 c0
  have c2 := (_root_.map_ne_zero ι').2 c0
  have := cut c⁻¹
  rw [map_inv₀ ι, map_inv₀ ι', valuation_inv_lt_inv_iff _ c1 frame_residual, valuation_inv_lt_inv_iff _ frame_residual c1, valuation_inv_lt_inv_iff _ c2 z0, valuation_inv_lt_inv_iff _ z0 c2] at this
  exact this.symm

theorem exists_matching_polynomial_power_classes {y : K} (hy : ∀ c, v y ≠ v (ι c)) :
    ∃ y' : K', ∀ g : k[X], SamePowerClasses (aeval y g) (aeval y' g) := by
  have frame_residual : y ≠ 0 := by rintro rfl; simpa using hy 0
  obtain ⟨y', s, cut⟩ := exists_matching_valuation_cut h h' hs hmax hr hy
  refine ⟨y', fun g => prime_quotient_substitution_relations h h' hs s frame_residual (fun m m0 _ c e =>
    (integral_factor_of_commuting_transform h h' hs hmax ⟨m, m0, c, e⟩).elim hy) (fun m m0 c => ?_) g.natDegree.lt_succ_self⟩
  obtain ⟨i, hi, w, e⟩ := exists_valuation_power_representative h h' hs hmax m0 c
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi.le
  have l1 : v (ι c) ≤ v (ι (w ^ (i + j))) := by
    rw [e, map_mul ι, map_pow, map_natCast]; exact support_exponent_le_of_total_degree_le (valuation_nat_cast_pow_le_one _ _ _) _
  have exists_square_decomposition_of_quartic : v (ι ((p * w) ^ (i + j))) ≤ v (ι c) := by
    rw [e, show (p * w) ^ (i + j) = p ^ j * (p ^ i * w ^ (i + j)) by ring, map_mul ι, map_pow,
      map_natCast]
    exact support_exponent_le_of_total_degree_le (valuation_nat_cast_pow_le_one _ _ _) _
  have h_loc_21460 := (valuation_le_iff_inv_mul_mem_comap h h' hs _ _).1 l1
  have h_loc_14838 := (valuation_le_iff_inv_mul_mem_comap h h' hs _ _).1 exists_square_decomposition_of_quartic
  rw [map_pow (algebraMap k _)] at l1 exists_square_decomposition_of_quartic h_loc_21460 h_loc_14838
  have exi_119 : v y < v (ι w) → v y < v (ι (p * w)) := fun h2 =>
    ((scaled_ball_mean_le_integral h h2).trans_eq (by rw [map_mul ι, map_natCast])).lt_of_ne (hy _)
  refine ⟨fun h2 => h_loc_21460.trans_lt ((norm_pow_sub_pow_lt_one m0).2 ((cut w).1 ?_)),
    fun h2 => ((norm_pow_sub_pow_lt_one m0).2 ((cut _).2 (exi_119 ((norm_pow_sub_pow_lt_one m0).1 (h2.trans_le l1))))).trans_le h_loc_14838⟩
  exact (hy w).lt_or_gt.resolve_left fun h3 => (exi_119 h3).not_gt ((norm_pow_sub_pow_lt_one m0).1 (exists_square_decomposition_of_quartic.trans_lt h2))

end ind_102.PolynomialValuation_2
