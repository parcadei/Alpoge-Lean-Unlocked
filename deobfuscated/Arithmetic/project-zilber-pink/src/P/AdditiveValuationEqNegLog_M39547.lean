import Mathlib
import P.WittCoordinateLift_M28223
import P.IntegralMatrixWitness_M45796
import P.NumberFieldLocalConditionHolds_M68368
import P.OneLeAbsNormHeightOnePrime_M47083
import P.AbelianRange_M74505

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

namespace residue_matrix_condition_6.G.FractionalIdealArithmetic_1

open NumberField IsDedekindDomain WithZeroMulInt

noncomputable section

theorem to_nnreal_congr {b b' : NNReal} (h : b = b') (hb : b ≠ 0) (hb' : b' ≠ 0)
    (m : WithZero (Multiplicative ℤ)) : toNNReal hb m = toNNReal hb' m := by
  subst h; rfl

theorem to_nnreal_pow_base {b : NNReal} (hb : b ≠ 0) {f : ℕ} (hf : f ≠ 0) (hbf : b ^ f ≠ 0)
    (m : WithZero (Multiplicative ℤ)) : toNNReal hbf m = toNNReal hb m ^ f := by
  by_cases hm : m = 0
  · rw [toNNReal_pos_apply hbf hm, toNNReal_pos_apply hb hm, zero_pow hf]
  · rw [toNNReal_neg_apply hbf hm, toNNReal_neg_apply hb hm, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, mul_comm]

section h_arg_11616

variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] [Algebra E F]

theorem abs_norm_eq_pow_inertia_degree_1 (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver v.asIdeal] :
    0 < v.asIdeal.ramificationIdx' w.asIdeal * v.asIdeal.inertiaDeg' w.asIdeal ∧
    (Ideal.absNorm w.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ v.asIdeal.inertiaDeg' w.asIdeal ∧
    ∀ x : E, Core.finite_place_absolute_value w (algebraMap E F x) =
      Core.finite_place_absolute_value v x ^ (v.asIdeal.ramificationIdx' w.asIdeal * v.asIdeal.inertiaDeg' w.asIdeal) := by
  have he : v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  have hN : Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ v.asIdeal.inertiaDeg' w.asIdeal :=
    Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal v.asIdeal v.isPrime v.ne_bot
  have hf : v.asIdeal.inertiaDeg' w.asIdeal ≠ 0 := by
    intro h0
    have h1 := HeightOneSpectrum.one_lt_absNorm w
    rw [hN, h0, pow_zero] at h1
    exact lt_irrefl _ h1
  refine ⟨Nat.pos_of_ne_zero (mul_ne_zero he hf), by exact_mod_cast hN, fun x => ?_⟩
  have h_le_7275 : (Ideal.absNorm w.asIdeal : NNReal) =
      (Ideal.absNorm v.asIdeal : NNReal) ^ v.asIdeal.inertiaDeg' w.asIdeal := by
    exact_mod_cast hN
  show (NumberField.HeightOneSpectrum.adicAbv F w (algebraMap E F x)) =
    (NumberField.HeightOneSpectrum.adicAbv E v x) ^ _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, NumberField.HeightOneSpectrum.adicAbv_def,
    ← HeightOneSpectrum.valuation_liesOver F v w x, map_pow]
  have key : ∀ m : WithZero (Multiplicative ℤ), toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w) m =
      toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v) m ^ v.asIdeal.inertiaDeg' w.asIdeal := by
    intro m
    have hbf : (Ideal.absNorm v.asIdeal : NNReal) ^ v.asIdeal.inertiaDeg' w.asIdeal ≠ 0 :=
      h_le_7275 ▸ NumberField.HeightOneSpectrum.absNorm_ne_zero w
    rw [to_nnreal_congr h_le_7275 _ hbf]
    exact to_nnreal_pow_base (NumberField.HeightOneSpectrum.absNorm_ne_zero v) hf hbf m
  rw [key]
  push_cast
  rw [← pow_mul, mul_comm]

end h_arg_11616


theorem to_nnreal_eq_zpow_log {b : NNReal} (hb : b ≠ 0) {x : WithZero (Multiplicative ℤ)}
    (hx : x ≠ 0) : toNNReal hb x = b ^ WithZero.log x := by
  rw [toNNReal_neg_apply hb hx]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rfl

open Classical in
def additive_valuation_order {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) :
    WithTop ℤ :=
  if x = 0 then ⊤ else ((-WithZero.log (v x) : ℤ) : WithTop ℤ)

theorem additive_valuation_eq_neg_log {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x : K}
    (hx : x ≠ 0) : additive_valuation_order v x = ((-WithZero.log (v x) : ℤ) : WithTop ℤ) := by
  simp [additive_valuation_order, hx]

theorem additive_order_zero {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x : K}
    (hx : x = 0) : additive_valuation_order v x = ⊤ := by
  simp [additive_valuation_order, hx]

def to_add_valuation_1 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) :
    AddValuation K (WithTop ℤ) :=
  AddValuation.of (additive_valuation_order v) (additive_order_zero v rfl) (by simp [additive_valuation_order])
    (by
      intro x y
      by_cases hx : x = 0
      · subst hx; simp [additive_order_zero]
      by_cases hy : y = 0
      · subst hy; simp [additive_order_zero]
      by_cases hxy : x + y = 0
      · rw [additive_order_zero v hxy]; exact le_top
      have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
      have hvy : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
      have h_ne_zero_371 : v (x + y) ≠ 0 := (Valuation.ne_zero_iff v).mpr hxy
      rw [additive_valuation_eq_neg_log v hx, additive_valuation_eq_neg_log v hy, additive_valuation_eq_neg_log v hxy]
      have hm := v.map_add x y
      rcases le_total (v x) (v y) with h | h
      · rw [max_eq_right h] at hm
        have h1 : WithZero.log (v (x + y)) ≤ WithZero.log (v y) := (WithZero.log_le_log h_ne_zero_371 hvy).mpr hm
        exact min_le_of_right_le (WithTop.coe_le_coe.mpr (neg_le_neg h1))
      · rw [max_eq_left h] at hm
        have h1 : WithZero.log (v (x + y)) ≤ WithZero.log (v x) := (WithZero.log_le_log h_ne_zero_371 hvx).mpr hm
        exact min_le_of_left_le (WithTop.coe_le_coe.mpr (neg_le_neg h1)))
    (by
      intro x y
      by_cases hx : x = 0
      · subst hx; simp [additive_order_zero]
      by_cases hy : y = 0
      · subst hy; simp [additive_order_zero]
      have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      rw [additive_valuation_eq_neg_log v hx, additive_valuation_eq_neg_log v hy, additive_valuation_eq_neg_log v hxy, v.map_mul,
        WithZero.log_mul ((Valuation.ne_zero_iff v).mpr hx) ((Valuation.ne_zero_iff v).mpr hy),
        neg_add, WithTop.coe_add])

theorem to_add_valuation_eq {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) :
    to_add_valuation_1 v x = additive_valuation_order v x := rfl

section h_arg_6957

variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] [Algebra E F]

theorem finite_abs_lt_one_iff_mem_prime (v : HeightOneSpectrum (𝓞 E)) (r : 𝓞 E) :
    Core.finite_place_absolute_value v (algebraMap (𝓞 E) E r) < 1 ↔ r ∈ v.asIdeal := by
  show (NumberField.HeightOneSpectrum.adicAbv E v) _ < 1 ↔ _
  unfold NumberField.HeightOneSpectrum.adicAbv
  exact HeightOneSpectrum.adicAbv_coe_lt_one_iff (K := E) v
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) r

theorem lies_over_of_absolute_value_pow (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F)) (c : ℕ)
    (hc : 0 < c) (h : ∀ x : E, Core.finite_place_absolute_value w (algebraMap E F x) = Core.finite_place_absolute_value v x ^ c) :
    w.asIdeal.LiesOver v.asIdeal := by
  constructor
  ext r
  show r ∈ v.asIdeal ↔ algebraMap (𝓞 E) (𝓞 F) r ∈ w.asIdeal
  rw [← finite_abs_lt_one_iff_mem_prime v r, ← finite_abs_lt_one_iff_mem_prime w, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝓞 E) E F, h]
  exact (pow_lt_one_iff_of_nonneg (by positivity) hc.ne').symm

theorem finite_abs_eq_norm_zpow (v : HeightOneSpectrum (𝓞 E)) (x : E) (k : ℤ)
    (hk : to_add_valuation_1 (v.valuation E) x = (k : WithTop ℤ)) :
    Core.finite_place_absolute_value v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k) := by
  by_cases hx : x = 0
  · rw [to_add_valuation_eq, show additive_valuation_order (v.valuation E) x = ⊤ from if_pos hx] at hk
    exact absurd hk.symm WithTop.coe_ne_top
  rw [to_add_valuation_eq, additive_valuation_eq_neg_log _ hx, WithTop.coe_inj] at hk
  have hvx : v.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  show (NumberField.HeightOneSpectrum.adicAbv E v x) = _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, to_nnreal_eq_zpow_log _ hvx, ← hk, neg_neg,
    NNReal.coe_zpow]
  rfl

end h_arg_6957

end

end residue_matrix_condition_6.G.FractionalIdealArithmetic_1

namespace residue_matrix_condition_6.G

open NumberField IsDedekindDomain

theorem dedekind_localization : dedekind_localization_condition := by
  intro E F _ _ _ _ φ w
  letI : Algebra E F := φ.toAlgebra
  haveI := w.isPrime
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  let wei_121 : HeightOneSpectrum (𝓞 E) :=
    { asIdeal := w.asIdeal.under (𝓞 E)
      isPrime := Ideal.comap_isPrime _ _
      ne_bot := Ideal.comap_ne_bot_of_integral_mem hy0 hy (Algebra.IsIntegral.isIntegral y) }
  haveI : w.asIdeal.LiesOver wei_121.asIdeal := Ideal.over_under w.asIdeal
  obtain ⟨hc, -, hx⟩ := FractionalIdealArithmetic_1.abs_norm_eq_pow_inertia_degree_1 wei_121 w
  exact ⟨wei_121, _, hc, hx⟩

theorem valuation_realizes_local_ring_holds : valuation_realizes_local_ring := by
  intro E F _ _ _ _ φ v
  letI : Algebra E F := φ.toAlgebra
  haveI := v.isMaximal
  obtain ⟨Q, hQ, h_loc_24063⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) v.asIdeal
  let w : HeightOneSpectrum (𝓞 F) := ⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  haveI : w.asIdeal.LiesOver v.asIdeal := h_loc_24063
  obtain ⟨hc, -, hx⟩ := FractionalIdealArithmetic_1.abs_norm_eq_pow_inertia_degree_1 v w
  exact ⟨w, _, hc, hx⟩

theorem height_one_prime_condition_2 : dedekind_number_field_condition_53 := by
  intro E F _ _ _ _ φ v w c hc h
  letI : Algebra E F := φ.toAlgebra
  haveI : w.asIdeal.LiesOver v.asIdeal := FractionalIdealArithmetic_1.lies_over_of_absolute_value_pow v w c hc h
  have he : v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  refine ⟨FractionalIdealArithmetic_1.to_add_valuation_1 (v.valuation E), FractionalIdealArithmetic_1.to_add_valuation_1 (w.valuation F),
    v.asIdeal.ramificationIdx' w.asIdeal, Nat.pos_of_ne_zero he, fun x => ?_,
    FractionalIdealArithmetic_1.finite_abs_eq_norm_zpow v, FractionalIdealArithmetic_1.finite_abs_eq_norm_zpow w⟩
  rw [FractionalIdealArithmetic_1.to_add_valuation_eq, FractionalIdealArithmetic_1.to_add_valuation_eq]
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, FractionalIdealArithmetic_1.additive_order_zero _ rfl, FractionalIdealArithmetic_1.additive_order_zero _ rfl]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero he
    rw [hn, succ_nsmul, WithTop.add_top]
  have h_loc_20884 : φ x ≠ 0 := (map_ne_zero φ).mpr hx
  rw [FractionalIdealArithmetic_1.additive_valuation_eq_neg_log _ hx, FractionalIdealArithmetic_1.additive_valuation_eq_neg_log _ h_loc_20884]
  change _ = _ • (((-WithZero.log (v.valuation E x) : ℤ)) : WithTop ℤ)
  rw [show φ x = algebraMap E F x from rfl, ← HeightOneSpectrum.valuation_liesOver F v w x,
    WithZero.log_pow, ← WithTop.coe_nsmul, smul_neg]

end residue_matrix_condition_6.G

namespace residue_matrix_condition_6.G

open NumberField IsDedekindDomain

theorem number_field_place_property : dedekind_domain_hypothesis := by
  classical
  intro E F _ _ _ _ φ t exc_101 mem_base_of_mem_dvr_localizations
  have h_ne_zero_310 : φ t ≠ 0 := (map_ne_zero φ).mpr exc_101
  have h_ne_100 : φ t ≠ 1 := fun h => mem_base_of_mem_dvr_localizations (φ.injective (h.trans (map_one φ).symm))
  obtain ⟨-, paired_representation_integral_matrix_condition, hSE, hE⟩ := height_one_field_condition E t exc_101 mem_base_of_mem_dvr_localizations
  obtain ⟨-, SmoothHypersurfaces_1, h_mem_130, hF⟩ := height_one_field_condition F (φ t) h_ne_zero_310 h_ne_100
  have h_loc_4519 : (Module.finrank ℚ E : ℝ) ≠ 0 := by
    have := (Module.finrank_pos : 0 < Module.finrank ℚ E); positivity
  have h_loc_10630 : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    have := (Module.finrank_pos : 0 < Module.finrank ℚ F); positivity
  rw [hE, hF, mul_div_cancel₀ _ h_loc_4519, mul_div_cancel₀ _ h_loc_10630]
  letI : Algebra E F := φ.toAlgebra
  have height_linear_forms_le : ∀ v : HeightOneSpectrum (𝓞 E), ∃ w : HeightOneSpectrum (𝓞 F),
      w.asIdeal.LiesOver v.asIdeal := by
    intro v
    haveI := v.isMaximal
    obtain ⟨Q, hQ, h_loc_24063⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) v.asIdeal
    exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, h_loc_24063⟩
  choose up height_linear_forms_le using height_linear_forms_le
  have inj : Function.Injective up := by
    intro v v' h_loc_23247
    have h1 := (height_linear_forms_le v).over
    have h2 := (height_linear_forms_le v').over
    rw [h_loc_23247] at h1
    exact HeightOneSpectrum.ext (h1.trans h2.symm)
  have hN1 : ∀ {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K)),
      (1 : ℝ) ≤ (Ideal.absNorm u.asIdeal : ℝ) := fun u => by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm u).le
  have h_loc_1563 : ∀ {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K)) (x : K),
      u.valuation K x = 1 ↔ Core.finite_place_absolute_value u x = 1 := fun u x => ((dedekind_local_condition_holds_2 _ u).1 x).symm
  calc ∑ v ∈ paired_representation_integral_matrix_condition, Real.log (Ideal.absNorm v.asIdeal : ℝ)
      ≤ ∑ v ∈ paired_representation_integral_matrix_condition, Real.log (Ideal.absNorm (up v).asIdeal : ℝ) := by
        apply Finset.sum_le_sum
        intro v _
        haveI := height_linear_forms_le v
        obtain ⟨hc, hNN, -⟩ := FractionalIdealArithmetic_1.abs_norm_eq_pow_inertia_degree_1 v (up v)
        have hf : v.asIdeal.inertiaDeg' (up v).asIdeal ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hc; exact lt_irrefl _ hc
        rw [hNN]
        exact Real.log_le_log (by linarith [hN1 v]) (le_self_pow₀ (hN1 v) hf)
    _ = ∑ w ∈ paired_representation_integral_matrix_condition.image up, Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ h => inj h)]
    _ ≤ ∑ w ∈ SmoothHypersurfaces_1, Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro w hw
          obtain ⟨v, wed_100, rfl⟩ := Finset.mem_image.mp hw
          haveI := height_linear_forms_le v
          obtain ⟨hc, -, hx⟩ := FractionalIdealArithmetic_1.abs_norm_eq_pow_inertia_degree_1 v (up v)
          have h_loc_9509 := (hSE v).mp wed_100
          refine (h_mem_130 (up v)).mpr ?_
          have key : ∀ x : E, (up v).valuation F (φ x) ≠ 1 ↔ v.valuation E x ≠ 1 := by
            intro x
            rw [Ne, Ne, h_loc_1563, h_loc_1563, show φ x = algebraMap E F x from rfl, hx,
              pow_eq_one_iff_of_nonneg (by positivity) hc.ne']
          rw [show (1 : F) - φ t = φ (1 - t) by rw [map_sub, map_one], key, key]
          exact h_loc_9509
        · intro w _ _
          exact Real.log_nonneg (hN1 w)

end residue_matrix_condition_6.G
