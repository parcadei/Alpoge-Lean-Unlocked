import P.InvMemOfResidueNeZero_M66819

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
namespace valuation_matrix_property
open NumberField IsDedekindDomain

set_option linter.unusedSectionVars false

variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

def exists_complementary_rank_minor {n : ℕ} (B : Matrix (Fin n) (Fin n) E) (s : Fin n → K) : Fin n → K := fun i => ∑ j, B i j • s j

abbrev Num_100 (v : FinitePlace E) (L : Submodule (𝓞 E) K) {n : ℕ} (s : Fin n → K)
    (B : Matrix (Fin n) (Fin n) E) : Prop :=
  B.det ≠ 0 ∧ Submodule.span (exists_ball_differentiable_scaled_chart v) (Set.range (exists_complementary_rank_minor B s)) = Submodule.span (exists_ball_differentiable_scaled_chart v) (L : Set K)

theorem smul_mem_integral_differential_span {v : FinitePlace E} {S : Submodule (exists_ball_differentiable_scaled_chart v) K} {x : E} (hx : x ∈ exists_ball_differentiable_scaled_chart v) {y : K}
    (hy : y ∈ S) : x • y ∈ S := by
  have h2 : (⟨x, hx⟩ : exists_ball_differentiable_scaled_chart v) • y = x • y := (algebraMap_smul E (⟨x, hx⟩ : exists_ball_differentiable_scaled_chart v) y).symm
  exact h2 ▸ S.smul_mem _ hy

theorem integers_smul_eq (r : 𝓞 E) (y : K) : r • y = algebraMap (𝓞 E) E r • y := (algebraMap_smul E r y).symm

theorem subring_smul_eq {v : FinitePlace E} (o : exists_ball_differentiable_scaled_chart v) (y : K) : o • y = (o : E) • y :=
  (algebraMap_smul E o y).symm

theorem inv_mem_of_valuation_one {v : FinitePlace E} {x : E} (hx : v x = 1) : x⁻¹ ∈ exists_ball_differentiable_scaled_chart v := by
  rw [dedekind_arithmetic_condition_holds_2.mem_place_ideal_iff, map_inv₀, hx, inv_one]

theorem integer_mem_finite_place_ring (v : FinitePlace E) (r : 𝓞 E) : algebraMap (𝓞 E) E r ∈ exists_ball_differentiable_scaled_chart v :=
  dedekind_arithmetic_condition_holds_2.is_integral_div_pow_of_chart _ r

theorem valuation_of_nonzero_constant_coeff {v : FinitePlace E} {r : 𝓞 E} (hr : r ∉ v.maximalIdeal.asIdeal) :
    v (algebraMap (𝓞 E) E r) = 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact (FinitePlace.norm_eq_one_iff_notMem (K := E) (v := v.maximalIdeal) r).mpr hr

theorem finite_place_eq_valuation (P : HeightOneSpectrum (𝓞 E)) (x : E) :
    FinitePlace.mk P x = (WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero P)
      (P.valuation E x) : ℝ) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']

theorem valuation_exp_neg_one_eq_inv_norm (P : HeightOneSpectrum (𝓞 E)) :
    (WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero P) (WithZero.exp (-1 : ℤ)) : ℝ)
      = (Ideal.absNorm P.asIdeal : ℝ)⁻¹ := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  have h : Multiplicative.toAdd (WithZero.unzero (WithZero.exp_ne_zero (a := (-1 : ℤ)))) = -1 := rfl
  rw [h]; simp

theorem valuation_power_cofinality (P : HeightOneSpectrum (𝓞 E)) : ∃ π : 𝓞 E, π ∈ P.asIdeal ∧
    FinitePlace.mk P (algebraMap (𝓞 E) E π) = (Ideal.absNorm P.asIdeal : ℝ)⁻¹ := by
  obtain ⟨π, hπ⟩ := P.intValuation_exists_uniformizer
  refine ⟨π, (P.intValuation_lt_one_iff_mem π).mp ?_, ?_⟩
  · rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  · rw [finite_place_eq_valuation, P.valuation_of_algebraMap (K := E) π, hπ, valuation_exp_neg_one_eq_inv_norm]

theorem valuation_le_uniformizer_1 (P : HeightOneSpectrum (𝓞 E)) {x : E} (hx : FinitePlace.mk P x < 1) :
    FinitePlace.mk P x ≤ (Ideal.absNorm P.asIdeal : ℝ)⁻¹ := by
  have he := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal P
  rw [finite_place_eq_valuation] at hx ⊢
  rw [← valuation_exp_neg_one_eq_inv_norm P, NNReal.coe_le_coe]
  rw [NNReal.coe_lt_one, WithZeroMulInt.toNNReal_lt_one_iff he] at hx
  apply (WithZeroMulInt.toNNReal_strictMono he).monotone
  by_cases h0 : P.valuation E x = 0
  · rw [h0]; exact zero_le
  · have hl : WithZero.log (P.valuation E x) < (0 : ℤ) := by
      rw [← WithZero.exp_lt_exp, WithZero.exp_log h0, WithZero.exp_zero]; exact hx
    rw [← WithZero.exp_log h0, WithZero.exp_le_exp]; omega

theorem finite_place_span_membership (P : HeightOneSpectrum (𝓞 E)) (M0 : Submodule (𝓞 E) K) (m : K) (hm : m ∉ M0)
    (hP : ∀ a ∈ P.asIdeal, a • m ∈ M0) :
    m ∉ Submodule.span (exists_ball_differentiable_scaled_chart (FinitePlace.mk P)) (M0 : Set K) := by
  have h_loc_1557 : (1 : 𝓞 E) ∉ P.asIdeal := fun h => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have key : ∀ x ∈ Submodule.span (exists_ball_differentiable_scaled_chart (FinitePlace.mk P)) (M0 : Set K),
      ∃ d : 𝓞 E, d ∉ P.asIdeal ∧ d • x ∈ M0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨1, h_loc_1557, by simpa using hx⟩
    | zero => exact ⟨1, h_loc_1557, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨d1, exists_normalized_moment_derivative, h1⟩ := hx
      obtain ⟨d2, has_deriv_at_linear_mul_difference, h2⟩ := hy
      refine ⟨d1 * d2, fun h => (P.isPrime.mem_or_mem h).elim exists_normalized_moment_derivative has_deriv_at_linear_mul_difference, ?_⟩
      have e : (d1 * d2) • (x + y) = d2 • (d1 • x) + d1 • (d2 • y) := by
        rw [smul_add, mul_smul, mul_smul, smul_comm d1 d2 x]
      rw [e]; exact M0.add_mem (M0.smul_mem d2 h1) (M0.smul_mem d1 h2)
    | smul o x _ hx =>
      obtain ⟨d, hd, h1⟩ := hx
      have wed_100 : P.valuation E (o : E) ≤ 1 := by
        have := o.2
        simpa only [exists_ball_differentiable_scaled_chart, FinitePlace.maximalIdeal_mk, Valuation.mem_valuationSubring_iff] using this
      obtain ⟨n', d', hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer P (o : E) wed_100
      refine ⟨(d' : 𝓞 E) * d, fun h => (P.isPrime.mem_or_mem h).elim d'.2 hd, ?_⟩
      have e : ((d' : 𝓞 E) * d) • (o • x) = n' • (d • x) := by
        rw [subring_smul_eq, integers_smul_eq, integers_smul_eq, integers_smul_eq, smul_smul, smul_smul, map_mul, ← hnd]
        ring_nf
      rw [e]; exact M0.smul_mem n' h1
  intro h
  obtain ⟨d, hd, hdm⟩ := key m h
  obtain ⟨y, i, hi, hyi⟩ := P.isMaximal.exists_inv hd
  apply hm
  have e : m = y • (d • m) + i • m := by rw [smul_smul, ← add_smul, hyi, one_smul]
  rw [e]; exact M0.add_mem (M0.smul_mem y hdm) (hP i hi)

theorem local_span_sup_singleton (v : FinitePlace E) (P : HeightOneSpectrum (𝓞 E)) (wed_100 : v.maximalIdeal ≠ P)
    (M0 : Submodule (𝓞 E) K) (m : K) (hP : ∀ a ∈ P.asIdeal, a • m ∈ M0) :
    Submodule.span (exists_ball_differentiable_scaled_chart v) ((M0 ⊔ Submodule.span (𝓞 E) {m} : Submodule (𝓞 E) K) : Set K) =
      Submodule.span (exists_ball_differentiable_scaled_chart v) (M0 : Set K) := by
  obtain ⟨a, h_loc_18871, hav⟩ : ∃ a ∈ P.asIdeal, a ∉ v.maximalIdeal.asIdeal := by
    by_contra h
    have hle : P.asIdeal ≤ v.maximalIdeal.asIdeal := fun a ha => by
      by_contra hn
      exact h ⟨a, ha, hn⟩
    exact wed_100 (HeightOneSpectrum.ext (P.isMaximal.eq_of_le v.maximalIdeal.isPrime.ne_top hle).symm)
  have h1 : v (algebraMap (𝓞 E) E a) = 1 := valuation_of_nonzero_constant_coeff hav
  have ha0 : algebraMap (𝓞 E) E a ≠ 0 := fun h => by simp [h] at h1
  have hm : m ∈ Submodule.span (exists_ball_differentiable_scaled_chart v) (M0 : Set K) := by
    have h2 : algebraMap (𝓞 E) E a • m ∈ Submodule.span (exists_ball_differentiable_scaled_chart v) (M0 : Set K) := by
      rw [← integers_smul_eq]; exact Submodule.subset_span (hP a h_loc_18871)
    have h3 := smul_mem_integral_differential_span (inv_mem_of_valuation_one h1) h2
    rwa [smul_smul, inv_mul_cancel₀ ha0, one_smul] at h3
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    refine add_mem (Submodule.subset_span hy) ?_
    rw [integers_smul_eq]; exact smul_mem_integral_differential_span (integer_mem_finite_place_ring v r) hm
  · exact Submodule.span_mono (SetLike.coe_subset_coe.mpr le_sup_left)

end valuation_matrix_property
end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
