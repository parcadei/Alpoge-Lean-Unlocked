import P.PolynomialIdentityWitness_M99309

noncomputable section
namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor.discriminant_error_bound
open Polynomial IntermediateField KaehlerDifferential

variable {k K : Type} [Field k] [Field K] [Algebra k K] {T g : K} {W W' : ValuationSubring K} {p q : k[X]}

theorem exists_integral_local_factor (hg : k⟮T⟯ = ⊤) (g : K) :
    ∃ p q : k[X], IsCoprime p q ∧ aeval T q ≠ 0 ∧ g * aeval T q = aeval T p := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k g).1 (hg ▸ mem_top : g ∈ k⟮T⟯)
  by_cases h : aeval T s = 0
  · exact ⟨0, 1, isCoprime_one_right, by simp, by simp [h]⟩
  obtain ⟨p, q, c, hc, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' r s (by rintro rfl; simp at h)
  rw [map_mul, mul_eq_zero, not_or] at h
  exact ⟨p, q, hc.isCoprime, h.2, by rw [map_mul, map_mul, mul_div_mul_left _ _ h.1, div_mul_cancel₀ _ h.2]⟩

theorem aeval_mem_of_integral_coeffs (hW : Over k W) (h : T ∈ W) (p : k[X]) : aeval T p ∈ W := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => Algebra.smul_def (p.coeff i) (T ^ i) ▸ mul_mem (hW _) (pow_mem h _)

theorem valuation_mul_lt_one_of_lt_of_le_2 {a b : K} (ha : a ∈ W) (hb : W.valuation b < 1) : W.valuation (a * b) < 1 :=
  (map_mul W.valuation a b).trans_lt ((mul_le_of_le_one_left' ((W.valuation_le_one_iff a).2 ha)).trans_lt hb)

theorem inv_mem_iff_not_valuation_lt_one (h : g ≠ 0) : g⁻¹ ∈ W ↔ ¬ W.valuation g < 1 := by
  rw [← W.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 h)), not_lt]

theorem inv_aeval_mem_of_coprime (hW : Over k W) (h : T ∈ W) (c : IsCoprime p q)
    (e : g * aeval T q = aeval T p) (m : g ∈ W) : (aeval T q)⁻¹ ∈ W := by
  obtain ⟨a, b, hab⟩ := c
  have := congrArg (aeval T) hab
  rw [map_add, map_mul, map_mul, map_one, ← e] at this
  rw [(eq_inv_of_mul_eq_one_left (a := aeval T a * g + aeval T b) (by linear_combination this)).symm]
  exact add_mem (mul_mem (aeval_mem_of_integral_coeffs hW h a) m) (aeval_mem_of_integral_coeffs hW h b)

theorem dvd_of_valuation_eval_lt_one (hW : Over k W) (h : T ∈ W) (i : Irreducible p) (hp : W.valuation (aeval T p) < 1)
    (hq : W.valuation (aeval T q) < 1) : p ∣ q := by
  by_contra n
  obtain ⟨a, b, hab⟩ := i.coprime_iff_not_dvd.2 n
  have := W.valuation.map_add_lt (valuation_mul_lt_one_of_lt_of_le_2 (aeval_mem_of_integral_coeffs hW h a) hp) (valuation_mul_lt_one_of_lt_of_le_2 (aeval_mem_of_integral_coeffs hW h b) hq)
  rw [← map_mul, ← map_mul, ← map_add, hab, map_one, map_one] at this
  exact this.false

theorem mem_of_sub_scalar_valuation_lt_one (hW : Over k W) {a : k} (h : W.valuation (T - algebraMap k K a) < 1) : T ∈ W := by
  simpa using add_mem ((W.valuation_le_one_iff _).1 h.le) (hW a)

theorem hom_103 (hW : Over k W) {a : k} (h : W.valuation (T - algebraMap k K a) < 1)
    (hq : W.valuation (aeval T q) < 1) : q.eval a = 0 :=
  dvd_iff_isRoot.1 (dvd_of_valuation_eval_lt_one hW (mem_of_sub_scalar_valuation_lt_one hW h) (irreducible_X_sub_C a) (by simpa using h) hq)

theorem le_of_common_irreducible (hg : k⟮T⟯ = ⊤) (hW : Over k W) (h : T ∈ W) (hW' : Over k W') (h' : T ∈ W') (i : Irreducible p)
    (hp : W.valuation (aeval T p) < 1) (hp' : W'.valuation (aeval T p) < 1) : W ≤ W' := fun g m => by
  obtain ⟨r, s, c, hs, e⟩ := exists_integral_local_factor hg g
  rw [(eq_mul_inv_iff_mul_eq₀ hs).2 e]
  refine mul_mem (aeval_mem_of_integral_coeffs hW' h' r) ((inv_mem_iff_not_valuation_lt_one hs).2 fun l => ?_)
  obtain ⟨d, rfl⟩ := dvd_of_valuation_eval_lt_one hW' h' i hp' l
  exact (inv_mem_iff_not_valuation_lt_one hs).1 (inv_aeval_mem_of_coprime hW h c e m) (by rw [mul_comm, map_mul]; exact valuation_mul_lt_one_of_lt_of_le_2 (aeval_mem_of_integral_coeffs hW h d) hp)

theorem coprime_curve_degree_criterion (hT : Transcendental k T) (hp : ¬ IsUnit p) :
    ∃ W : ValuationSubring K, Over k W ∧ T ∈ W ∧ W.valuation (aeval T p) < 1 := by
  obtain ⟨W, h, h'⟩ := Ideal.image_subset_nonunits_valuationSubring
    (Ideal.span {(⟨aeval T p, p, rfl⟩ : (aeval T : k[X] →ₐ[k] K).toRingHom.range)}) fun e => by
      obtain ⟨⟨_, r, rfl⟩, hr⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
      exact hp (.of_mul_eq_one r (transcendental_iff_injective.1 hT
        (by rw [map_mul, map_one]; exact congrArg Subtype.val hr)))
  exact ⟨W, fun c => h ⟨C c, by simp⟩, h ⟨.X, by simp⟩,
    W.mem_nonunits_iff.1 (h' ⟨_, Ideal.mem_span_singleton_self _, rfl⟩)⟩

theorem valuation_inv_lt_inv_iff (h : T ∉ W) : W.valuation T⁻¹ < 1 := by
  by_contra n
  exact h (by simpa using (inv_mem_iff_not_valuation_lt_one (inv_ne_zero (a := T) (by rintro rfl; exact h W.zero_mem))).2 n)

theorem monic_root_mem_valuation_ring (hW : Over k W) (m : p.Monic) (hp : W.valuation (aeval T p) < 1) : T ∈ W := by
  by_contra n
  have := invertibleOfNonzero (a := T) (by rintro rfl; exact n W.zero_mem)
  have e := eval₂_reverse_mul_pow (algebraMap k K) T p
  rw [invOf_eq_inv, ← aeval_def, ← aeval_def, ← eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ (Invertible.ne_zero T)),
    ← inv_pow, mul_comm] at e
  have z := hom_103 (a := 0) (q := p.reverse) hW (by simpa using valuation_inv_lt_inv_iff n)
    (e ▸ valuation_mul_lt_one_of_lt_of_le_2 (pow_mem ((W.valuation_le_one_iff _).1 (valuation_inv_lt_inv_iff n).le) _) hp)
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, m.leadingCoeff] at z
  exact one_ne_zero z

theorem differential_rational_function (hq : aeval T q ≠ 0) (e : g * aeval T q = aeval T p) :
    D k K g = ((aeval T q)⁻¹ * (aeval T (derivative p) - g * aeval T (derivative q))) • D k K T := by
  have := congrArg (D k K) e
  rw [Derivation.leibniz, Derivation.map_aeval, Derivation.map_aeval] at this
  rw [mul_smul, sub_smul, mul_smul, ← this, add_sub_cancel_left, inv_smul_smul₀ hq]

theorem singular_chart_discriminant_criterion (hg : k⟮T⟯ = ⊤) (hW : Over k W) (h : T ∈ W) (m : g ∈ W) : ∃ d ∈ W, D k K g = d • D k K T := by
  obtain ⟨r, s, c, hs, e⟩ := exists_integral_local_factor hg g
  exact ⟨_, mul_mem (inv_aeval_mem_of_coprime hW h c e m) (sub_mem (aeval_mem_of_integral_coeffs hW h _) (mul_mem m (aeval_mem_of_integral_coeffs hW h _))), differential_rational_function hs e⟩

theorem tensor_power_smul (m : ℕ) (d : K) (ω : Ω[K⁄k]) : exists_joint_modular_model k m (d • ω) = d ^ m • exists_joint_modular_model k m ω := by
  rw [← Fin.prod_const]
  exact (PiTensorProduct.tprod K).map_smul_univ (fun _ : Fin m => d) fun _ => ω

theorem exists_gram_form_of_smooth_coordinates (hg : k⟮T⟯ = ⊤) (hW : Over k W) (h : T ∈ W) {m : ℕ} {ω} (hω : ω ∈ differential_tensor_span k m (W : Set K)) :
    ∃ c ∈ W, ω = c • exists_joint_modular_model k m (D k K T) := by
  induction hω using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    choose d hd e using fun i => singular_chart_discriminant_criterion hg hW h (hu i)
    exact ⟨c * ∏ i, d i, mul_mem hc (prod_mem fun i _ => hd i), by
      simp only [e, mul_smul]; exact congrArg _ ((PiTensorProduct.tprod K).map_smul_univ d _)⟩
  | zero => exact ⟨0, zero_mem _, (zero_smul _ _).symm⟩
  | add _ _ _ _ a b =>
    obtain ⟨c, hc, rfl⟩ := a
    obtain ⟨d, hd, rfl⟩ := b
    exact ⟨c + d, add_mem hc hd, (add_smul _ _ _).symm⟩
  | smul a _ _ b =>
    obtain ⟨d, hd, rfl⟩ := b
    exact ⟨algebraMap k K a * d, mul_mem (hW a) hd, by rw [mul_smul, algebraMap_smul]⟩

theorem dvd_pow_of_irreducible_dvd (hq : q ≠ 0) (h : ∀ r, Irreducible r → r ∣ q → r ∣ p) : ∃ N, q ∣ p ^ N := by
  induction q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hq rfl).elim
  | unit u hu => exact ⟨0, hu.dvd⟩
  | mul a i ha hi ih =>
    obtain ⟨N, hN⟩ := ih ha fun r hr d => h r hr (d.mul_left _)
    exact ⟨N + 1, pow_succ' p N ▸ mul_dvd_mul (h i hi (dvd_mul_right _ _)) hN⟩

theorem exists_unit_factorization_at_simple_root (hT : Transcendental k T) (hg : k⟮T⟯ = ⊤)
    (h : ∀ W : ValuationSubring K, Over k W → T ∈ W → g ∈ W ∨ W.valuation (aeval T q) < 1) :
    ∃ (p : k[X]) (N : ℕ), g * aeval T (q ^ N) = aeval T p := by
  obtain ⟨r, s, c, hs, e⟩ := exists_integral_local_factor hg g
  obtain ⟨N, d, hd⟩ := dvd_pow_of_irreducible_dvd (q := s) (p := q) (by rintro rfl; simp at hs) fun i hi ⟨d, hd⟩ => by
    obtain ⟨W, hW, m, l⟩ := coprime_curve_degree_criterion hT hi.not_isUnit
    refine (h W hW m).elim (fun scaled_observable_preserves_invariant_tensors => ((inv_mem_iff_not_valuation_lt_one hs).1 (inv_aeval_mem_of_coprime hW m c e scaled_observable_preserves_invariant_tensors) ?_).elim) (dvd_of_valuation_eval_lt_one hW m hi l)
    rw [hd, mul_comm, map_mul]
    exact valuation_mul_lt_one_of_lt_of_le_2 (aeval_mem_of_integral_coeffs hW m d) l
  exact ⟨r * d, N, by rw [hd, map_mul, map_mul, ← mul_assoc, e]⟩

end w_arith.SmoothCurve_1.CyclicInvariantDivisor.discriminant_error_bound
