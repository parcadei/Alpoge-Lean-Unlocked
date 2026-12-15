module
public import P.UpperHalfPlanePoint_M88599
public import P.NumberFieldCondition_M73365
import P.ModularTorsionCoordinatesNe_M90333
import P.FinitePlaceOrderMap_M61091
import P.DedekindFieldConditionHolds_M22354
import P.ExpansionConstMul_M10997

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal Manifold

section Helpers

private lemma reduction_mul_vec_mul {p : ℕ} (g h : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
  exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma reduced_one_mul_vec {p : ℕ} (b : Fin 2 → ZMod p) :
    ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b := by
  simp

private lemma mul_vec_inv_mul_vec_mod {p : ℕ} (g : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b) = b := by
  rw [← reduction_mul_vec_mul, mul_inv_cancel, reduced_one_mul_vec]

private lemma reduced_inv_mul_vec_cancel {p : ℕ} (g : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) = b := by
  rw [← reduction_mul_vec_mul, inv_mul_cancel, reduced_one_mul_vec]

private lemma mul_vec_ne_zero {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := fun h =>
  hb (by rw [← reduced_inv_mul_vec_cancel g b, h, Matrix.mulVec_zero])

private lemma torsion_coordinate_smul (h_mem_374 : modular_torsion_coordinate_invariance) (k : Fin 3) {p : ℕ} [Fact p.Prime] (γ : SL(2, ℤ))
    (a : Fin 2 → ZMod p) (z : ℍ) :
    modular_torsion_coordinate k p a (γ • z) = modular_torsion_coordinate k p ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) z := by
  have h := h_mem_374 k p γ ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) z
  rwa [mul_vec_inv_mul_vec_mod] at h

private lemma valuation_nat_cast_le_one_5 {K : Type} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (le_of_eq v.map_one))

private theorem fourier_expansion_one_1 (p : ℕ) :
    fourier_expansion_condition p 0 (fun _ => (1 : ℂ)) fun n => if n = 0 then 1 else 0 := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
  · funext n
    split_ifs with hn <;> simp [hn]
  · simp

private theorem fourier_expansion_condition.fourier_expansion_sub_const {p B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : fourier_expansion_condition p B f φ) (c : ℂ) :
    fourier_expansion_condition p B (fun τ => f τ - c) fun n => φ n - if n = B then c else 0 := by
  refine ⟨hf.1.sub mdifferentiable_const, fun τ => ?_⟩
  have hc : HasSum (fun n => (if n = B then c else 0) * Function.Periodic.qParam p τ ^ n)
      (Function.Periodic.qParam p τ ^ B * c) := by
    convert hasSum_ite_eq B (c * Function.Periodic.qParam p τ ^ B) using 1
    · funext n
      split_ifs with hn <;> simp [hn]
    · ring
  convert (hf.2 τ).sub hc using 1
  · funext n
    ring
  · ring

private theorem fourier_expansion_condition.fourier_expansion_const_mul {p B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : fourier_expansion_condition p B f φ) (u : ℂ) :
    fourier_expansion_condition p B (fun τ => u * f τ) fun n => u * φ n := by
  refine ⟨mdifferentiable_const.mul hf.1, fun τ => ?_⟩
  convert (hf.2 τ).mul_left u using 1
  · funext n
    ring
  · ring

private theorem fourier_expansion_condition.product_condition_convolution {p a b : ℕ} {f g : ℍ → ℂ} {φ ψ : ℕ → ℂ}
    (hf : fourier_expansion_condition p a f φ) (hg : fourier_expansion_condition p b g ψ) :
    fourier_expansion_condition p (a + b) (fun τ => f τ * g τ)
      fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, φ x.1 * ψ x.2 := by
  refine ⟨hf.1.mul hg.1, fun τ => ?_⟩
  convert ModularForm.has_sum_cauchy_product (hf.2 τ) (hg.2 τ) using 1
  beta_reduce
  ring

private def integral_modular_expansion (p : ℕ) (A : Subring ℂ) (f : ℍ → ℂ) : Prop :=
  ∃ (B : ℕ) (φ : ℕ → ℂ), (∀ n, φ n ∈ A) ∧ fourier_expansion_condition p B f φ

private lemma integral_modular_expansion_one (p : ℕ) (A : Subring ℂ) : integral_modular_expansion p A fun _ => 1 :=
  ⟨0, fun n => if n = 0 then 1 else 0, fun n => by beta_reduce; split_ifs; exacts [A.one_mem, A.zero_mem],
    fourier_expansion_one_1 p⟩

private lemma integral_modular_expansion.mul {p : ℕ} {A : Subring ℂ} {f g : ℍ → ℂ}
    (hf : integral_modular_expansion p A f) (hg : integral_modular_expansion p A g) :
    integral_modular_expansion p A fun z => f z * g z := by
  obtain ⟨B, φ, hφ, h⟩ := hf
  obtain ⟨B', ψ, hψ, h'⟩ := hg
  exact ⟨B + B', _, fun n => A.sum_mem fun x _ => A.mul_mem (hφ _) (hψ _), fourier_expansion_condition.product_condition_convolution h h'⟩

private lemma integral_modular_expansion.pow {p : ℕ} {A : Subring ℂ} {f : ℍ → ℂ}
    (hf : integral_modular_expansion p A f) (μ : ℕ) : integral_modular_expansion p A fun z => f z ^ μ := by
  induction μ with
  | zero => simpa using integral_modular_expansion_one p A
  | succ m ih => simpa only [pow_succ] using ih.mul hf

private lemma integral_expansion_prod {p : ℕ} {A : Subring ℂ} {ι : Type} (s : Finset ι)
    (f : ι → ℍ → ℂ) (hf : ∀ i ∈ s, integral_modular_expansion p A (f i)) :
    integral_modular_expansion p A fun z => ∏ i ∈ s, f i z := by
  induction s using Finset.induction_on with
  | empty => simpa using integral_modular_expansion_one p A
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_expansion_of_torsion (h_le_3977 : torsion_coordinate_fourier_expansion) (k : Fin 3) {p : ℕ}
    [Fact p.Prime] (A : Subring ℂ) (hA : (prime_complex_subring p : Set ℂ) ⊆ A)
    (hM : ((valuation_exponent_1 k p : ℂ))⁻¹ ∈ A) {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0) {c : ℂ}
    (hc : c ∈ A) : integral_modular_expansion p A fun z => modular_torsion_coordinate k p v z - c := by
  obtain ⟨β, hβ, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := h_le_3977 k p v wed_100
  have first_period_eq : (valuation_exponent_1 k p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (Nat.mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  refine ⟨p, fun n => ((valuation_exponent_1 k p : ℂ))⁻¹ *
    (β n - if n = p then (valuation_exponent_1 k p : ℂ) * c else 0), fun n => ?_, ?_⟩
  · refine A.mul_mem hM (A.sub_mem (hA (hβ n)) ?_)
    split_ifs
    exacts [A.mul_mem (natCast_mem A _) hc, A.zero_mem]
  · convert fourier_expansion_condition.fourier_expansion_const_mul (fourier_expansion_condition.fourier_expansion_sub_const parabolic_lie_automorphism_exp_of_nilpotent_ad ((valuation_exponent_1 k p : ℂ) * c))
      ((valuation_exponent_1 k p : ℂ))⁻¹ using 1
    funext τ
    field_simp

private lemma mdiff_modular_torsion_coordinate (h_le_3977 : torsion_coordinate_fourier_expansion) (k : Fin 3) {p : ℕ} [Fact p.Prime]
    {b : Fin 2 → ZMod p} (hb : b ≠ 0) : MDiff (modular_torsion_coordinate k p b) := by
  obtain ⟨β, -, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := h_le_3977 k p b hb
  have first_period_eq : (valuation_exponent_1 k p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (Nat.mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  have h := (fourier_expansion_condition.fourier_expansion_const_mul parabolic_lie_automorphism_exp_of_nilpotent_ad ((valuation_exponent_1 k p : ℂ))⁻¹).1
  convert h using 1
  funext τ
  field_simp

private lemma local_lipschitz_of_mdiff {f : ℍ → ℂ} (hf : MDiff f) (z₀ : ℍ) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ z : ℍ, dist z z₀ < ε → ‖f z - f z₀‖ ≤ C * dist z z₀ := by
  have hd : DifferentiableAt ℂ (f ∘ ofComplex) (z₀ : ℂ) := UpperHalfPlane.mdifferentiableAt_iff.1 (hf z₀)
  obtain ⟨c, hc, hO⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hO.bound
  have has_fderiv_at_im_of_has_deriv_at := z₀.im_pos
  refine ⟨c * (2 * z₀.im), min 1 (ε / (4 * z₀.im)), by positivity,
    lt_min one_pos (by positivity), fun z hz => ?_⟩
  have coordinate_height_bound_one : dist z z₀ ≤ 1 := (hz.trans_le (min_le_left _ _)).le
  have hz2 : dist z z₀ < ε / (4 * z₀.im) := hz.trans_le (min_le_right _ _)
  have has_matrix_derivative_at_ratio : 0 ≤ dist z z₀ := dist_nonneg
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (dist z z₀) - 1 ≤ 2 * dist z z₀ := by
    have h := Real.abs_exp_sub_one_le (x := dist z z₀) (by rw [abs_of_nonneg has_matrix_derivative_at_ratio]; exact coordinate_height_bound_one)
    rw [abs_of_nonneg has_matrix_derivative_at_ratio] at h
    exact (le_abs_self _).trans h
  have hcoe : dist (z : ℂ) z₀ ≤ z₀.im * (2 * dist z z₀) :=
    (dist_coe_le z z₀).trans (mul_le_mul_of_nonneg_left parabolic_lie_automorphism_exp_of_nilpotent_ad has_fderiv_at_im_of_has_deriv_at.le)
  have hlt : dist (z : ℂ) z₀ < ε := by
    refine hcoe.trans_lt ?_
    have : z₀.im * (2 * dist z z₀) < z₀.im * (2 * (ε / (4 * z₀.im))) := by gcongr
    refine this.trans_le (le_of_eq_of_le ?_ (half_le_self hε.le))
    field_simp
    ring
  have h := hball hlt
  simp only [Function.comp_apply, ofComplex_apply] at h
  calc ‖f z - f z₀‖ ≤ c * ‖(z : ℂ) - z₀‖ := h
    _ = c * dist (z : ℂ) z₀ := by rw [dist_eq_norm]
    _ ≤ c * (z₀.im * (2 * dist z z₀)) := mul_le_mul_of_nonneg_left hcoe hc.le
    _ = c * (2 * z₀.im) * dist z z₀ := by ring

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem primitive_root_finite_place_estimate
    (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (h_loc_8291 : torsion_separation_and_pair_fourier_expansions) (h_loc_3778 : polynomial_evaluation_valuation_condition)
    (blo_104 : modular_value_eq_discriminant) (h_lt_508 : number_field_condition) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p)
    {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v) (h_le_5589 : finite_place_order v (6 * p : F) = 0)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) {τ : ℍ} {g : SL(2, ℤ)} (K : Subfield ℂ)
    (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0) (ring_hom_ext_of_surjective_mod : extends_prime_valuation ι w K hK v')
    (h_loc_367 : complex_subfield_parameter_condition K p c)
    (hm : modular_point_valuation_condition ι w p (ternary_index c) τ (upper_half_plane_point c) g K v') (μ₀ : ℕ) :
    ∃ T : ℍ → ℂ,
      (∀ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T (γ • z) = T z) ∧
      (∀ γ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), fourier_expansion_condition p B (fun z => T (γ • z)) φ ∧
        ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1) ∧
      (∀ γ : SL(2, ℤ), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 →
          δ • g • upper_half_plane_point c ≠ γ • g • upper_half_plane_point c) →
        ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (r : ℝ), r < r₀ → dist z (γ • g • upper_half_plane_point c) ≤ r →
          ‖T z‖ ≤ C * r ^ μ₀) ∧
      ∃ h : T τ ∈ K, v' ⟨T τ, h⟩ = 1 := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  set A : Subring ℂ := (v'.integer).map K.subtype with hA
  have mem_regular_away_iff : ∀ {x : ℂ} (hx : x ∈ K), v' ⟨x, hx⟩ ≤ 1 → x ∈ A := fun hx h =>
    Subring.mem_map.2 ⟨⟨_, hx⟩, h, rfl⟩
  have to_lang_silverman_variety : ∀ {x : ℂ}, x ∈ A → ∃ h : x ∈ K, v' ⟨x, h⟩ ≤ 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 hx
    exact ⟨y.2, hy⟩
  have h_loc_11939 : v' ((6 * p : ℕ) : K) = 1 := by
    have h0 : ((6 * p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_ne_zero (by norm_num) hp0)
    have e : ((6 * p : ℕ) : K) = ⟨ι ((6 * p : ℕ) : L), hK _⟩ := by
      ext
      change (((6 * p : ℕ) : K) : ℂ) = ι ((6 * p : ℕ) : L)
      rw [map_natCast]
      rfl
    have e' : ((6 * p : ℕ) : L) = algebraMap F L (6 * p : F) := by simp [map_ofNat]
    rw [e, ring_hom_ext_of_surjective_mod _ h0, e', finite_place_order_map hwv, h_le_5589]
    simp
  have polynomial_span_condition_holds : v' (2 : K) = 1 := by
    have e : ((6 * p : ℕ) : K) = 2 * ((3 * p : ℕ) : K) := by
      push_cast
      ring
    rw [e, map_mul] at h_loc_11939
    refine le_antisymm (by simpa using valuation_nat_cast_le_one_5 v' 2) ?_
    calc (1 : ℝ≥0) = v' 2 * v' ((3 * p : ℕ) : K) := h_loc_11939.symm
      _ ≤ v' 2 := mul_le_of_le_one_right (by positivity) (valuation_nat_cast_le_one_5 v' _)
  have h_loc_5876 : v' ((valuation_exponent_1 (ternary_index c) p : ℕ) : K) = 1 := by
    have e : ((valuation_exponent_1 (ternary_index c) p : ℕ) : K) =
        (2 * ((6 * p : ℕ) : K)) ^ ((ternary_index c).val + 1) := by
      rw [valuation_exponent_1]
      push_cast
      ring
    rw [e, map_pow, map_mul, polynomial_span_condition_holds, h_loc_11939, mul_one, one_pow]
  have h_mem_252 : ((valuation_exponent_1 (ternary_index c) p : ℂ))⁻¹ ∈ A := by
    refine Subring.mem_map.2 ⟨((valuation_exponent_1 (ternary_index c) p : ℕ) : K)⁻¹, ?_, ?_⟩
    · rw [Valuation.mem_integer_iff, map_inv₀, h_loc_5876, inv_one]
    · simp
  have hcyc : (prime_complex_subring p : Set ℂ) ⊆ A := by
    have h_lt_49 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    obtain ⟨i, -, hi⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one h_lt_49
    have hlo_158 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ K := by
      rw [← hi, ← map_pow]
      exact hK _
    have h_analytic_18 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ A := by
      refine mem_regular_away_iff hlo_158 (not_lt.1 fun hlt => ?_)
      have h1 := one_lt_pow₀ hlt hp0
      have e : (⟨_, hlo_158⟩ : K) ^ p = 1 := by
        ext
        simpa using h_lt_49
      rw [← map_pow, e, map_one] at h1
      exact lt_irrefl _ h1
    have hle : prime_complex_subring p ≤ A := by
      unfold prime_complex_subring
      exact Subring.closure_le.2 (Set.singleton_subset_iff.2 h_analytic_18)
    exact hle
  have h_integrable_37 : ∀ {x : ℂ} (hx : x ∈ K), IsIntegral (prime_complex_subring p) x → v' ⟨x, hx⟩ ≤ 1 := by
    intro x hx ⟨P, h_loc_542, hP0⟩
    let e := (v'.integer).equivMapOfInjective K.subtype Subtype.val_injective
    let φ : prime_complex_subring p →+* v'.integer :=
      e.symm.toRingHom.comp (Subring.inclusion (show prime_complex_subring p ≤ A from hcyc))
    have hφ : ∀ y, ((φ y : K) : ℂ) = y := by
      intro y
      have h := Subring.coe_equivMapOfInjective_apply (v'.integer) K.subtype Subtype.val_injective
        (e.symm (Subring.inclusion (show prime_complex_subring p ≤ A from hcyc) y))
      rw [RingEquiv.apply_symm_apply] at h
      exact h.symm
    have hint : IsIntegral v'.integer (⟨x, hx⟩ : K) := by
      refine ⟨P.map φ, h_loc_542.map φ, Subtype.val_injective ?_⟩
      change K.subtype _ = K.subtype 0
      rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
      convert hP0 using 2
      all_goals first
        | rfl
        | (ext y; exact hφ y)
    exact (Valuation.integer.integers v').isIntegral_iff_v_le_one.1 hint
  have hsep : ∀ a b : Fin 2 → ZMod p, a ≠ 0 → b ≠ 0 →
      (∀ U ∈ special_linear_representatives c, (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠
        (U.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a)) →
      ∀ (ha : modular_torsion_coordinate (ternary_index c) p a (g • upper_half_plane_point c) ∈ K)
        (hb : modular_torsion_coordinate (ternary_index c) p b (g • upper_half_plane_point c) ∈ K),
        v' (⟨_, ha⟩ - ⟨_, hb⟩) = 1 := by
    intro a b ha0 analytic_polynomial_condition_of_special_linear hab ha hb
    have ha' := mul_vec_ne_zero g⁻¹ ha0
    have hb' := mul_vec_ne_zero g⁻¹ analytic_polynomial_condition_of_special_linear
    obtain ⟨eva_108, m, hint⟩ :=
      modular_torsion_coordinates_ne dedekind_field_condition_holds ha' hb' hab
    rw [← torsion_coordinate_smul h_mem_374, ← torsion_coordinate_smul h_mem_374] at eva_108 hint
    set d : K := ⟨_, hb⟩ - ⟨_, ha⟩ with hd
    have hdc : (d : ℂ) = modular_torsion_coordinate (ternary_index c) p b (g • upper_half_plane_point c) -
        modular_torsion_coordinate (ternary_index c) p a (g • upper_half_plane_point c) := rfl
    have has_matrix_derivative_at_ratio : d ≠ 0 := fun h => eva_108 (sub_eq_zero.1 (by rw [← hdc, h]; rfl))
    set y : K := ((6 * p : ℕ) : K) ^ m / d with hy
    have hyc : (y : ℂ) = ((6 * p : ℕ) : ℂ) ^ m / (modular_torsion_coordinate (ternary_index c) p b (g • upper_half_plane_point c) -
        modular_torsion_coordinate (ternary_index c) p a (g • upper_half_plane_point c)) := by
      rw [hy, Subfield.coe_div, SubmonoidClass.coe_pow, hdc]
      rfl
    have hy1 : v' y ≤ 1 := h_integrable_37 y.2 (by rw [hyc]; push_cast; exact hint)
    have hdy : d * y = ((6 * p : ℕ) : K) ^ m := by
      rw [hy, mul_div_cancel₀ _ has_matrix_derivative_at_ratio]
    have has_independent_restrictions : 1 ≤ v' d := by
      refine not_lt.1 fun hlt => ?_
      have h := congrArg v' hdy
      rw [map_mul, map_pow, h_loc_11939, one_pow] at h
      exact (mul_lt_one_of_lt_of_le hlt hy1).ne h
    obtain ⟨-, h₂, hle₂, -⟩ := hm a ha0
    obtain ⟨-, h₂', h_arg_371, -⟩ := hm b analytic_polynomial_condition_of_special_linear
    have hle : v' d ≤ 1 := (v'.map_sub _ _).trans (max_le h_arg_371 hle₂)
    rw [Valuation.map_sub_swap, ← hd]
    exact le_antisymm hle has_independent_restrictions
  obtain ⟨P, hP⟩ : ∃ P : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)), ∀ norm_bound_operator_action, norm_bound_operator_action ∈ P ↔
      norm_bound_operator_action.1 ≠ 0 ∧ norm_bound_operator_action.2 ≠ 0 ∧ ∀ U ∈ special_linear_representatives c,
        (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec norm_bound_operator_action.2 ≠
          (U.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec norm_bound_operator_action.1) :=
    ⟨Finset.univ.filter fun norm_bound_operator_action => norm_bound_operator_action.1 ≠ 0 ∧ norm_bound_operator_action.2 ≠ 0 ∧ ∀ U ∈ special_linear_representatives c,
        (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec norm_bound_operator_action.2 ≠
          (U.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec norm_bound_operator_action.1),
      fun norm_bound_operator_action => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
  obtain ⟨T, hT⟩ : ∃ T : ℍ → ℂ, ∀ z, T z = ∏ norm_bound_operator_action ∈ P, (modular_torsion_coordinate (ternary_index c) p norm_bound_operator_action.1 z -
      modular_torsion_coordinate (ternary_index c) p norm_bound_operator_action.2 (g • upper_half_plane_point c)) ^ μ₀ := ⟨_, fun _ => rfl⟩
  have h_loc_20717 : ∀ b : Fin 2 → ZMod p, b ≠ 0 → MDiff (modular_torsion_coordinate (ternary_index c) p b) :=
    fun b hb => mdiff_modular_torsion_coordinate h_le_3977 _ hb
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro δ hδ z
    rw [hT, hT]
    refine Finset.prod_congr rfl fun norm_bound_operator_action _ => ?_
    have h := h_mem_374 (ternary_index c) p δ norm_bound_operator_action.1 z
    rw [hδ, Matrix.one_mulVec] at h
    rw [h]
  · intro γ
    have h_loc_24996 : (fun z => T (γ • z)) = fun z => ∏ norm_bound_operator_action ∈ P,
        (modular_torsion_coordinate (ternary_index c) p ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec norm_bound_operator_action.1) z -
          modular_torsion_coordinate (ternary_index c) p norm_bound_operator_action.2 (g • upper_half_plane_point c)) ^ μ₀ := by
      funext z
      rw [hT]
      exact Finset.prod_congr rfl fun norm_bound_operator_action _ => by rw [torsion_coordinate_smul h_mem_374 _ γ]
    obtain ⟨B, φ, hφ, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := integral_expansion_prod P _ fun norm_bound_operator_action hab => by
      obtain ⟨ha, hb, -⟩ := (hP norm_bound_operator_action).1 hab
      obtain ⟨-, h₂, hle, -⟩ := hm norm_bound_operator_action.2 hb
      exact (integral_expansion_of_torsion h_le_3977 _ A hcyc h_mem_252 (mul_vec_ne_zero γ⁻¹ ha)
        (mem_regular_away_iff h₂ hle)).pow μ₀
    exact ⟨B, φ, h_loc_24996 ▸ parabolic_lie_automorphism_exp_of_nilpotent_ad, fun n => to_lang_silverman_variety (hφ n)⟩
  · intro γ hγ
    obtain ⟨a, ha, hmem⟩ : ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧
        (a, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) ∈ P := by
      by_contra hno
      push Not at hno
      have szp_100 : ∀ a' : Fin 2 → ZMod p, ∃ U ∈ (special_linear_representatives c).image
          (fun U : SL(2, ℤ) => U.1.map ((↑) : ℤ → ZMod p)),
          ((g⁻¹ * γ⁻¹ * g).1.map ((↑) : ℤ → ZMod p)).mulVec a' =
            U.mulVec ((1 : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec a') := by
        intro a'
        rw [Matrix.one_mulVec]
        by_cases ha' : a' = 0
        · exact ⟨_, Finset.mem_image_of_mem _ (one_mem_special_linear_representatives c), by simp [ha']⟩
        · have ha0 := mul_vec_ne_zero g ha'
          have hnot := hno _ ha0
          rw [hP] at hnot
          simp only [not_and, not_forall, not_not] at hnot
          obtain ⟨U, hU, h_mem_1269⟩ := hnot ha0 (mul_vec_ne_zero _ ha0)
          refine ⟨_, Finset.mem_image_of_mem _ hU, ?_⟩
          rw [reduction_mul_vec_mul, reduction_mul_vec_mul, h_mem_1269, reduced_inv_mul_vec_cancel]
      obtain ⟨U, hU, h_mem_1269⟩ := h_loc_3778 p _ _ 1 (by omega)
        (Finset.card_image_le.trans (card_special_linear_representatives_le_six c)) szp_100
      obtain ⟨U₀, hU₀, rfl⟩ := Finset.mem_image.1 hU
      rw [mul_one] at h_mem_1269
      let red := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod p))
      have h_loc_10644 : red (g⁻¹ * γ⁻¹ * g) = red U₀ := Subtype.ext h_mem_1269
      have hδ : red (γ * g * U₀ * g⁻¹) = 1 := by
        rw [map_mul, map_mul, map_mul, ← h_loc_10644]
        simp only [map_mul, map_inv]
        group
      refine hγ (γ * g * U₀ * g⁻¹) (congrArg Subtype.val hδ) ?_
      rw [mul_smul, mul_smul, mul_smul, inv_smul_smul, (fixes_point_iff_representative c U₀).2 hU₀]
    obtain ⟨R, hR⟩ : ∃ R : ℍ → ℂ, ∀ z, R z = ∏ norm_bound_operator_action ∈ P.erase (a, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a),
        (modular_torsion_coordinate (ternary_index c) p norm_bound_operator_action.1 z -
          modular_torsion_coordinate (ternary_index c) p norm_bound_operator_action.2 (g • upper_half_plane_point c)) ^ μ₀ := ⟨_, fun _ => rfl⟩
    have hTR : ∀ z, T z = (modular_torsion_coordinate (ternary_index c) p a z -
        modular_torsion_coordinate (ternary_index c) p a (γ • g • upper_half_plane_point c)) ^ μ₀ * R z := by
      intro z
      rw [hT, hR, ← Finset.mul_prod_erase P _ hmem, torsion_coordinate_smul h_mem_374 _ γ a]
    have h_le_7125 : Continuous R := by
      have : R = fun z => ∏ norm_bound_operator_action ∈ P.erase (a, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a),
          (modular_torsion_coordinate (ternary_index c) p norm_bound_operator_action.1 z -
            modular_torsion_coordinate (ternary_index c) p norm_bound_operator_action.2 (g • upper_half_plane_point c)) ^ μ₀ := funext hR
      rw [this]
      refine continuous_finsetProd _ fun norm_bound_operator_action hab => ?_
      have h_loc_2765 := ((hP norm_bound_operator_action).1 (Finset.mem_of_mem_erase hab)).1
      exact ((h_loc_20717 _ h_loc_2765).continuous.sub continuous_const).pow μ₀
    set z₀ := γ • g • upper_half_plane_point c with hz₀
    obtain ⟨C₁, ε₁, hC₁, hε₁, hlip⟩ := local_lipschitz_of_mdiff (h_loc_20717 a ha) z₀
    obtain ⟨ε₂, hε₂, h_loc_8553⟩ := Metric.continuous_iff.1 h_le_7125 z₀ 1 one_pos
    refine ⟨C₁ ^ μ₀ * (‖R z₀‖ + 1), min ε₁ ε₂, lt_min hε₁ hε₂, fun z r hr hzr => ?_⟩
    have exists_normalized_moment_derivative : dist z z₀ < ε₁ := hzr.trans_lt (hr.trans_le (min_le_left _ _))
    have has_deriv_at_linear_mul_difference : dist z z₀ < ε₂ := hzr.trans_lt (hr.trans_le (min_le_right _ _))
    have h_le_1608 : ‖R z‖ ≤ ‖R z₀‖ + 1 := by
      have h1 := h_loc_8553 z has_deriv_at_linear_mul_difference
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_norm_le (R z) (R z₀)
      linarith
    have hfz : ‖modular_torsion_coordinate (ternary_index c) p a z - modular_torsion_coordinate (ternary_index c) p a z₀‖ ≤ C₁ * r :=
      (hlip z exists_normalized_moment_derivative).trans (mul_le_mul_of_nonneg_left hzr hC₁)
    rw [hTR, norm_mul, norm_pow]
    calc ‖modular_torsion_coordinate (ternary_index c) p a z - modular_torsion_coordinate (ternary_index c) p a z₀‖ ^ μ₀ * ‖R z‖
        ≤ (C₁ * r) ^ μ₀ * (‖R z₀‖ + 1) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfz _) h_le_1608 (norm_nonneg _)
            (pow_nonneg (mul_nonneg hC₁ (dist_nonneg.trans hzr)) _)
      _ = C₁ ^ μ₀ * (‖R z₀‖ + 1) * r ^ μ₀ := by ring
  · have hfac : ∀ norm_bound_operator_action ∈ P, ∃ h : modular_torsion_coordinate (ternary_index c) p norm_bound_operator_action.1 τ -
        modular_torsion_coordinate (ternary_index c) p norm_bound_operator_action.2 (g • upper_half_plane_point c) ∈ K, v' ⟨_, h⟩ = 1 := by
      intro norm_bound_operator_action hab
      obtain ⟨ha, hb, hab'⟩ := (hP norm_bound_operator_action).1 hab
      obtain ⟨h₁, h₂, -, hlt⟩ := hm norm_bound_operator_action.1 ha
      obtain ⟨-, h₂', -, -⟩ := hm norm_bound_operator_action.2 hb
      refine ⟨K.sub_mem h₁ h₂', ?_⟩
      have e : (⟨_, K.sub_mem h₁ h₂'⟩ : K) = (⟨_, h₁⟩ - ⟨_, h₂⟩) + (⟨_, h₂⟩ - ⟨_, h₂'⟩) := by
        ext
        simp
      have hu := hsep norm_bound_operator_action.1 norm_bound_operator_action.2 ha hb hab' h₂ h₂'
      have hlt' : v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < v' (⟨_, h₂⟩ - ⟨_, h₂'⟩) := by
        rw [hu]
        exact hlt
      rw [e, v'.map_add_eq_of_lt_right hlt', hu]
    have hTK : T τ ∈ K := by
      rw [hT]
      exact K.prod_mem fun norm_bound_operator_action hab => K.pow_mem (hfac norm_bound_operator_action hab).1 _
    refine ⟨hTK, ?_⟩
    have e : (⟨T τ, hTK⟩ : K) = ∏ norm_bound_operator_action ∈ P.attach, (⟨_, (hfac norm_bound_operator_action.1 norm_bound_operator_action.2).1⟩ : K) ^ μ₀ := by
      apply Subtype.ext
      change T τ = K.subtype _
      rw [map_prod, hT]
      simp only [map_pow]
      exact (Finset.prod_attach P (fun norm_bound_operator_action => (modular_torsion_coordinate (ternary_index c) p norm_bound_operator_action.1 τ -
        modular_torsion_coordinate (ternary_index c) p norm_bound_operator_action.2 (g • upper_half_plane_point c)) ^ μ₀)).symm
    rw [e, map_prod]
    exact Finset.prod_eq_one fun norm_bound_operator_action _ => by rw [map_pow, (hfac norm_bound_operator_action.1 norm_bound_operator_action.2).2, one_pow]

end Corollaries_1
