import P.Algebraic_M91589

noncomputable section

open Set Topology

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma exists_common_denominator_of_log_height (A R : Subalgebra k K) [IsFractionRing A K] (hR : R.FG) :
    ∃ b : A, b ≠ 0 ∧ ∀ r ∈ R, ∃ m : ℕ, (b : K) ^ m * r ∈ A := by
  obtain ⟨s, hs⟩ := hR
  obtain ⟨⟨b, hb⟩, hbs⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A) s
  refine ⟨b, nonZeroDivisors.ne_zero hb, ?_⟩
  let S : Subalgebra k K :=
    { carrier := {r | ∃ m : ℕ, (b : K) ^ m * r ∈ A}
      mul_mem' := by
        rintro x y ⟨m, hm⟩ ⟨l, hl⟩
        exact ⟨m + l, by convert A.mul_mem hm hl using 1; ring⟩
      add_mem' := by
        rintro x y ⟨m, hm⟩ ⟨l, hl⟩
        refine ⟨m + l, ?_⟩
        convert A.add_mem (A.mul_mem (A.pow_mem b.2 l) hm) (A.mul_mem (A.pow_mem b.2 m) hl) using 1
        ring
      algebraMap_mem' := fun c => ⟨0, by simp [A.algebraMap_mem c]⟩ }
  have hRS : R ≤ S := by
    rw [← hs, Algebra.adjoin_le_iff]
    intro r hr
    obtain ⟨a, ha⟩ := hbs r hr
    refine ⟨1, ?_⟩
    have hba : (b : K) * r = a := by rw [Algebra.smul_def] at ha; exact ha.symm
    rw [pow_one, hba]
    exact a.2
  exact fun r hr => hRS hr

private lemma exists_polynomial_denominator_3 (A : Subalgebra k K) {n : ℕ} (z : Fin n → K)
    (h_analytic_18 : ∀ i, z i ∈ A) (hz : IsTranscendenceBasis k z) (b : K) (analytic_polynomial_condition_of_special_linear : b ≠ 0) (h_loc_5200 : b ∈ A) :
    ∃ c : MvPolynomial (Fin n) k, c ≠ 0 ∧ ∃ t ∈ A, MvPolynomial.aeval z c = b * t := by
  have := hz.isAlgebraic
  obtain ⟨p, hp0, hpb⟩ := Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k (range z)) b
  obtain ⟨q, hpq, hqX⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  have hqb : Polynomial.aeval b q = 0 := by
    rw [hpq, map_mul, map_pow] at hpb
    simpa [analytic_polynomial_condition_of_special_linear] using hpb
  have tan_101 : q.coeff 0 ≠ 0 := by
    rwa [map_zero, sub_zero, Polynomial.X_dvd_iff] at hqX
  have hSA : Algebra.adjoin k (range z) ≤ A := Algebra.adjoin_le (range_subset_iff.2 h_analytic_18)
  have hmem : ((q.coeff 0 : Algebra.adjoin k (range z)) : K) ∈ (MvPolynomial.aeval (R := k) z).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact (q.coeff 0).2
  obtain ⟨c, hc⟩ := hmem
  have htA : Polynomial.aeval b q.divX ∈ A := by
    rw [Polynomial.aeval_eq_sum_range]
    refine Subalgebra.sum_mem A fun i _ => ?_
    rw [Algebra.smul_def]
    exact A.mul_mem (hSA (q.divX.coeff i).2) (A.pow_mem h_loc_5200 i)
  refine ⟨c, ?_, -Polynomial.aeval b q.divX, A.neg_mem htA, ?_⟩
  · rintro rfl
    apply tan_101
    have h0 : ((q.coeff 0 : Algebra.adjoin k (range z)) : K) = 0 := by simpa using hc.symm
    exact_mod_cast h0
  · have h := congrArg (Polynomial.aeval b) (Polynomial.divX_mul_X_add q)
    rw [hqb, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h
    change Polynomial.aeval b q.divX * b + ((q.coeff 0 : Algebra.adjoin k (range z)) : K) = 0 at h
    rw [show MvPolynomial.aeval z c = _ from hc]
    linear_combination h

variable [Algebra k ℂ]

private lemma val_eq_hom {R : Subalgebra k K} (φ : TorusCoordinateRealization R) (x : R) :
    φ.val (x : K) = (show R →ₐ[k] ℂ from φ) x := by
  simp [TorusCoordinateRealization.val]

private lemma val_eq_hom_of_mem {R : Subalgebra k K} (φ : TorusCoordinateRealization R) {s : K} (hs : s ∈ R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ :=
  val_eq_hom φ ⟨s, hs⟩

section Extension

variable (A : Subalgebra k K) (b : A)

open Classical in
private def complex_extension_eval (φ : A →ₐ[k] ℂ) (r : K) : ℂ :=
  if h : ∃ p : A × ℕ, (b : K) ^ p.2 * r = p.1 then φ h.choose.1 / φ b ^ h.choose.2 else 0

private lemma localized_eval_eq_div (φ : A →ₐ[k] ℂ) (hb : φ b ≠ 0) {r : K} (x : A) (m : ℕ)
    (hx : (b : K) ^ m * r = x) : complex_extension_eval A b φ r = φ x / φ b ^ m := by
  have h : ∃ p : A × ℕ, (b : K) ^ p.2 * r = p.1 := ⟨(x, m), hx⟩
  rw [complex_extension_eval, dite_eq_left h]
  have hm := h.choose_spec
  have e : b ^ m * h.choose.1 = b ^ h.choose.2 * x :=
    Subtype.ext (by push_cast; rw [← hm, ← hx]; ring)
  have e' := congrArg φ e
  simp only [map_mul, map_pow] at e'
  rw [div_eq_div_iff (pow_ne_zero _ hb) (pow_ne_zero _ hb)]
  linear_combination e'

variable (R : Subalgebra k K) (hden : ∀ r ∈ R, ∃ m : ℕ, (b : K) ^ m * r ∈ A)

private def transport_additive_lift (φ : A →ₐ[k] ℂ) (hb : φ b ≠ 0) : R →ₐ[k] ℂ where
  toFun r := complex_extension_eval A b φ r
  map_one' := by
    rw [localized_eval_eq_div A b φ hb 1 0 (by simp)]
    simp
  map_mul' r s := by
    obtain ⟨m, hm⟩ := hden r r.2
    obtain ⟨l, hl⟩ := hden s s.2
    have hx : (b : K) ^ (m + l) * (r * s : R) = ((⟨_, hm⟩ * ⟨_, hl⟩ : A) : K) := by
      push_cast; ring
    rw [localized_eval_eq_div A b φ hb ⟨_, hm⟩ m rfl, localized_eval_eq_div A b φ hb ⟨_, hl⟩ l rfl,
      localized_eval_eq_div A b φ hb _ (m + l) hx]
    have := pow_ne_zero m hb
    have := pow_ne_zero l hb
    rw [map_mul, pow_add]
    field_simp
  map_zero' := by
    rw [localized_eval_eq_div A b φ hb 0 0 (by simp)]
    simp
  map_add' r s := by
    obtain ⟨m, hm⟩ := hden r r.2
    obtain ⟨l, hl⟩ := hden s s.2
    have hx : (b : K) ^ (m + l) * (r + s : R) = ((b ^ l * ⟨_, hm⟩ + b ^ m * ⟨_, hl⟩ : A) : K) := by
      push_cast; ring
    rw [localized_eval_eq_div A b φ hb ⟨_, hm⟩ m rfl, localized_eval_eq_div A b φ hb ⟨_, hl⟩ l rfl,
      localized_eval_eq_div A b φ hb _ (m + l) hx]
    have := pow_ne_zero m hb
    have := pow_ne_zero l hb
    simp only [map_add, map_mul, map_pow, pow_add]
    field_simp
  commutes' c := by
    rw [localized_eval_eq_div A b φ hb (algebraMap k A c) 0 (by simp)]
    simp

private lemma extension_apply_of_mem (h_le_1577 : A ≤ R) (φ : A →ₐ[k] ℂ) (hb : φ b ≠ 0) (x : A) :
    transport_additive_lift A b R hden φ hb ⟨x, h_le_1577 x.2⟩ = φ x := by
  change complex_extension_eval A b φ x = φ x
  rw [localized_eval_eq_div A b φ hb x 0 (by simp)]
  simp

private lemma extension_unique_1 (h_le_1577 : A ≤ R) (φ : A →ₐ[k] ℂ) (hb : φ b ≠ 0) (ψ : R →ₐ[k] ℂ)
    (hψ : ∀ x : A, ψ ⟨x, h_le_1577 x.2⟩ = φ x) : ψ = transport_additive_lift A b R hden φ hb := by
  ext r
  obtain ⟨m, hm⟩ := hden r r.2
  change ψ r = complex_extension_eval A b φ r
  rw [localized_eval_eq_div A b φ hb ⟨_, hm⟩ m rfl, eq_div_iff (pow_ne_zero _ hb)]
  have e : (⟨_, h_le_1577 hm⟩ : R) = ⟨b, h_le_1577 b.2⟩ ^ m * r := Subtype.ext (by simp)
  rw [← hψ ⟨_, hm⟩, ← hψ b, ← map_pow, mul_comm, ← map_mul]
  exact congrArg ψ e.symm

end Extension

theorem torus_realization_eq_iff_values_agree : valuation_restriction_condition_75 := by
  intro k K _ _ _ _ n A R _ _ z h_le_1577 hR h_analytic_18 hz
  classical
  obtain ⟨b, analytic_polynomial_condition_of_special_linear, hden⟩ := exists_common_denominator_of_log_height A R hR
  obtain ⟨c, hc0, t, htA, hct⟩ :=
    exists_polynomial_denominator_3 A z h_analytic_18 hz b (by exact_mod_cast analytic_polynomial_condition_of_special_linear) b.2
  set H := MvPolynomial.map (algebraMap k ℂ) c
  let hom : TorusCoordinateRealization A → (A →ₐ[k] ℂ) := fun φ => φ
  have h_loc_24104 : ∀ φ : TorusCoordinateRealization A, MvPolynomial.eval (φ.exi_110 z) H ≠ 0 → hom φ b ≠ 0 := by
    intro φ hφ hb
    apply hφ
    let z' : Fin n → A := fun i => ⟨z i, h_analytic_18 i⟩
    have e : MvPolynomial.aeval z' c = b * ⟨t, htA⟩ := Subtype.ext (by
      rw [Subalgebra.coe_mul, ← hct]
      exact congrArg (· c) (MvPolynomial.comp_aeval (R := k) z' A.val))
    have e' := congrArg (hom φ) e
    rw [map_mul, hb, zero_mul, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, MvPolynomial.aeval_def,
      ← MvPolynomial.eval_map] at e'
    have weierstrass_root_parameters : φ.exi_110 z = fun i => hom φ (z' i) := funext fun i => val_eq_hom φ (z' i)
    rw [weierstrass_root_parameters]
    exact e'
  let e : TorusCoordinateRealization A → TorusCoordinateRealization R := fun φ =>
    if h : hom φ b ≠ 0 then transport_additive_lift A b R hden (hom φ) h else Classical.arbitrary _
  have he : ∀ φ (h : hom φ b ≠ 0), e φ = transport_additive_lift A b R hden (hom φ) h := fun φ h => dite_eq_left h
  refine ⟨H, e, fun h0 => hc0 (MvPolynomial.map_injective _ (algebraMap k ℂ).injective
    (by rw [map_zero]; exact h0)), ?_, ?_⟩
  · have hind : IsInducing (fun (ψ : TorusCoordinateRealization R) (s : K) => ψ.val s) := ⟨rfl⟩
    have com_102 : ∀ y : K, Continuous fun φ : TorusCoordinateRealization A => φ.val y := fun y =>
      (continuous_apply y).comp (⟨rfl⟩ : IsInducing (fun (φ : TorusCoordinateRealization A) (s : K) => φ.val s)).continuous
    rw [hind.continuousOn_iff, continuousOn_pi]
    intro s
    by_cases hs : s ∈ R
    · obtain ⟨m, hm⟩ := hden s hs
      refine ((com_102 ((b : K) ^ m * s)).continuousOn.div ((com_102 (b : K)).pow m).continuousOn fun φ hφ =>
        pow_ne_zero m (by show φ.val (b : K) ≠ 0; rw [val_eq_hom]; exact h_loc_24104 φ hφ)).congr fun φ hφ => ?_
      change (e φ).val s = φ.val ((b : K) ^ m * s) / φ.val (b : K) ^ m
      rw [val_eq_hom_of_mem _ hs, he φ (h_loc_24104 φ hφ), val_eq_hom_of_mem φ hm, val_eq_hom]
      exact localized_eval_eq_div A b (hom φ) (h_loc_24104 φ hφ) ⟨_, hm⟩ m rfl
    · exact continuousOn_const.congr fun φ _ => by
        change (e φ).val s = 0
        simp [TorusCoordinateRealization.val, hs]
  · intro φ hφ ψ
    rw [he φ (h_loc_24104 φ hφ)]
    constructor
    · rintro rfl s hs
      exact (val_eq_hom_of_mem _ (h_le_1577 hs)).trans
        ((extension_apply_of_mem A b R hden h_le_1577 (hom φ) _ ⟨s, hs⟩).trans (val_eq_hom_of_mem φ hs).symm)
    · intro h
      refine extension_unique_1 A b R hden h_le_1577 (hom φ) _ ψ fun x => ?_
      have := h x x.2
      rwa [val_eq_hom_of_mem ψ (h_le_1577 x.2), val_eq_hom φ x] at this

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
