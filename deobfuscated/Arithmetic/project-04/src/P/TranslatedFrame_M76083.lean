import P.MeasureBoundOfPrimeDecomposition_M57609
import P.LocalMatrixAlgebraData_M59360

noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102.Pri_101.prime_power_bound_condition (preserves_product_and_polynomial)
open Ari_102.Pri_101.PolynomialElimination_2 (Mat_100 RelationTerm Pol_101 weighted_span_value)
open Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents (weight_of_column_sums weighted_span_value_add weighted_span_value_single)

section Degrees
variable {p : ℕ} {ι : Type} [Fintype ι] {dep : ι → ℕ}

private theorem relation_weight_add (ω : ι → ℝ) (t s : RelationTerm dep → ℕ) :
    relation_term_multiplicity_weight p ω (t + s) = relation_term_multiplicity_weight p ω t + relation_term_multiplicity_weight p ω s := by
  simp only [relation_term_multiplicity_weight, relation_multiplicity_div_pow, Pi.add_apply, Nat.cast_add, add_div, mul_add,
    Finset.sum_add_distrib]

private theorem relation_weight_eq_span_value (ω : ι → ℝ) (s : Mat_100 dep) :
    relation_term_multiplicity_weight p ω s = weighted_span_value p ω s := by
  rw [weighted_span_value, weight_of_column_sums]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [relation_multiplicity_div_pow]
  ring

variable (p) in
private def relation_term_compatibility (a : Mat_100 dep) (t u : RelationTerm dep → ℕ) : Prop :=
  (∀ ω : ι → ℝ, relation_term_multiplicity_weight p ω u = relation_term_multiplicity_weight p ω t + weighted_span_value p ω a) ∧
    ∑ β, t β + ∑ β, a β ≤ ∑ β, u β

private theorem exponent_condition_add {a b : Mat_100 dep} {t e u : RelationTerm dep → ℕ} (hb : relation_term_compatibility p b t e)
    (ha : relation_term_compatibility p a e u) : relation_term_compatibility p (a + b) t u := by
  refine ⟨fun ω => ?_, ?_⟩
  · rw [ha.1, hb.1, weighted_span_value_add]
    ring
  · have hsum : ∑ β, (a + b) β = ∑ β, a β + ∑ β, b β := by
      simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    have := hb.2
    have := ha.2
    omega

private theorem relation_term_add_span (t : RelationTerm dep → ℕ) (s : Mat_100 dep) : relation_term_compatibility p s t (t + s) := by
  refine ⟨fun ω => by rw [relation_weight_add, relation_weight_eq_span_value], ?_⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib, le_refl]

end Degrees

private theorem weighted_span_value_eq_single {p : ℕ} {ι : Type} {dep : ι → ℕ} {β : RelationTerm dep} {s : Mat_100 dep}
    (hs : (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ weighted_span_value p 1 s = 1 / (p : ℝ) ^ β.1.2)
    (ω : ι → ℝ) : weighted_span_value p ω s = weighted_span_value p ω (Finsupp.single β 1) := by
  have key : weighted_span_value p ω s = ω β.1.1 * weighted_span_value p 1 s := by
    rw [weighted_span_value, weighted_span_value, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun β' hβ' => ?_
    rw [(hs.1 β' hβ').1, Pi.one_apply, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [key, hs.2, weighted_span_value_single]
  ring

namespace PolynomialMonodromyData
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (Z : PolynomialMonodromyData p dep)

private def TranslatedFrame (R : (RelationTerm dep → ℕ) → (RelationTerm dep → ℕ) → Prop) (f : Z.N.toint_102.admissible_endomorphisms) : Prop :=
  ∀ t u, Z.G.π u * f * Z.G.π t ≠ 0 → R t u

private theorem sum_projections_apply : ∑ u ∈ Z.G.π.support, Z.G.π u = 1 := Z.G.total

private theorem double_support_expansion (f : Z.N.toint_102.admissible_endomorphisms) :
    f = ∑ u ∈ Z.G.π.support, ∑ t ∈ Z.G.π.support, Z.G.π u * f * Z.G.π t := by
  calc f = (∑ u ∈ Z.G.π.support, Z.G.π u) * f * ∑ t ∈ Z.G.π.support, Z.G.π t := by
        rw [Z.sum_projections_apply, one_mul, mul_one]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _

private theorem mul_eq_sum_over_support (f g : Z.N.toint_102.admissible_endomorphisms) (t u : RelationTerm dep → ℕ) :
    Z.G.π u * (f * g) * Z.G.π t =
      ∑ e ∈ Z.G.π.support, Z.G.π u * f * Z.G.π e * (Z.G.π e * g * Z.G.π t) := by
  rw [show f * g = f * (∑ e ∈ Z.G.π.support, Z.G.π e) * g by rw [Z.sum_projections_apply, mul_one],
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  conv_lhs => rw [← Z.G.idem e]
  simp only [mul_assoc]

private theorem translated_frame_zero (R : (RelationTerm dep → ℕ) → (RelationTerm dep → ℕ) → Prop) : Z.TranslatedFrame R 0 :=
  fun _ _ h => (h (by rw [mul_zero, zero_mul])).elim

private theorem translated_frame_add {R : (RelationTerm dep → ℕ) → (RelationTerm dep → ℕ) → Prop} {f g : Z.N.toint_102.admissible_endomorphisms}
    (hf : Z.TranslatedFrame R f) (hg : Z.TranslatedFrame R g) : Z.TranslatedFrame R (f + g) := fun t u h => by
  rw [mul_add, add_mul] at h
  by_cases eq_zero_of_rat_mul_integral : Z.G.π u * f * Z.G.π t = 0
  · rw [eq_zero_of_rat_mul_integral, zero_add] at h
    exact hg t u h
  · exact hf t u eq_zero_of_rat_mul_integral

private theorem translated_frame_sum {R : (RelationTerm dep → ℕ) → (RelationTerm dep → ℕ) → Prop} {κ : Type} (s : Finset κ)
    (f : κ → Z.N.toint_102.admissible_endomorphisms) (h : ∀ k ∈ s, Z.TranslatedFrame R (f k)) : Z.TranslatedFrame R (∑ k ∈ s, f k) :=
  Finset.sum_induction f (Z.TranslatedFrame R) (fun _ _ => Z.translated_frame_add) (Z.translated_frame_zero R) h

private theorem translated_frame_smul {R : (RelationTerm dep → ℕ) → (RelationTerm dep → ℕ) → Prop} {f : Z.N.toint_102.admissible_endomorphisms}
    (c : preserves_product_and_polynomial p) (hf : Z.TranslatedFrame R f) : Z.TranslatedFrame R (c • f) := fun t u h =>
  hf t u fun h0 => h (by rw [mul_smul_comm, smul_mul_assoc, h0, smul_zero])

private theorem translated_frame_mul {R R' R'' : (RelationTerm dep → ℕ) → (RelationTerm dep → ℕ) → Prop}
    {f g : Z.N.toint_102.admissible_endomorphisms} (hf : Z.TranslatedFrame R f) (hg : Z.TranslatedFrame R' g)
    (h : ∀ t e u, R' t e → R e u → R'' t u) : Z.TranslatedFrame R'' (f * g) := fun t u eva_108 => by
  rw [Z.mul_eq_sum_over_support] at eva_108
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero eva_108
  exact h t e u (hg t e (right_ne_zero_of_mul he)) (hf e u (left_ne_zero_of_mul he))

private theorem translated_frame_of_intertwining {R : (RelationTerm dep → ℕ) → (RelationTerm dep → ℕ) → Prop}
    {f : Z.N.toint_102.admissible_endomorphisms} (s : RelationTerm dep → ℕ) (hf : ∀ t, f * Z.G.π t = Z.G.π (t + s) * f)
    (hR : ∀ t, R t (t + s)) : Z.TranslatedFrame R f := fun t u eva_108 => by
  by_cases hu : u = t + s
  · exact hu ▸ hR t
  · rw [mul_assoc, hf, ← mul_assoc, Z.G.ske_100 u _ hu, zero_mul] at eva_108
    exact (eva_108 rfl).elim

private theorem translated_frame_mono {R R' : (RelationTerm dep → ℕ) → (RelationTerm dep → ℕ) → Prop} {f : Z.N.toint_102.admissible_endomorphisms}
    (hf : Z.TranslatedFrame R f) (h : ∀ t u, R t u → R' t u) : Z.TranslatedFrame R' f :=
  fun t u eva_108 => h t u (hf t u eva_108)

section h_arg_3012
variable [Fintype ι]

private theorem translated_frame_one : Z.TranslatedFrame (relation_term_compatibility p 0) 1 :=
  Z.translated_frame_of_intertwining 0 (fun t => by rw [add_zero, one_mul, mul_one]) fun t => by
    simpa using relation_term_add_span (p := p) t 0

private theorem translated_frame_var (β : RelationTerm dep) :
    Z.TranslatedFrame (relation_term_compatibility p (Finsupp.single β 1)) (Z.ϱ (MvPolynomial.X β)) := by
  rw [Z.generator]
  refine Z.translated_frame_add (Z.translated_frame_of_intertwining (Pi.single β 1) (Z.mat_109 β) fun t => ?_)
    (Z.translated_frame_sum _ _ fun s hs => Z.translated_frame_of_intertwining s (Z.translation_intertwines β s) fun t => ?_)
  · rw [← Finsupp.single_eq_pi_single]
    exact relation_term_add_span t _
  · have hl := Z.support_condition_1 β s hs
    have eva_108 : s ≠ 0 := by
      rintro rfl
      have h0 := hl.2
      simp only [weighted_span_value, map_zero] at h0
      exact one_div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
        h0.symm
    obtain ⟨β', hβ'⟩ := Finsupp.ne_iff.1 eva_108
    refine ⟨fun ω => ?_, ?_⟩
    · rw [(relation_term_add_span (p := p) t s).1, weighted_span_value_eq_single hl]
    · have h1 : 1 ≤ ∑ γ, s γ :=
        (Nat.one_le_iff_ne_zero.2 hβ').trans
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β'))
      simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Pi.add_apply, Finset.sum_add_distrib]
      omega

private theorem translated_frame_var_pow (β : RelationTerm dep) (k : ℕ) :
    Z.TranslatedFrame (relation_term_compatibility p (Finsupp.single β k)) (Z.ϱ (MvPolynomial.X β) ^ k) := by
  induction k with
  | zero =>
    rw [Finsupp.single_zero, pow_zero]
    exact Z.translated_frame_one
  | succ k ih =>
    rw [pow_succ, Finsupp.single_add]
    exact Z.translated_frame_mul ih (Z.translated_frame_var β) fun _ _ _ hb ha => exponent_condition_add hb ha

private theorem translated_frame_monomial (a : Mat_100 dep) :
    Z.TranslatedFrame (relation_term_compatibility p a) (Z.ϱ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← MvPolynomial.C_apply, map_one, map_one]
    exact Z.translated_frame_one
  | add a b ha hb =>
    rw [← mul_one (1 : preserves_product_and_polynomial p), ← MvPolynomial.monomial_mul_monomial, map_mul]
    exact Z.translated_frame_mul ha hb fun _ _ _ hb' ha' => exponent_condition_add hb' ha'
  | single β k =>
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
    exact Z.translated_frame_var_pow β k

end h_arg_3012

private theorem nilpotent_of_constant_coeff_zero [Finite ι] (ψ : Pol_101 (preserves_product_and_polynomial p) dep)
    (hψ : MvPolynomial.constantCoeff ψ = 0) : IsNilpotent (Z.ϱ ψ) := by
  have := Fintype.ofFinite ι
  have h_measurable_40 : Z.TranslatedFrame (fun t u => ∑ β, t β + 1 ≤ ∑ β, u β) (Z.ϱ ψ) := by
    rw [MvPolynomial.as_sum ψ, map_sum]
    refine Z.translated_frame_sum _ _ fun a ha => ?_
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact MvPolynomial.mem_support_iff.1 ha (by rwa [← MvPolynomial.constantCoeff_eq])
    obtain ⟨β, hβ⟩ := Finsupp.ne_iff.1 ha0
    have h1 : 1 ≤ ∑ γ, a γ :=
      (Nat.one_le_iff_ne_zero.2 hβ).trans
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β))
    rw [show MvPolynomial.monomial a (ψ.coeff a) = ψ.coeff a • MvPolynomial.monomial a 1 by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    exact Z.translated_frame_smul _ (Z.translated_frame_mono (Z.translated_frame_monomial a) fun t u h => by have := h.2; omega)
  have ten_101 : ∀ m : ℕ, Z.TranslatedFrame (fun t u => ∑ β, t β + m ≤ ∑ β, u β) (Z.ϱ ψ ^ m) := fun m => by
    induction m with
    | zero =>
      exact Z.translated_frame_of_intertwining 0 (fun t => by rw [add_zero, pow_zero, one_mul, mul_one])
        fun t => by simp
    | succ m ih =>
      rw [pow_succ]
      exact Z.translated_frame_mul ih h_measurable_40 fun _ _ _ h h' => by omega
  set top := Z.G.π.support.sup fun u => ∑ β, u β
  refine ⟨top + 1, ?_⟩
  rw [Z.double_support_expansion (Z.ϱ ψ ^ (top + 1))]
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun t _ => ?_
  by_contra eva_108
  have hle : ∑ β, u β ≤ top := Finset.le_sup (f := fun u => ∑ β, u β) hu
  have := ten_101 (top + 1) t u eva_108
  omega

end PolynomialMonodromyData

theorem analytic_shift_estimate : analytic_measure_condition_3 := by
  intro p _ ι _ _ dep Z
  refine ⟨fun a t u h ω => (Z.translated_frame_monomial a t u h).1 ω, fun φ hφ => ?_⟩
  have hψ : MvPolynomial.constantCoeff (φ - 1) = 0 := by rw [map_sub, hφ, map_one, sub_self]
  have h := (Z.nilpotent_of_constant_coeff_zero (φ - 1) hψ).isUnit_one_add
  rwa [map_sub, map_one, add_sub_cancel] at h

end w_arith.PrimeSumEstimates
