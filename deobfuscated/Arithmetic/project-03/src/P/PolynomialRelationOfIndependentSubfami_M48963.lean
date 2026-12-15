module
public import P.GradedCoefficientSystem_M36717

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.power_nonresonance
open Polynomial
open scoped NNReal

namespace closure_powers_and_projectors_eq_top

variable {F : Type} [Field F] {v : Valuation F ℝ≥0}

private lemma prime_local_projector_eq_zero_iff {x : F} (hx : v x ≤ 1) : prime_local_projector v x hx = 0 ↔ v x < 1 := by
  unfold prime_local_projector
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private lemma local_projector_mul {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (hxy : v (x * y) ≤ 1) :
    prime_local_projector v (x * y) hxy = prime_local_projector v x hx * prime_local_projector v y hy :=
  map_mul (IsLocalRing.residue v.valuationSubring) ⟨x, hx⟩ ⟨y, hy⟩

private lemma prime_local_projector_eq {x y : F} (e : x = y) (hx : v x ≤ 1) (hy : v y ≤ 1) :
    prime_local_projector v x hx = prime_local_projector v y hy := by
  subst e; rfl

private def lie_word_functional_of_index_bounds (v : Valuation F ℝ≥0) (K : Subfield (GradedCoefficientSystem v)) : Subring F :=
  (K.toSubring.comap (IsLocalRing.residue v.valuationSubring)).map v.valuationSubring.subtype

private lemma mem_iff_projector_mem {K : Subfield (GradedCoefficientSystem v)} {x : F} (hx : v x ≤ 1) :
    x ∈ lie_word_functional_of_index_bounds v K ↔ prime_local_projector v x hx ∈ K := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro h
    exact ⟨⟨x, hx⟩, h, rfl⟩

variable [Algebra base_field F]

private lemma algebra_map_mem_of_abs_le_one (h_le_822 : weighted_extension_compatibility) {s : AbsoluteValueExtensionPoint} (mat_106 : LocallyScaledValuation s v) (K : Subfield (GradedCoefficientSystem v))
    (hK : ∀ y : GradedCoefficientSystem v, y ^ s.p ∈ K) (c : base_field) (hc : s.v c ≤ 1) : algebraMap base_field F c ∈ lie_word_functional_of_index_bounds v K := by
  have hc' : v (algebraMap base_field F c) ≤ 1 := by rw [mat_106.const]; exact hc
  rw [mem_iff_projector_mem hc']
  obtain ⟨n, hn, hlt⟩ := (h_le_822 s).2.1 c hc
  have h0 : IsLocalRing.residue v.valuationSubring
      ((⟨algebraMap base_field F c, hc'⟩ : v.valuationSubring) ^ s.p ^ n - ⟨algebraMap base_field F c, hc'⟩) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    have e1 : (((⟨algebraMap base_field F c, hc'⟩ : v.valuationSubring) ^ s.p ^ n - ⟨algebraMap base_field F c, hc'⟩ :
        v.valuationSubring) : F) = algebraMap base_field F (c ^ s.p ^ n - c) := by
      rw [map_sub, map_pow]; rfl
    rw [e1, mat_106.const]
    exact hlt
  rw [map_sub, map_pow, sub_eq_zero] at h0
  have e : prime_local_projector v (algebraMap base_field F c) hc' = prime_local_projector v (algebraMap base_field F c) hc' ^ s.p ^ n := h0.symm
  rw [e]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ, pow_mul]
  exact hK _

private lemma aeval_mem_of_integral_coeffs (h_le_822 : weighted_extension_compatibility) {s : AbsoluteValueExtensionPoint} (mat_106 : LocallyScaledValuation s v) {K : Subfield (GradedCoefficientSystem v)}
    (hK : ∀ y : GradedCoefficientSystem v, y ^ s.p ∈ K) {g : ℕ} (T : Fin g → F) (hT : ∀ i, T i ∈ lie_word_functional_of_index_bounds v K)
    (P : MvPolynomial (Fin g) base_field) (hP : ∀ d, s.v (P.coeff d) ≤ 1) : MvPolynomial.aeval T P ∈ lie_word_functional_of_index_bounds v K := by
  rw [P.as_sum, map_sum]
  refine Subring.sum_mem _ fun d _ => ?_
  rw [MvPolynomial.aeval_monomial]
  exact mul_mem (algebra_map_mem_of_abs_le_one h_le_822 mat_106 K hK _ (hP d)) (Subring.prod_mem _ fun i _ => pow_mem (hT i) _)

private lemma polynomial_relation_of_independent_subfamily (s : AbsoluteValueExtensionPoint) {g : ℕ} {T : Fin g → F} {y : F} (hy : y ∈ Subring.closure (Set.range T)) :
    ∃ P : MvPolynomial (Fin g) base_field, (∀ d, s.v (P.coeff d) ≤ 1) ∧ MvPolynomial.aeval T P = y := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨MvPolynomial.X i, fun d => ?_, MvPolynomial.aeval_X _ _⟩
    rw [MvPolynomial.coeff_X']
    split_ifs <;> simp
  | zero => exact ⟨0, fun d => by simp, map_zero _⟩
  | one => exact ⟨1, fun d => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp, map_one _⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, fun d => by rw [MvPolynomial.coeff_add]; exact s.v.map_add_le (hP d) (hQ d), map_add _ _ _⟩
  | neg x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    exact ⟨-P, fun d => by rw [MvPolynomial.coeff_neg, Valuation.map_neg]; exact hP d, map_neg _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    refine ⟨P * Q, fun d => ?_, map_mul _ _ _⟩
    rw [MvPolynomial.coeff_mul]
    exact s.v.map_sum_le fun p _ => by rw [map_mul]; exact mul_le_one' (hP _) (hQ _)

private lemma valuation_presentation_subfield_bound (h_le_822 : weighted_extension_compatibility) {s : AbsoluteValueExtensionPoint} (mat_106 : LocallyScaledValuation s v) {K : Subfield (GradedCoefficientSystem v)}
    (hK : ∀ y : GradedCoefficientSystem v, y ^ s.p ∈ K) {g : ℕ} {T : Fin g → F} (hT : ∀ i, T i ∈ lie_word_functional_of_index_bounds v K)
    (hG : IntegralValuationPresentation s.v v T) {y : F} (hy : y ∈ Subfield.closure (Set.range T)) (wed_100 : v y ≤ 1) :
    y ∈ lie_word_functional_of_index_bounds v K := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hy
  obtain ⟨P, -, rfl⟩ := polynomial_relation_of_independent_subfamily s ha
  obtain ⟨Q, -, rfl⟩ := polynomial_relation_of_independent_subfamily s hb
  by_cases h0 : MvPolynomial.aeval T Q = 0
  · rw [h0, div_zero]
    exact zero_mem _
  have h_ne_zero_368 : Q ≠ 0 := fun h => h0 (by rw [h, map_zero])
  obtain ⟨d₀, hd₀, hmax⟩ := Q.support.exists_max_image (fun d => s.v (Q.coeff d))
    (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h_ne_zero_368))
  have hc : Q.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have hle : ∀ d, s.v (Q.coeff d) ≤ s.v (Q.coeff d₀) := fun d => by
    by_cases hd : d ∈ Q.support
    · exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
      exact zero_le
  have com_102 : ∀ R : MvPolynomial (Fin g) base_field, MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * R) =
      algebraMap base_field F (Q.coeff d₀)⁻¹ * MvPolynomial.aeval T R := fun R => by
    rw [map_mul, MvPolynomial.aeval_C]
  have hQ' : ∀ d, s.v ((MvPolynomial.C (Q.coeff d₀)⁻¹ * Q).coeff d) ≤ 1 := fun d => by
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_eq_div]
    exact div_le_one_of_le₀ (hle d) (zero_le)
  have h_loc_18077 : v (MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * Q)) = 1 := by
    rw [hG]
    apply le_antisymm (Finset.sup_le fun d _ => hQ' d)
    have h_le_8656 : d₀ ∈ (MvPolynomial.C (Q.coeff d₀)⁻¹ * Q).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul]
      exact mul_ne_zero (inv_ne_zero hc) hc
    refine le_trans (le_of_eq ?_)
      (Finset.le_sup (f := fun d => s.v ((MvPolynomial.C (Q.coeff d₀)⁻¹ * Q).coeff d)) h_le_8656)
    rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc, map_one]
  have hy' : MvPolynomial.aeval T P / MvPolynomial.aeval T Q =
      MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * P) /
        MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * Q) := by
    rw [com_102, com_102, mul_div_mul_left _ _ ((_root_.map_ne_zero _).2 (inv_ne_zero hc))]
  rw [hy'] at wed_100 ⊢
  set P' := MvPolynomial.C (Q.coeff d₀)⁻¹ * P
  set Q' := MvPolynomial.C (Q.coeff d₀)⁻¹ * Q
  have h_ne_zero_1088 : MvPolynomial.aeval T Q' ≠ 0 := fun h => by
    rw [h, map_zero] at h_loc_18077
    exact zero_ne_one h_loc_18077
  have h_mem_1051 : v (MvPolynomial.aeval T P') ≤ 1 := by
    rw [← div_mul_cancel₀ (MvPolynomial.aeval T P') h_ne_zero_1088, map_mul, h_loc_18077, mul_one]
    exact wed_100
  have hP' : ∀ d, s.v (P'.coeff d) ≤ 1 := fun d => by
    by_cases hd : d ∈ P'.support
    · rw [hG] at h_mem_1051
      exact le_trans (Finset.le_sup (f := fun d => s.v (P'.coeff d)) hd) h_mem_1051
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
      exact zero_le
  have stable_under_block_det := aeval_mem_of_integral_coeffs h_le_822 mat_106 hK T hT P' hP'
  have coordinate_valuation := aeval_mem_of_integral_coeffs h_le_822 mat_106 hK T hT Q' hQ'
  have h_loc_3705 : v (MvPolynomial.aeval T Q') ≤ 1 := h_loc_18077.le
  rw [mem_iff_projector_mem h_mem_1051] at stable_under_block_det
  rw [mem_iff_projector_mem h_loc_3705] at coordinate_valuation
  rw [mem_iff_projector_mem wed_100]
  have hr : prime_local_projector v (MvPolynomial.aeval T Q') h_loc_3705 ≠ 0 := by
    rw [Ne, prime_local_projector_eq_zero_iff, h_loc_18077]
    exact lt_irrefl 1
  have hm := local_projector_mul wed_100 h_loc_3705 (by rw [div_mul_cancel₀ _ h_ne_zero_1088]; exact h_mem_1051)
  rw [prime_local_projector_eq (div_mul_cancel₀ _ h_ne_zero_1088) _ h_mem_1051] at hm
  rw [eq_div_of_mul_eq hr hm.symm]
  exact div_mem stable_under_block_det coordinate_valuation

end closure_powers_and_projectors_eq_top

open closure_powers_and_projectors_eq_top in
public theorem valuation_compatibility : closure_powers_and_projectors_eq_top := by
  intro h_le_822 F _ _ s v g T h
  classical
  set K := Subfield.closure (Set.range (fun y : GradedCoefficientSystem v => y ^ s.p) ∪
    Set.range fun i => prime_local_projector v (T i) (h.frame.mem i)) with h_loc_10744
  have hK : ∀ y : GradedCoefficientSystem v, y ^ s.p ∈ K := fun y => Subfield.subset_closure (Or.inl ⟨y, rfl⟩)
  have hT : ∀ i, T i ∈ lie_word_functional_of_index_bounds v K := fun i =>
    (mem_iff_projector_mem (h.frame.mem i)).2 (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
  haveI : Fact s.p.Prime := ⟨s.prime⟩
  haveI : CharP (GradedCoefficientSystem v) s.p := by
    refine (CharP.charP_iff_prime_eq_zero s.prime).2 ?_
    have h1 : v ((s.p : ℕ) : F) < 1 := by
      rw [← map_natCast (algebraMap base_field F), h.place.const]
      exact s.lt
    have h2 : ((s.p : ℕ) : GradedCoefficientSystem v) = prime_local_projector v ((s.p : ℕ) : F) h1.le := by
      rw [← map_natCast (IsLocalRing.residue v.valuationSubring)]
      rfl
    rw [h2, prime_local_projector_eq_zero_iff]
    exact h1
  rw [eq_top_iff]
  rintro z -
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective z
  have hx' : v x ≤ 1 := hx
  change prime_local_projector v x hx' ∈ K
  obtain ⟨q, hq, h_loc_6467, h_arg_5114⟩ := h.valuation_growth_of_transcendental x hx'
  obtain ⟨map_mem_valuation_subring_of_mem, h_mem_2459⟩ := (Polynomial.mem_lifts q).1
    ((Polynomial.lifts_iff_coeff_lifts q).2 fun n => ⟨⟨q.coeff n, (hq n).2⟩, rfl⟩ :
      q ∈ Polynomial.lifts v.valuationSubring.subtype)
  have h_loc_16179 : ∀ n, IsLocalRing.residue v.valuationSubring (map_mem_valuation_subring_of_mem.coeff n) ∈ K := fun n => by
    have e0 := congrArg (fun p => Polynomial.coeff p n) h_mem_2459
    simp only [Polynomial.coeff_map] at e0
    have e : map_mem_valuation_subring_of_mem.coeff n = ⟨q.coeff n, (hq n).2⟩ := Subtype.ext e0
    have adjoin_image_eq_top_of_base_change := valuation_presentation_subfield_bound h_le_822 h.place hK hT h.pow_dvd_of_mem_sup_span (hq n).1 (hq n).2
    rw [mem_iff_projector_mem (hq n).2] at adjoin_image_eq_top_of_base_change
    rw [e]
    exact adjoin_image_eq_top_of_base_change
  obtain ⟨h_loc_12387, h_loc_11889⟩ := (Polynomial.mem_lifts _).1
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h_loc_16179 n⟩, by rw [Polynomial.coeff_map]; rfl⟩ :
      map_mem_valuation_subring_of_mem.map (IsLocalRing.residue v.valuationSubring) ∈ Polynomial.lifts (algebraMap K (GradedCoefficientSystem v)))
  have exi_115 : ∀ r : (v.valuationSubring)[X],
      ((r.eval (⟨x, hx'⟩ : v.valuationSubring) : v.valuationSubring) : F) =
        (r.map v.valuationSubring.subtype).eval x := fun r => by
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom v.valuationSubring.subtype (⟨x, hx'⟩ : v.valuationSubring)).symm
  set filtration_height_data := prime_local_projector v x hx' with hxb
  have h_loc_6717 : Polynomial.aeval filtration_height_data h_loc_12387 = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, h_loc_11889, Polynomial.eval_map]
    change Polynomial.eval₂ (IsLocalRing.residue v.valuationSubring)
      (IsLocalRing.residue v.valuationSubring ⟨x, hx'⟩) map_mem_valuation_subring_of_mem = 0
    rw [Polynomial.eval₂_hom, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, exi_115, h_mem_2459]
    exact h_loc_6467
  have has_deriv_at_radial_eval : Polynomial.aeval filtration_height_data (Polynomial.derivative h_loc_12387) ≠ 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map, h_loc_11889,
      Polynomial.derivative_map, Polynomial.eval_map]
    change Polynomial.eval₂ (IsLocalRing.residue v.valuationSubring)
      (IsLocalRing.residue v.valuationSubring ⟨x, hx'⟩) (Polynomial.derivative map_mem_valuation_subring_of_mem) ≠ 0
    rw [Polynomial.eval₂_hom, Ne, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, exi_115,
      ← Polynomial.derivative_map, h_mem_2459, h_arg_5114]
    exact lt_irrefl 1
  have hint : IsIntegral K filtration_height_data := ⟨Polynomial.X ^ s.p - Polynomial.C ⟨filtration_height_data ^ s.p, hK filtration_height_data⟩,
    Polynomial.monic_X_pow_sub_C _ s.prime.ne_zero, by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
      rfl⟩
  have hsep : IsSeparable K filtration_height_data := by
    unfold IsSeparable
    rw [Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
    intro h0
    obtain ⟨r, hr⟩ := minpoly.dvd K filtration_height_data h_loc_6717
    apply has_deriv_at_radial_eval
    rw [hr, Polynomial.derivative_mul, h0, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]
  have hpc : filtration_height_data ∈ perfectClosure K (GradedCoefficientSystem v) :=
    (mem_perfectClosure_iff_pow_mem s.p).2 ⟨1, by rw [pow_one]; exact ⟨⟨filtration_height_data ^ s.p, hK filtration_height_data⟩, rfl⟩⟩
  have hmem : filtration_height_data ∈ separableClosure K (GradedCoefficientSystem v) ⊓ perfectClosure K (GradedCoefficientSystem v) :=
    ⟨mem_separableClosure_iff.2 hsep, hpc⟩
  rw [separableClosure_inf_perfectClosure] at hmem
  obtain ⟨k, hk⟩ := IntermediateField.mem_bot.1 hmem
  rw [← hk]
  exact k.2

end w_arith.AbelianHeights_1.Dual.power_nonresonance
