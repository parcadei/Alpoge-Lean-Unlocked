import Mathlib
import P.SmoothHomogeneousPresentation_M77948
import P.PolynomialAtlasHypotheses_M31203
import P.BoundedCoefficientFamily_M44476
import P.ExistsColumnChoiceForDetProduct_M62630

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.M.PolynomialValuation_7

open Polynomial IntermediateField

theorem transcendental_of_nonzero_comparison {exists_integral_lift_of_integer K : Type*} [Field exists_integral_lift_of_integer] [CharZero exists_integral_lift_of_integer] [Field K] [Algebra exists_integral_lift_of_integer K]
    (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) {x : K} (hx : exists_continuous_polynomial_divided_difference x ≠ 0) : Transcendental exists_integral_lift_of_integer x := by
  intro halg
  have hint : IsIntegral exists_integral_lift_of_integer x := halg.isIntegral
  have hsep : (minpoly exists_integral_lift_of_integer x).Separable := (minpoly.irreducible hint).separable
  have h := exists_continuous_polynomial_divided_difference.map_aeval (minpoly exists_integral_lift_of_integer x) x
  rw [minpoly.aeval, map_zero] at h
  exact hx ((smul_eq_zero.1 h.symm).resolve_left
    (hsep.aeval_derivative_ne_zero (minpoly.aeval exists_integral_lift_of_integer x)))

theorem finite_dimensional_over_simple_extension {exists_integral_lift_of_integer K : Type} [Field exists_integral_lift_of_integer] [Field K] [Algebra exists_integral_lift_of_integer K] {s x : K}
    (hs : Transcendental exists_integral_lift_of_integer s) (hK : FiniteDimensional exists_integral_lift_of_integer⟮s⟯ K) (hx : Transcendental exists_integral_lift_of_integer x) :
    FiniteDimensional exists_integral_lift_of_integer⟮x⟯ K := by
  have hbs : IsTranscendenceBasis exists_integral_lift_of_integer (fun _ : Unit => s) := by
    rw [(algebraicIndependent_unique_type_iff.2 hs).isTranscendenceBasis_iff_isAlgebraic,
      Set.range_const]
    open IntermediateField.algebraAdjoinAdjoin in
    exact Algebra.IsAlgebraic.trans (R := Algebra.adjoin exists_integral_lift_of_integer {s}) (S := exists_integral_lift_of_integer⟮s⟯) (A := K)
  have hbx : IsTranscendenceBasis exists_integral_lift_of_integer (fun _ : Unit => x) :=
    (algebraicIndependent_unique_type_iff.2 hx).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [← hbs.cardinalMk_eq_trdeg])
  have halg := hbx.isAlgebraic_field
  rw [Set.range_const] at halg
  have h_mem_2399 : IsIntegral exists_integral_lift_of_integer⟮x⟯ s := (halg.isAlgebraic s).isIntegral
  set E := IntermediateField.adjoin exists_integral_lift_of_integer⟮x⟯ {s}
  have h1 : FiniteDimensional exists_integral_lift_of_integer⟮x⟯ E := IntermediateField.adjoin.finiteDimensional h_mem_2399
  have hle : exists_integral_lift_of_integer⟮s⟯ ≤ E.restrictScalars exists_integral_lift_of_integer :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self _ s)
  let _ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower exists_integral_lift_of_integer⟮s⟯ (E.restrictScalars exists_integral_lift_of_integer) K := .of_algebraMap_eq' rfl
  have h2 : FiniteDimensional (E.restrictScalars exists_integral_lift_of_integer) K :=
    Module.Finite.of_restrictScalars_finite exists_integral_lift_of_integer⟮s⟯ _ K
  have h3 : FiniteDimensional E K := h2
  exact Module.Finite.trans E K

theorem eq_zero_of_inverse_eval {exists_integral_lift_of_integer K : Type*} [Field exists_integral_lift_of_integer] [Field K] [Algebra exists_integral_lift_of_integer K] {l : K}
    (hl : Transcendental exists_integral_lift_of_integer l) (hlo_200 : l ≠ 0) {n : ℕ} (hn : 0 < n) (p q : exists_integral_lift_of_integer[X])
    (h : l ^ n * aeval l p = aeval l⁻¹ q) : p = 0 := by
  letI : Invertible l⁻¹ := invertibleOfNonzero (inv_ne_zero hlo_200)
  set d := q.natDegree
  have hr := eval₂_reflect_mul_pow (algebraMap exists_integral_lift_of_integer K) l⁻¹ d q le_rfl
  rw [invOf_eq_inv, inv_inv] at hr
  have key : aeval l (X ^ (n + d) * p) = aeval l (q.reflect d) := by
    have hr' : eval₂ (algebraMap exists_integral_lift_of_integer K) l (q.reflect d) = l ^ d * aeval l⁻¹ q := by
      rw [aeval_def, ← hr, inv_pow]; field_simp
    rw [map_mul, map_pow, aeval_X, aeval_def (R := exists_integral_lift_of_integer) l (q.reflect d), hr', ← h]
    ring
  have hinj := (transcendental_iff_injective.1 hl) key
  by_contra hp
  have h1 := congrArg natDegree hinj
  rw [natDegree_X_pow_mul (n + d) hp] at h1
  have h2 : (q.reflect d).natDegree ≤ d := by
    have := natDegree_reflect_le (N := d) (p := q); simpa [d] using this
  omega

end residue_matrix_condition_6.M.PolynomialValuation_7

namespace residue_matrix_condition_6.M.PolynomialValuation_7

open Polynomial IntermediateField

section Conv

variable {K : Type*} [Field K]

noncomputable def additive_valuation (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : WithTop ℤ :=
  if w z = 0 then ⊤ else ((-(WithZero.log (w z)) : ℤ) : WithTop ℤ)

theorem order_antitone_of_valuation_le (w : Valuation K (WithZero (Multiplicative ℤ))) {a b : K} (h : w a ≤ w b) : additive_valuation w b ≤ additive_valuation w a := by
  unfold additive_valuation
  by_cases ha : w a = 0
  · simp [ha]
  · have hb : w b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ h) zero_le)
    simp only [ha, hb, if_false, WithTop.coe_le_coe, neg_le_neg_iff]
    exact (WithZero.log_le_log ha hb).2 h

noncomputable def to_add_valuation (w : Valuation K (WithZero (Multiplicative ℤ))) : AddValuation K (WithTop ℤ) :=
  AddValuation.of (additive_valuation w) (by simp [additive_valuation]) (by simp [additive_valuation])
    (fun x y => by
      rcases le_total (w x) (w y) with h | h
      · exact le_trans (min_le_right _ _)
          (order_antitone_of_valuation_le w (le_trans (w.map_add x y) (max_le h le_rfl)))
      · exact le_trans (min_le_left _ _)
          (order_antitone_of_valuation_le w (le_trans (w.map_add x y) (max_le le_rfl h))))
    (fun x y => by
      unfold additive_valuation
      by_cases hx : w x = 0
      · simp [hx]
      by_cases hy : w y = 0
      · simp [hy]
      simp only [map_mul, mul_eq_zero, hx, hy, or_self, if_false]
      rw [WithZero.log_mul hx hy, neg_add, WithTop.coe_add])

theorem valuation_eq_standard (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : to_add_valuation w z = additive_valuation w z := rfl

theorem to_add_valuation_nonneg_iff (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : 0 ≤ to_add_valuation w z ↔ w z ≤ 1 := by
  rw [valuation_eq_standard]; unfold additive_valuation
  by_cases hz : w z = 0
  · simp [hz]
  · rw [if_neg hz, WithTop.coe_nonneg, ← WithZero.exp_zero, ← WithZero.log_le_iff_le_exp hz]
    omega

end Conv

open scoped IntermediateField.algebraAdjoinAdjoin in
open IsDedekindDomain in
theorem uniformizer_criterion_1 {exists_integral_lift_of_integer K : Type} [Field exists_integral_lift_of_integer] [CharZero exists_integral_lift_of_integer] [Field K] [Algebra exists_integral_lift_of_integer K] {s : K}
    (hK : FiniteDimensional exists_integral_lift_of_integer⟮s⟯ K) {y : K}
    (hy : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), residue_matrix_condition_6.G.uniformizer_condition_2 (κ := exists_integral_lift_of_integer) s v π →
      0 ≤ v y) :
    ∃ p : exists_integral_lift_of_integer[X], ((Algebra.norm exists_integral_lift_of_integer⟮s⟯ y : exists_integral_lift_of_integer⟮s⟯) : K) = aeval s p := by
  classical
  let A := Algebra.adjoin exists_integral_lift_of_integer {s}
  have hsurj : Function.Surjective
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton exists_integral_lift_of_integer s⟩ : A) : exists_integral_lift_of_integer[X] →ₐ[exists_integral_lift_of_integer] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin exists_integral_lift_of_integer {s} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  have h_loc_22523 : True := by
    trivial
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap exists_integral_lift_of_integer K).injective
  haveI : IsDedekindDomain (integralClosure A K) := integralClosure.isDedekindDomain A exists_integral_lift_of_integer⟮s⟯ K
  haveI : IsFractionRing (integralClosure A K) K :=
    integralClosure.isFractionRing_of_finite_extension exists_integral_lift_of_integer⟮s⟯ K
  have h_loc_241 : ∀ (P : HeightOneSpectrum (integralClosure A K)) (a : A),
      P.valuation K (a : K) ≤ 1 := fun P a =>
    P.valuation_le_one (K := K) (⟨(a : K), isIntegral_algebraMap (R := A) (x := a)⟩ :
      integralClosure A K)
  have hmem : y ∈ (algebraMap (integralClosure A K) K).range := by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one (R := integralClosure A K) K y fun P => ?_
    obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer K
    rw [← to_add_valuation_nonneg_iff]
    refine hy (to_add_valuation (P.valuation K)) π ⟨fun c hc => ?_, ?_, ?_⟩
    · have h1 := h_loc_241 P (algebraMap exists_integral_lift_of_integer A c)
      have h2 := h_loc_241 P (algebraMap exists_integral_lift_of_integer A c⁻¹)
      simp only [Subalgebra.coe_algebraMap] at h1 h2
      have hm : P.valuation K (algebraMap exists_integral_lift_of_integer K c) * P.valuation K (algebraMap exists_integral_lift_of_integer K c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
      have : P.valuation K (algebraMap exists_integral_lift_of_integer K c) = 1 :=
        le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)
      rw [valuation_eq_standard, additive_valuation, this]; simp
    · rw [to_add_valuation_nonneg_iff]
      exact h_loc_241 P ⟨s, Algebra.self_mem_adjoin_singleton exists_integral_lift_of_integer s⟩
    · rw [valuation_eq_standard, additive_valuation, hπ]; simp
  obtain ⟨r, hr⟩ := hmem
  have hint : IsIntegral A y := hr ▸ r.2
  have hn := Algebra.isIntegral_norm exists_integral_lift_of_integer⟮s⟯ hint
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hn
  have h_loc_16329 : (a : K) ∈ Algebra.adjoin exists_integral_lift_of_integer {s} := a.2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h_loc_16329
  obtain ⟨p, hp⟩ := h_loc_16329
  exact ⟨p, by rw [← ha]; exact hp.symm⟩

end residue_matrix_condition_6.M.PolynomialValuation_7

namespace residue_matrix_condition_6.M.PolynomialValuation_7

open Polynomial IntermediateField

theorem order_nonneg_of_product_coeffs {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {a b : K}
    (ha : v a ≤ 0) (h : 0 ≤ v (a * b)) : 0 ≤ v b :=
  le_trans h (by rw [AddValuation.map_mul]; exact add_le_of_nonpos_left ha)

theorem recursive_weight_initial_le_zero {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) (x : K) :
    v (recursive_weight_bound v x 0) ≤ 0 := by
  unfold recursive_weight_bound; split_ifs with h
  · exact h.le
  · simp

theorem lie_word_functionals_of_valuation (hG : residue_matrix_condition_6.G.number_field_place_condition_16) : residue_matrix_condition_6.M.lie_word_functionals := by
  intro exists_integral_lift_of_integer K _ _ _ _ s exists_continuous_polynomial_divided_difference l l' h_loc_4613 h_ne_89 h_arg_10871 Ψ hΨ
  obtain ⟨hs, hfin, hdl, hlo_200, level_ne_one⟩ := h_loc_4613
  have h_loc_13710 : FiniteDimensional exists_integral_lift_of_integer⟮s⟯ K := hfin
  have core_of_structural_hypotheses : Transcendental exists_integral_lift_of_integer l := transcendental_of_nonzero_comparison exists_continuous_polynomial_divided_difference hdl
  have h_linIndep_8 : exists_continuous_polynomial_divided_difference l⁻¹ ≠ 0 := by
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero hlo_200))) hdl
  have h_loc_21122 := transcendental_of_nonzero_comparison exists_continuous_polynomial_divided_difference h_linIndep_8
  have h_finite_128 : FiniteDimensional exists_integral_lift_of_integer⟮l⟯ K := finite_dimensional_over_simple_extension hs h_loc_13710 core_of_structural_hypotheses
  have h_finite_20 : FiniteDimensional exists_integral_lift_of_integer⟮l⁻¹⟯ K := finite_dimensional_over_simple_extension hs h_loc_13710 h_loc_21122
  have loc : ∀ t : K, Transcendental exists_integral_lift_of_integer t → FiniteDimensional exists_integral_lift_of_integer⟮t⟯ K →
      ∀ (v : AddValuation K (WithTop ℤ)) (π : K), residue_matrix_condition_6.G.uniformizer_condition_2 (κ := exists_integral_lift_of_integer) t v π →
        0 ≤ v (recursive_weight_bound v l' 0 * Ψ 0 2 * (recursive_weight_bound v l 2)⁻¹) := by
    intro t ht backward_orbit_weight_2 v π wed_100
    obtain ⟨h1, h2⟩ := hG exists_integral_lift_of_integer K t ht backward_orbit_weight_2 v π wed_100 (exists_continuous_polynomial_divided_difference.restrictScalars ℤ)
      (fun c => by simp [Derivation.coe_restrictScalars])
      (fun h => hdl (by simpa [Derivation.coe_restrictScalars] using DFunLike.congr_fun h l))
    simp only [Derivation.coe_restrictScalars] at h1 h2
    refine uniformizer_matrix_estimate ((π / exists_continuous_polynomial_divided_difference π) • exists_continuous_polynomial_divided_difference) (v := v) (π := π) ?_ wed_100.2.2 ?_ ?_ hlo_200 level_ne_one h_ne_89 h_arg_10871
      Ψ ?_
    · simpa using h1
    · intro g hg; simpa using h2 g hg
    · intro n hn
      have := wed_100.1 (n : exists_integral_lift_of_integer) (Nat.cast_ne_zero.2 hn)
      simpa using this
    · ext i j
      have := congrFun (congrFun hΨ i) j
      simp only [Matrix.map_apply, Derivation.smul_apply, smul_eq_mul, Matrix.sub_apply,
        Matrix.smul_apply] at this ⊢
      rw [this]; ring
  have hA : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), residue_matrix_condition_6.G.uniformizer_condition_2 (κ := exists_integral_lift_of_integer) l v π →
      0 ≤ v (Ψ 0 2) := by
    intro v π wed_100
    have h := loc l core_of_structural_hypotheses h_finite_128 v π wed_100
    have hl : ¬ v l < 0 := not_lt.2 wed_100.2.1
    have e : recursive_weight_bound v l 2 = 1 := by simp [recursive_weight_bound, hl]
    rw [e, inv_one, mul_one] at h
    exact order_nonneg_of_product_coeffs (recursive_weight_initial_le_zero v l') h
  have hB : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), residue_matrix_condition_6.G.uniformizer_condition_2 (κ := exists_integral_lift_of_integer) l⁻¹ v π →
      0 ≤ v (l * Ψ 0 2) := by
    intro v π wed_100
    have h := loc l⁻¹ h_loc_21122 h_finite_20 v π wed_100
    by_cases hl : v l < 0
    · have e : recursive_weight_bound v l 2 = l⁻¹ := by simp [recursive_weight_bound, hl]
      rw [e, inv_inv, show recursive_weight_bound v l' 0 * Ψ 0 2 * l = recursive_weight_bound v l' 0 * (l * Ψ 0 2) by ring] at h
      exact order_nonneg_of_product_coeffs (recursive_weight_initial_le_zero              v l') h
    · have e : recursive_weight_bound v l 2 = 1 := by simp [recursive_weight_bound, hl]
      rw [e, inv_one, mul_one] at h
      rw [AddValuation.map_mul]
      exact add_nonneg (not_lt.1 hl)    (order_nonneg_of_product_coeffs (recursive_weight_initial_le_zero v l') h)
  obtain ⟨p, hp⟩ := uniformizer_criterion_1 h_finite_128 hA
  obtain ⟨q, hq⟩ := uniformizer_criterion_1 h_finite_20 hB
  have h_loc_20454 : exists_integral_lift_of_integer⟮l⁻¹⟯ = exists_integral_lift_of_integer⟮l⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self exists_integral_lift_of_integer l)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self exists_integral_lift_of_integer l⁻¹)))
  have h_loc_12136 : ∀ (constraint_indicator_product joint_observable_filtration : IntermediateField exists_integral_lift_of_integer K), constraint_indicator_product = joint_observable_filtration → ∀ z : K,
      ((Algebra.norm constraint_indicator_product z : constraint_indicator_product) : K) = ((Algebra.norm joint_observable_filtration z : joint_observable_filtration) : K) := by
    rintro constraint_indicator_product joint_observable_filtration rfl z; rfl
  rw [h_loc_12136 _ _ h_loc_20454] at hq
  have hmul : ((Algebra.norm exists_integral_lift_of_integer⟮l⟯ (l * Ψ 0 2) : exists_integral_lift_of_integer⟮l⟯) : K) =
      l ^ Module.finrank exists_integral_lift_of_integer⟮l⟯ K * aeval l p := by
    rw [show l * Ψ 0 2 = algebraMap exists_integral_lift_of_integer⟮l⟯ K (AdjoinSimple.gen exists_integral_lift_of_integer l) * Ψ 0 2 from rfl, map_mul,
      Algebra.norm_algebraMap, IntermediateField.coe_mul, IntermediateField.coe_pow,
      AdjoinSimple.coe_gen, hp]
  rw [hmul] at hq
  have hp0 := eq_zero_of_inverse_eval core_of_structural_hypotheses hlo_200 Module.finrank_pos p q hq
  rw [hp0, map_zero] at hp
  have form_nonneg_of_mem : Algebra.norm exists_integral_lift_of_integer⟮l⟯ (Ψ 0 2) = 0 := by exact_mod_cast hp
  exact Algebra.norm_eq_zero_iff.1 form_nonneg_of_mem

end residue_matrix_condition_6.M.PolynomialValuation_7

namespace residue_matrix_condition_6.M

theorem modular_lie_word_functionals : residue_matrix_condition_6.M.lie_word_functionals := PolynomialValuation_7.lie_word_functionals_of_valuation residue_matrix_condition_6.G.modular_matrix_valuation_condition

end residue_matrix_condition_6.M
