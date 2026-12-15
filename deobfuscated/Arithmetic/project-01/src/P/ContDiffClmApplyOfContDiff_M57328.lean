import Mathlib
import P.ShiftedMatrixEntry_M56058
import P.ExistsBoundedLocalIdealExpansion_M91288
import P.PolynomialRingProperty_M49594
import P.ModularRingConditionHolds_M22680
import P.LocalValuationFieldCondition_M10295
import P.DerivationAevalEqSum_M23559

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.L.DedekindWeierstrassCurve

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem torsion_orbit_finsum {characteristic_locus : Type} [Field characteristic_locus] [DecidableEq characteristic_locus] {M : Type} [AddCommMonoid M]
    (l : characteristic_locus) (T : (MarkedLabel l).toAffine.Point) (N : ℕ) (hN : addOrderOf T = N) (hN1 : 0 < N)
    (G : (MarkedLabel l).toAffine.Point → M) :
    ∑ᶠ S ∈ marked_points l (AddSubgroup.zmultiples T), G S = ∑ i ∈ Finset.Ioo 0 N, G (i • T) := by
  have hT : IsOfFinAddOrder T := by rw [← addOrderOf_pos_iff]; omega
  rw [← finsum_mem_coe_finset]
  symm
  apply finsum_mem_eq_of_bijOn (fun i : ℕ => i • T)
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi
      simp only [Finset.coe_Ioo, Set.mem_Ioo] at hi
      refine ⟨AddSubgroup.nsmul_mem_zmultiples T i, ?_⟩
      simp only [Set.mem_singleton_iff]
      intro h0
      have := addOrderOf_le_of_nsmul_eq_zero hi.1 h0
      omega
    · intro i hi j hj hij
      simp only [Finset.coe_Ioo, Set.mem_Ioo] at hi hj
      exact nsmul_injOn_Iio_addOrderOf (by simp only [Set.mem_Iio]; omega)
        (by simp only [Set.mem_Iio]; omega) hij
    · rintro S ⟨hS, hS0⟩
      rw [SetLike.mem_coe, hT.mem_zmultiples_iff_mem_range_addOrderOf] at hS
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hS
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.coe_Ioo, Set.mem_Ioo]
      simp only [Finset.mem_range] at hi
      refine ⟨Nat.pos_of_ne_zero fun h0 => hS0 ?_, by omega⟩
      simp [h0]
  · intro i _; rfl

theorem map_ring_inverse {A E : Type} [CommRing A] [Field E] (α : A →+* E) {u : A} (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  obtain ⟨U, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, U.inv_mul, map_one])

theorem eval_derivative_legendre {R : Type} [CommRing R] (l u : R) :
    (derivative (definable_relation_of_terms l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [definable_relation_of_terms, derivative_mul, derivative_X, derivative_sub, derivative_C, derivative_one,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one, eval_zero]
  ring

theorem eval_legendre_cubic {R : Type} [CommRing R] (l u : R) : (definable_relation_of_terms l).eval u = u * (u - 1) * (u - l) := by
  simp [definable_relation_of_terms]

section h_arg_345

variable {L : Type} [Field L] {O : ValuationSubring L} {x1 mixed_anticommutator_eq_scaled_delta : L} {hx : x1 ∈ O} {hy : mixed_anticommutator_eq_scaled_delta ∈ O}

theorem weierstrass_specialization_of_unit_conditions {E : Type} [Field E] [CharZero E] [DecidableEq E]
    (α : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy →+* E) (N : ℕ) (hN1 : 0 < N)
    (hu2 : IsUnit (2 : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (hu3 : IsUnit (3 : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy))
    (h_loc_12846 : IsUnit (N : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy))
    (hul : IsUnit (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (h_loc_19773 : IsUnit (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1))
    (x y : E) (h : (MarkedLabel (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy))).toAffine.Nonsingular x y)
    (h_loc_11950 : addOrderOf (Point.some x y h) = N)
    (hX : ∀ i, 0 < i → i < N → definable_exists_of_reindexing (i • Point.some x y h) = α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1)
    (i : Fin 5) :
    α (five_weighted_elements O x1 mixed_anticommutator_eq_scaled_delta hx hy N i) =
      has_deriv_at_matrix_subst (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) i := by
  have h_loc_24133 : valuation_pow_degree_le_of_total_degree_le (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = N := by rw [valuation_pow_degree_le_of_total_degree_le, Nat.card_zmultiples, h_loc_11950]
  have hsx : variable_degree_and_coeff_le (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy j).1 := by
    rw [variable_degree_and_coeff_le, torsion_orbit_finsum _ _ N h_loc_11950 hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj; rw [hX j hj.1 hj.2]
  have mem_base_of_mem_dvr_localizations : affine_height_le_of_pullback_vanishes (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, (3 * α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy j).1 ^ 2 -
      2 * (1 + α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) * α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy j).1 + α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) := by
    rw [affine_height_le_of_pullback_vanishes, torsion_orbit_finsum _ _ N h_loc_11950 hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj; rw [hX j hj.1 hj.2, residue_matrix_condition_6.V.WeierstrassPolynomials_3.legendre_cubic_derivative_eval]
  have height_pair_one : homogeneous_quotient_span_eq_iff (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, (2 * (α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy j).1 *
      (α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy j).1 - 1) * (α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy j).1 - α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy))) +
      α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy j).1 * (3 * α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy j).1 ^ 2 -
      2 * (1 + α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) * α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy j).1 + α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy))) := by
    rw [homogeneous_quotient_span_eq_iff, torsion_orbit_finsum _ _ N h_loc_11950 hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj
      rw [hX j hj.1 hj.2, residue_matrix_condition_6.V.WeierstrassPolynomials_3.legendre_cubic_derivative_eval, residue_matrix_condition_6.V.WeierstrassPolynomials_3.eval_cubic_factored]
  have h_loc_8971 : IsUnit (27 : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) := by
    have := hu3.pow 3; norm_num at this; exact this
  have h_loc_102 : IsUnit (9 * (N : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) ^ 2) := by
    have := (hu3.pow 2).mul (h_loc_12846.pow 2)
    rwa [show (3 : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) ^ 2 = 9 by norm_num] at this
  have e2 : α 2 = 2 := map_ofNat α 2
  have spe_100 : α 3 = 3 := map_ofNat α 3
  have finite_prime_condition_of_max_valuation_diff : α 4 = 4 := map_ofNat α 4
  have integral_polynomial_hypothesis_of_aux_conditions : α 5 = 5 := map_ofNat α 5
  have h_loc_14860 : α 7 = 7 := map_ofNat α 7
  have field_condition_of_matrix_valuation : α 9 = 9 := map_ofNat α 9
  have h_loc_314 : α 27 = 27 := map_ofNat α 27
  have h2n : IsUnit (2 * (N : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) ^ 3) := hu2.mul (h_loc_12846.pow 3)
  have hll : IsUnit (2 * legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy * (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1)) := (hu2.mul hul).mul h_loc_19773
  fin_cases i <;>
    simp [five_weighted_elements, has_deriv_at_matrix_subst, P, p, Q, R, a, exists_adjoin_generator_smul_sq, hsx, mem_base_of_mem_dvr_localizations, height_pair_one, h_loc_24133, transform_weighted_polynomial, eval_derivative_legendre, eval_legendre_cubic,
      map_ring_inverse α hu3, map_ring_inverse α h_loc_12846, map_ring_inverse α h_loc_8971, map_ring_inverse α h_loc_102, map_ring_inverse α h2n,
      map_ring_inverse α hll, div_eq_mul_inv, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, h_loc_14860, field_condition_of_matrix_valuation, h_loc_314]

end h_arg_345


section Val

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

abbrev local_valuation_ring : ValuationSubring F := (w.valuation F).valuationSubring

theorem finite_abs_eq_one_iff_valuation_eq_one (x : F) : Core.finite_place_absolute_value w x = 1 ↔ w.valuation F x = 1 := by
  rw [Core.finite_place_absolute_value, NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_eq_one]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ _
    (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w))

theorem finite_abs_lt_one_iff_valuation_lt_one (x : F) : Core.finite_place_absolute_value w x < 1 ↔ w.valuation F x < 1 := by
  rw [Core.finite_place_absolute_value, NumberField.HeightOneSpectrum.adicAbv_def, ← NNReal.coe_one, NNReal.coe_lt_coe]
  exact WithZeroMulInt.toNNReal_lt_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem finite_place_le_one_iff_valuation_le_one (x : F) : Core.finite_place_absolute_value w x ≤ 1 ↔ w.valuation F x ≤ 1 := by
  rw [Core.finite_place_absolute_value, NumberField.HeightOneSpectrum.adicAbv_def, ← NNReal.coe_one, NNReal.coe_le_coe]
  exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem valuation_eq_one_iff_finite_abs_eq_one (x : F) : (local_valuation_ring w).valuation x = 1 ↔ Core.finite_place_absolute_value w x = 1 := by
  rw [finite_abs_eq_one_iff_valuation_eq_one, ((w.valuation F).isEquiv_valuation_valuationSubring).eq_one_iff_eq_one]

theorem local_unit_of_absolute_value_one (u : local_valuation_ring w) (h : Core.finite_place_absolute_value w (u : F) = 1) : IsUnit u :=
  (ValuationSubring.valuation_eq_one_iff _ u).2 ((valuation_eq_one_iff_finite_abs_eq_one w _).2 h)

theorem left_norm_eq_one_of_product {a b : F} (h : Core.finite_place_absolute_value w (a * b) = 1) (ha : Core.finite_place_absolute_value w a ≤ 1)
    (hb : Core.finite_place_absolute_value w b ≤ 1) : Core.finite_place_absolute_value w a = 1 := by
  simp only [Core.finite_place_absolute_value, map_mul] at h ha hb ⊢
  have h0 := (NumberField.HeightOneSpectrum.adicAbv F w).nonneg a
  have h1 := (NumberField.HeightOneSpectrum.adicAbv F w).nonneg b
  nlinarith

def valuation_filtration_ideal (i : ℕ) : Ideal (local_valuation_ring w) where
  carrier := {a | w.valuation F (a : F) ≤ WithZero.exp (-(i : ℤ))}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact le_trans (Valuation.map_add _ _ _) (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha ⊢
    rw [show ((c * a : local_valuation_ring w) : F) = (c : F) * a from rfl, map_mul]
    exact le_trans (mul_le_of_le_one_left' c.2) ha

theorem mem_first_valuation_ideal_of_mem_maximal {a : local_valuation_ring w} (ha : a ∈ IsLocalRing.maximalIdeal (local_valuation_ring w)) : a ∈ valuation_filtration_ideal w 1 := by
  have h := (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).1 ha
  show w.valuation F (a : F) ≤ WithZero.exp (-((1 : ℕ) : ℤ))
  refine (WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero).1 ?_
  rwa [← WithZero.exp_add, Nat.cast_one, neg_add_cancel, WithZero.exp_zero]

theorem mul_mem_succ_valuation_ideal {i : ℕ} (hi : 1 ≤ i) {a b : local_valuation_ring w} (ha : a ∈ valuation_filtration_ideal w i) (hb : b ∈ valuation_filtration_ideal w i) :
    a * b ∈ valuation_filtration_ideal w (i + 1) := by
  show w.valuation F ((a * b : local_valuation_ring w) : F) ≤ _
  rw [show ((a * b : local_valuation_ring w) : F) = (a : F) * b from rfl, map_mul]
  refine le_trans (mul_le_mul' ha hb) ?_
  rw [← WithZero.exp_add, WithZero.exp_le_exp]
  push_cast; omega

theorem exists_valuation_ideal_le_span_pow (t : local_valuation_ring w) (ht : (t : F) ≠ 0) (k : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ a ∈ valuation_filtration_ideal w n, a ∈ Ideal.span {t ^ k} := by
  have wed_100 : w.valuation F (t : F) ≠ 0 := by simpa using ht
  refine ⟨(-((k : ℤ) * WithZero.log (w.valuation F (t : F)))).toNat + 1, by omega, fun a ha => ?_⟩
  have ha' : w.valuation F (a : F) ≤ w.valuation F ((t : F) ^ k) := by
    refine le_trans ha ?_
    rw [map_pow, ← WithZero.exp_log wed_100, ← WithZero.exp_nsmul, WithZero.exp_log wed_100,
      WithZero.exp_le_exp, nsmul_eq_mul]
    have := Int.self_le_toNat (-((k : ℤ) * WithZero.log (w.valuation F (t : F))))
    omega
  have exists_spanning_coordinates : ((t : F) ^ k) ≠ 0 := pow_ne_zero _ ht
  have hmem : (a : F) / (t : F) ^ k ∈ local_valuation_ring w := by
    show w.valuation F _ ≤ 1
    rw [map_div₀]
    exact (div_le_one₀ (zero_lt_iff.2 (by simpa using exists_spanning_coordinates))).2 ha'
  refine (Ideal.mem_span_singleton').2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  show (a : F) / (t : F) ^ k * ((t ^ k : local_valuation_ring w) : F) = a
  rw [show ((t ^ k : local_valuation_ring w) : F) = (t : F) ^ k from rfl]
  field_simp

end Val

section Ring

variable {L : Type} [Field L] {O : ValuationSubring L} {x1 mixed_anticommutator_eq_scaled_delta : L} {hx : x1 ∈ O} {hy : mixed_anticommutator_eq_scaled_delta ∈ O}

theorem map_term_eval (p : MvPolynomial (Fin 2) O) :
    scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy (algebraMap _ _ p) = is_term_eval O x1 mixed_anticommutator_eq_scaled_delta hx hy p :=
  IsLocalization.lift_eq _ _

theorem weighted_constant_mem (c : O) : algebraMap O (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) c =
    algebraMap (MvPolynomial (Fin 2) O) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (MvPolynomial.C c) := rfl

theorem evaluation_algebra_map_eq_self (c : O) : scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy (algebraMap O _ c) = c := by
  rw [weighted_constant_mem, map_term_eval]; simp [is_term_eval]

theorem is_unit_of_scaling_is_unit (b : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (hb : IsUnit (scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy b)) : IsUnit b := by
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy).primeCompl b
  have hs : IsUnit (algebraMap _ (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (s : MvPolynomial (Fin 2) O)) :=
    IsLocalization.map_units _ s
  have hp : p ∈ (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy).primeCompl := by
    intro hmem
    have hu : IsUnit (is_term_eval O x1 mixed_anticommutator_eq_scaled_delta hx hy p) := by
      rw [← map_term_eval, ← hps, map_mul]; exact hb.mul (hs.map _)
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu (RingHom.mem_ker.1 hmem)
  have hpu := IsLocalization.map_units (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (⟨p, hp⟩ : (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy).primeCompl)
  exact isUnit_of_mul_isUnit_left (show IsUnit (b * _) by rw [hps]; exact hpu)

theorem polynomial_property_of_add_mul_closed (Q : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy → Prop) (hC : ∀ c : O, Q (algebraMap O _ c))
    (hX : Q (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (hY : Q (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy))
    (log_height_add_le_of_finrank_le : ∀ a b, Q a → Q b → Q (a + b)) (hmul : ∀ a b, Q a → Q b → Q (a * b))
    (height_ratio_le : ∀ a s, IsUnit s → Q s → Q (a * s) → Q a) (b : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) : Q b := by
  have hp : ∀ p : MvPolynomial (Fin 2) O, Q (algebraMap _ (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [← weighted_constant_mem]; exact hC c
    | add p q hp hq => rw [map_add]; exact log_height_add_le_of_finrank_le _ _ hp hq
    | mul_X p n hp =>
      rw [map_mul]; refine hmul _ _ hp ?_
      fin_cases n
      · exact hX
      · exact hY
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy).primeCompl b
  exact height_ratio_le b _ (IsLocalization.map_units _ s) (hp _) (by rw [hps]; exact hp p)

theorem derivation_inverse_eq_zero {A : Type} [CommRing A] (d : Derivation ℤ A A) {u : A} (hu : IsUnit u)
    (hd : d u = 0) : d (Ring.inverse u) = 0 := by
  have h1 : d (u * Ring.inverse u) = 0 := by
    rw [Ring.mul_inverse_cancel u hu, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, hd, smul_zero, add_zero, smul_eq_mul] at h1
  exact hu.mul_right_eq_zero.1 h1

theorem con_101 {S : Type} [CommRing S] (h_mem_1711 h_loc_19751 : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy →+* S) (J J' : Ideal S)
    (h_le_2654 : ∀ a b, a ∈ J → b ∈ J → a * b ∈ J') (hδ : ∀ b, h_mem_1711 b - h_loc_19751 b ∈ J)
    (hO : ∀ c : O, h_mem_1711 (algebraMap O _ c) = h_loc_19751 (algebraMap O _ c))
    (d1 d2 : Derivation ℤ (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy))
    (h_le_575 : integral_derivation_condition_2 (O := O) d1) (h_loc_15564 : integral_derivation_condition_2 (O := O) d2)
    (h1x : d1 (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) = 2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)
    (h_loc_11266 : d1 (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) = transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy))
    (h_le_8449 : d2 (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) = 0) (h_loc_21959 : d2 (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) = 1)
    (hy2 : IsUnit (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (l hh : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (hl : h_mem_1711 l = h_loc_19751 l)
    (h1l : d1 l = 0) (h_loc_3173 : IsUnit (d2 l)) (h_loc_12741 : h_mem_1711 hh = h_loc_19751 hh) (h_arg_2172 : IsUnit (d1 hh)) :
    ∀ b, h_mem_1711 b - h_loc_19751 b ∈ J' := by
  obtain ⟨u, hu⟩ : ∃ u, u = h_loc_19751 (Ring.inverse (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)) *
      (h_mem_1711 (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) - h_loc_19751 (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)) := ⟨_, rfl⟩
  obtain ⟨v, wed_100⟩ : ∃ v, v = (h_mem_1711 (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) - h_loc_19751 (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)) -
      h_loc_19751 (transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)) * u := ⟨_, rfl⟩
  have hE : ∀ b, h_mem_1711 b - h_loc_19751 b - h_loc_19751 (d1 b) * u - h_loc_19751 (d2 b) * v ∈ J' := by
    refine polynomial_property_of_add_mul_closed _ ?_ ?_ ?_ ?_ ?_ ?_
    · intro c; rw [hO c, h_le_575 c, h_loc_15564 c]; simp
    · have h2 : h_loc_19751 (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) * h_loc_19751 (Ring.inverse (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)) = 1 := by
        rw [← map_mul, Ring.mul_inverse_cancel _ hy2, map_one]
      have e : h_mem_1711 (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) - h_loc_19751 (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) - h_loc_19751 (d1 (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)) * u -
          h_loc_19751 (d2 (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)) * v = 0 := by
        rw [h1x, h_le_8449, map_zero, hu]
        linear_combination (-(h_mem_1711 (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) - h_loc_19751 (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy))) * h2
      rw [e]; exact J'.zero_mem
    · have e : h_mem_1711 (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) - h_loc_19751 (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) - h_loc_19751 (d1 (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)) * u -
          h_loc_19751 (d2 (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)) * v = 0 := by
        rw [h_loc_11266, h_loc_21959, map_one, wed_100]; ring
      rw [e]; exact J'.zero_mem
    · intro a b ha hb
      have e : h_mem_1711 (a + b) - h_loc_19751 (a + b) - h_loc_19751 (d1 (a + b)) * u - h_loc_19751 (d2 (a + b)) * v =
          (h_mem_1711 a - h_loc_19751 a - h_loc_19751 (d1 a) * u - h_loc_19751 (d2 a) * v) +
            (h_mem_1711 b - h_loc_19751 b - h_loc_19751 (d1 b) * u - h_loc_19751 (d2 b) * v) := by
        simp only [map_add]; ring
      rw [e]; exact J'.add_mem ha hb
    · intro a b ha hb
      have e : h_mem_1711 (a * b) - h_loc_19751 (a * b) - h_loc_19751 (d1 (a * b)) * u - h_loc_19751 (d2 (a * b)) * v =
          h_loc_19751 a * (h_mem_1711 b - h_loc_19751 b - h_loc_19751 (d1 b) * u - h_loc_19751 (d2 b) * v) +
            h_loc_19751 b * (h_mem_1711 a - h_loc_19751 a - h_loc_19751 (d1 a) * u - h_loc_19751 (d2 a) * v) +
            (h_mem_1711 a - h_loc_19751 a) * (h_mem_1711 b - h_loc_19751 b) := by
        simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]; ring
      rw [e]
      exact J'.add_mem (J'.add_mem (J'.mul_mem_left _ hb) (J'.mul_mem_left _ ha))
        (h_le_2654 _ _ (hδ a) (hδ b))
    · intro a s hs h_le_313 h_arg_8541
      have e : h_loc_19751 s * (h_mem_1711 a - h_loc_19751 a - h_loc_19751 (d1 a) * u - h_loc_19751 (d2 a) * v) =
          (h_mem_1711 (a * s) - h_loc_19751 (a * s) - h_loc_19751 (d1 (a * s)) * u - h_loc_19751 (d2 (a * s)) * v) -
            h_loc_19751 a * (h_mem_1711 s - h_loc_19751 s - h_loc_19751 (d1 s) * u - h_loc_19751 (d2 s) * v) -
            (h_mem_1711 a - h_loc_19751 a) * (h_mem_1711 s - h_loc_19751 s) := by
        simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]; ring
      rw [← Ideal.unit_mul_mem_iff_mem _ (hs.map h_loc_19751), e]
      exact J'.sub_mem (J'.sub_mem h_arg_8541 (J'.mul_mem_left _ h_le_313)) (h_le_2654 _ _ (hδ a) (hδ s))
  have h_le_771 : v ∈ J' := by
    have h := hE l
    rw [hl, h1l, map_zero, sub_self, zero_mul, sub_zero, zero_sub, neg_mem_iff] at h
    exact (Ideal.unit_mul_mem_iff_mem _ (h_loc_3173.map h_loc_19751)).1 h
  have h_mem_1419 : u ∈ J' := by
    have h := hE hh
    rw [h_loc_12741, sub_self, zero_sub] at h
    have e : h_loc_19751 (d1 hh) * u = -(-(h_loc_19751 (d1 hh) * u) - h_loc_19751 (d2 hh) * v) - h_loc_19751 (d2 hh) * v := by ring
    refine (Ideal.unit_mul_mem_iff_mem _ (h_arg_2172.map h_loc_19751)).1 ?_
    rw [e]; exact J'.sub_mem (J'.neg_mem h) (J'.mul_mem_left _ h_le_771)
  intro b
  have e : h_mem_1711 b - h_loc_19751 b = (h_mem_1711 b - h_loc_19751 b - h_loc_19751 (d1 b) * u - h_loc_19751 (d2 b) * v) + h_loc_19751 (d1 b) * u +
      h_loc_19751 (d2 b) * v := by ring
  rw [e]; exact J'.add_mem (J'.add_mem (hE b) (J'.mul_mem_left _ h_mem_1419)) (J'.mul_mem_left _ h_le_771)

end Ring

section Sums

theorem truncated_taylor_identity {A O : Type} [CommRing A] [CommRing O] (ana_102 : Derivation ℤ A A)
    (α : A →+* O) (t : O) (k : ℕ) (b : A) (hb : ana_102 b = 0) :
    ∑ j ∈ Finset.range (k + 1), α ((⇑ana_102)^[j] b) * t ^ j * Ring.inverse (j.factorial : O) = α b := by
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [Function.iterate_succ_apply, hb, residue_matrix_condition_6.G.WeierstrassReduction.jet_vanishing_transfer, map_zero, zero_mul, zero_mul]]
  simp

theorem iterated_derivation_taylor_term_identity {A O : Type} [CommRing A] [CommRing O] (ana_102 : Derivation ℤ A A)
    (α : A →+* O) (t : O) (k : ℕ) (b : A) (hb : ana_102 b = 1) :
    ∑ j ∈ Finset.range (k + 2), α ((⇑ana_102)^[j] b) * t ^ j * Ring.inverse (j.factorial : O) =
      α b + t := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hb,
      Derivation.map_one_eq_zero, residue_matrix_condition_6.G.WeierstrassReduction.jet_vanishing_transfer, map_zero, zero_mul, zero_mul]]
  simp [hb]
  ring

theorem affine_point_congr_2 {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {x y x' y' : E}
    (h : W.Nonsingular x y) (h' : W.Nonsingular x' y') (ex : x = x') (specialize_coefficients : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst ex; subst specialize_coefficients; rfl

end Sums

section congruent_at_prime

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

theorem local_weierstrass_derivation_estimate {x1 mixed_anticommutator_eq_scaled_delta : F} {hx : x1 ∈ local_valuation_ring w} {hy : mixed_anticommutator_eq_scaled_delta ∈ local_valuation_ring w} (N k : ℕ) (val_151 : 1 ≤ k)
    (β : weighted_polynomial_submodule_of_lattice_pairs (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy →+* local_valuation_ring w)
    (ana_102 d1 exists_gl_of_dyadic_inverse : Derivation ℤ (weighted_polynomial_submodule_of_lattice_pairs (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) (weighted_polynomial_submodule_of_lattice_pairs (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy))
    (h_mem_716 : local_valuation_ring w) (exc_101 : (h_mem_716 : F) ≠ 0) (htm : h_mem_716 ∈ IsLocalRing.maximalIdeal (local_valuation_ring w))
    (h_mem_1748 : h_mem_716 = β (legendre_parameter (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) - scaling_eq_zero_of_mul_vec_eq_zero (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy (legendre_parameter (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy))
    (ψ : weighted_polynomial_submodule_of_lattice_pairs (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy →+* local_valuation_ring w ⧸ Ideal.span {h_mem_716 ^ k})
    (hψ : ∀ b, ψ b = Ideal.Quotient.mk _ (∑ j ∈ Finset.range k,
      scaling_eq_zero_of_mul_vec_eq_zero (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy ((⇑ana_102)^[j] b) * h_mem_716 ^ j * Ring.inverse (j.factorial : local_valuation_ring w)))
    (h_mem_981 : ∀ b, β b - scaling_eq_zero_of_mul_vec_eq_zero (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy b ∈ IsLocalRing.maximalIdeal (local_valuation_ring w))
    (h_loc_24742 : ∀ c : local_valuation_ring w, β (algebraMap (local_valuation_ring w) _ c) = c) (h_loc_14427 : β (weighted_polynomial_element_1 (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy N) = 0)
    (derivation_mem_2 : integral_derivation_condition_2 (O := local_valuation_ring w) ana_102) (h_loc_19869 : ana_102 (legendre_parameter (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) = 1)
    (h_arg_10634 : ana_102 (weighted_polynomial_element_1 (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy N) = 0)
    (h_loc_16410 : scaling_eq_zero_of_mul_vec_eq_zero (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_element_1 (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy N) = 0)
    (h_le_575 : integral_derivation_condition_2 (O := local_valuation_ring w) d1) (h1x : d1 (weighted_polynomial_element (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) = 2 * shi_101 (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy)
    (h_loc_11266 : d1 (shi_101 (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) = transform_weighted_polynomial (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_element (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy))
    (h1l : d1 (legendre_parameter (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) = 0) (h_arg_2172 : IsUnit (d1 (weighted_polynomial_element_1 (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy N)))
    (h_loc_23048 : integral_derivation_condition_2 (O := local_valuation_ring w) exists_gl_of_dyadic_inverse) (h_loc_14533 : exists_gl_of_dyadic_inverse (weighted_polynomial_element (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) = 0)
    (h_loc_6452 : exists_gl_of_dyadic_inverse (shi_101 (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) = 1) (h_loc_3173 : IsUnit (exists_gl_of_dyadic_inverse (legendre_parameter (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy)))
    (hy2 : IsUnit (2 * shi_101 (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy)) (b : weighted_polynomial_submodule_of_lattice_pairs (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) :
    β b - ∑ j ∈ Finset.range k, scaling_eq_zero_of_mul_vec_eq_zero (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy ((⇑ana_102)^[j] b) * h_mem_716 ^ j *
      Ring.inverse (j.factorial : local_valuation_ring w) ∈ Ideal.span {h_mem_716 ^ k} := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hbase : ∀ b, (Ideal.Quotient.mk (Ideal.span {h_mem_716 ^ (k' + 1)})).comp β b - ψ b ∈ (valuation_filtration_ideal w 1).map (Ideal.Quotient.mk (Ideal.span {h_mem_716 ^ (k' + 1)})) := by
    intro b
    rw [RingHom.comp_apply, hψ, ← map_sub]
    apply Ideal.mem_map_of_mem
    apply mem_first_valuation_ideal_of_mem_maximal
    rw [Finset.sum_range_succ']
    have hs : ∑ j ∈ Finset.range k', scaling_eq_zero_of_mul_vec_eq_zero (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy ((⇑ana_102)^[j + 1] b) * h_mem_716 ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : local_valuation_ring w) ∈ IsLocalRing.maximalIdeal (local_valuation_ring w) :=
      Ideal.sum_mem _ fun j _ => by
        rw [pow_succ]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ htm))
    have e : β b - (∑ j ∈ Finset.range k', scaling_eq_zero_of_mul_vec_eq_zero (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy ((⇑ana_102)^[j + 1] b) * h_mem_716 ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : local_valuation_ring w) + scaling_eq_zero_of_mul_vec_eq_zero (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy ((⇑ana_102)^[0] b) * h_mem_716 ^ 0 *
        Ring.inverse ((0 : ℕ).factorial : local_valuation_ring w)) = (β b - scaling_eq_zero_of_mul_vec_eq_zero (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy b) -
        ∑ j ∈ Finset.range k', scaling_eq_zero_of_mul_vec_eq_zero (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy ((⇑ana_102)^[j + 1] b) * h_mem_716 ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : local_valuation_ring w) := by
      simp; ring
    rw [e]; exact Ideal.sub_mem _ (h_mem_981 b) hs
  have szp_100 : ∀ i, 1 ≤ i → ∀ b, (Ideal.Quotient.mk (Ideal.span {h_mem_716 ^ (k' + 1)})).comp β b - ψ b ∈
      (valuation_filtration_ideal w i).map (Ideal.Quotient.mk (Ideal.span {h_mem_716 ^ (k' + 1)})) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact hbase
    | succ i hi ih =>
      refine con_101 ((Ideal.Quotient.mk (Ideal.span {h_mem_716 ^ (k' + 1)})).comp β) ψ _ _ ?_ ih ?_ d1 exists_gl_of_dyadic_inverse h_le_575 h_loc_23048 h1x h_loc_11266 h_loc_14533 h_loc_6452
        hy2 (legendre_parameter (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) (weighted_polynomial_element_1 (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy N) ?_ h1l h_loc_3173 ?_ h_arg_2172
      · intro a c ha hc
        obtain ⟨a', ha', rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ha
        obtain ⟨c', hc', rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hc
        rw [← map_mul]; exact Ideal.mem_map_of_mem _ (mul_mem_succ_valuation_ideal w hi ha' hc')
      · intro c
        rw [RingHom.comp_apply, h_loc_24742, hψ, truncated_taylor_identity _ _ _ _ _ (derivation_mem_2 c), evaluation_algebra_map_eq_self]
      · rw [RingHom.comp_apply, hψ]
        refine Ideal.Quotient.eq.2 ?_
        rcases k' with _ | k''
        · simp only [zero_add, Finset.sum_range_one, Function.iterate_zero, id, pow_zero,
            Nat.factorial_zero, Nat.cast_one, Ring.inverse_one, mul_one, ← h_mem_1748]
          exact Ideal.subset_span (by simp)
        · rw [iterated_derivation_taylor_term_identity _ _ _ _ _ h_loc_19869, show β (legendre_parameter (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) - (scaling_eq_zero_of_mul_vec_eq_zero (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy (legendre_parameter (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) + h_mem_716) = 0 by rw [h_mem_1748]; ring]
          exact Ideal.zero_mem _
      · rw [RingHom.comp_apply, hψ, h_loc_14427, truncated_taylor_identity _ _ _ _ _ h_arg_10634, h_loc_16410]
  obtain ⟨n, hn1, hn⟩ := exists_valuation_ideal_le_span_pow w h_mem_716 exc_101 (k' + 1)
  obtain ⟨a, ha, hae⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (szp_100 n hn1 b)
  have h0 : (Ideal.Quotient.mk (Ideal.span {h_mem_716 ^ (k' + 1)})) (β b) - ψ b = 0 := by
    rw [← RingHom.comp_apply (Ideal.Quotient.mk (Ideal.span {h_mem_716 ^ (k' + 1)})) β, ← hae]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hn a ha)
  rw [hψ, ← map_sub] at h0
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

end congruent_at_prime

end

end residue_matrix_condition_6.L.DedekindWeierstrassCurve

namespace residue_matrix_condition_6.L

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.L.DedekindWeierstrassCurve NumberField IsDedekindDomain

theorem nondegenerate_matrix_of_valuation_conditions (h_arg_9467 : weierstrass_integrality_condition_2) (h_arg_12784 : weierstrass_reduction_property) (h_arg_5622 : integral_derivation_at_torsion_point) : nondegenerate_matrix_conditions := by
  intro F _ _ _ w N k analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta l' h_arg_12999 h_arg_7165 h h' polynomial_valuation_data h_loc_11950 h_loc_24133 h_loc_3403 h_le_4175 hwk h_lt_1295 h_arg_7341 h_arg_11716
    h_arg_14612 hdx hdy eva_108
  have hle : ∀ n : ℕ, Core.finite_place_absolute_value w (n : F) ≤ 1 := fun n =>
    NumberField.HeightOneSpectrum.adicAbv_natCast_le_one F w n
  have h_le_4976 : Core.finite_place_absolute_value w 2 ≤ 1 := by
    have := hle 2; rwa [Nat.cast_ofNat] at this
  have h2 : Core.finite_place_absolute_value w 2 = 1 := left_norm_eq_one_of_product w h_loc_3403 h_le_4976 (hle N)
  have hN1 : Core.finite_place_absolute_value w (N : F) = 1 := left_norm_eq_one_of_product w (by rwa [mul_comm] at h_loc_3403) (hle N) h_le_4976
  have h_mem_1740 : valuation_subring_power_condition (local_valuation_ring w) analytic_at_of_local_condition N := ⟨(valuation_eq_one_iff_finite_abs_eq_one w _).2 h_loc_3403, (valuation_eq_one_iff_finite_abs_eq_one w _).2 h_le_4175,
    (valuation_eq_one_iff_finite_abs_eq_one w _).2 h_lt_1295, (valuation_eq_one_iff_finite_abs_eq_one w _).2 h_arg_7341⟩
  obtain ⟨hx, hy, -, -, hy2, -, hxx, hlo_200, hmul⟩ := h_arg_9467 F analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta h N (local_valuation_ring w) polynomial_valuation_data h_loc_11950 h_mem_1740
  obtain ⟨d1, h_le_575, h1x, h_loc_11266, h1l, -, h_loc_16410, -, h_arg_2172⟩ :=
    h_arg_12784 F analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta h N (local_valuation_ring w) polynomial_valuation_data h_loc_11950 h_mem_1740 hx hy
  obtain ⟨⟨ana_102, derivation_mem_2, h_loc_19869, h_arg_10634⟩, hΦ⟩ := h_arg_5622 F analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta h N (local_valuation_ring w) polynomial_valuation_data h_loc_11950 h_mem_1740 hx hy
  obtain ⟨-, -, -, -, -, h_loc_16179⟩ := hΦ ana_102 derivation_mem_2 h_loc_19869 h_arg_10634
  have hc : ∀ (i : Fin 5) (j : ℕ),
      ((scaling_eq_zero_of_mul_vec_eq_zero (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy ((⇑ana_102)^[j] (five_weighted_elements (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy N i)) : local_valuation_ring w) : F) =
        MvPolynomial.aeval (has_deriv_at_matrix_subst analytic_at_of_local_condition (AddSubgroup.zmultiples (Point.some x1 mixed_anticommutator_eq_scaled_delta h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) := by
    intro i j
    have e := congrArg (PowerSeries.coeff j) (h_loc_16179 i)
    simp only [residue_matrix_condition_6.G.derivation_taylor_series, PowerSeries.coeff_mk, RingHom.comp_apply] at e
    exact smul_right_injective F (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j))) e
  have h_mem_663 : h_arg_12999 - x1 ∈ local_valuation_ring w := le_of_lt ((finite_abs_lt_one_iff_valuation_lt_one w _).1 hdx)
  have h_mem_548 : h_arg_7165 - mixed_anticommutator_eq_scaled_delta ∈ local_valuation_ring w := le_of_lt ((finite_abs_lt_one_iff_valuation_lt_one w _).1 hdy)
  have hx' : h_arg_12999 ∈ local_valuation_ring w := by simpa using (local_valuation_ring w).add_mem _ _ hx h_mem_663
  have hy' : h_arg_7165 ∈ local_valuation_ring w := by simpa using (local_valuation_ring w).add_mem _ _ hy h_mem_548
  have h_le_8669 : (⟨h_arg_12999, hx'⟩ : local_valuation_ring w) - ⟨x1, hx⟩ ∈ IsLocalRing.maximalIdeal (local_valuation_ring w) :=
    (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).2 ((finite_abs_lt_one_iff_valuation_lt_one w _).1 hdx)
  have h_loc_12911 : (⟨h_arg_7165, hy'⟩ : local_valuation_ring w) - ⟨mixed_anticommutator_eq_scaled_delta, hy⟩ ∈ IsLocalRing.maximalIdeal (local_valuation_ring w) :=
    (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).2 ((finite_abs_lt_one_iff_valuation_lt_one w _).1 hdy)
  have hres : (IsLocalRing.residue (local_valuation_ring w)).comp (is_term_eval (local_valuation_ring w) h_arg_12999 h_arg_7165 hx' hy') =
      (IsLocalRing.residue (local_valuation_ring w)).comp (is_term_eval (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) := by
    refine MvPolynomial.ringHom_ext (fun c => by simp [is_term_eval]) (fun i => ?_)
    fin_cases i
    · simp only [RingHom.comp_apply, is_term_eval, MvPolynomial.eval_X]
      exact Ideal.Quotient.eq.2 h_le_8669
    · simp only [RingHom.comp_apply, is_term_eval, MvPolynomial.eval_X]
      exact Ideal.Quotient.eq.2 h_loc_12911
  obtain ⟨β, hβ⟩ : ∃ β : weighted_polynomial_submodule_of_lattice_pairs (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy →+* local_valuation_ring w,
      ∀ p, β (algebraMap _ _ p) = is_term_eval (local_valuation_ring w) h_arg_12999 h_arg_7165 hx' hy' p :=
    ⟨IsLocalization.lift (M := (matrix_tuple_value (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy).primeCompl)
      (g := is_term_eval (local_valuation_ring w) h_arg_12999 h_arg_7165 hx' hy') fun u =>
        (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => u.2 (RingHom.mem_ker.2 (by
          exact (RingHom.congr_fun hres u).symm.trans h0)),
     fun p => IsLocalization.lift_eq _ _⟩
  have h_loc_24742 : ∀ c : local_valuation_ring w, β (algebraMap (local_valuation_ring w) _ c) = c := fun c => by
    rw [weighted_constant_mem, hβ]; simp [is_term_eval]
  have h_loc_16566 : β (weighted_polynomial_element (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) = ⟨h_arg_12999, hx'⟩ := by rw [weighted_polynomial_element, hβ]; simp [is_term_eval]
  have h_loc_4736 : β (shi_101 (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) = ⟨h_arg_7165, hy'⟩ := by rw [shi_101, hβ]; simp [is_term_eval]
  have h_mem_981 : ∀ b, β b - scaling_eq_zero_of_mul_vec_eq_zero (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy b ∈ IsLocalRing.maximalIdeal (local_valuation_ring w) := by
    have e : (IsLocalRing.residue (local_valuation_ring w)).comp β =
        (IsLocalRing.residue (local_valuation_ring w)).comp (scaling_eq_zero_of_mul_vec_eq_zero (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) := by
      refine IsLocalization.ringHom_ext (matrix_tuple_value (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy).primeCompl (RingHom.ext fun p => ?_)
      simp only [RingHom.comp_apply, hβ, map_term_eval]
      exact RingHom.congr_fun hres p
    intro b; exact Ideal.Quotient.eq.1 (RingHom.congr_fun e b)
  obtain ⟨α, hα⟩ : ∃ α : weighted_polynomial_submodule_of_lattice_pairs (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy →+* F, α = (algebraMap (local_valuation_ring w) F).comp β :=
    ⟨_, rfl⟩
  have h_loc_5756 : ∀ b, α b = (β b : F) := fun b => by rw [hα]; rfl
  have hαx : α (weighted_polynomial_element (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) = h_arg_12999 := by rw [h_loc_5756, h_loc_16566]
  have h_loc_5750 : α (shi_101 (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) = h_arg_7165 := by rw [h_loc_5756, h_loc_4736]
  have hxx' : h_arg_12999 * (h_arg_12999 - 1) ≠ 0 := by
    have := (hxx.map α).ne_zero
    rwa [map_mul, map_sub, map_one, hαx] at this
  have h_integrable_19 : α (legendre_parameter (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) = l' := by
    have e : α (legendre_parameter (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) = h_arg_12999 - h_arg_7165 ^ 2 * (h_arg_12999 * (h_arg_12999 - 1))⁻¹ := by
      rw [legendre_parameter, map_sub, map_mul, map_pow, map_ring_inverse α hxx, map_mul, map_sub, map_one, hαx, h_loc_5750]
    have heq := h'.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [MarkedLabel, exists_adjoin_generator_smul_sq] at heq
    have h_loc_14592 : h_arg_7165 ^ 2 = h_arg_12999 * (h_arg_12999 - 1) * (h_arg_12999 - l') := by linear_combination heq
    rw [e, h_loc_14592, mul_comm (h_arg_12999 * (h_arg_12999 - 1)) (h_arg_12999 - l'), mul_assoc, mul_inv_cancel₀ hxx', mul_one]
    ring
  subst h_integrable_19
  have h_exists_164 : ∀ i, 0 < i → i < N → ∃ hi : (MarkedLabel (α (legendre_parameter (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy))).toAffine.Nonsingular
      (α (weighted_polynomial_pairs (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy i).1) (α (weighted_polynomial_pairs (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy i).2),
      Point.some _ _ hi = i • Point.some h_arg_12999 h_arg_7165 h' := by
    intro i mul_vec_mem_kernel nonnegative_scale_3
    obtain ⟨h1, hi, e⟩ := hmul F α i mul_vec_mem_kernel nonnegative_scale_3
    exact ⟨hi, by rw [e, affine_point_congr_2 h1 h' hαx h_loc_5750]⟩
  have h_loc_15161 : ∀ i, 0 < i → i < N →
      definable_exists_of_reindexing (i • Point.some h_arg_12999 h_arg_7165 h') = α (weighted_polynomial_pairs (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy i).1 := by
    intro i mul_vec_mem_kernel nonnegative_scale_3; obtain ⟨hi, e⟩ := h_exists_164 i mul_vec_mem_kernel nonnegative_scale_3; rw [← e]; rfl
  have h_loc_4140 : ∀ b : weighted_polynomial_submodule_of_lattice_pairs (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy,
      Core.finite_place_absolute_value w (algebraMap (local_valuation_ring w) F (scaling_eq_zero_of_mul_vec_eq_zero (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy b)) = 1 → IsUnit b :=
    fun b hb => is_unit_of_scaling_is_unit b (local_unit_of_absolute_value_one w _ hb)
  have hu2 : IsUnit (2 : weighted_polynomial_submodule_of_lattice_pairs (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) :=
    h_loc_4140 _ (by rw [map_ofNat, map_ofNat]; exact h2)
  have hu3 : IsUnit (3 : weighted_polynomial_submodule_of_lattice_pairs (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) :=
    h_loc_4140 _ (by rw [map_ofNat, map_ofNat]; exact h_le_4175)
  have h_loc_12846 : IsUnit (N : weighted_polynomial_submodule_of_lattice_pairs (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) :=
    h_loc_4140 _ (by rw [map_natCast, map_natCast]; exact hN1)
  have hul : IsUnit (legendre_parameter (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) :=
    h_loc_4140 _ (by rw [ValuationSubring.algebraMap_apply, hlo_200]; exact h_lt_1295)
  have h_loc_19773 : IsUnit (legendre_parameter (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy - 1) := h_loc_4140 _ (by
    rw [map_sub, map_one, map_sub, map_one, ValuationSubring.algebraMap_apply, hlo_200]
    have e := (NumberField.HeightOneSpectrum.adicAbv F w).map_sub (1 : F) analytic_at_of_local_condition
    show NumberField.HeightOneSpectrum.adicAbv F w (analytic_at_of_local_condition - 1) = 1
    rw [← e]; exact h_arg_7341)
  have h_loc_5509 := weierstrass_specialization_of_unit_conditions α N (by omega) hu2 hu3 h_loc_12846 hul h_loc_19773 h_arg_12999 h_arg_7165 h' h_loc_24133 h_loc_15161
  have h_loc_16148 : α (weighted_polynomial_element_1 (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy N) = 0 := by
    obtain ⟨hi, e⟩ := h_exists_164 (N - 1) (by omega) (by omega)
    have hneg : (N - 1) • Point.some h_arg_12999 h_arg_7165 h' = -Point.some h_arg_12999 h_arg_7165 h' := by
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← succ_nsmul, Nat.sub_add_cancel (by omega), ← h_loc_24133, addOrderOf_nsmul_eq_zero]
    rw [hneg, Point.neg_some] at e
    have ex := (Point.some.inj e).1
    rw [weighted_polynomial_element_1, map_sub, ex, hαx, sub_self]
  have h_loc_14427 : β (weighted_polynomial_element_1 (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy N) = 0 := Subtype.ext (by rw [← h_loc_5756, h_loc_16148]; rfl)
  obtain ⟨h_mem_716, h_mem_1748⟩ : ∃ h_mem_716 : local_valuation_ring w, h_mem_716 = β (legendre_parameter (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) -
      scaling_eq_zero_of_mul_vec_eq_zero (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy (legendre_parameter (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) := ⟨_, rfl⟩
  have htF : (h_mem_716 : F) = α (legendre_parameter (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) - analytic_at_of_local_condition := by rw [h_mem_1748, ← hlo_200, h_loc_5756]; rfl
  have htm : h_mem_716 ∈ IsLocalRing.maximalIdeal (local_valuation_ring w) := h_mem_1748 ▸ h_mem_981 _
  have exc_101 : (h_mem_716 : F) ≠ 0 := by rw [htF]; exact sub_ne_zero.2 eva_108
  have hk : IsUnit (k.factorial : local_valuation_ring w) := local_unit_of_absolute_value_one w _ (by
    rw [show ((k.factorial : local_valuation_ring w) : F) = (k.factorial : F) from
      map_natCast (algebraMap (local_valuation_ring w) F) _]; exact hwk)
  obtain ⟨ψ, hψ⟩ := residue_matrix_condition_6.G.finite_ideal_criterion_2 (weighted_polynomial_submodule_of_lattice_pairs (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) (local_valuation_ring w) ana_102 (scaling_eq_zero_of_mul_vec_eq_zero (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy)
    h_mem_716 k hk
  obtain ⟨exists_gl_of_dyadic_inverse, hdy, -⟩ := residue_matrix_condition_6.G.modular_ring_condition_holds ℤ (MvPolynomial (Fin 2) (local_valuation_ring w)) (weighted_polynomial_submodule_of_lattice_pairs (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy)
    (matrix_tuple_value (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy).primeCompl ((MvPolynomial.pderiv 1).restrictScalars ℤ)
  have h_loc_14533 : exists_gl_of_dyadic_inverse (weighted_polynomial_element (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) = 0 := by rw [weighted_polynomial_element, hdy]; simp
  have h_loc_6452 : exists_gl_of_dyadic_inverse (shi_101 (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) = 1 := by rw [shi_101, hdy]; simp
  have h_loc_23048 : integral_derivation_condition_2 (O := local_valuation_ring w) exists_gl_of_dyadic_inverse := fun c => by rw [weighted_constant_mem, hdy]; simp
  have h_loc_3173 : IsUnit (exists_gl_of_dyadic_inverse (legendre_parameter (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy)) := by
    have hinv : exists_gl_of_dyadic_inverse (Ring.inverse (weighted_polynomial_element (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy * (weighted_polynomial_element (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy - 1))) = 0 :=
      derivation_inverse_eq_zero exists_gl_of_dyadic_inverse hxx (by
        rw [Derivation.leibniz, map_sub, h_loc_14533, Derivation.map_one_eq_zero]; simp)
    have e : exists_gl_of_dyadic_inverse (legendre_parameter (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy) = -(2 * shi_101 (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy *
        Ring.inverse (weighted_polynomial_element (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy * (weighted_polynomial_element (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy - 1))) := by
      rw [legendre_parameter, map_sub, Derivation.leibniz, Derivation.leibniz_pow, hinv, h_loc_14533, h_loc_6452]; simp; ring
    rw [e]; exact (hy2.mul (isUnit_ringInverse.2 hxx)).neg
  have hcong : ∀ b, β b - ∑ j ∈ Finset.range k, scaling_eq_zero_of_mul_vec_eq_zero (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy ((⇑ana_102)^[j] b) * h_mem_716 ^ j *
      Ring.inverse (j.factorial : local_valuation_ring w) ∈ Ideal.span {h_mem_716 ^ k} := by
    rcases Nat.eq_zero_or_pos k with matrix_comparison_of_local_data | val_151
    · subst matrix_comparison_of_local_data; intro b; simp
    exact local_weierstrass_derivation_estimate w N k val_151 β ana_102 d1 exists_gl_of_dyadic_inverse h_mem_716 exc_101 htm h_mem_1748 ψ hψ h_mem_981 h_loc_24742 h_loc_14427 derivation_mem_2 h_loc_19869 h_arg_10634 h_loc_16410
      h_le_575 h1x h_loc_11266 h1l (is_unit_of_scaling_is_unit _ h_arg_2172) h_loc_23048 h_loc_14533 h_loc_6452 h_loc_3173 hy2
  have h_loc_4658 : ∀ i, has_deriv_at_matrix_subst analytic_at_of_local_condition (AddSubgroup.zmultiples (Point.some x1 mixed_anticommutator_eq_scaled_delta h)) i =
      ((scaling_eq_zero_of_mul_vec_eq_zero (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy (five_weighted_elements (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy N i) : local_valuation_ring w) : F) := by
    intro i; have e := hc i 0
    simp only [Function.iterate_zero, id, MvPolynomial.aeval_X] at e; exact e.symm
  have h_loc_10768 : ∀ i, has_deriv_at_matrix_subst (α (legendre_parameter (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy)) (AddSubgroup.zmultiples (Point.some h_arg_12999 h_arg_7165 h')) i =
      ((β (five_weighted_elements (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy N i) : local_valuation_ring w) : F) := fun i => by rw [← h_loc_5509, h_loc_5756]
  have tan_101 : has_deriv_at_matrix_subst (α (legendre_parameter (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy)) (AddSubgroup.zmultiples (Point.some h_arg_12999 h_arg_7165 h')) 0 -
      has_deriv_at_matrix_subst analytic_at_of_local_condition (AddSubgroup.zmultiples (Point.some x1 mixed_anticommutator_eq_scaled_delta h)) 0 = (h_mem_716 : F) := by
    rw [htF]; simp [has_deriv_at_matrix_subst]
  unfold Core.local_taylor_congruence
  refine ⟨fun i => ?_, fun i => ?_, ?_, fun i _ => ?_⟩
  · rw [h_loc_4658]; exact (scaling_eq_zero_of_mul_vec_eq_zero (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy _).2
  · rw [h_loc_10768]; exact (β _).2
  · rw [tan_101]
    exact (finite_abs_lt_one_iff_valuation_lt_one w _).2 ((Valuation.mem_maximalIdeal_iff (v := w.valuation F)).1 htm)
  · rw [tan_101]
    obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.1 (hcong (five_weighted_elements (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy N i))
    have h_loc_9746 : algebraMap (local_valuation_ring w) F (∑ j ∈ Finset.range k, scaling_eq_zero_of_mul_vec_eq_zero (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy
        ((⇑ana_102)^[j] (five_weighted_elements (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy N i)) * h_mem_716 ^ j * Ring.inverse (j.factorial : local_valuation_ring w)) =
        ∑ j ∈ Finset.range k, MvPolynomial.aeval (has_deriv_at_matrix_subst analytic_at_of_local_condition (AddSubgroup.zmultiples (Point.some x1 mixed_anticommutator_eq_scaled_delta h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) * (h_mem_716 : F) ^ j / (j.factorial : F) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_mul, map_mul, map_pow,
        map_ring_inverse _ (residue_matrix_condition_6.G.WeierstrassReduction.is_unit_factorial_of_le hk (by simp at hj; omega)), map_natCast,
        div_eq_mul_inv, ValuationSubring.algebraMap_apply, ValuationSubring.algebraMap_apply, hc i j]
    have e : has_deriv_at_matrix_subst (α (legendre_parameter (local_valuation_ring w) x1 mixed_anticommutator_eq_scaled_delta hx hy)) (AddSubgroup.zmultiples (Point.some h_arg_12999 h_arg_7165 h')) i -
        ∑ j ∈ Finset.range k, MvPolynomial.aeval (has_deriv_at_matrix_subst analytic_at_of_local_condition (AddSubgroup.zmultiples (Point.some x1 mixed_anticommutator_eq_scaled_delta h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) * (h_mem_716 : F) ^ j / (j.factorial : F) =
        (c : F) * (h_mem_716 : F) ^ k := by
      rw [h_loc_10768, ← h_loc_9746]
      have := congrArg (algebraMap (local_valuation_ring w) F) hc'
      rw [map_mul, map_pow, map_sub] at this
      simp only [ValuationSubring.algebraMap_apply] at this ⊢
      rw [← this]
    rw [e]
    simp only [Core.finite_place_absolute_value, map_mul, map_pow]
    have val_151 : NumberField.HeightOneSpectrum.adicAbv F w (k.factorial : F) = 1 := hwk
    have hc1 : NumberField.HeightOneSpectrum.adicAbv F w (c : F) ≤ 1 := (finite_place_le_one_iff_valuation_le_one w _).2 c.2
    rw [val_151, one_mul]
    exact mul_le_of_le_one_left (pow_nonneg (AbsoluteValue.nonneg _ _) _) hc1

theorem nondegenerate_matrix_conditions_hold : residue_matrix_condition_6.L.nondegenerate_matrix_conditions := nondegenerate_matrix_of_valuation_conditions local_valuation_field_condition weierstrass_reduction_of_point_order weierstrass_valuation_condition_holds

end residue_matrix_condition_6.L
