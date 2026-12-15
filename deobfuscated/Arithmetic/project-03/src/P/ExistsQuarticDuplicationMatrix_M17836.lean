module

public import P.ValuationUnitChart_M63323
public import P.MvPolynomialMulBoundedAdd_M21302
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10.cone_evaluation_after_clearing_minors

open w_arith.V.EffectiveForm_1 number_field_absolute_value_condition_33.IntegralSpecialization

section Bezout
open Polynomial

variable {R : Type} [CommRing R]

theorem exists_resultant_bezout_coeffs (f g : R[X]) {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hm : 0 < m) :
    ∃ p q : R[X], f * p + g * q = C (f.resultant g m n) ∧ q.natDegree < m ∧
      ∀ k, ∃ c : Fin (m + n) → R, (∀ i, c i = 0 ∨ c i = 1) ∧
        q.coeff k = ∑ i, (sylvester f g m n).adjugate i ⟨0, by omega⟩ * c i := by
  classical
  let one : R[X]_(m + n) := degreeLT.basis R (m + n) ⟨0, by omega⟩
  have bounded_field_representation_one : (one : R[X]) = 1 := by simp [one]
  let V := adjSylvester (m := m) (n := n) f g one
  have hV : V = ∑ i, (sylvester f g m n).adjugate i ⟨0, by omega⟩ • degreeLT.basisProd R m n i := by
    simp only [V, adjSylvester, one, Matrix.toLin_self]
    rfl
  have local_valuation_transfer_of_variable_family : f * (V.2 : R[X]) + g * (V.1 : R[X]) = C (f.resultant g m n) := by
    have h := congr(($(sylveserMap_comp_adjSylvester f g hf hg) one).1)
    simpa [V, bounded_field_representation_one, Algebra.smul_def] using h
  refine ⟨V.2, V.1, local_valuation_transfer_of_variable_family, ?_, fun k => ⟨fun i => ((degreeLT.basisProd R m n i).1 : R[X]).coeff k, fun i => ?_, ?_⟩⟩
  · have h1 := V.1.2
    rw [mem_degreeLT] at h1
    by_cases h0 : (V.1 : R[X]) = 0
    · rw [h0, natDegree_zero]; exact hm
    · exact (natDegree_lt_iff_degree_lt h0).2 h1
  · induction i using Fin.addCases with
    | left j =>
      simp only [degreeLT.basisProd_castAdd, degreeLT.basis_val, coeff_X_pow]
      split_ifs <;> simp
    | right j => simp [degreeLT.basisProd_natAdd]
  · rw [hV]
    simp only [Prod.fst_sum, Prod.smul_fst, Submodule.coe_sum, Submodule.coe_smul, finset_sum_coeff, coeff_smul,
      smul_eq_mul]

end Bezout

open MvPolynomial

section CommonModulusApproximation_1
variable {σ : Type}

theorem bounded_sum_of_card_le_pow_two {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded_1 g (f i)) :
    Bounded_1 (g + s.card) (∑ i ∈ s, f i) :=
  ((bombieri_lang_height_conjecture_holds_1 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem height_polynomial_bound_mono {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)} (hq : height_polynomial_bound g q) :
    height_polynomial_bound g' q :=
  ⟨hq.1.trans h, fun k => bounded_of_lift h (hq.2 k)⟩

theorem height_bound_option_product {g g' : ℕ} {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : height_polynomial_bound g P)
    (hQ : height_polynomial_bound g' Q) : height_polynomial_bound (2 * (g + g') + 1) (P * Q) := by
  classical
  have exists_weighted_homogeneous_monic_relation : (P * Q).natDegree ≤ g + g' := Polynomial.natDegree_mul_le.trans (add_le_add hP.1 hQ.1)
  refine ⟨exists_weighted_homogeneous_monic_relation.trans (by omega), fun k => ?_⟩
  by_cases hk : k ≤ g + g'
  · rw [Polynomial.coeff_mul]
    refine bounded_of_lift ?_ (bounded_sum_of_card_le_pow_two _ _ fun x _ => mv_polynomial_mul_bounded_add (hP.2 x.1) (hQ.2 x.2))
    rw [Finset.Nat.card_antidiagonal]
    omega
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact bounded_zero_1 _

theorem bounded_homogeneous_component {g : ℕ} {φ : MvPolynomial σ ℤ} (h : Bounded_1 g φ) (j : ℕ) :
    Bounded_1 g (homogeneousComponent j φ) := by
  classical
  have hs : (homogeneousComponent j φ).support ⊆ φ.support := by
    rw [support_homogeneousComponent]; exact Finset.filter_subset _ _
  refine ⟨le_trans ?_ h.1, le_trans ?_ h.2⟩
  · unfold totalDegree; exact Finset.sup_mono hs
  · calc ∑ a ∈ (homogeneousComponent j φ).support, ((homogeneousComponent j φ).coeff a).natAbs
        ≤ ∑ a ∈ (homogeneousComponent j φ).support, (φ.coeff a).natAbs :=
          Finset.sum_le_sum fun a _ => by rw [coeff_homogeneousComponent]; split_ifs <;> simp
      _ ≤ _ := Finset.sum_le_sum_of_subset hs

theorem bounded_adjugate_entry {τ : Type} [Fintype τ] [DecidableEq τ] {b : ℕ} (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded_1 b (M i j)) (i j : τ) :
    Bounded_1 (Fintype.card τ * (b + Fintype.card τ)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine bounded_det_2 _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using bounded_int_const (σ := σ) (g := b) 1 (by simpa using Nat.one_le_two_pow)
    · exact bounded_zero_1 _
  · exact h _ _

end CommonModulusApproximation_1

section Expansion
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]

theorem aeval_scaled_algebra_map_of_homogeneous {A : Type} [CommRing A] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (z : σ → A) : aeval (fun j => a * z j) P = a ^ d * aeval z P := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hw
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring

theorem aeval_smul_of_is_homogeneous {P : MvPolynomial σ ℤ} {d : ℕ} (hP : P.IsHomogeneous d) (T : L)
    (κ : σ → K) : aeval (fun j => T * algebraMap K L (κ j)) P = T ^ d * algebraMap K L (aeval κ P) := by
  rw [aeval_scaled_algebra_map_of_homogeneous hP, show (fun j => algebraMap K L (κ j)) = algebraMap K L ∘ κ from rfl,
    aeval_algebraMap_apply]

def exists_dual_tangent_expansion (κ : σ → K) (N : MvPolynomial σ ℤ) : Polynomial K :=
  ∑ m ∈ Finset.range (N.totalDegree + 1), Polynomial.C (aeval κ (homogeneousComponent m N)) * Polynomial.X ^ m

theorem expansion_coeff_eq (κ : σ → K) (N : MvPolynomial σ ℤ) (k : ℕ) :
    (exists_dual_tangent_expansion κ N).coeff k = aeval κ (homogeneousComponent k N) := by
  classical
  simp only [exists_dual_tangent_expansion, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]

theorem eval_scaled_variables (T : L) (κ : σ → K) (N : MvPolynomial σ ℤ) :
    Polynomial.aeval T (exists_dual_tangent_expansion κ N) = aeval (fun j => T * algebraMap K L (κ j)) N := by
  conv_rhs => rw [← sum_homogeneousComponent N]
  simp only [exists_dual_tangent_expansion, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_smul_of_is_homogeneous (homogeneousComponent_isHomogeneous m N)]
  ring

def weighted_polynomial_specialization (κ : σ → K) (c : K) (wt : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) : Polynomial K :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), exists_dual_tangent_expansion κ (Q.coeff i) * Polynomial.C (c ^ i) * Polynomial.X ^ (wt * i)

theorem scaled_evaluation_formula (T : L) (κ : σ → K) (c : K) (wt : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) :
    Polynomial.aeval T (weighted_polynomial_specialization κ c wt Q) =
      Q.eval₂ (aeval (fun j => T * algebraMap K L (κ j))).toRingHom (algebraMap K L c * T ^ wt) := by
  rw [Polynomial.eval₂_eq_sum_range, weighted_polynomial_specialization, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eval_scaled_variables, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, mul_pow, ← pow_mul]
  ring

def translated_frame_estimate_of_separation (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) : Polynomial (MvPolynomial σ ℤ) :=
  ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => wt * i ≤ j),
    Polynomial.monomial i (homogeneousComponent (j - wt * i) (Q.coeff i))

theorem coeff_weighted_homogeneous_component (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) (i : ℕ) :
    (translated_frame_estimate_of_separation wt j Q).coeff i = if wt * i ≤ j then homogeneousComponent (j - wt * i) (Q.coeff i) else 0 := by
  classical
  simp only [translated_frame_estimate_of_separation, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_range]
  by_cases h : i < Q.natDegree + 1
  · simp [h]
  · simp [h, Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega)]

theorem homogeneous_coefficient_transform (T : L) (κ : σ → K) (c : K) (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) :
    (translated_frame_estimate_of_separation wt j Q).eval₂ (aeval (fun k => T * algebraMap K L (κ k))).toRingHom (algebraMap K L c * T ^ wt) =
      T ^ j * algebraMap K L ((weighted_polynomial_specialization κ c wt Q).coeff j) := by
  classical
  have hcoeff : (weighted_polynomial_specialization κ c wt Q).coeff j = ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => wt * i ≤ j),
      aeval κ (homogeneousComponent (j - wt * i) (Q.coeff i)) * c ^ i := by
    rw [Finset.sum_filter, weighted_polynomial_specialization, Polynomial.finset_sum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C, expansion_coeff_eq]
  rw [hcoeff, translated_frame_estimate_of_separation, Polynomial.eval₂_finset_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : wt * i ≤ j := (Finset.mem_filter.1 hi).2
  have hT : T ^ j = T ^ (j - wt * i) * T ^ (wt * i) := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [Polynomial.eval₂_monomial]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [aeval_smul_of_is_homogeneous (homogeneousComponent_isHomogeneous _ _), map_mul, map_pow, mul_pow, ← pow_mul,
    hT]
  ring

end Expansion

section Cone
variable {ι α β : Type} [Fintype α] [Fintype β] {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {T : L}

open w_arith.AbelianHeights_1.GradedOperatorExpansion.local_bound_of_relation_and_growth

theorem map_homogeneous_image {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') {m : ℕ} (ℓ : Fin m → β × α × α → ℤ)
    (ρ : ℕ) (θ : α → ι) (u : β → ι) (x : Option ι → S) (j : Fin m) :
    φ (filtered_piece_le_homogeneous_image ℓ ρ θ u x j) = filtered_piece_le_homogeneous_image ℓ ρ θ u (φ ∘ x) j := by
  simp [filtered_piece_le_homogeneous_image, exists_homogeneous_tensor_poly, map_sum, map_mul, map_pow, map_intCast]

theorem homogeneous_image_coordinate (C : local_bound_of_relation_and_growth.Cone s ρ w θ u T n) (j : Fin (n + 2)) :
    cone_coordinates_1 C j = T * algebraMap K L (filtered_piece_le_homogeneous_image C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) := by
  have h := map_homogeneous_image (algebraMap K L) C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
  rw [h, cone_coordinates_1, filtered_piece_le_homogeneous_image, filtered_piece_le_homogeneous_image, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [exists_homogeneous_tensor_poly, derivation_minor_term, Function.comp, Option.elim, map_one]
  ring

theorem aeval_cone_coordinates_ne_zero (C : local_bound_of_relation_and_growth.Cone s ρ w θ u T n) {Δ : MvPolynomial (Fin (n + 2)) ℤ}
    (hΔ : Δ ≠ 0) : aeval (cone_coordinates_1 C) Δ ≠ 0 := by
  have h : aeval (cone_coordinates_1 C) Δ = aeval (R := ℚ) (cone_coordinates_1 C) (map (Int.castRingHom ℚ) Δ) := by
    rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  rw [h]
  intro h0
  apply hΔ
  have h1 : map (Int.castRingHom ℚ) Δ = 0 := C.indep.eq_zero_of_aeval_eq_zero _ h0
  exact MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (by rw [h1, map_zero])

theorem laurent_eval_mul (C : local_bound_of_relation_and_growth.Cone s ρ w θ u T n) (P Q : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) :
    eval_nested_mv_polynomial C (P * Q) = eval_nested_mv_polynomial C P * eval_nested_mv_polynomial C Q := Polynomial.eval₂_mul _ _

theorem eval_nested_polynomial_add (C : local_bound_of_relation_and_growth.Cone s ρ w θ u T n) (P Q : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) :
    eval_nested_mv_polynomial C (P + Q) = eval_nested_mv_polynomial C P + eval_nested_mv_polynomial C Q := Polynomial.eval₂_add _ _

theorem eval_rat_func_const (C : local_bound_of_relation_and_growth.Cone s ρ w θ u T n) (a : MvPolynomial (Fin (n + 2)) ℤ) :
    eval_nested_mv_polynomial C (Polynomial.C a) = aeval (cone_coordinates_1 C) a := by simp [eval_nested_mv_polynomial]

theorem cone_polynomial_prime (C : local_bound_of_relation_and_growth.Cone s ρ w θ u T n) : Prime C.F := by
  refine ⟨C.monic.ne_zero, fun hu => ?_, fun a b hab => ?_⟩
  · have h1 := (C.minimal 1).2 hu.dvd
    simp at h1
  · have h := (C.minimal (a * b)).2 hab
    rw [Polynomial.eval₂_mul, mul_eq_zero] at h
    exact h.imp (C.minimal a).1 (C.minimal b).1

theorem cone_polynomial_nat_degree_pos (C : local_bound_of_relation_and_growth.Cone s ρ w θ u T n) : 0 < C.F.natDegree := by
  by_contra h
  have hF : C.F = 1 := Polynomial.eq_one_of_monic_natDegree_zero C.monic (by omega)
  exact (cone_polynomial_prime C).not_unit (by rw [hF]; exact isUnit_one)

theorem specialized_resultant_ne_zero (C : local_bound_of_relation_and_growth.Cone s ρ w θ u T n) (P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ))
    (hP : eval_nested_mv_polynomial C P ≠ 0) : C.F.resultant P C.F.natDegree P.natDegree ≠ 0 := by
  classical
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin (n + 2)) ℤ)
      (FractionRing (MvPolynomial (Fin (n + 2)) ℤ))) := IsFractionRing.injective _ _
  have hirr : Irreducible (C.F.map (algebraMap (MvPolynomial (Fin (n + 2)) ℤ)
      (FractionRing (MvPolynomial (Fin (n + 2)) ℤ)))) :=
    (C.monic.irreducible_iff_irreducible_map_fraction_map).1 (cone_polynomial_prime C).irreducible
  have hnd : ¬ C.F ∣ P := fun h => hP ((C.minimal P).2 h)
  have hcop := hirr.coprime_iff_not_dvd.2 fun h => hnd ((Polynomial.map_dvd_map _ hinj C.monic).1 h)
  have h := Polynomial.resultant_ne_zero _ _ hcop
  rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.resultant_map_map] at h
  exact fun h0 => h (by rw [h0, map_zero])

def bound (g : ℕ) : ℕ := (11 * g + 3) * (21 * g + 6) + 14 * g + 3

theorem combine_iterate_bounds {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) : bound g ≤ G^[2000] g := by
  have h2 : g + 2 ≤ G^[2] g := hG.up (i := 1) (by simpa using hG.add_two_le_majorant_1 g) (by norm_num)
  have h3 : 1000 * (g + 2) ≤ G^[3] g := hG.mat_101 (hG.thousand_le_majorant g) h2
  have h4 : 1000 * (g + 2) * (g + 2) ≤ G^[4] g := hG.mat_101 h3 (hG.up h2 (by norm_num))
  refine le_trans ?_ (hG.up h4 (by norm_num))
  unfold bound
  nlinarith

theorem exists_quartic_duplication_matrix (hT : Transcendental K T) (C : local_bound_of_relation_and_growth.Cone s ρ w θ u T n) (c0 : K)
    (hy : C.y = algebraMap K L c0 * T ^ C.wt) {g : ℕ} (hF : height_polynomial_bound g C.F)
    (D : MvPolynomial (Fin (n + 2)) ℤ) (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ))
    (h_loc_20842 : Bounded_1 g D) (hnum : ∀ o, height_polynomial_bound g (num o)) (hD0 : D ≠ 0)
    (h_loc_17854 : D.IsHomogeneous D.totalDegree) (heval : ∀ o, eval_nested_mv_polynomial C (num o) = aeval (cone_coordinates_1 C) D * derivation_minor_term T w o)
    (a b : ι) (ha : w a ≠ 0) (hb : w b ≠ 0) :
    ∃ (D' : MvPolynomial (Fin (n + 2)) ℤ) (p : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
      Bounded_1 (bound g) D' ∧ height_polynomial_bound (bound g) p ∧ D' ≠ 0 ∧ D'.IsHomogeneous D'.totalDegree ∧
      eval_nested_mv_polynomial C p * (derivation_minor_term T w none * derivation_minor_term T w (some a) * derivation_minor_term T w (some b)) = aeval (cone_coordinates_1 C) D' := by
  classical
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin (n + 2) → K, ∀ j, cone_coordinates_1 C j = T * algebraMap K L (κ j) := ⟨_, homogeneous_image_coordinate C⟩
  have ht : cone_coordinates_1 C = fun j => T * algebraMap K L (κ j) := funext hκ
  have exi_115 : ∀ Q, eval_nested_mv_polynomial C Q =
      Q.eval₂ (aeval (fun j => T * algebraMap K L (κ j))).toRingHom (algebraMap K L c0 * T ^ C.wt) := fun Q => by
    rw [eval_nested_mv_polynomial, ht, hy]
  have h_loc_24867 : derivation_minor_term T w none * derivation_minor_term T w (some a) * derivation_minor_term T w (some b) = T * algebraMap K L (w a * w b) := by
    simp only [derivation_minor_term, Option.elim, map_mul]; ring
  have hD : aeval (cone_coordinates_1 C) D = T ^ D.totalDegree * algebraMap K L (aeval κ D) := by
    rw [ht, aeval_smul_of_is_homogeneous h_loc_17854]
  let P := num none * num (some a) * num (some b)
  have h_loc_15097 : eval_nested_mv_polynomial C P = aeval (cone_coordinates_1 C) D ^ 3 * (T * algebraMap K L (w a * w b)) := by
    rw [← h_loc_24867]; simp only [P, laurent_eval_mul, heval]; ring
  have h_ne_107 : eval_nested_mv_polynomial C P ≠ 0 := by
    rw [h_loc_15097]
    exact mul_ne_zero (pow_ne_zero _ (aeval_cone_coordinates_ne_zero C hD0))
      (mul_ne_zero hT.ne_zero ((map_ne_zero _).2 (mul_ne_zero ha hb)))
  have hN := specialized_resultant_ne_zero C P h_ne_107
  obtain ⟨p1, q, local_valuation_transfer_of_variable_family, h_loc_14663, hqc⟩ := exists_resultant_bezout_coeffs C.F P le_rfl le_rfl (cone_polynomial_nat_degree_pos C)
  have h_lt_369 : eval_nested_mv_polynomial C C.F = 0 := (C.minimal C.F).2 dvd_rfl
  have h_loc_18819 : aeval (cone_coordinates_1 C) (C.F.resultant P C.F.natDegree P.natDegree) = eval_nested_mv_polynomial C q * eval_nested_mv_polynomial C P := by
    have h := congrArg (eval_nested_mv_polynomial C) local_valuation_transfer_of_variable_family
    rw [eval_nested_polynomial_add, laurent_eval_mul, laurent_eval_mul, h_lt_369, eval_rat_func_const] at h
    rw [← h]; ring
  have exists_mvpolynomial_of_bivariate : exists_dual_tangent_expansion κ (C.F.resultant P C.F.natDegree P.natDegree) = weighted_polynomial_specialization κ c0 C.wt q *
      Polynomial.C (aeval κ D ^ 3 * (w a * w b)) * Polynomial.X ^ (3 * D.totalDegree + 1) := by
    refine sub_eq_zero.1 (transcendental_iff.1 hT _ ?_)
    rw [map_sub, eval_scaled_variables, ← ht, h_loc_18819, map_mul, map_mul, scaled_evaluation_formula, ← exi_115, h_loc_15097, hD]
    simp only [Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_mul]
    ring
  obtain ⟨k, hk⟩ : ∃ k, homogeneousComponent k (C.F.resultant P C.F.natDegree P.natDegree) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hN
    rw [← sum_homogeneousComponent (C.F.resultant P C.F.natDegree P.natDegree)]
    exact Finset.sum_eq_zero fun i _ => h i
  have h_ne_zero_162 : aeval κ (homogeneousComponent k (C.F.resultant P C.F.natDegree P.natDegree)) ≠ 0 := by
    intro h0
    apply aeval_cone_coordinates_ne_zero C hk
    rw [ht, aeval_smul_of_is_homogeneous (homogeneousComponent_isHomogeneous _ _), h0, map_zero, mul_zero]
  have h_loc_24255 := congrArg (fun f => Polynomial.coeff f k) exists_mvpolynomial_of_bivariate
  simp only [expansion_coeff_eq, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C] at h_loc_24255
  have prime_measure_eq_4 : 3 * D.totalDegree + 1 ≤ k := by
    by_contra h
    rw [if_neg h] at h_loc_24255
    exact h_ne_zero_162 h_loc_24255
  obtain ⟨j, rfl⟩ : ∃ j, k = j + (3 * D.totalDegree + 1) := ⟨k - (3 * D.totalDegree + 1), by omega⟩
  rw [if_pos prime_measure_eq_4, Nat.add_sub_cancel] at h_loc_24255
  have hP : height_polynomial_bound (10 * g + 3) P :=
    height_polynomial_bound_mono (by omega) (height_bound_option_product (height_bound_option_product (hnum none) (hnum (some a))) (hnum (some b)))
  have hS : C.F.natDegree + P.natDegree ≤ 11 * g + 3 := by have := hF.1; have := hP.1; omega
  have h_loc_576 : ∀ i i', Bounded_1 (10 * g + 3) (Polynomial.sylvester C.F P C.F.natDegree P.natDegree i i') := by
    intro i i'
    rcases sylvester_entry_is_coefficient C.F P C.F.natDegree P.natDegree i i' with h | ⟨k', h⟩ | ⟨k', h⟩ <;> rw [h]
    · exact bounded_zero_1 _
    · exact bounded_of_lift (by omega) (hF.2 k')
    · exact hP.2 k'
  have h_le_6888 : (C.F.natDegree + P.natDegree) * (10 * g + 3 + (C.F.natDegree + P.natDegree)) ≤
      (11 * g + 3) * (21 * g + 6) := Nat.mul_le_mul hS (by omega)
  have h_le_2509 : Bounded_1 ((11 * g + 3) * (21 * g + 6)) (C.F.resultant P C.F.natDegree P.natDegree) := by
    have h1 := bounded_det_2 _ h_loc_576
    rw [Fintype.card_fin] at h1
    exact bounded_of_lift h_le_6888 h1
  have hqb : ∀ i, Bounded_1 ((11 * g + 3) * (21 * g + 6) + (11 * g + 3)) (q.coeff i) := by
    intro i
    obtain ⟨c, h_le_3672, hc⟩ := hqc i
    rw [hc]
    have h0 : 0 < C.F.natDegree + P.natDegree := by have := cone_polynomial_nat_degree_pos C; omega
    have h1 := bounded_sum_of_card_le_pow_two (g := (C.F.natDegree + P.natDegree) * (10 * g + 3 + (C.F.natDegree + P.natDegree)))
      (Finset.univ : Finset (Fin (C.F.natDegree + P.natDegree)))
      (fun i' => (Polynomial.sylvester C.F P C.F.natDegree P.natDegree).adjugate i' ⟨0, h0⟩ * c i') fun i' _ => by
        have h2 := bounded_adjugate_entry _ h_loc_576 i' ⟨0, h0⟩
        rw [Fintype.card_fin] at h2
        rcases h_le_3672 i' with h3 | h3 <;> simp only [h3, mul_zero, mul_one]
        · exact bounded_zero_1 _
        · exact h2
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact bounded_of_lift (by linarith) h1
  refine ⟨homogeneousComponent (j + (3 * D.totalDegree + 1)) (C.F.resultant P C.F.natDegree P.natDegree),
    translated_frame_estimate_of_separation C.wt j q * Polynomial.C (D ^ 3), ?_, ?_, hk, ?_, ?_⟩
  · exact bounded_of_lift (by unfold bound; linarith) (bounded_homogeneous_component h_le_2509 _)
  · refine ⟨?_, fun i => ?_⟩
    · refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
      refine (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_).trans ((h_loc_14663.le.trans hF.1).trans
        (by unfold bound; nlinarith))
      rw [coeff_weighted_homogeneous_component, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), map_zero, ite_self]
    · rw [Polynomial.coeff_mul_C, coeff_weighted_homogeneous_component]
      have matrix_geometry_eq := bounded_pow_1 h_loc_20842 3
      split_ifs
      · exact bounded_of_lift (by unfold bound; linarith) (mv_polynomial_mul_bounded_add (bounded_homogeneous_component (hqb i) _) matrix_geometry_eq)
      · rw [zero_mul]; exact bounded_zero_1 _
  · rw [(homogeneousComponent_isHomogeneous _ _).totalDegree hk]
    exact homogeneousComponent_isHomogeneous _ _
  · rw [laurent_eval_mul, eval_rat_func_const, map_pow, hD, exi_115, homogeneous_coefficient_transform, h_loc_24867, ht,
      aeval_smul_of_is_homogeneous (homogeneousComponent_isHomogeneous _ _), h_loc_24255, pow_add]
    simp only [map_mul, map_pow]
    ring

end Cone

end w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10.cone_evaluation_after_clearing_minors

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10

open w_arith.V.EffectiveForm_1 number_field_absolute_value_condition_33.IntegralSpecialization cone_evaluation_after_clearing_minors

public theorem inverse : cone_evaluation_after_clearing_minors := by
  intro hW G hG _ E s g ρ n ι α β L _ _ _ _ _ _ w θ u T _ _ hsg hT C D num h_loc_20842 hnum hD0 h_loc_17854 _ heval a b ha hb
  obtain ⟨c0, hy⟩ := hW E.K L s ρ n ι α β w θ u T hT C
  have hF : height_polynomial_bound g C.F := ⟨C.size.2.1.1.trans hsg, fun k => bounded_of_lift hsg (C.size.2.1.2 k)⟩
  obtain ⟨D', p, h1, h2, h3, h4, h5⟩ := exists_quartic_duplication_matrix hT C c0 hy hF D num h_loc_20842 hnum hD0 h_loc_17854 heval a b ha hb
  exact ⟨D', p, bounded_of_lift (combine_iterate_bounds hG g) h1, height_polynomial_bound_mono (combine_iterate_bounds hG g) h2, h3, h4, h5⟩

end w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10
