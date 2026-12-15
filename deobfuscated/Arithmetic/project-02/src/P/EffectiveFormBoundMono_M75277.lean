module
public import P.ExistsSectionDerivativeMatrix_M93135
import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem aeval_eq_nested_eval {μ R : Type} [CommRing R] (x : Option μ → R)
    (q : MvPolynomial (Option μ) ℤ) :
    aeval x q = eval_nested_polynomial (x ∘ some) (x none) (optionEquivLeft ℤ μ q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_nested_polynomial, optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_C]
  | add p q hp hq => simp only [map_add, hp, hq, eval_nested_polynomial, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, eval_nested_polynomial, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem map_aeval_option_eq_eval {μ R K : Type} [CommRing R] [CommRing K] (π : R →+* K)
    (x : Option μ → R) (q : MvPolynomial (Option μ) ℤ) :
    π (aeval x q) =
      ((optionEquivLeft ℤ μ q).map (π.comp (aeval (x ∘ some)).toRingHom)).eval (π (x none)) := by
  rw [aeval_eq_nested_eval, eval_nested_polynomial, Polynomial.hom_eval₂, Polynomial.eval_map]

private theorem eval_nested_polynomial_eq_sum {τ R : Type} [CommRing R] (w : τ → R) (x : R)
    (ν : Polynomial (MvPolynomial τ ℤ)) :
    eval_nested_polynomial w x ν = ∑ k ∈ Finset.range (ν.natDegree + 1), aeval w (ν.coeff k) * x ^ k :=
  Polynomial.eval₂_eq_sum_range _ _

private theorem exists_aeval_coeff_ne_zero {τ R : Type} [CommRing R] {w : τ → R} {x : R}
    {ν : Polynomial (MvPolynomial τ ℤ)} (h : eval_nested_polynomial w x ν ≠ 0) :
    ∃ k, aeval w (ν.coeff k) ≠ 0 := by
  by_contra! h'
  exact h (by simp [eval_nested_polynomial_eq_sum, h'])

open Polynomial in
private theorem exists_root_not_root_of_remainder {K : Type} [Field K] [IsAlgClosed K] {ν P q r c : K[X]}
    (hν : ν ≠ 0) (hr : r ≠ 0) (exists_weighted_homogeneous_monic_relation : r.natDegree < ν.natDegree)
    (h : c * P ^ ν.natDegree = q * ν + r) : ∃ a, ν.eval a = 0 ∧ P.eval a ≠ 0 := by
  classical
  by_contra! szp_100
  have hdvd : ν ∣ P ^ ν.natDegree := by
    rcases eq_or_ne P 0 with hP | hP
    · rw [hP, zero_pow (by omega)]
      exact dvd_zero _
    conv_lhs =>
      rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := ν) IsAlgClosed.card_roots_eq_natDegree]
    rw [(isUnit_C.mpr (leadingCoeff_ne_zero.mpr hν).isUnit).mul_left_dvd,
      Multiset.prod_X_sub_C_dvd_iff_le_roots (pow_ne_zero _ hP), roots_pow, Multiset.le_iff_count]
    intro a
    rcases Nat.eq_zero_or_pos (ν.roots.count a) with h0 | hpos
    · simp [h0]
    have scaled_root_bound : P.eval a = 0 := szp_100 a (Multiset.count_pos.mp hpos |> (mem_roots hν).mp)
    have : 1 ≤ P.roots.count a := Multiset.count_pos.mpr ((mem_roots hP).mpr scaled_root_bound)
    calc ν.roots.count a ≤ ν.roots.card := Multiset.count_le_card _ _
      _ = ν.natDegree := IsAlgClosed.card_roots_eq_natDegree
      _ ≤ (ν.natDegree • P.roots).count a := by rw [Multiset.count_nsmul]; nlinarith
  have h_loc_24136 : ν ∣ r := by
    rw [show r = c * P ^ ν.natDegree - q * ν by rw [h]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hdvd c) (dvd_mul_left ν q)
  exact hr (eq_zero_of_dvd_of_natDegree_lt h_loc_24136 exists_weighted_homogeneous_monic_relation)

section CommonModulusApproximation_1
variable {σ : Type}

private theorem effective_form_bound_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

private theorem height_polynomial_bound_mono {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : height_polynomial_bound g q) : height_polynomial_bound g' q :=
  ⟨hq.1.trans h, fun k => effective_form_bound_mono h (hq.2 k)⟩

private theorem bounded_zero_1 (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.1

private theorem bounded_of_variable_or_constant (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  simpa using (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.1 1 (Nat.one_le_two_pow)

private theorem bounded_neg {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) : Bounded_1 g (-P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.1 hP

private theorem mv_polynomial_mul_bounded_add {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_pow_1 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (k : ℕ) :
    Bounded_1 (k * g) (P ^ k) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem bounded_rename_of_le {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (f : σ → τ) : Bounded_1 g (rename f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem bounded_sum_and_prod {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded_1 g (f i)) :
    Bounded_1 (g + s.card) (∑ i ∈ s, f i) ∧ Bounded_1 (s.card * g) (∏ i ∈ s, f i) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf

private theorem height_bound_option_equiv_left_1 {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : Bounded_1 g R) : height_polynomial_bound g (optionEquivLeft ℤ σ R) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR

private theorem bounded_option_equiv_left_symm {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : height_polynomial_bound g q) : Bounded_1 (2 * g + 1) ((optionEquivLeft ℤ σ).symm q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by simpa using hq)

private theorem height_polynomial_bound_derivative {g : ℕ} {ν : Polynomial (MvPolynomial σ ℤ)}
    (hν : height_polynomial_bound g ν) : height_polynomial_bound (g + g) (Polynomial.derivative ν) := by
  refine ⟨(Polynomial.natDegree_derivative_le ν).trans (by have := hν.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ g
  · have hc : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
    rw [hc]
    exact mv_polynomial_mul_bounded_add (hν.2 _) ((bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.1 _
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hν.1; omega), zero_mul]
    exact bounded_zero_1 _

end CommonModulusApproximation_1

section weighted_integral_identity
variable {μ F : Type} [Field F]

private def bounded_solution_condition (b : ℕ) (S : Set (MvPolynomial (Option μ) ℤ)) (D : MvPolynomial (Option μ) ℤ)
    (t : Option μ → F) : Prop :=
  ∃ (S' : Set (MvPolynomial μ ℤ)) (D' : MvPolynomial μ ℤ), polynomial_set_condition b S' ∧ Bounded_1 b D' ∧
    ideal_point_condition S' (t ∘ some) ∧ aeval (t ∘ some) D' ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
      [IsAlgClosed K] [CharP K p] (y : μ → WittVector p K), witt_polynomial_system S' D' y →
        ∃ x, witt_polynomial_system S D x ∧ x ∘ some = y

private theorem bounded_solution_condition.mono {b b' : ℕ} {S : Set (MvPolynomial (Option μ) ℤ)}
    {D : MvPolynomial (Option μ) ℤ} {t : Option μ → F} (h : b ≤ b') :
    bounded_solution_condition b S D t → bounded_solution_condition b' S D t := by
  rintro ⟨S', D', hS', hD', h_mem_588⟩
  exact ⟨S', D', fun q hq => effective_form_bound_mono h (hS' q hq), effective_form_bound_mono h hD', h_mem_588⟩

private theorem bounded_specialization_of_nonzero_denominator {g : ℕ} {S : Set (MvPolynomial (Option μ) ℤ)}
    {D : MvPolynomial (Option μ) ℤ} {t : Option μ → F} (hS : polynomial_set_condition g S) (hD : Bounded_1 g D)
    (h_loc_9617 : aeval t D ≠ 0)
    (hme_109 : ∀ q ∈ S, ∀ k, aeval (t ∘ some) ((optionEquivLeft ℤ μ q).coeff k) = 0) :
    bounded_solution_condition g S D t := by
  obtain ⟨k₀, hk₀⟩ := exists_aeval_coeff_ne_zero (w := t ∘ some) (x := t none)
    (ν := optionEquivLeft ℤ μ D) (by rwa [← aeval_eq_nested_eval])
  refine ⟨{c | ∃ q ∈ S, ∃ k, c = (optionEquivLeft ℤ μ q).coeff k},
    (optionEquivLeft ℤ μ D).coeff k₀, ?_, (height_bound_option_equiv_left_1 hD).2 k₀, ?_, hk₀, ?_⟩
  · rintro _ ⟨q, hq, k, rfl⟩
    exact (height_bound_option_equiv_left_1 (hS q hq)).2 k
  · rintro _ ⟨q, hq, k, rfl⟩
    exact hme_109 q hq k
  intro p _ K _ _ _ y ⟨hy0, h_mem_1263⟩
  set φ : MvPolynomial μ ℤ →+* K := WittVector.constantCoeff.comp (aeval y).toRingHom
  have hP : (optionEquivLeft ℤ μ D).map φ ≠ 0 := fun h0 => h_mem_1263 <| by
    have h1 := congrArg (Polynomial.coeff · k₀) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    rw [← WittVector.constantCoeff_apply]
    exact h1
  obtain ⟨a, ha⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card _ hP
    (Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_mk K))
  refine ⟨fun o => o.elim (WittVector.teichmuller p a) y, ⟨fun q hq => ?_, ?_⟩, rfl⟩
  · rw [aeval_eq_nested_eval, eval_nested_polynomial_eq_sum]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left (hy0 _ ⟨q, hq, k, rfl⟩) _
  · rw [← WittVector.constantCoeff_apply, map_aeval_option_eq_eval]
    convert ha using 2 <;> rfl

end weighted_integral_identity

private theorem positive_degree_specialization {μ F : Type} [Field F] {G : ℕ → ℕ} (hG : Num_100 G)
    (h_loc_11122 : polynomial_vanishing_condition G) {g : ℕ} {t : Option μ → F} {ν : Polynomial (MvPolynomial μ ℤ)}
    (hν : height_polynomial_bound (G g) ν) (exists_weighted_homogeneous_monic_relation : 0 < ν.natDegree) (hlc : aeval (t ∘ some) ν.leadingCoeff ≠ 0)
    {f : MvPolynomial (Option μ) ℤ} (hf : Bounded_1 g f) (hft : aeval t f = 0) :
    ∃ (E : MvPolynomial (Option μ) ℤ) (L : Set (MvPolynomial μ ℤ)), Bounded_1 (G^[5] g) E ∧
      polynomial_set_condition (G^[2] g) L ∧ ideal_point_condition L (t ∘ some) ∧ aeval t E ≠ 0 ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (x : Option μ → R), ideal_point_condition L (x ∘ some) →
        eval_nested_polynomial (x ∘ some) (x none) ν = 0 → aeval x E ≠ 0 → aeval x f = 0 := by
  classical
  obtain ⟨hlt, -, -, hmono, exists_square_parameter_configuration, -⟩ := polynomial_presentation_property G hG
  have hle : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => hmono i j g g h le_rfl
  set e : Option μ → Unit ⊕ μ := fun o => o.elim (Sum.inl ()) Sum.inr
  set h : Polynomial (MvPolynomial (Unit ⊕ μ) ℤ) := Polynomial.X - Polynomial.C (rename e f)
  have hh : height_polynomial_bound (G g) h := by
    refine ⟨(Polynomial.natDegree_X_sub_C_le _).trans (by have := hlt g; omega), fun k => ?_⟩
    rcases k with _ | _ | k
    · simpa [h] using bounded_neg (bounded_rename_of_le (effective_form_bound_mono (hlt g).le hf) e)
    · simpa [h] using bounded_of_variable_or_constant (G g)
    · simpa [h, Polynomial.coeff_X, Polynomial.coeff_C] using bounded_zero_1 (G g)
  obtain ⟨χ, n, hχ, h_loc_15375, scaled_root_bound⟩ := h_loc_11122 μ Unit (G g) (fun _ => ν) h
    (by simp only [Fintype.card_unit]; have := hlt g; omega) (fun _ => ⟨hν, exists_weighted_homogeneous_monic_relation⟩) hh
    (Polynomial.monic_X_sub_C _)
  have hex : ∃ r, aeval (t ∘ some) (χ.coeff r) ≠ 0 := ⟨χ.natDegree, by simp [h_loc_15375, hlc]⟩
  obtain ⟨r, hr, hei_109⟩ : ∃ r, aeval (t ∘ some) (χ.coeff r) ≠ 0 ∧
      ∀ k < r, aeval (t ∘ some) (χ.coeff k) = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.mp (Nat.find_min hex hk)⟩
  have h_le_4856 : r ≤ χ.natDegree :=
    Polynomial.le_natDegree_of_ne_zero fun h0 => hr (by rw [h0, map_zero])
  obtain ⟨m, hm⟩ : ∃ m, χ.natDegree + 1 = r + m := ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
  set E := ∑ k ∈ Finset.range m, rename some (χ.coeff (r + k)) * f ^ k
  have h_loc_15349 : ∀ (R : Type) [CommRing R] (x : Option μ → R), aeval x E =
      ∑ k ∈ Finset.range m, aeval (x ∘ some) (χ.coeff (r + k)) * aeval x f ^ k := by
    intro R _ x
    simp [E, aeval_rename]
  refine ⟨E, χ.coeff '' Set.Iio r, ?_, fun _ ⟨k, _, hk⟩ => hk ▸ hχ.2 k,
    fun _ ⟨k, hk, hk'⟩ => hk' ▸ hei_109 k hk, ?_, ?_⟩
  · have h_loc_9567 : χ.natDegree ≤ G^[2] g := hχ.1
    have h_loc_5629 : ∀ k ∈ Finset.range m,
        Bounded_1 (G^[4] g) (rename some (χ.coeff (r + k)) * f ^ k) := by
      intro k hk
      have hk' : k ≤ G^[2] g := by have := Finset.mem_range.mp hk; omega
      refine effective_form_bound_mono ?_ (mv_polynomial_mul_bounded_add (bounded_rename_of_le (hχ.2 _) some) (bounded_pow_1 hf k))
      exact (exists_square_parameter_configuration 3 g _ _ (hle 2 3 (by omega)) (exists_square_parameter_configuration 2 g k g hk' (hle 0 2 (by omega))).2.1).1
    refine effective_form_bound_mono ?_ (bounded_sum_and_prod _ _ h_loc_5629).1
    have h23 : G^[2] g < G^[3] g := by
      rw [Function.iterate_succ_apply' G 2]
      exact hlt _
    have neg_three_quarters_lt_im := hle 3 4 (by omega)
    exact (exists_square_parameter_configuration 4 g _ _ le_rfl (by rw [Finset.card_range]; omega)).1
  · rw [h_loc_15349]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simpa [hft] using hr
  · intro R _ _ x hL h_loc_5653 hE
    have hx : Sum.elim (fun _ : Unit => x none) (x ∘ some) ∘ e = x :=
      funext fun o => by cases o <;> rfl
    have h0 := scaled_root_bound R (x ∘ some) (fun _ => x none) (aeval x f) (fun _ => h_loc_5653)
      (by simp [eval_nested_polynomial, h, aeval_rename, hx])
    have hsplit : eval_nested_polynomial (x ∘ some) (aeval x f) χ = ∑ k ∈ Finset.range r,
        aeval (x ∘ some) (χ.coeff k) * aeval x f ^ k + aeval x f ^ r * aeval x E := by
      rw [eval_nested_polynomial_eq_sum, hm, Finset.sum_range_add, h_loc_15349, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
    rw [hsplit, Finset.sum_eq_zero fun k hk => by
      rw [hL _ ⟨k, Finset.mem_range.mp hk, rfl⟩, zero_mul], zero_add] at h0
    by_contra eva_108
    exact mul_ne_zero (pow_ne_zero _ eva_108) hE h0

theorem polynomial_growth_transfer_principle : polynomial_growth_transfer := by
  intro h_arg_9618 G G' h_le_8207 h_loc_22298 h_loc_11122 h_loc_23042 h_loc_15553 μ _ F _ _ g S D t hcard hS hD house_zero_2 h_loc_9617
  obtain ⟨hG, hG'⟩ := h_le_8207
  obtain ⟨hlt, -, -, hmono, exists_square_parameter_configuration, -⟩ := polynomial_presentation_property G hG
  have hle : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => hmono i j g g h le_rfl
  have hsucc : ∀ i, G^[i] g < G^[i + 1] g := fun i => by
    rw [Function.iterate_succ_apply']
    exact hlt _
  suffices hP : bounded_solution_condition (G^[99] g) S D t from hP.mono (hG' g)
  by_cases hme_109 : ∀ q ∈ S, ∀ k, aeval (t ∘ some) ((optionEquivLeft ℤ μ q).coeff k) = 0
  · exact (bounded_specialization_of_nonzero_denominator hS hD h_loc_9617 hme_109).mono (hle 0 99 (by omega))
  push Not at hme_109
  obtain ⟨q, hq, k, hk⟩ := hme_109
  obtain ⟨ν, hν, exists_weighted_homogeneous_monic_relation, hlc, h_le_616, h_loc_14836⟩ := h_loc_23042 μ F g (t ∘ some) (t none)
    ⟨optionEquivLeft ℤ μ q, height_bound_option_equiv_left_1 (hS q hq), ⟨k, hk⟩,
      by rw [← aeval_eq_nested_eval]; exact house_zero_2 q hq⟩
  have h_loc_15940 : ∀ f, ∃ (E : MvPolynomial (Option μ) ℤ) (L : Set (MvPolynomial μ ℤ)), f ∈ S →
      Bounded_1 (G^[5] g) E ∧ polynomial_set_condition (G^[2] g) L ∧ ideal_point_condition L (t ∘ some) ∧ aeval t E ≠ 0 ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (x : Option μ → R), ideal_point_condition L (x ∘ some) →
        eval_nested_polynomial (x ∘ some) (x none) ν = 0 → aeval x E ≠ 0 → aeval x f = 0 := fun f => by
    by_cases hf : f ∈ S
    · obtain ⟨E, L, hE⟩ := positive_degree_specialization hG h_loc_11122 hν exists_weighted_homogeneous_monic_relation hlc (hS f hf) (house_zero_2 f hf)
      exact ⟨E, L, fun _ => hE⟩
    · exact ⟨0, ∅, fun h => (hf h).elim⟩
  choose E L h_loc_24591 using h_loc_15940
  classical
  obtain ⟨s, hscard, h_mem_2222⟩ := h_loc_15553 (Option μ) g (by omega)
  set s' := s.filter (· ∈ S)
  set is_compatible_embedding := D * (optionEquivLeft ℤ μ).symm (Polynomial.derivative ν) * ∏ f ∈ s', E f
  have h_loc_18705 : Bounded_1 (G^[8] g) is_compatible_embedding := by
    have height_bound_prod := (bounded_sum_and_prod s' E fun f hf => (h_loc_24591 f (Finset.mem_filter.mp hf).2).1).2
    refine effective_form_bound_mono ?_ (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add hD
      (bounded_option_equiv_left_symm (height_polynomial_bound_derivative hν))) height_bound_prod)
    have h2 : G g + G g ≤ G^[2] g := (exists_square_parameter_configuration 1 g (G g) (G g) le_rfl le_rfl).1
    have h3 : G g + G g + (G g + G g) ≤ G^[3] g := (exists_square_parameter_configuration 2 g _ _ h2 h2).1
    have neg_three_quarters_lt_im : G^[3] g < G^[4] g := hsucc 3
    have h_loc_11165 : s'.card ≤ G^[5] g :=
      (Finset.card_filter_le _ _).trans (hscard.trans (hle 1 5 (by omega)))
    have abv_100 : s'.card * G^[5] g ≤ G^[6] g := (exists_square_parameter_configuration 5 g _ _ h_loc_11165 le_rfl).2.1
    have h7 : g + (2 * (G g + G g) + 1) ≤ G^[7] g :=
      (exists_square_parameter_configuration 6 g g _ (hle 0 6 (by omega)) (by have := hle 4 6 (by omega); omega)).1
    exact (exists_square_parameter_configuration 7 g _ _ h7 (abv_100.trans (hle 6 7 (by omega)))).1
  obtain ⟨qq, rem, height_ratio_le, h_arg_12132, h_loc_874⟩ :=
    h_loc_22298 μ (G^[9] g) ν (optionEquivLeft ℤ μ (is_compatible_embedding ^ ν.natDegree))
    (height_polynomial_bound_mono (hle 1 9 (by omega)) hν)
    (height_bound_option_equiv_left_1 (effective_form_bound_mono
      (exists_square_parameter_configuration 8 g _ _ (hν.1.trans (hle 1 8 (by omega))) le_rfl).2.1 (bounded_pow_1 h_loc_18705 _))) exists_weighted_homogeneous_monic_relation
  have h_ne_zero_899 : aeval t is_compatible_embedding ≠ 0 := by
    simp only [is_compatible_embedding, map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero h_loc_9617 ?_)
      (Finset.prod_ne_zero_iff.mpr fun f hf => (h_loc_24591 f (Finset.mem_filter.mp hf).2).2.2.2.1)
    rw [aeval_eq_nested_eval, AlgEquiv.apply_symm_apply]
    exact h_loc_14836
  have h_ne_zero_143 : eval_nested_polynomial (t ∘ some) (t none) rem ≠ 0 := by
    have h1 := congrArg (eval_nested_polynomial (t ∘ some) (t none)) height_ratio_le
    have h2 := (aeval_eq_nested_eval t (is_compatible_embedding ^ ν.natDegree)).symm
    simp only [eval_nested_polynomial, Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_C] at h1 h2 h_le_616
    rw [h_le_616, mul_zero, zero_add, h2] at h1
    rw [eval_nested_polynomial, ← h1]
    exact mul_ne_zero (pow_ne_zero _ hlc) (by rw [map_pow]; exact pow_ne_zero _ h_ne_zero_899)
  obtain ⟨j, hj⟩ := exists_aeval_coeff_ne_zero h_ne_zero_143
  refine ⟨{c | ∃ f ∈ S, c ∈ L f}, ν.leadingCoeff * rem.coeff j, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨f, hf, hc⟩
    exact effective_form_bound_mono (hle 2 99 (by omega)) ((h_loc_24591 f hf).2.1 _ hc)
  · refine effective_form_bound_mono ?_ (mv_polynomial_mul_bounded_add (hν.2 _) (h_loc_874.2 j))
    have hlo_156 : G (G^[9] g) = G^[10] g := (Function.iterate_succ_apply' G 9 g).symm
    rw [hlo_156]
    exact ((exists_square_parameter_configuration 10 g _ _ (hle 1 10 (by omega)) le_rfl).1).trans (hle 11 99 (by omega))
  · rintro _ ⟨f, hf, hc⟩
    exact (h_loc_24591 f hf).2.2.1 _ hc
  · rw [map_mul]
    exact mul_ne_zero hlc hj
  intro p _ K _ _ _ y ⟨hy0, h_mem_1263⟩
  set ψ : MvPolynomial μ ℤ →+* WittVector p K := (aeval y).toRingHom
  set φ : MvPolynomial μ ℤ →+* K := WittVector.constantCoeff.comp ψ
  have hφ : φ ν.leadingCoeff * φ (rem.coeff j) ≠ 0 := by
    rw [← map_mul, RingHom.comp_apply, WittVector.constantCoeff_apply]
    exact h_mem_1263
  have h_loc_3773 := left_ne_zero_of_mul hφ
  have h_loc_5071 : (ν.map φ).natDegree = ν.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ h_loc_3773
  have is_unit_of_matrix_base_change := congrArg (Polynomial.map φ) height_ratio_le
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
    map_pow] at is_unit_of_matrix_base_change
  rw [← h_loc_5071] at is_unit_of_matrix_base_change
  obtain ⟨a, ha0, h_loc_18871⟩ := exists_root_not_root_of_remainder
    (fun h0 => by rw [h0, Polynomial.natDegree_zero] at h_loc_5071; omega)
    (fun h0 => right_ne_zero_of_mul hφ (by simpa using congrArg (Polynomial.coeff · j) h0))
    ((Polynomial.natDegree_map_le).trans_lt (h_loc_5071 ▸ h_arg_12132)) is_unit_of_matrix_base_change
  simp only [is_compatible_embedding, map_mul, map_prod, AlgEquiv.apply_symm_apply, Polynomial.map_mul,
    Polynomial.map_prod, Polynomial.eval_mul, Polynomial.eval_prod, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff] at h_loc_18871
  obtain ⟨⟨h_le_1732, h_arg_13376⟩, h_mem_2379⟩ := h_loc_18871
  have h_ne_zero_1103 : ψ ν.leadingCoeff ≠ 0 := fun h0 => h_loc_3773 (by rw [RingHom.comp_apply, h0, map_zero])
  obtain ⟨z, hz, hza⟩ := h_arg_9618 p K (ν.map ψ) a
    (by rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ψ h_ne_zero_1103,
      ← WittVector.constantCoeff_apply]; exact h_loc_3773)
    (by rw [Polynomial.eval₂_map]; rwa [Polynomial.eval_map] at ha0)
    (by rw [Polynomial.derivative_map, Polynomial.eval₂_map]; rwa [Polynomial.eval_map] at h_arg_13376)
  have h_loc_16536 : WittVector.constantCoeff z = a := by rw [WittVector.constantCoeff_apply, hza]
  have h_le_4598 : eval_nested_polynomial y z ν = 0 := by rw [← hz, Polynomial.eval_map]; rfl
  refine ⟨fun o => o.elim z y, ⟨fun f hf => ?_, ?_⟩, rfl⟩
  · have pairing_sub_left : f ∈ s' := Finset.mem_filter.mpr ⟨h_mem_2222 f (hS f hf), hf⟩
    refine (h_loc_24591 f hf).2.2.2.2 (WittVector p K) _ (fun c hc => hy0 c ⟨f, hf, hc⟩) h_le_4598
      fun h0 => h_mem_2379 f pairing_sub_left ?_
    have h1 := map_aeval_option_eq_eval WittVector.constantCoeff (fun o => o.elim z y) (E f)
    rw [h0, map_zero] at h1
    exact h_loc_16536 ▸ h1.symm
  · rw [← WittVector.constantCoeff_apply, map_aeval_option_eq_eval]
    exact h_loc_16536 ▸ h_le_1732

end w_arith.scalar_extension_condition_1.EffectiveForm_1
