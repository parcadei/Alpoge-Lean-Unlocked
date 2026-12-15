module
public import P.WittCharacter_M62172
public import P.WittExponentialCoefficients_M61187
import P.UniversalWittCoeff_M41683
import P.ExistsComplexLatticeRealization_M99666

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial PolynomialIdentities_4

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p dep) in
def factorial_mem_prime_of_log_norm_bound (c : ℕ → ℕ) {A : Type} [CommRing A] (l : ι) (i : ℕ) (ν : A) : Pol_101 A dep :=
  witt_coordinate_eval_1 c (dep l) (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun _ => i) (exists_universal_support_polynomial p dep A) l) (C ν)

section witt_coordinate_eval_1
variable {c : ℕ → ℕ} {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} {ν : S}

omit [Fact p.Prime] in
private theorem witt_eval_congr (h : ∀ k < n, ξ.coeff k = η.coeff k) : witt_coordinate_eval_1 c n ξ ν = witt_coordinate_eval_1 c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

private theorem witt_eval_eq_one_of_vanishing (hc : c 0 = 1) (h : ∀ k, ξ.coeff k * ν ^ p ^ k = 0) :
    witt_coordinate_eval_1 c n ξ ν = 1 := by
  refine Finset.prod_eq_one fun k _ => ?_
  rw [h k, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (pow_pos (Fact.out : p.Prime).pos n))]
  · simp [hc]
  · intro i _ hi
    rw [zero_pow hi, mul_zero]

private theorem witt_eval_prime_power_eq_one (hc : c 0 = 1) (hp : (p : S) = 0) (hν : ν ^ p ^ n = 0) :
    witt_coordinate_eval_1 c n ξ ν ^ p ^ n = 1 := by
  nontriviality S
  have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  have : ExpChar S p := ExpChar.prime Fact.out
  have e := map_witt_coordinate_eval_1 c n (iterateFrobenius S p n) ξ ν
  rw [iterateFrobenius_def, iterateFrobenius_def, hν] at e
  rw [e]
  exact witt_eval_eq_one_of_vanishing hc fun k => by simp [(Fact.out : p.Prime).ne_zero]

end witt_coordinate_eval_1

section fac
variable {c : ℕ → ℕ} {A : Type} [CommRing A]

omit [Fintype ι] [DecidableEq ι] in
private theorem frobenius_scaling_coeff (hp : (p : A) = 0) (l : ι) (i k : ℕ) (h : k < dep l) :
    (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun _ => i) (exists_universal_support_polynomial p dep A) l).coeff k = X (exists_complex_lattice_realization l k h) ^ p ^ i := by
  rw [frobenius_scaling_coeff_1 (nat_cast_zero_of_algebra hp _), universal_witt_coeff (p := p) ⟨(l, k), h⟩]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem witt_eval_frobenius_scaling (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) {S : Type} [CommRing S]
    [Algebra A S] (z : WittCoordinateLift p ι S) :
    ev A dep z (factorial_mem_prime_of_log_norm_bound p dep c l i ν) =
      witt_coordinate_eval_1 c (dep l) (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun _ => i) z l) (algebraMap A S ν) := by
  refine (map_witt_coordinate_eval_1 c (dep l) (ev A dep z : Pol_101 A dep →+* S) _ (C ν)).trans ?_
  rw [RingHom.coe_coe, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  refine witt_eval_congr fun k hk => ?_
  rw [WittVector.map_coeff, frobenius_scaling_coeff hp l i k hk, frobenius_scaling_coeff_1 (nat_cast_zero_of_algebra hp S), map_pow,
    RingHom.coe_coe, ev_variable]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem witt_character_expansion (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    factorial_mem_prime_of_log_norm_bound p dep c l i ν = ∏ k : Fin (dep l), ∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (exists_complex_lattice_realization l k k.2) (p ^ i * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) := by
  rw [factorial_mem_prime_of_log_norm_bound, witt_coordinate_eval_1, Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [frobenius_scaling_coeff hp l i k k.2, monomial_eq, Finsupp.prod_single_index (by simp)]
  simp only [map_mul, map_pow, map_natCast]
  ring

omit [Fintype ι] in
private theorem witt_coordinate_mem_family {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A] {Φ : (ι → ℕ) → σ}
    [SetLike.GradedMonoid Φ] (hp : (p : A) = 0) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ Φ (Pi.single l (p ^ i))) : factorial_mem_prime_of_log_norm_bound p dep c l i ν ∈ PolynomialIdentities_4.OrderedFamilyIso p dep Φ := by
  rw [witt_character_expansion hp]
  refine prod_mem fun k _ => sum_mem fun j _ => monomial_mem_ordered_family ?_
  rw [weight_single_witt, ← nsmul_eq_mul, ← pow_mul]
  convert nsmul_mem (SetLike.pow_mem_graded (p ^ (k : ℕ) * j) hν) (c j) using 2
  rw [← Pi.single_smul', smul_eq_mul]
  ring_nf

omit [Fintype ι] [DecidableEq ι] in
private theorem factor_prime_power_eq_one (hc : c 0 = 1) (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A}
    (hν : ν ^ p ^ dep l = 0) : factorial_mem_prime_of_log_norm_bound p dep c l i ν ^ p ^ dep l = 1 :=
  witt_eval_prime_power_eq_one hc (nat_cast_zero_of_algebra hp _) (by rw [← map_pow, hν, map_zero])

omit [Fintype ι] [DecidableEq ι] in
private theorem frobenius_advances_factor_index (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    expand p (factorial_mem_prime_of_log_norm_bound p dep c l i ν) = factorial_mem_prime_of_log_norm_bound p dep c l (i + 1) ν := by
  refine (map_witt_coordinate_eval_1 c (dep l) (expand p : Pol_101 A dep →ₐ[A] Pol_101 A dep).toRingHom _ (C ν)).trans ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, expand_C]
  refine witt_eval_congr fun k hk => ?_
  rw [WittVector.map_coeff, frobenius_scaling_coeff hp l i k hk, frobenius_scaling_coeff hp l (i + 1) k hk,
    RingHom.coe_coe, map_pow, expand_X]
  ring

omit [Fintype ι] in
private theorem linear_coefficient_of_initial_factor (hc : WittExponentialCoefficients p c) (hp : (p : A) = 0) (l : ι) (ν : A) (v : RelationTerm dep) :
    (factorial_mem_prime_of_log_norm_bound p dep c l 0 ν).coeff (Finsupp.single v 1) = if v.1.1 = l then ν ^ p ^ v.1.2 else 0 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  rw [witt_character_expansion hp, linear_coeff_sum]
  · have key : ∀ k : Fin (dep l), (∑ j ∈ Finset.range (p ^ dep l),
        monomial (Finsupp.single (exists_complex_lattice_realization l k k.2) (p ^ 0 * j)) ((c j : A) * (ν ^ p ^ (k : ℕ)) ^ j) :
          Pol_101 A dep).coeff (Finsupp.single v 1) = if exists_complex_lattice_realization l k k.2 = v then ν ^ p ^ (k : ℕ) else 0 :=
      fun k => by
      rw [coeff_sum, Finset.sum_eq_single_of_mem 1]
      · by_cases wed_100 : exists_complex_lattice_realization l k k.2 = v
        · subst wed_100
          simp [hc.one]
        · rw [if_neg wed_100, coeff_monomial, if_neg]
          rwa [pow_zero, one_mul, Finsupp.single_left_inj one_ne_zero]
      · exact Finset.mem_range.2 (one_lt_pow₀ hp1 (by have := k.2; omega))
      · intro j _ hj
        rw [coeff_monomial, if_neg]
        rw [pow_zero, one_mul, Finsupp.single_eq_single_iff]
        rintro (⟨-, h⟩ | ⟨-, h⟩) <;> omega
    simp only [key]
    split_ifs with h
    · rw [Fintype.sum_eq_single ⟨v.1.2, h ▸ v.2⟩, if_pos]
      · exact Subtype.ext (Prod.ext h.symm rfl)
      · intro k hk
        rw [if_neg]
        rintro rfl
        exact hk rfl
    · refine Finset.sum_eq_zero fun k _ => if_neg ?_
      rintro rfl
      exact h rfl
  · intro k _
    rw [map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (pow_pos (by omega) _))]
    · simp [hc.zero]
    · intro j _ hj
      rw [constantCoeff_monomial, if_neg]
      simpa using hj

end fac

theorem witt_character_of_nilpotent {c : ℕ → ℕ} (hc : WittExponentialCoefficients p c) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι)
    (i : ℕ) {ν : A} (hν : ν ^ p ^ dep l = 0) : WittCharacter p (factorial_mem_prime_of_log_norm_bound p dep c l i ν) where
  zero := by
    rw [← finite_place_approximation (p := p), witt_eval_frobenius_scaling hp]
    refine witt_eval_eq_one_of_vanishing hc.zero fun k => ?_
    simp [frobenius_scaling_coeff_1 hp, (Fact.out : p.Prime).ne_zero]
  add S _ _ x y := by
    rw [witt_eval_frobenius_scaling hp, witt_eval_frobenius_scaling hp, witt_eval_frobenius_scaling hp, frobenius_scaling_add]
    exact hc.add S (nat_cast_zero_of_algebra hp S) (dep l) _ (by rw [← map_pow, hν, map_zero]) _ _

theorem exists_single_support_coefficient (c : ℕ → ℕ) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A)
    (I : Mat_100 dep) (hI : (factorial_mem_prime_of_log_norm_bound p dep c l i ν).coeff I ≠ 0) :
    ∃ s z : ℕ, exists_ring_maps_with_nilpotent_images p I = Pi.single l (p ^ i * s) ∧ (factorial_mem_prime_of_log_norm_bound p dep c l i ν).coeff I = z * ν ^ s := by
  have h₀ : (Pi.single l (p ^ i) : ι → ℕ) ≠ 0 := fun h =>
    pow_ne_zero i (Fact.out : p.Prime).ne_zero (by simpa using congrFun h l)
  have hν : ν ∈ weighted_additive_monoid (Pi.single l (p ^ i)) ν (Pi.single l (p ^ i)) :=
    AddSubmonoid.subset_closure ⟨1, (one_smul _ _).symm, (pow_one ν).symm⟩
  obtain ⟨s, z, hs, hz⟩ := nonzero_coefficient_has_power_form h₀ (witt_coordinate_mem_family (c := c) hp hν I) hI
  exact ⟨s, z, by rw [hs, ← Pi.single_smul', smul_eq_mul, mul_comm], hz⟩

theorem WittCharacter.exists_expand_of_linear_coeff_zero {A : Type} [CommRing A] (hp : (p : A) = 0) {T : Pol_101 A dep} (h : WittCharacter p T)
    (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) : ∃ T' : Pol_101 A dep, WittCharacter p T' ∧ expand p T' = T :=
  PolynomialIdentities_4.exists_expand_of_linear_coeff_zero hp h h1

private theorem WittCharacter.witt_substitution_preserves_weight {c : ℕ → ℕ} (hc : WittExponentialCoefficients p c) (K : Type) [CommRing K] {A : Type}
    [CommRing A] [Algebra K A] (hp : (p : A) = 0) {T : Pol_101 A dep} (h : WittCharacter p T) :
    ∃ (ν : ι → A) (T' : Pol_101 A dep), (∀ l, ν l ∈ weighted_polynomial_span p K T (Pi.single l (p ^ 0))) ∧
      (∀ l, ν l ^ p ^ dep l = 0) ∧ WittCharacter p T' ∧ (∀ I, T'.coeff I ∈ weighted_polynomial_span p K T (p • exists_ring_maps_with_nilpotent_images p I)) ∧
      T = expand p T' * ∏ l, factorial_mem_prime_of_log_norm_bound p dep c l 0 (ν l) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have := weighted_span_graded_monoid (p := p) K h
  set ν : ι → A := fun l => if h0 : 0 < dep l then T.coeff (Finsupp.single (exists_complex_lattice_realization l 0 h0) 1) else 0
    with hν
  have h_loc_14326 : ∀ l, ν l ∈ weighted_polynomial_span p K T (Pi.single l (p ^ 0)) := fun l => by
    by_cases h0 : 0 < dep l
    · have hm := coefficient_mem_weighted_polynomial_span (p := p) K T (Finsupp.single (exists_complex_lattice_realization l 0 h0) 1)
      rw [weight_single_witt, one_mul] at hm
      simpa only [hν, dif_pos h0] using hm
    · simpa only [hν, dif_neg h0] using zero_mem _
  have h_le_6071 : ∀ l, ν l ^ p ^ dep l = 0 := fun l => by
    by_cases h0 : 0 < dep l
    · simpa only [hν, dif_pos h0] using initial_variable_prime_power_eq_zero hp h l h0
    · simp [hν, dif_neg h0, hp0]
  set F := ∏ l, factorial_mem_prime_of_log_norm_bound p dep c l 0 (ν l) with h_arg_6082
  have hfac : ∀ l, WittCharacter p (factorial_mem_prime_of_log_norm_bound p dep c l 0 (ν l)) := fun l => witt_character_of_nilpotent hc hp l 0 (h_le_6071 l)
  have hF : WittCharacter p F := (mem_character_set_iff_witt_character).1 (prod_mem fun l _ => (mem_character_set_iff_witt_character).2 (hfac l))
  set e := p ^ ∑ l, dep l
  have h_monic_44 : F ^ e = 1 := by
    rw [h_arg_6082, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun l _ => ?_
    obtain ⟨m, hm⟩ : p ^ dep l ∣ e :=
      pow_dvd_pow p (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
    rw [hm, pow_mul, factor_prime_power_eq_one hc.zero hp l 0 (h_le_6071 l), one_pow]
  set U := T * F ^ (e - 1) with h_arg_9403
  have hU : WittCharacter p U :=
    (mem_character_set_iff_witt_character).1 (MulMemClass.mul_mem ((mem_character_set_iff_witt_character).2 h) (pow_mem ((mem_character_set_iff_witt_character).2 hF) _))
  have h_loc_18499 : U * F = T := by
    rw [h_arg_9403, mul_assoc, ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hp0)), h_monic_44, mul_one]
  have dedekind_valuation : ∀ v, U.coeff (Finsupp.single v 1) = 0 := fun v => by
    have h0 : 0 < dep v.1.1 := by have := v.2; omega
    have wed_100 := congrArg (fun Q => Q.coeff (Finsupp.single v 1)) h_loc_18499
    rw [linear_coeff_mul, hF.zero, hU.zero, mul_one, one_mul, h_arg_6082,
      linear_coeff_sum v _ fun l _ => (hfac l).zero] at wed_100
    simp only [linear_coefficient_of_initial_factor hc hp, Finset.sum_ite_eq, Finset.mem_univ, if_true, hν, dif_pos h0,
      ← linear_coeff_frobenius hp h v.1.1 h0 v.1.2 v.2] at wed_100
    change U.coeff (Finsupp.single v 1) + T.coeff (Finsupp.single v 1) = _ at wed_100
    linear_combination wed_100
  obtain ⟨T', hT', parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := PolynomialIdentities_4.exists_expand_of_linear_coeff_zero hp hU dedekind_valuation
  have h_mem_2003 : T ∈ OrderedFamilyIso p dep (weighted_polynomial_span p K T) := fun I => coefficient_mem_weighted_polynomial_span K T I
  have h_mem_923 : F ∈ OrderedFamilyIso p dep (weighted_polynomial_span p K T) := prod_mem fun l _ => witt_coordinate_mem_family hp (h_loc_14326 l)
  refine ⟨ν, T', h_loc_14326, h_le_6071, hT', fun I => ?_, by rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, h_loc_18499]⟩
  rw [← coeff_expand_smul (p := p) (hp := hp0), parabolic_lie_automorphism_exp_of_nilpotent_ad, ← ring_equiv_symm_comp_smul]
  exact MulMemClass.mul_mem h_mem_2003 (pow_mem h_mem_923 _) (p • I)

theorem WittCharacter.exists_witt_coefficients_of_support_bound {c : ℕ → ℕ} (hc : WittExponentialCoefficients p c) (K : Type) [Field K] [CharP K p] {A : Type}
    [CommRing A] [Algebra K A] {T : Pol_101 A dep} (h : WittCharacter p T) (M : ℕ)
    (hM : ∀ I l, p ^ M ≤ exists_ring_maps_with_nilpotent_images p I l → T.coeff I = 0) :
    ∃ ν : ι → ℕ → A, (∀ l i, ν l i ∈ weighted_polynomial_span p K T (Pi.single l (p ^ i))) ∧
      (∀ l i, ν l i ^ p ^ dep l = 0) ∧ T = ∏ l, ∏ i ∈ Finset.range M, factorial_mem_prime_of_log_norm_bound p dep c l i (ν l i) := by
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction M generalizing T with
  | zero =>
    refine ⟨fun _ _ => 0, fun _ _ => zero_mem _, fun _ _ => zero_pow (pow_ne_zero _ hp0), ?_⟩
    simp only [Finset.range_zero, Finset.prod_empty, Finset.prod_const_one]
    ext I
    rw [coeff_one]
    split_ifs with hI
    · exact hI ▸ h.zero
    · obtain ⟨l, hl⟩ := nonzero_index_has_positive_weight (Fact.out : p.Prime).pos (Ne.symm hI)
      exact hM I l (by rwa [pow_zero])
  | succ M ih =>
    obtain ⟨finset_spec, T', h_lt_557, h_arg_7142, hT', hcoeff, h_loc_24518⟩ := h.witt_substitution_preserves_weight hc K hp
    have hcp : ∀ w, weighted_polynomial_span p K T' w ≤ weighted_polynomial_span p K T (p • w) := fun w =>
      Submodule.span_le.2 fun x ⟨I, hI, hx⟩ => hx ▸ hI ▸ hcoeff I
    have hM' : ∀ I l, p ^ M ≤ exists_ring_maps_with_nilpotent_images p I l → T'.coeff I = 0 := fun I l hl => by
      have hbot : weighted_polynomial_span p K T (p • exists_ring_maps_with_nilpotent_images p I) = ⊥ := by
        refine Submodule.span_eq_bot.2 ?_
        rintro _ ⟨J, blo_104, rfl⟩
        refine hM J l ?_
        rw [blo_104, Pi.smul_apply, smul_eq_mul, pow_succ, mul_comm]
        exact Nat.mul_le_mul_left p hl
      exact (Submodule.mem_bot K).1 (hbot ▸ hcoeff I)
    obtain ⟨ν', hν', h_arg_2430, h_arg_1899⟩ := ih hT' hM'
    refine ⟨fun l i => Nat.casesOn (motive := fun _ => A) i (finset_spec l) (ν' l), fun l i => ?_,
      fun l i => ?_, ?_⟩
    · cases i with
      | zero => exact h_lt_557 l
      | succ i =>
        have hm := hcp _ (hν' l i)
        rwa [← Pi.single_smul', smul_eq_mul, ← pow_succ'] at hm
    · cases i with
      | zero => exact h_arg_7142 l
      | succ i => exact h_arg_2430 l i
    · rw [h_loc_24518, h_arg_1899, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [map_prod, Finset.prod_range_succ']
      simp only [frobenius_advances_factor_index hp]
      rfl

variable (p dep) in
def integer_weight_polynomial (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ) : Pol_101 K dep :=
  ∏ β : RelationTerm dep, witt_coordinate_eval_1 c (dep β.1.1) (integer_witt_lift p (Pol_101 K dep) z β.1.1) (X β)

end Ari_102.Pri_101.PolynomialElimination_2
