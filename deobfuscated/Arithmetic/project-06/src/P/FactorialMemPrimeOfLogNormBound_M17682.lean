module
public import P.WittCharacter_M62172
public import P.WittExponentialCoefficients_M61187
import P.UniversalWittCoeff_M41683
import P.ExistsComplexLatticeRealization_M99666

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p dep) in
def factorial_mem_prime_of_log_norm_bound (c : ℕ → ℕ) {A : Type} [CommRing A] (l : ι) (i : ℕ) (ν : A) : Pol_101 A dep :=
  witt_coordinate_eval_1 c (dep l) (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun _ => i) (exists_universal_support_polynomial p dep A) l) (C ν)

section witt_coordinate_eval_1
variable {c : ℕ → ℕ} {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} {ν : S}

omit [Fact p.Prime] in
private theorem witt_eval_congr (h : ∀ k < n, ξ.coeff k = η.coeff k) : witt_coordinate_eval_1 c n ξ ν = witt_coordinate_eval_1 c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

private theorem sum_prime_pow_eval_zero (hc : c 0 = 1) (n : ℕ) : ∑ i ∈ Finset.range (p ^ n), (c i : S) * 0 ^ i = 1 := by
  rw [Finset.sum_eq_single 0 (fun i _ hi => by rw [zero_pow hi, mul_zero])
    fun h => absurd (Finset.mem_range.2 (Nat.pow_pos (Fact.out : p.Prime).pos)) h, hc]
  simp

private theorem witt_eval_eq_one_of_vanishing (hc : c 0 = 1) (h : ∀ k, ξ.coeff k * ν ^ p ^ k = 0) : witt_coordinate_eval_1 c n ξ ν = 1 :=
  Finset.prod_eq_one fun k _ => by rw [h k, sum_prime_pow_eval_zero hc]

private theorem witt_eval_prime_power_eq_one (hc : c 0 = 1) (hp : (p : S) = 0) (hν : ν ^ p ^ n = 0) : witt_coordinate_eval_1 c n ξ ν ^ p ^ n = 1 := by
  have h : ν ∣ witt_coordinate_eval_1 c n ξ ν - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_witt_coordinate_eval_1,
      witt_eval_eq_one_of_vanishing hc, sub_self]
    intro k
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ν),
      zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne', mul_zero]
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) 1 (ν * u) n
  rw [eq_add_of_sub_eq' hu, hr, mul_pow, hν, hp]
  simp

end witt_coordinate_eval_1

section fac
variable {c : ℕ → ℕ} {A : Type} [CommRing A]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem coeff_universal_support_polynomial (l : ι) (k : ℕ) (h : k < dep l) : (exists_universal_support_polynomial p dep A l).coeff k = X (PolynomialIdentities_4.exists_complex_lattice_realization l k h) :=
  PolynomialIdentities_4.universal_witt_coeff (PolynomialIdentities_4.exists_complex_lattice_realization l k h)

omit [Fintype ι] [DecidableEq ι] in
private theorem witt_eval_frobenius_scaling (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) {S : Type} [CommRing S] [Algebra A S]
    (z : WittCoordinateLift p ι S) :
    ev A dep z (factorial_mem_prime_of_log_norm_bound p dep c l i ν) = witt_coordinate_eval_1 c (dep l) (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun _ => i) z l) (algebraMap A S ν) := by
  have h := map_witt_coordinate_eval_1 c (dep l) (ev A dep z : Pol_101 A dep →+* S) (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun _ => i) (exists_universal_support_polynomial p dep A) l) (C ν)
  have hC : (ev A dep z : Pol_101 A dep →+* S) (C ν) = algebraMap A S ν := (ev A dep z).commutes ν
  rw [hC] at h
  refine h.trans (witt_eval_congr fun k hk => ?_)
  rw [WittVector.map_coeff, PolynomialIdentities_4.frobenius_scaling_coeff_1 (PolynomialIdentities_4.nat_cast_zero_of_algebra hp _), PolynomialIdentities_4.frobenius_scaling_coeff_1 (PolynomialIdentities_4.nat_cast_zero_of_algebra hp _),
    map_pow, coeff_universal_support_polynomial l k hk, RingHom.coe_coe, ev_variable]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem witt_character_expansion (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    factorial_mem_prime_of_log_norm_bound p dep c l i ν = ∏ k : Fin (dep l), ∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (PolynomialIdentities_4.exists_complex_lattice_realization l k k.2) (p ^ i * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) := by
  rw [factorial_mem_prime_of_log_norm_bound, witt_coordinate_eval_1, Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [PolynomialIdentities_4.frobenius_scaling_coeff_1 (PolynomialIdentities_4.nat_cast_zero_of_algebra hp _), coeff_universal_support_polynomial l k k.2, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, map_natCast]
  ring

omit [Fintype ι] in
private theorem witt_coordinate_mem_family {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A] {Φ : (ι → ℕ) → σ}
    [SetLike.GradedMonoid Φ] (hp : (p : A) = 0) {l : ι} {i : ℕ} {ν : A} (hν : ν ∈ Φ (Pi.single l (p ^ i))) :
    factorial_mem_prime_of_log_norm_bound p dep c l i ν ∈ PolynomialIdentities_4.OrderedFamilyIso p dep Φ := by
  rw [witt_character_expansion hp]
  refine prod_mem fun k _ => sum_mem fun j _ => PolynomialIdentities_4.monomial_mem_ordered_family ?_
  have e : exists_ring_maps_with_nilpotent_images p (Finsupp.single (PolynomialIdentities_4.exists_complex_lattice_realization l k k.2) (p ^ i * j)) =
      (p ^ (k : ℕ) * j) • (Pi.single l (p ^ i) : ι → ℕ) := by
    rw [PolynomialIdentities_4.weight_single_witt, ← Pi.single_smul, smul_eq_mul]
    congr 1
    ring
  rw [e, ← nsmul_eq_mul, ← pow_mul]
  exact nsmul_mem (SetLike.pow_mem_graded _ hν) _

omit [Fintype ι] [DecidableEq ι] in
private theorem factor_prime_power_eq_one (hc : c 0 = 1) (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A} (hν : ν ^ p ^ dep l = 0) :
    factorial_mem_prime_of_log_norm_bound p dep c l i ν ^ p ^ dep l = 1 :=
  witt_eval_prime_power_eq_one hc (PolynomialIdentities_4.nat_cast_zero_of_algebra hp _) (by rw [← map_pow, hν, map_zero])

omit [Fintype ι] [DecidableEq ι] in
private theorem frobenius_advances_factor_index (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    expand p (factorial_mem_prime_of_log_norm_bound p dep c l i ν) = factorial_mem_prime_of_log_norm_bound p dep c l (i + 1) ν := by
  rw [← eval_elimination_coordinate (p := p) (expand p _), ← PolynomialIdentities_4.eval_frobenius_eq_eval_expand hp, witt_eval_frobenius_scaling hp]
  rfl

omit [Fintype ι] in
private theorem linear_coefficient_of_initial_factor (hc : WittExponentialCoefficients p c) (hp : (p : A) = 0) (l : ι) (ν : A) (v : RelationTerm dep) :
    (factorial_mem_prime_of_log_norm_bound p dep c l 0 ν).coeff (Finsupp.single v 1) = if v.1.1 = l then ν ^ p ^ v.1.2 else 0 := by
  have hconst : ∀ k : Fin (dep l), constantCoeff (∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (PolynomialIdentities_4.exists_complex_lattice_realization l k k.2) (p ^ 0 * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j)) = 1 := fun k => by
    rw [map_sum, ← sum_prime_pow_eval_zero (p := p) hc.zero (dep l)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [constantCoeff_monomial, hj]
  have coefficient_linear_map_3 : ∀ k : Fin (dep l), (∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (PolynomialIdentities_4.exists_complex_lattice_realization l k k.2) (p ^ 0 * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) : Pol_101 A dep).coeff
        (Finsupp.single v 1) = if PolynomialIdentities_4.exists_complex_lattice_realization l k k.2 = v then ν ^ p ^ (k : ℕ) else 0 := fun k => by
    have h1 : 1 ∈ Finset.range (p ^ dep l) :=
      Finset.mem_range.2 (Nat.one_lt_pow k.pos.ne' (Fact.out : p.Prime).one_lt)
    rw [coeff_sum, Finset.sum_eq_single_of_mem 1 h1]
    · simp [coeff_monomial, hc.one, Finsupp.single_left_inj]
    · intro j _ hj
      simp [coeff_monomial, Finsupp.single_eq_single_iff, hj]
  rw [witt_character_expansion hp, PolynomialIdentities_4.linear_coeff_sum v _ fun k _ => hconst k, Finset.sum_congr rfl fun k _ => coefficient_linear_map_3 k]
  obtain ⟨⟨l', k'⟩, wed_100⟩ := v
  split_ifs with h
  · obtain rfl : l' = l := h
    rw [Finset.sum_eq_single_of_mem ⟨k', wed_100⟩ (Finset.mem_univ _)]
    · exact ite_eq_left rfl
    · exact fun k _ hk => ite_eq_right fun e => hk (Fin.ext (congrArg (fun u : RelationTerm dep => u.1.2) e))
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right fun e => h (congrArg (fun u : RelationTerm dep => u.1.1) e).symm

end fac

theorem witt_character_of_nilpotent {c : ℕ → ℕ} (hc : WittExponentialCoefficients p c) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A}
    (hν : ν ^ p ^ dep l = 0) : WittCharacter p (factorial_mem_prime_of_log_norm_bound p dep c l i ν) := by
  refine ⟨?_, fun S _ _ x y => ?_⟩
  · rw [← finite_place_approximation (p := p), witt_eval_frobenius_scaling hp]
    refine witt_eval_eq_one_of_vanishing hc.zero fun k => ?_
    rw [PolynomialIdentities_4.frobenius_scaling_coeff_1 hp, Pi.zero_apply, WittVector.zero_coeff,
      zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne', zero_mul]
  · rw [witt_eval_frobenius_scaling hp, witt_eval_frobenius_scaling hp, witt_eval_frobenius_scaling hp, PolynomialIdentities_4.frobenius_scaling_add, Pi.add_apply]
    exact hc.add S (PolynomialIdentities_4.nat_cast_zero_of_algebra hp S) _ _ (by rw [← map_pow, hν, map_zero]) _ _

theorem exists_single_support_coefficient (c : ℕ → ℕ) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) (I : Mat_100 dep)
    (hI : (factorial_mem_prime_of_log_norm_bound p dep c l i ν).coeff I ≠ 0) :
    ∃ s z : ℕ, exists_ring_maps_with_nilpotent_images p I = Pi.single l (p ^ i * s) ∧ (factorial_mem_prime_of_log_norm_bound p dep c l i ν).coeff I = z * ν ^ s := by
  have hν : ν ∈ PolynomialIdentities_4.weighted_additive_monoid (Pi.single l (p ^ i)) ν (Pi.single l (p ^ i)) :=
    AddSubmonoid.subset_closure ⟨1, (one_smul _ _).symm, (pow_one _).symm⟩
  have h0 : (Pi.single l (p ^ i) : ι → ℕ) ≠ 0 :=
    Pi.single_ne_zero_iff.2 (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  obtain ⟨s, z, hs, hz⟩ := PolynomialIdentities_4.nonzero_coefficient_has_power_form h0 (witt_coordinate_mem_family hp hν I) hI
  exact ⟨s, z, by rw [hs, ← Pi.single_smul, smul_eq_mul, mul_comm], hz⟩

theorem WittCharacter.exists_expand_of_linear_coeff_zero {A : Type} [CommRing A] (hp : (p : A) = 0) {T : Pol_101 A dep} (h : WittCharacter p T)
    (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) : ∃ T' : Pol_101 A dep, WittCharacter p T' ∧ expand p T' = T :=
  PolynomialIdentities_4.exists_expand_of_linear_coeff_zero hp h h1

private theorem WittCharacter.witt_substitution_preserves_weight {c : ℕ → ℕ} (hc : WittExponentialCoefficients p c) (K : Type) [CommRing K] {A : Type} [CommRing A]
    [Algebra K A] (hp : (p : A) = 0) {T : Pol_101 A dep} (h : WittCharacter p T) :
    ∃ (ν : ι → A) (T' : Pol_101 A dep), (∀ l, ν l ∈ weighted_polynomial_span p K T (Pi.single l (p ^ 0))) ∧ (∀ l, ν l ^ p ^ dep l = 0) ∧
      WittCharacter p T' ∧ (∀ I, T'.coeff I ∈ weighted_polynomial_span p K T (p • exists_ring_maps_with_nilpotent_images p I)) ∧
      T = expand p T' * ∏ l, factorial_mem_prime_of_log_norm_bound p dep c l 0 (ν l) := by
  have := PolynomialIdentities_4.weighted_span_graded_monoid K h
  let ν : ι → A := fun l => if h0 : 0 < dep l then T.coeff (Finsupp.single (PolynomialIdentities_4.exists_complex_lattice_realization l 0 h0) 1) else 0
  have hmem : ∀ l, ν l ∈ weighted_polynomial_span p K T (Pi.single l (p ^ 0)) := fun l => by
    simp only [ν]
    split_ifs with h0
    · have := PolynomialIdentities_4.coefficient_mem_weighted_polynomial_span (p := p) K T (Finsupp.single (PolynomialIdentities_4.exists_complex_lattice_realization l 0 h0) 1)
      rwa [PolynomialIdentities_4.weight_single_witt, one_mul] at this
    · exact zero_mem _
  have hnil : ∀ l, ν l ^ p ^ dep l = 0 := fun l => by
    simp only [ν]
    split_ifs with h0
    · exact PolynomialIdentities_4.initial_variable_prime_power_eq_zero hp h l h0
    · exact zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  have hfac : ∀ l, WittCharacter p (factorial_mem_prime_of_log_norm_bound p dep c l 0 (ν l)) := fun l => witt_character_of_nilpotent hc hp l 0 (hnil l)
  set G : Pol_101 A dep := ∏ l, factorial_mem_prime_of_log_norm_bound p dep c l 0 (ν l) with hG
  have h_loc_1128 : ∀ v, G.coeff (Finsupp.single v 1) = T.coeff (Finsupp.single v 1) := fun v => by
    have h0 : 0 < dep v.1.1 := Nat.zero_lt_of_lt v.2
    rw [hG, PolynomialIdentities_4.linear_coeff_sum v _ fun l _ => (hfac l).zero,
      Finset.sum_congr rfl fun l _ => linear_coefficient_of_initial_factor hc hp l (ν l) v, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ _)]
    simp only [ν, dite_eq_left h0]
    exact (PolynomialIdentities_4.linear_coeff_frobenius hp h v.1.1 h0 v.1.2 v.2).symm
  have continuous_matrix_eq : constantCoeff G = 1 := by rw [hG, map_prod, Finset.prod_eq_one fun l _ => (hfac l).zero]
  let H : Pol_101 A dep := ∏ l, factorial_mem_prime_of_log_norm_bound p dep c l 0 (ν l) ^ (p ^ dep l - 1)
  have hHG : H * G = 1 := by
    rw [hG, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun l _ => ?_
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pow_pos (Fact.out : p.Prime).pos), factor_prime_power_eq_one hc.zero hp l 0 (hnil l)]
  have hT : T * H * G = T := by rw [mul_assoc, hHG, mul_one]
  have h_loc_14443 : WittCharacter p (T * H) :=
    (PolynomialIdentities_4.sum_ex_eq_ite_dvd_1 p dep A).mul_mem h (prod_mem fun l _ => pow_mem (PolynomialIdentities_4.mem_character_set_iff_witt_character.2 (hfac l)) _)
  have hiso : T * H ∈ PolynomialIdentities_4.OrderedFamilyIso p dep (weighted_polynomial_span p K T) :=
    (PolynomialIdentities_4.OrderedFamilyIso p dep _).mul_mem (PolynomialIdentities_4.coefficient_mem_weighted_polynomial_span K T) (prod_mem fun l _ => pow_mem (witt_coordinate_mem_family hp (hmem l)) _)
  have coefficient_linear_map_3 : ∀ v, (T * H).coeff (Finsupp.single v 1) = 0 := fun v => by
    have := PolynomialIdentities_4.linear_coeff_mul v (T * H) G
    rw [hT, continuous_matrix_eq, h_loc_14443.zero, mul_one, one_mul, h_loc_1128] at this
    exact left_eq_add.1 (this.trans (add_comm _ _))
  obtain ⟨T', hT', e⟩ := h_loc_14443.exists_expand_of_linear_coeff_zero hp coefficient_linear_map_3
  refine ⟨ν, T', hmem, hnil, hT', fun I => ?_, by rw [e, hT]⟩
  rw [← coeff_expand_smul p (Fact.out : p.Prime).ne_zero, e, ← PolynomialIdentities_4.ring_equiv_symm_comp_smul]
  exact hiso _

theorem WittCharacter.exists_witt_coefficients_of_support_bound {c : ℕ → ℕ} (hc : WittExponentialCoefficients p c) (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A]
    [Algebra K A] {T : Pol_101 A dep} (h : WittCharacter p T) (M : ℕ) (hM : ∀ I l, p ^ M ≤ exists_ring_maps_with_nilpotent_images p I l → T.coeff I = 0) :
    ∃ ν : ι → ℕ → A, (∀ l i, ν l i ∈ weighted_polynomial_span p K T (Pi.single l (p ^ i))) ∧ (∀ l i, ν l i ^ p ^ dep l = 0) ∧
      T = ∏ l, ∏ i ∈ Finset.range M, factorial_mem_prime_of_log_norm_bound p dep c l i (ν l i) := by
  have hp : (p : A) = 0 := PolynomialIdentities_4.nat_cast_zero_of_algebra (CharP.cast_eq_zero K p) A
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  induction M generalizing T with
  | zero =>
    refine ⟨0, fun _ _ => zero_mem _, fun l _ => zero_pow (Nat.pow_pos hp0).ne', ?_⟩
    simp only [Finset.range_zero, Finset.prod_empty, Finset.prod_const_one]
    ext I
    rw [coeff_one]
    split_ifs with hI
    · exact hI ▸ h.zero
    · obtain ⟨l, hl⟩ := PolynomialIdentities_4.nonzero_index_has_positive_weight hp0 (Ne.symm hI)
      exact hM I l (by rwa [pow_zero])
  | succ M ih =>
    obtain ⟨finset_spec, T', hmem, hnil, hT', hcoeff, e⟩ := h.witt_substitution_preserves_weight hc K hp
    have hle : ∀ w, weighted_polynomial_span p K T' w ≤ weighted_polynomial_span p K T (p • w) := fun w => Submodule.span_le.2 <| by
      rintro _ ⟨I, rfl, rfl⟩
      exact hcoeff I
    have hM' : ∀ I l, p ^ M ≤ exists_ring_maps_with_nilpotent_images p I l → T'.coeff I = 0 := fun I l hl => by
      have : weighted_polynomial_span p K T (p • exists_ring_maps_with_nilpotent_images p I) ≤ ⊥ := Submodule.span_le.2 <| by
        rintro _ ⟨J, blo_104, rfl⟩
        refine hM J l ?_
        rw [blo_104, pow_succ', Pi.smul_apply, smul_eq_mul]
        exact Nat.mul_le_mul_left p hl
      exact this (hcoeff I)
    obtain ⟨ν, hν, h_arg_641, e'⟩ := ih hT' hM'
    refine ⟨fun l i => Nat.casesOn i (finset_spec l) (ν l), fun l i => ?_, fun l i => ?_, ?_⟩
    · cases i with
      | zero => exact hmem l
      | succ i =>
        have := hle _ (hν l i)
        rwa [← Pi.single_smul, smul_eq_mul, ← pow_succ'] at this
    · cases i with
      | zero => exact hnil l
      | succ i => exact h_arg_641 l i
    · rw [e, e', map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [Finset.prod_range_succ', map_prod, Finset.prod_congr rfl fun i _ => frobenius_advances_factor_index hp l i (ν l i)]
      rfl

variable (p dep) in
def integer_weight_polynomial (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ) : Pol_101 K dep :=
  ∏ β : RelationTerm dep, witt_coordinate_eval_1 c (dep β.1.1) (integer_witt_lift p (Pol_101 K dep) z β.1.1) (X β)

end Ari_102.Pri_101.PolynomialElimination_2
