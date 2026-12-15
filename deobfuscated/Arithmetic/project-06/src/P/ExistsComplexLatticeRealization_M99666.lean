module
public import P.WittCharacter_M62172

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdentities_4
open MvPolynomial

variable {p : ℕ} {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def exists_complex_lattice_realization (l : ι) (k : ℕ) (h : k < dep l) : RelationTerm dep := ⟨(l, k), h⟩

theorem compatible_level_operator_bound : exists_ring_maps_with_nilpotent_images p (0 : Mat_100 dep) = 0 := funext fun _ => map_zero _

theorem refinement_add (I J : Mat_100 dep) : exists_ring_maps_with_nilpotent_images p (I + J) = exists_ring_maps_with_nilpotent_images p I + exists_ring_maps_with_nilpotent_images p J := funext fun _ => map_add _ _ _

theorem ring_equiv_symm_comp_smul (n : ℕ) (I : Mat_100 dep) : exists_ring_maps_with_nilpotent_images p (n • I) = n • exists_ring_maps_with_nilpotent_images p I := funext fun _ => map_nsmul _ _ _

theorem relation_weight_single (v : RelationTerm dep) (s : ℕ) : exists_ring_maps_with_nilpotent_images p (Finsupp.single v s) = Pi.single v.1.1 (s * p ^ v.1.2) := by
  funext l
  rw [exists_ring_maps_with_nilpotent_images, Finsupp.weight_single, Pi.single_apply]
  by_cases h : v.1.1 = l
  · simp [h]
  · simp [h, Ne.symm h]

theorem weight_single_witt (l : ι) (k : ℕ) (h : k < dep l) (s : ℕ) :
    exists_ring_maps_with_nilpotent_images p (Finsupp.single (exists_complex_lattice_realization l k h) s) = Pi.single l (s * p ^ k) :=
  relation_weight_single _ _

theorem nonzero_index_has_positive_weight (hp : 0 < p) {I : Mat_100 dep} (hI : I ≠ 0) : ∃ l, 1 ≤ exists_ring_maps_with_nilpotent_images p I l := by
  obtain ⟨v, wed_100⟩ := Finsupp.ne_iff.1 hI
  have e : I - Finsupp.single v 1 + Finsupp.single v 1 = I :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 wed_100))
  refine ⟨v.1.1, ?_⟩
  rw [← e, refinement_add, relation_weight_single, Pi.add_apply, Pi.single_eq_same, one_mul]
  exact le_add_left (Nat.pow_pos hp)

section iso
variable {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A]

variable (p dep) in
def OrderedFamilyIso (Φ : (ι → ℕ) → σ) [SetLike.GradedMonoid Φ] : Subsemiring (Pol_101 A dep) where
  carrier := {P | ∀ I, P.coeff I ∈ Φ (exists_ring_maps_with_nilpotent_images p I)}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun hP hQ I => add_mem (hP I) (hQ I)
  one_mem' := fun I => by
    rw [coeff_one]
    split_ifs with h
    · rw [← h, compatible_level_operator_bound]; exact SetLike.one_mem_graded Φ
    · exact zero_mem _
  mul_mem' := fun hP hQ I => by
    rw [coeff_mul]
    refine sum_mem fun q hq => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, refinement_add]
    exact SetLike.mul_mem_graded (hP _) (hQ _)

variable {Φ : (ι → ℕ) → σ} [SetLike.GradedMonoid Φ]

theorem monomial_mem_ordered_family {J : Mat_100 dep} {a : A} (ha : a ∈ Φ (exists_ring_maps_with_nilpotent_images p J)) : monomial J a ∈ OrderedFamilyIso p dep Φ := fun I => by
  rw [coeff_monomial]
  split_ifs with h
  · exact h ▸ ha
  · exact zero_mem _

end iso

def weighted_additive_monoid (w₀ : ι → ℕ) (ν : A) (w : ι → ℕ) : AddSubmonoid A :=
  AddSubmonoid.closure {x | ∃ s : ℕ, w = s • w₀ ∧ x = ν ^ s}

omit [DecidableEq ι] in
theorem weighted_graded_monoid (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (weighted_additive_monoid w₀ ν) where
  one_mem := AddSubmonoid.subset_closure ⟨0, by simp, by simp⟩
  mul_mem := fun w w' x y hx hy => by
    have := AddSubmonoid.mul_mem_mul hx hy
    rw [weighted_additive_monoid, weighted_additive_monoid, AddSubmonoid.closure_mul_closure] at this
    refine AddSubmonoid.closure_mono ?_ this
    rintro _ ⟨_, ⟨s, rfl, rfl⟩, _, ⟨t, rfl, rfl⟩, rfl⟩
    exact ⟨s + t, (add_smul _ _ _).symm, (pow_add _ _ _).symm⟩

instance (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (weighted_additive_monoid w₀ ν) := weighted_graded_monoid w₀ ν

omit [DecidableEq ι] in
theorem nonzero_coefficient_has_power_form {w₀ w : ι → ℕ} (h₀ : w₀ ≠ 0) {ν x : A} (hx : x ∈ weighted_additive_monoid w₀ ν w) (h0 : x ≠ 0) :
    ∃ s z : ℕ, w = s • w₀ ∧ x = z * ν ^ s := by
  by_cases h : ∃ s : ℕ, w = s • w₀
  · obtain ⟨s, rfl⟩ := h
    have : weighted_additive_monoid w₀ ν (s • w₀) ≤ AddSubmonoid.closure {ν ^ s} := by
      refine AddSubmonoid.closure_mono ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀
      rw [Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hl) (congrFun ht l), Set.mem_singleton_iff]
    obtain ⟨z, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 (this hx)
    exact ⟨s, z, rfl, nsmul_eq_mul _ _⟩
  · have : weighted_additive_monoid w₀ ν w ≤ ⊥ := AddSubmonoid.closure_le.2 fun _ ⟨s, hs, _⟩ => absurd ⟨s, hs⟩ h
    exact absurd (AddSubmonoid.mem_bot.1 (this hx)) h0

omit [DecidableEq ι] in
theorem linear_coeff_mul (v : RelationTerm dep) (P Q : Pol_101 A dep) :
    (P * Q).coeff (Finsupp.single v 1) =
      P.coeff (Finsupp.single v 1) * constantCoeff Q + constantCoeff P * Q.coeff (Finsupp.single v 1) := by
  have key : ∀ R : Pol_101 A dep, R.coeff (Finsupp.single v 1) = constantCoeff (pderiv v R) := fun R => by
    rw [constantCoeff_eq, coeff_pderiv]; simp
  rw [key, key, key, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

omit [DecidableEq ι] in
theorem linear_coeff_sum {β : Type} (v : RelationTerm dep) (s : Finset β) {f : β → Pol_101 A dep}
    (hf : ∀ b ∈ s, constantCoeff (f b) = 1) :
    (∏ b ∈ s, f b).coeff (Finsupp.single v 1) = ∑ b ∈ s, (f b).coeff (Finsupp.single v 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one, (Finsupp.single_ne_zero.2 one_ne_zero).symm]
  | insert b s hb ih =>
    have hs : ∀ b ∈ s, constantCoeff (f b) = 1 := fun b h => hf b (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hb, Finset.sum_insert hb, linear_coeff_mul, ih hs, map_prod,
      Finset.prod_eq_one hs, hf b (Finset.mem_insert_self _ _), mul_one, one_mul]

variable [Fact p.Prime] [Fintype ι]

variable (p dep A) in
def sum_ex_eq_ite_dvd_1 : Submonoid (Pol_101 A dep) where
  carrier := {T | WittCharacter p T}
  one_mem' := ⟨map_one _, fun _ _ _ _ _ => by simp⟩
  mul_mem' := fun hP hQ =>
    ⟨by rw [map_mul, hP.zero, hQ.zero, mul_one], fun S _ _ x y => by
      rw [map_mul, map_mul, map_mul, hP.add, hQ.add]; ring⟩

omit [DecidableEq ι] [Fintype ι] in
theorem mem_character_set_iff_witt_character {T : Pol_101 A dep} : T ∈ sum_ex_eq_ite_dvd_1 p dep A ↔ WittCharacter p T := Iff.rfl

variable (K : Type) [CommRing K] [Algebra K A] {T : Pol_101 A dep}

omit [Fact p.Prime] [Fintype ι] in
theorem coefficient_mem_weighted_polynomial_span (T : Pol_101 A dep) (I : Mat_100 dep) : T.coeff I ∈ weighted_polynomial_span p K T (exists_ring_maps_with_nilpotent_images p I) :=
  Submodule.subset_span ⟨I, rfl, rfl⟩

theorem weighted_span_graded_monoid (h : WittCharacter p T) : SetLike.GradedMonoid (weighted_polynomial_span p K T) where
  one_mem := by
    have := coefficient_mem_weighted_polynomial_span (p := p) K T 0
    rwa [compatible_level_operator_bound, ← constantCoeff_eq, h.zero] at this
  mul_mem := fun _ _ _ _ hx hy => h.mul_mem_of_add_weights K hx hy

theorem linear_coeff_frobenius (hp : (p : A) = 0) (h : WittCharacter p T) (l : ι) (h0 : 0 < dep l) (k : ℕ) (hk : k < dep l) :
    T.coeff (Finsupp.single (exists_complex_lattice_realization l k hk) 1) = T.coeff (Finsupp.single (exists_complex_lattice_realization l 0 h0) 1) ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ← ih (by omega)]
    exact (h.coeff_pow_eq_next_coeff hp l k 1 hk).symm

theorem initial_variable_prime_power_eq_zero (hp : (p : A) = 0) (h : WittCharacter p T) (l : ι) (h0 : 0 < dep l) :
    T.coeff (Finsupp.single (exists_complex_lattice_realization l 0 h0) 1) ^ p ^ dep l = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, dep l = k + 1 := ⟨dep l - 1, by omega⟩
  have := h.top_level_coeff_pow_eq_zero hp (exists_complex_lattice_realization l k (by omega)) hk.symm one_ne_zero
  rw [linear_coeff_frobenius hp h l h0, ← pow_mul, ← pow_succ, ← hk] at this
  exact this

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdentities_4
