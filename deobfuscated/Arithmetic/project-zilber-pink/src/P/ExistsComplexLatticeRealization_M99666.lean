module
public import P.WittCharacter_M62172

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdentities_4
open MvPolynomial

variable {p : ℕ} {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def exists_complex_lattice_realization (l : ι) (k : ℕ) (h : k < dep l) : RelationTerm dep := ⟨(l, k), h⟩

theorem compatible_level_operator_bound : exists_ring_maps_with_nilpotent_images p (0 : Mat_100 dep) = 0 := funext fun l => by simp [exists_ring_maps_with_nilpotent_images]

theorem refinement_add (I J : Mat_100 dep) : exists_ring_maps_with_nilpotent_images p (I + J) = exists_ring_maps_with_nilpotent_images p I + exists_ring_maps_with_nilpotent_images p J := funext fun l => by simp [exists_ring_maps_with_nilpotent_images]

theorem ring_equiv_symm_comp_smul (n : ℕ) (I : Mat_100 dep) : exists_ring_maps_with_nilpotent_images p (n • I) = n • exists_ring_maps_with_nilpotent_images p I := funext fun l => by simp [exists_ring_maps_with_nilpotent_images]

theorem relation_weight_single (v : RelationTerm dep) (s : ℕ) :
    exists_ring_maps_with_nilpotent_images p (Finsupp.single v s) = Pi.single v.1.1 (s * p ^ v.1.2) := by
  funext l; rcases eq_or_ne v.1.1 l with rfl | h
  · simp [exists_ring_maps_with_nilpotent_images, Finsupp.weight_single]
  · simp [exists_ring_maps_with_nilpotent_images, Finsupp.weight_single, Pi.single_apply, h, h.symm]

theorem weight_single_witt (l : ι) (k : ℕ) (h : k < dep l) (s : ℕ) :
    exists_ring_maps_with_nilpotent_images p (Finsupp.single (exists_complex_lattice_realization l k h) s) = Pi.single l (s * p ^ k) :=
  relation_weight_single (exists_complex_lattice_realization l k h) s

theorem nonzero_index_has_positive_weight (hp : 0 < p) {I : Mat_100 dep} (hI : I ≠ 0) : ∃ l, 1 ≤ exists_ring_maps_with_nilpotent_images p I l := by
  obtain ⟨v, wed_100⟩ := Finsupp.support_nonempty_iff.2 hI
  have e := tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (le_refl (I v)))
  refine ⟨v.1.1, e ▸ ?_⟩; rw [refinement_add, relation_weight_single, Pi.add_apply, Pi.single_eq_same]
  exact le_add_left (Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 wed_100)) (pow_pos hp _))

section iso
variable {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A]

variable (p dep) in
def OrderedFamilyIso (Φ : (ι → ℕ) → σ) [SetLike.GradedMonoid Φ] : Subsemiring (Pol_101 A dep) where
  carrier := {P | ∀ I, P.coeff I ∈ Φ (exists_ring_maps_with_nilpotent_images p I)}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun hP hQ I => by rw [MvPolynomial.coeff_add]; exact add_mem (hP I) (hQ I)
  one_mem' := fun I => by
    rcases eq_or_ne I 0 with rfl | h
    · rw [coeff_zero_one, compatible_level_operator_bound]; exact SetLike.one_mem_graded Φ
    · rw [coeff_one, if_neg (Ne.symm h)]; exact zero_mem _
  mul_mem' := fun hP hQ I => by
    rw [coeff_mul]; refine sum_mem fun x hx => ?_
    have e : exists_ring_maps_with_nilpotent_images p x.1 + exists_ring_maps_with_nilpotent_images p x.2 = exists_ring_maps_with_nilpotent_images p I := by
      rw [← refinement_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    exact e ▸ SetLike.mul_mem_graded (hP x.1) (hQ x.2)

variable {Φ : (ι → ℕ) → σ} [SetLike.GradedMonoid Φ]

theorem monomial_mem_ordered_family {J : Mat_100 dep} {a : A} (ha : a ∈ Φ (exists_ring_maps_with_nilpotent_images p J)) :
    monomial J a ∈ OrderedFamilyIso p dep Φ := fun I => by
  rcases eq_or_ne J I with rfl | h <;> simp [coeff_monomial, *]

end iso

def weighted_additive_monoid (w₀ : ι → ℕ) (ν : A) (w : ι → ℕ) : AddSubmonoid A :=
  AddSubmonoid.closure {x | ∃ s : ℕ, w = s • w₀ ∧ x = ν ^ s}

omit [DecidableEq ι] in
theorem weighted_graded_monoid (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (weighted_additive_monoid w₀ ν) where
  one_mem := AddSubmonoid.subset_closure ⟨0, (zero_smul ℕ w₀).symm, (pow_zero ν).symm⟩
  mul_mem := fun w w' x y hx hy => by
    have h := AddSubmonoid.mul_mem_mul hx hy
    rw [weighted_additive_monoid, weighted_additive_monoid, AddSubmonoid.closure_mul_closure] at h
    refine AddSubmonoid.closure_mono ?_ h
    rintro _ ⟨a, ⟨s, hs, rfl⟩, b, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨s + t, by rw [hs, ht, add_smul], (pow_add ν s t).symm⟩

instance (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (weighted_additive_monoid w₀ ν) := weighted_graded_monoid w₀ ν

omit [DecidableEq ι] in
theorem nonzero_coefficient_has_power_form {w₀ w : ι → ℕ} (h₀ : w₀ ≠ 0) {ν x : A}
    (hx : x ∈ weighted_additive_monoid w₀ ν w) (h0 : x ≠ 0) :
    ∃ s z : ℕ, w = s • w₀ ∧ x = z * ν ^ s := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀
  suffices H : x = 0 ∨ ∃ s z : ℕ, w = s • w₀ ∧ x = z * ν ^ s from H.resolve_left h0
  clear h0; unfold weighted_additive_monoid at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem _ h => obtain ⟨s, hs, rfl⟩ := h; exact .inr ⟨s, 1, hs, by simp⟩
  | zero => exact .inl rfl
  | add a b _ _ iha ihb =>
    rcases iha with rfl | ⟨s, z, hs, rfl⟩
    · simpa using ihb
    rcases ihb with rfl | ⟨t, u, ht, rfl⟩
    · exact .inr ⟨s, z, hs, by simp⟩
    obtain rfl : s = t := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hl)
      (by simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (hs.symm.trans ht) l)
    exact .inr ⟨s, z + u, hs, by push_cast; ring⟩

omit [DecidableEq ι] in
theorem linear_coeff_mul (v : RelationTerm dep) (P Q : Pol_101 A dep) :
    (P * Q).coeff (Finsupp.single v 1) = P.coeff (Finsupp.single v 1) * constantCoeff Q +
      constantCoeff P * Q.coeff (Finsupp.single v 1) := by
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
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, coeff_one, if_neg]
    exact fun h => Finsupp.single_ne_zero.2 one_ne_zero h.symm
  | insert b s hb ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.prod_insert hb, Finset.sum_insert hb, linear_coeff_mul, ih hf.2, hf.1, map_prod,
      Finset.prod_eq_one hf.2, mul_one, one_mul]

variable [Fact p.Prime] [Fintype ι]

variable (p dep A) in
def sum_ex_eq_ite_dvd_1 : Submonoid (Pol_101 A dep) where
  carrier := {T | WittCharacter p T}
  one_mem' := ⟨map_one _, fun _ _ _ _ _ => by simp only [map_one, mul_one]⟩
  mul_mem' := fun hP hQ =>
    ⟨by rw [map_mul, hP.zero, hQ.zero, one_mul], fun S _ _ x y => by
      simp only [map_mul, hP.add, hQ.add]; ring⟩

omit [DecidableEq ι] [Fintype ι] in
theorem mem_character_set_iff_witt_character {T : Pol_101 A dep} : T ∈ sum_ex_eq_ite_dvd_1 p dep A ↔ WittCharacter p T := Iff.rfl

variable (K : Type) [CommRing K] [Algebra K A] {T : Pol_101 A dep}

omit [Fact p.Prime] [Fintype ι] in
theorem coefficient_mem_weighted_polynomial_span (T : Pol_101 A dep) (I : Mat_100 dep) : T.coeff I ∈ weighted_polynomial_span p K T (exists_ring_maps_with_nilpotent_images p I) :=
  Submodule.subset_span ⟨I, rfl, rfl⟩

theorem weighted_span_graded_monoid (h : WittCharacter p T) : SetLike.GradedMonoid (weighted_polynomial_span p K T) where
  one_mem := by
    simpa only [show T.coeff 0 = 1 from h.zero, compatible_level_operator_bound] using coefficient_mem_weighted_polynomial_span (p := p) K T 0
  mul_mem := fun _ _ _ _ hx hy => h.mul_mem_of_add_weights K hx hy

theorem linear_coeff_frobenius (hp : (p : A) = 0) (h : WittCharacter p T) (l : ι) (h0 : 0 < dep l) (k : ℕ)
    (hk : k < dep l) :
    T.coeff (Finsupp.single (exists_complex_lattice_realization l k hk) 1) = T.coeff (Finsupp.single (exists_complex_lattice_realization l 0 h0) 1) ^ p ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_one]
  | succ k ih =>
    calc _ = T.coeff (Finsupp.single (exists_complex_lattice_realization l k (by omega)) 1) ^ p := (h.coeff_pow_eq_next_coeff hp l k 1 hk).symm
      _ = _ := by rw [ih, ← pow_mul, ← pow_succ]

theorem initial_variable_prime_power_eq_zero (hp : (p : A) = 0) (h : WittCharacter p T) (l : ι) (h0 : 0 < dep l) :
    T.coeff (Finsupp.single (exists_complex_lattice_realization l 0 h0) 1) ^ p ^ dep l = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = dep l := ⟨dep l - 1, by omega⟩
  have e : p ^ dep l = p ^ k * p := by rw [← hk, pow_succ]
  rw [e, pow_mul, ← linear_coeff_frobenius hp h l h0 k (by omega)]
  exact h.top_level_coeff_pow_eq_zero hp (exists_complex_lattice_realization l k (by omega)) hk one_ne_zero

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdentities_4
