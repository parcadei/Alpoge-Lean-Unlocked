module
public import Q.ExistsBoundedCounterexampleCondition_M18194

@[expose] public section

noncomputable section
namespace MultivariatePolynomial_2
open MvPolynomial
open scoped Polynomial ENNReal

namespace OrderedFamilyIso
variable {p : ℕ} [Fact p.Prime]

def coordinate_field_condition_matrix {S : Type*} [CommRing S] (x : S) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => x ^ p ^ j * a.coeff j

theorem witt_map_coordinate_field_condition_matrix {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R)
    (a : WittVector p R) : WittVector.map f (coordinate_field_condition_matrix x a) = coordinate_field_condition_matrix (f x) (WittVector.map f a) := by
  ext j; simp [coordinate_field_condition_matrix, WittVector.map_coeff]

theorem teichmuller_mul_rational_polynomial {σ : Type*} (x : MvPolynomial σ ℚ) (a : WittVector p (MvPolynomial σ ℚ)) :
    WittVector.teichmuller p x * a = coordinate_field_condition_matrix x a := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial σ ℚ)).1
  rw [map_mul]
  ext1 n
  simp only [Pi.mul_apply, WittVector.ghostMap_apply, WittVector.ghostComponent_teichmuller]
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, coordinate_field_condition_matrix, WittVector.coeff_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e : (x ^ p ^ i) ^ p ^ (n - i) = x ^ p ^ n := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hi']
  rw [mul_pow, e]; ring

theorem teichmuller_mul_integer_polynomial {σ : Type*} (x : MvPolynomial σ ℤ) (a : WittVector p (MvPolynomial σ ℤ)) :
    WittVector.teichmuller p x * a = coordinate_field_condition_matrix x a := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  rw [map_mul, WittVector.map_teichmuller, witt_map_coordinate_field_condition_matrix, teichmuller_mul_rational_polynomial]

theorem teichmuller_mul_coordinates {S : Type*} [CommRing S] (x : S) (a : WittVector p S) :
    WittVector.teichmuller p x * a = coordinate_field_condition_matrix x a := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S :=
    MvPolynomial.eval₂Hom (Int.castRingHom S) fun o => o.elim x a.coeff
  have hx : f (X none) = x := by simp [f]
  have ha : WittVector.map f (WittVector.mk p fun i => (X (some i) : MvPolynomial (Option ℕ) ℤ)) = a := by
    ext i; simp [f, WittVector.map_coeff]
  have := congrArg (WittVector.map f)
    (teichmuller_mul_integer_polynomial (p := p) (X none : MvPolynomial (Option ℕ) ℤ) (WittVector.mk p fun i => X (some i)))
  rwa [map_mul, WittVector.map_teichmuller, witt_map_coordinate_field_condition_matrix, hx, ha] at this

end OrderedFamilyIso

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : Mri_100 S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem teichmuller_mul_coeff_2 (x : S) (a : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p x * a).coeff j = x ^ p ^ j * a.coeff j := by
  rw [OrderedFamilyIso.teichmuller_mul_coordinates]; simp [OrderedFamilyIso.coordinate_field_condition_matrix]

namespace OrderedFamilyIso
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

def exists_power_ideal_cancel (Φ : Mri_100 S) : Subring (LaurentPolynomial S) where
  carrier := {f | ∀ x, f.coeff x ∈ Φ.F x}
  mul_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    refine AddSubgroup.sum_mem _ fun h _ => ?_
    have := Φ.mul (hf h) (hg (-h + x))
    rwa [add_neg_cancel_left] at this
  one_mem' x := by
    have e : (1 : LaurentPolynomial S) = AddMonoidAlgebra.single 0 1 := rfl
    rw [e, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; exact Φ.one
    · exact zero_mem _
  add_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hf x) (hg x)
  zero_mem' x := by simp
  neg_mem' {f} hf x := by
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]; exact neg_mem (hf x)

theorem single_mem_iff_mem_filtration {Φ : Mri_100 S} (x : ℤ) (s : S) :
    AddMonoidAlgebra.single x s ∈ exists_power_ideal_cancel Φ ↔ s ∈ Φ.F x := by
  constructor
  · intro h; have := h x
    rwa [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
  · intro h y
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with e
    · subst e; exact h
    · exact zero_mem _

def witt_subring (A : Subring S) : Subring (WittVector p S) := (WittVector.map A.subtype).range

theorem mem_witt_subring_iff {A : Subring S} {w : WittVector p S} : w ∈ witt_subring A ↔ ∀ j, w.coeff j ∈ A := by
  constructor
  · rintro ⟨v, rfl⟩ j; rw [WittVector.map_coeff]; exact (v.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨w.coeff j, h j⟩, ?_⟩
    ext j; simp [WittVector.map_coeff]

def exists_ring_maps_with_nilpotent_images (γ : ℤ) (c : WittVector p S) : WittVector p (LaurentPolynomial S) :=
  WittVector.teichmuller p (LaurentPolynomial.T γ) * WittVector.map LaurentPolynomial.C c

theorem mem_witt_subring_iff_coeff {Φ : Mri_100 S} {γ : ℤ} {c : WittVector p S} :
    exists_ring_maps_with_nilpotent_images γ c ∈ witt_subring (exists_power_ideal_cancel Φ) ↔ ∀ j, c.coeff j ∈ Φ.F (γ * (p : ℤ) ^ j) := by
  rw [mem_witt_subring_iff]
  refine forall_congr' fun j => ?_
  rw [exists_ring_maps_with_nilpotent_images, teichmuller_mul_coeff_2, WittVector.map_coeff, LaurentPolynomial.T_pow, mul_comm,
    ← LaurentPolynomial.single_eq_C_mul_T, single_mem_iff_mem_filtration]
  have e : ((p ^ j : ℕ) : ℤ) * γ = γ * (p : ℤ) ^ j := by push_cast; ring
  rw [e]

theorem refinement_add (γ : ℤ) (c d : WittVector p S) : exists_ring_maps_with_nilpotent_images γ (c + d) = exists_ring_maps_with_nilpotent_images γ c + exists_ring_maps_with_nilpotent_images γ d := by
  simp [exists_ring_maps_with_nilpotent_images, mul_add]

theorem refinement_neg (γ : ℤ) (c : WittVector p S) : exists_ring_maps_with_nilpotent_images γ (-c) = -exists_ring_maps_with_nilpotent_images γ c := by
  rw [exists_ring_maps_with_nilpotent_images, exists_ring_maps_with_nilpotent_images, map_neg, mul_neg]

theorem refinement_mul (γ δ : ℤ) (c d : WittVector p S) : exists_ring_maps_with_nilpotent_images (γ + δ) (c * d) = exists_ring_maps_with_nilpotent_images γ c * exists_ring_maps_with_nilpotent_images δ d := by
  simp only [exists_ring_maps_with_nilpotent_images, map_mul, LaurentPolynomial.T_add]; ring

def trdeg_of_independent_coordinate_polynomials (m : ℕ) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => if j ≤ m then a.coeff j else 0

theorem truncation_coeff_of_le {m j : ℕ} (a : WittVector p S) (h : j ≤ m) : (trdeg_of_independent_coordinate_polynomials m a).coeff j = a.coeff j := by
  simp [trdeg_of_independent_coordinate_polynomials, h]

theorem valuation_refinement_congr {Φ : Mri_100 S} {γ : ℤ} {m : ℕ} {a : WittVector p S} (h : witt_coefficient_condition Φ γ m a) :
    exists_ring_maps_with_nilpotent_images γ (trdeg_of_independent_coordinate_polynomials m a) ∈ witt_subring (exists_power_ideal_cancel Φ) := by
  rw [mem_witt_subring_iff_coeff]; intro j
  simp only [trdeg_of_independent_coordinate_polynomials, WittVector.coeff_mk]
  split_ifs with hj
  · exact h j hj
  · exact zero_mem _

theorem witt_condition_of_coeff_agreement {Φ : Mri_100 S} {γ : ℤ} {m : ℕ} {c a : WittVector p S} (h : exists_ring_maps_with_nilpotent_images γ c ∈ witt_subring (exists_power_ideal_cancel Φ))
    (e : ∀ j ≤ m, a.coeff j = c.coeff j) : witt_coefficient_condition Φ γ m a := fun j hj => by
  rw [e j hj]; exact mem_witt_subring_iff_coeff.1 h j

end OrderedFamilyIso

open OrderedFamilyIso

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : Mri_100 S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem truncate_eq_iff_coeff_eq : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b ↔
    ∀ j ≤ m, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff ⟨j, by omega⟩) h
    simpa [TruncatedWittVector.coeff_truncate] using this
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact h i (by omega)

namespace OrderedFamilyIso
theorem trunc_eq_of_coeff_vanish {m : ℕ} {a b : WittVector p S} (h : ∀ j ≤ m, a.coeff j = b.coeff j) :
    WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b := truncate_eq_iff_coeff_eq.2 h
theorem truncate_valuation_lift (m : ℕ) (a : WittVector p S) :
    WittVector.truncate (m + 1) (trdeg_of_independent_coordinate_polynomials m a) = WittVector.truncate (m + 1) a :=
  trunc_eq_of_coeff_vanish fun j hj => truncation_coeff_of_le a hj
end OrderedFamilyIso

set_option linter.unusedSectionVars false
theorem witt_coefficient_condition.exists_bounded_local_ideal_expansion : witt_coefficient_condition Φ γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]; exact zero_mem _

theorem witt_coefficient_condition.tendsto_of_flat_valuation_transfer : witt_coefficient_condition Φ 0 m (1 : WittVector p S) := fun j _ => by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero]; simpa using Φ.one
  · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj]; exact zero_mem _

theorem witt_coefficient_condition.ideal_morphism_transport (ha : witt_coefficient_condition Φ γ m a) (e : γ = δ) : witt_coefficient_condition Φ δ m a := e ▸ ha

theorem witt_coefficient_condition.add (ha : witt_coefficient_condition Φ γ m a) (hb : witt_coefficient_condition Φ γ m b) : witt_coefficient_condition Φ γ m (a + b) := by
  refine witt_condition_of_coeff_agreement (c := trdeg_of_independent_coordinate_polynomials m a + trdeg_of_independent_coordinate_polynomials m b) ?_ ?_
  · rw [refinement_add]; exact add_mem (valuation_refinement_congr ha) (valuation_refinement_congr hb)
  · refine truncate_eq_iff_coeff_eq.1 ?_
    rw [map_add, map_add, truncate_valuation_lift, truncate_valuation_lift]

theorem witt_coefficient_condition.exi_106 (ha : witt_coefficient_condition Φ γ m a) : witt_coefficient_condition Φ γ m (-a) := by
  refine witt_condition_of_coeff_agreement (c := -trdeg_of_independent_coordinate_polynomials m a) ?_ ?_
  · rw [refinement_neg]; exact neg_mem (valuation_refinement_congr ha)
  · refine truncate_eq_iff_coeff_eq.1 ?_
    rw [map_neg, map_neg, truncate_valuation_lift]

theorem witt_coefficient_condition.mul (ha : witt_coefficient_condition Φ γ m a) (hb : witt_coefficient_condition Φ δ m b) : witt_coefficient_condition Φ (γ + δ) m (a * b) := by
  refine witt_condition_of_coeff_agreement (c := trdeg_of_independent_coordinate_polynomials m a * trdeg_of_independent_coordinate_polynomials m b) ?_ ?_
  · rw [refinement_mul]; exact mul_mem (valuation_refinement_congr ha) (valuation_refinement_congr hb)
  · refine truncate_eq_iff_coeff_eq.1 ?_
    rw [map_mul, map_mul, truncate_valuation_lift, truncate_valuation_lift]

theorem witt_coefficient_condition.pow (ha : witt_coefficient_condition Φ γ m a) (r : ℕ) : witt_coefficient_condition Φ (r * γ) m (a ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact witt_coefficient_condition.tendsto_of_flat_valuation_transfer.ideal_morphism_transport (by simp)
  | succ r ih => rw [pow_succ]; exact (ih.mul ha).ideal_morphism_transport (by push_cast; ring)

theorem witt_coefficient_condition.pol_100 {ι : Type*} {t : Finset ι} {c : ι → WittVector p S} (h : ∀ i ∈ t, witt_coefficient_condition Φ γ m (c i)) :
    witt_coefficient_condition Φ γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact witt_coefficient_condition.exists_bounded_local_ideal_expansion
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem witt_coefficient_condition.witt_weight_bound_teichmuller {x : S} (hx : x ∈ Φ.F γ) : witt_coefficient_condition Φ γ m (WittVector.teichmuller p x) := fun j _ => by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.teichmuller_coeff_zero]; simpa using hx
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj]; exact zero_mem _

theorem witt_coefficient_condition.mono (hm : Monotone Φ.F) (ha : witt_coefficient_condition Φ γ m a) (h : γ ≤ δ) : witt_coefficient_condition Φ δ m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right h (by positivity)) (ha j hj)

theorem witt_coefficient_condition.algebraic_relation_of_cofinite_specializations {k : Type*} [CommRing k] [Algebra k S] (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0)
    (c : WittVector p k) : witt_coefficient_condition Φ 0 m (algebraic_relation_of_cofinite_specializations p k S c) := fun j _ => by
  rw [MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations, WittVector.map_coeff, zero_mul]; exact hk _

theorem witt_coefficient_condition.arithmeticAction_1 {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, witt_coefficient_condition Φ γ m (z i)) (i : Fin n) :
    witt_coefficient_condition Φ γ m (arithmeticAction_1 B z i) := by
  simp only [MultivariatePolynomial_2.arithmeticAction_1, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact witt_coefficient_condition.pol_100 fun l _ => ((witt_coefficient_condition.algebraic_relation_of_cofinite_specializations hk (B i l)).mul (hz l)).ideal_morphism_transport (zero_add γ)

namespace OrderedFamilyIso
theorem witt_coeff_add_of_lower_zero {x y : WittVector p S} {j : ℕ} (hx : ∀ l < j, x.coeff l = 0)
    (hy : ∀ l < j, y.coeff l = 0) :
    (∀ l < j, (x + y).coeff l = 0) ∧ (x + y).coeff j = x.coeff j + y.coeff j := by
  obtain ⟨u, rfl⟩ : ∃ u, x = WittVector.verschiebung^[j] u := ⟨_, WittVector.eq_iterate_verschiebung hx⟩
  obtain ⟨v, rfl⟩ : ∃ v, y = WittVector.verschiebung^[j] v := ⟨_, WittVector.eq_iterate_verschiebung hy⟩
  rw [← iterate_map_add]
  refine ⟨fun l hl => WittVector.iterate_verschiebung_coeff_eq_zero _ hl, ?_⟩
  have h1 := WittVector.iterate_verschiebung_coeff (u + v) j 0
  have h2 := WittVector.iterate_verschiebung_coeff u j 0
  have h3 := WittVector.iterate_verschiebung_coeff v j 0
  simp only [zero_add] at h1 h2 h3
  rw [h1, h2, h3, WittVector.add_coeff_zero]
end OrderedFamilyIso

theorem compare_sections_of_orbit_bounds (A : Subring S) (j : ℕ) (ha : ∀ l < j, a.coeff l ∈ A) (hb : ∀ l < j, b.coeff l ∈ A) :
    (a + b).coeff j - a.coeff j - b.coeff j ∈ A := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have complexity_select_option : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l; simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  have h_loc_24499 : ∀ l, c.coeff l ∈ A := by
    have : c ∈ witt_subring A := by
      refine add_mem (mem_witt_subring_iff.2 fun l => ?_) (mem_witt_subring_iff.2 fun l => ?_) <;>
      · rw [complexity_select_option]; split_ifs with h
        · first | exact ha l h | exact hb l h
        · exact zero_mem _
    exact mem_witt_subring_iff.1 this
  set a2 := WittVector.select (fun i => ¬P i) a
  set blm_100 := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ (x : WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl; rw [complexity_select_option]; simp [P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + blm_100)) := by
    have complex_linear_part_basis : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have antilinear_part_eq : WittVector.select P b + blm_100 = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -complex_linear_part_basis - antilinear_part_eq
  have hab := OrderedFamilyIso.witt_coeff_add_of_lower_zero (hi a) (hi b)
  have hcab := OrderedFamilyIso.witt_coeff_add_of_lower_zero (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [complexity_select_option, if_neg (lt_irrefl j)]
    have h1 : c2.coeff j = c.coeff j := by rw [complexity_select_option]; simp [P]
    have h2 : a2.coeff j = a.coeff j := by rw [complexity_select_option]; simp [P]
    have h3 : blm_100.coeff j = b.coeff j := by rw [complexity_select_option]; simp [P]
    rw [h1, h2, h3]
    convert h_loc_24499 j using 1; ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left; rw [complexity_select_option, if_neg hl]

end MultivariatePolynomial_2
