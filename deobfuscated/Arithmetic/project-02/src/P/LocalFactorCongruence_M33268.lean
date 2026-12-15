module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {R S : Type} [CommRing R] [CommRing S]

def coeff_eq_one_and_nat_degree_le (n : ℕ) (q : R[X]) : Prop := q.coeff n = 1 ∧ q.natDegree ≤ n

def polynomial_degree_relation (n : ℕ) (l q : R[X]) : Prop := (l * q).coeff n = 1

def ring_hom_family_condition {Ω : Type*} {S : Ω → Type} [∀ o, CommRing (S o)] (f : ∀ o, R →+* S o) : Prop :=
  ∀ r, (∀ o, f o r = 0) → r = 0

def complex_coeff_set (q : R[X]) : Set R := Set.range q.coeff

def specialization_set (q : R[X][Y]) : Set R := Set.range fun weighted_polynomial_degree : ℕ × ℕ => (q.coeff weighted_polynomial_degree.2).coeff weighted_polynomial_degree.1

theorem coeff_eq_one_and_nat_degree_le.monic_of_monic_specializations {n : ℕ} {q : R[X]} (h : coeff_eq_one_and_nat_degree_le n q) : q.Monic := by
  exact monic_of_natDegree_le_of_coeff_eq_one n h.2 h.1

theorem coeff_eq_one_and_nat_degree_le.nat_degree_eq [Nontrivial R] {n : ℕ} {q : R[X]} (h : coeff_eq_one_and_nat_degree_le n q) : q.natDegree = n := by
  exact natDegree_eq_of_le_of_coeff_ne_zero h.2 (by rw [h.1]; exact one_ne_zero)

theorem degree_condition_of_monic {n : ℕ} {q : R[X]} (h : q.Monic) (hn : q.natDegree = n) : coeff_eq_one_and_nat_degree_le n q := by
  subst hn
  exact ⟨h.coeff_natDegree, le_rfl⟩

theorem coeff_eq_one_and_nat_degree_le.map {n : ℕ} {q : R[X]} (h : coeff_eq_one_and_nat_degree_le n q) (f : R →+* S) : coeff_eq_one_and_nat_degree_le n (q.map f) := by
  exact ⟨by rw [coeff_map, h.1, map_one], natDegree_map_le.trans h.2⟩

theorem polynomial_degree_relation.map {n : ℕ} {l q : R[X]} (h : polynomial_degree_relation n l q) (f : R →+* S) :
    polynomial_degree_relation n (l.map f) (q.map f) := by
  unfold polynomial_degree_relation at h ⊢
  rw [← Polynomial.map_mul, coeff_map, h, map_one]

theorem polynomial_degree_relation.local_factor_congruence [Nontrivial R] {n : ℕ} {l q : R[X]} (h : polynomial_degree_relation n l q) : q ≠ 0 := by
  rintro rfl
  unfold polynomial_degree_relation at h
  rw [mul_zero, coeff_zero] at h
  exact zero_ne_one h

theorem finite_complex_coeff_set (q : R[X]) : (complex_coeff_set q).Finite := by
  refine (((Set.finite_Iic q.natDegree).image q.coeff).insert 0).subset ?_
  rintro _ ⟨i, rfl⟩
  by_cases hi : i ≤ q.natDegree
  · exact Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩
  · exact Set.mem_insert_iff.2 (Or.inl (coeff_eq_zero_of_natDegree_lt (not_le.1 hi)))

theorem specialization_set_finite (q : R[X][Y]) : (specialization_set q).Finite := by
  refine ((Set.finite_Iic q.natDegree).biUnion fun j _ => finite_complex_coeff_set (q.coeff j)).subset ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  by_cases hj : j ≤ q.natDegree
  · exact Set.mem_biUnion (x := j) hj ⟨i, rfl⟩
  · refine Set.mem_biUnion (x := 0) (Nat.zero_le _) ⟨(q.coeff 0).natDegree + 1, ?_⟩
    simp only
    rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hj), coeff_zero,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]

theorem complex_coeff_set_map (q : R[X]) (f : R →+* S) : complex_coeff_set (q.map f) = f '' complex_coeff_set q := by
  ext x
  simp [complex_coeff_set, coeff_map]

theorem specialization_set_map (q : R[X][Y]) (f : R →+* S) : specialization_set (q.map (mapRingHom f)) = f '' specialization_set q := by
  ext x
  simp [specialization_set, coeff_map]

theorem exists_polynomial_over_subfield_1 {A : Subring R} {q : R[X]} (h : complex_coeff_set q ⊆ A) :
    ∃ q' : A[X], q'.map A.subtype = q := by
  have hl : q ∈ lifts A.subtype :=
    (lifts_iff_coeff_lifts q).2 fun n => ⟨⟨q.coeff n, h ⟨n, rfl⟩⟩, rfl⟩
  exact (lifts_iff_set_range q).1 hl

theorem exists_bivariate_lift {A : Subring R} {q : R[X][Y]} (h : specialization_set q ⊆ A) :
    ∃ q' : A[X][Y], q'.map (mapRingHom A.subtype) = q := by
  have hl : q ∈ lifts (mapRingHom A.subtype) := by
    refine (lifts_iff_coeff_lifts q).2 fun j => ?_
    obtain ⟨p, hp⟩ := exists_polynomial_over_subfield_1 (A := A) (q := q.coeff j) (by
      rintro _ ⟨i, rfl⟩
      exact h ⟨(i, j), rfl⟩)
    exact ⟨p, hp⟩
  exact (lifts_iff_set_range q).1 hl

theorem finite_type_of_finite_integral_closure {s : Set R} (hs : s.Finite) : Algebra.FiniteType ℤ (Subring.closure s) := by
  have hfg : (Algebra.adjoin ℤ s).FG := Subalgebra.fg_def.2 ⟨s, hs, rfl⟩
  exact ((Subalgebra.fg_iff_finiteType _).1 hfg).equiv (Subring.closureEquivAdjoinInt s).symm

namespace ring_hom_family_condition

variable {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o} (hf : ring_hom_family_condition f)
include hf

theorem eq {a b : R} (h : ∀ o, f o a = f o b) : a = b := by
  exact sub_eq_zero.1 (hf _ fun o => by rw [map_sub, h o, sub_self])

theorem polynomial : ring_hom_family_condition fun o => mapRingHom (f o) := by
  intro p hp
  ext n
  rw [coeff_zero]
  refine hf _ fun o => ?_
  have := congrArg (fun r : (T o)[X] => r.coeff n) (hp o)
  simpa [coeff_map] using this

theorem ring_hom_family_restrict (A : Subring R) : ring_hom_family_condition fun o => (f o).comp A.subtype := by
  intro a ha
  exact Subtype.ext (hf _ ha)

theorem minpoly_nat_degree_le_of_size {n : ℕ} {q : R[X]} (h : ∀ o, (q.map (f o)).natDegree ≤ n) : q.natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  refine hf _ fun o => ?_
  rw [← coeff_map]
  exact natDegree_le_iff_coeff_eq_zero.1 (h o) N hN

theorem projective_coordinate_polynomial_bound {n : ℕ} {q : R[X]} (h : ∀ o, coeff_eq_one_and_nat_degree_le n (q.map (f o))) : coeff_eq_one_and_nat_degree_le n q := by
  refine ⟨hf.eq fun o => ?_, hf.minpoly_nat_degree_le_of_size fun o => (h o).2⟩
  rw [map_one, ← coeff_map]
  exact (h o).1

theorem polynomial_condition_descends {n : ℕ} {l q : R[X]} (h : ∀ o, polynomial_degree_relation n (l.map (f o)) (q.map (f o))) :
    polynomial_degree_relation n l q := by
  unfold polynomial_degree_relation at h ⊢
  refine hf.eq fun o => ?_
  rw [map_one, ← coeff_map, Polynomial.map_mul]
  exact h o

theorem galois_prime_set_estimate {G E : R[X]} (hG : G.Monic) (h : ∀ o, G.map (f o) ∣ E.map (f o)) : G ∣ E := by
  rw [← modByMonic_eq_zero_iff_dvd hG]
  refine hf.polynomial _ fun o => ?_
  rw [coe_mapRingHom, map_modByMonic _ hG]
  exact (modByMonic_eq_zero_iff_dvd (hG.map _)).2 (h o)

end ring_hom_family_condition

end w_arith.scalar_extension_condition_1
