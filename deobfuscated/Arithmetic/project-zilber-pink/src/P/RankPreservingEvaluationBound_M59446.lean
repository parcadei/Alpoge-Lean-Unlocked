module
public import P.TruncateEqIffCoeffEq_M14500

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomialTheory
open MvPolynomial MultivariatePolynomial_2

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def rank_preserving_evaluation_bound (u : RelationTerm dep) : Set (RelationTerm dep) := {t | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2}

variable (p K) in
def compare_local_sections (u : RelationTerm dep) : Pol_101 (Pol_101 K dep) dep := eventually_distance_bound_of_rationality p dep K (X u) - C (X u) - X u

theorem variable_mem_supported {σ R : Type*} [CommRing R] {T : Set σ} {t : σ} (ht : t ∈ T) :
    (X t : MvPolynomial σ R) ∈ supported R T :=
  Algebra.subset_adjoin (Set.mem_image_of_mem X ht)

theorem local_section_mem (u : RelationTerm dep) (A : Subring (Pol_101 (Pol_101 K dep) dep))
    (hw : ∀ t ∈ rank_preserving_evaluation_bound u, C (X t) ∈ A) (he : ∀ t ∈ rank_preserving_evaluation_bound u, X t ∈ A) : compare_local_sections p K u ∈ A := by
  have key := compare_sections_of_orbit_bounds A u.1.2 (b := exists_universal_support_polynomial p dep (Pol_101 K dep) u.1.1)
    (a := WittVector.map (C : Pol_101 K dep →+* Pol_101 (Pol_101 K dep) dep) (exists_universal_support_polynomial p dep K u.1.1))
    (fun i hi => by rw [WittVector.map_coeff, coeff_universal_polynomial_of_lt (hi.trans u.2)]; exact hw _ ⟨rfl, hi⟩)
    (fun i hi => by rw [coeff_universal_polynomial_of_lt (hi.trans u.2)]; exact he _ ⟨rfl, hi⟩)
  simpa only [compare_local_sections, witt_sum_coeff, WittVector.map_coeff, support_polynomial_top_coeff] using key

theorem linear_coeff_compare_sections_zero {u v : RelationTerm dep} (wed_100 : v ∉ rank_preserving_evaluation_bound u) :
    (compare_local_sections p K u).coeff (Finsupp.single v 1) = 0 := by
  have hs := local_section_mem (p := p) u (supported (Pol_101 K dep) (rank_preserving_evaluation_bound u)).toSubring
    (fun t _ => Subalgebra.algebraMap_mem _ _) fun t ht => variable_mem_supported ht
  rw [Subalgebra.mem_toSubring, mem_supported] at hs
  by_contra h0
  exact wed_100 (hs ((mem_vars_iff_mem_support v).2 ⟨_, mem_support_iff.2 h0, by simp⟩))

theorem coeff_compare_local_sections_mem (u : RelationTerm dep) (I : Mat_100 dep) :
    (compare_local_sections p K u).coeff I ∈ supported K (rank_preserving_evaluation_bound u) := by
  obtain ⟨Q, hQ⟩ : compare_local_sections p K u ∈ (MvPolynomial.map (σ := RelationTerm dep)
      (supported K (rank_preserving_evaluation_bound u)).val.toRingHom).range :=
    local_section_mem u _ (fun t ht => ⟨C ⟨X t, variable_mem_supported ht⟩, by simp⟩) fun t _ =>
      ⟨X t, by simp⟩
  rw [← hQ, coeff_map]; exact (Q.coeff I).2

theorem linear_coeff_eq_delta_add [DecidableEq ι] (u v : RelationTerm dep) :
    (eventually_distance_bound_of_rationality p dep K (X u)).coeff (Finsupp.single v 1) =
      (if u = v then 1 else 0) + (compare_local_sections p K u).coeff (Finsupp.single v 1) := by
  rw [compare_local_sections, coeff_sub, coeff_sub, coeff_C,
    ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm, coeff_X]
  by_cases h : u = v <;> simp [h, Finsupp.single_left_inj one_ne_zero]

end Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomialTheory
