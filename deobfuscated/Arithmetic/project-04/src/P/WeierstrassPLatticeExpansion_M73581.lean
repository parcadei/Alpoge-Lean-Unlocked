module
public import P.WeierstrassPCubicIdentity_M18960

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {L L' : PeriodPair} {s : Finset ℂ}

private lemma exists_neg_period_representative (hs : period_representatives L L' s) {t : ℂ} (ht : t ∈ s) :
    ∃ u ∈ s, -t - u ∈ L.lattice := by
  rcases hs.2.2.2 (-t) (neg_mem (hs.2.1 t ht).1) with h | h
  · exact absurd (by simpa using neg_mem h) (hs.2.1 t ht).2
  · exact h

private lemma weierstrass_values_of_neg_congruent {t u : ℂ} (h : -t - u ∈ L.lattice) :
    L.weierstrassP u = L.weierstrassP t ∧ L.derivWeierstrassP u = -L.derivWeierstrassP t := by
  have e : u = -t - (-t - u) := by ring
  constructor
  · calc L.weierstrassP u = L.weierstrassP (-t - (-t - u)) := congrArg _ e
      _ = L.weierstrassP (-t) := L.weierstrassP_sub_coe (-t) ⟨-t - u, h⟩
      _ = L.weierstrassP t := L.weierstrassP_neg t
  · calc L.derivWeierstrassP u = L.derivWeierstrassP (-t - (-t - u)) := congrArg _ e
      _ = L.derivWeierstrassP (-t) := L.derivWeierstrassP_sub_coe (-t) ⟨-t - u, h⟩
      _ = -L.derivWeierstrassP t := L.derivWeierstrassP_neg t

private lemma sum_weierstrass_deriv_quotient_eq_zero (hs : period_representatives L L' s) (x : ℂ) :
    ∑ t ∈ s, L.derivWeierstrassP t / (2 * (x - L.weierstrassP t) ^ 2) = 0 := by
  have hodd : ∀ t u : ℂ, -t - u ∈ L.lattice →
      L.derivWeierstrassP u / (2 * (x - L.weierstrassP u) ^ 2) =
        -(L.derivWeierstrassP t / (2 * (x - L.weierstrassP t) ^ 2)) := by
    intro t u h
    obtain ⟨h₁, h₂⟩ := weierstrass_values_of_neg_congruent h
    rw [h₁, h₂, neg_div]
  refine Finset.sum_involution (fun t ht ↦ (exists_neg_period_representative hs ht).choose) ?_ ?_ ?_ ?_
  · intro t ht
    rw [hodd t _ (exists_neg_period_representative hs ht).choose_spec.2, add_neg_cancel]
  · intro t ht eva_108 heq
    have h := hodd t _ (exists_neg_period_representative hs ht).choose_spec.2
    rw [heq] at h
    exact eva_108 (by linear_combination h / 2)
  · intro t ht
    exact (exists_neg_period_representative hs ht).choose_spec.1
  · intro t ht
    have hu := (exists_neg_period_representative hs ht).choose_spec
    have wed_100 := (exists_neg_period_representative hs hu.1).choose_spec
    refine hs.2.2.1 _ wed_100.1 t ht ?_
    have e : (exists_neg_period_representative hs hu.1).choose - t =
        (-(exists_neg_period_representative hs ht).choose - t) -
          (-(exists_neg_period_representative hs ht).choose - (exists_neg_period_representative hs hu.1).choose) := by
      ring
    rw [e]
    refine L.lattice.sub_mem ?_ wed_100.2
    convert hu.2 using 1
    ring

theorem weierstrass_p_lattice_expansion (hs : period_representatives L L' s)
    {z : ℂ} (hz : z ∉ L.lattice) (eva_108 : ∀ t ∈ s, L.weierstrassP z ≠ L.weierstrassP t) :
    L'.weierstrassP z = finite_rational_expression L.weierstrassP
      (fun t ↦ (4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) / 2)
      (fun t ↦ (12 * L.weierstrassP t ^ 2 - L.g₂) / 4) s (L.weierstrassP z) := by
  have h_loc_5629 : ∀ t ∈ s, L.weierstrassP (z - t) - L.weierstrassP t =
      ((4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) / 2 /
          (L.weierstrassP z - L.weierstrassP t) ^ 2 +
        (12 * L.weierstrassP t ^ 2 - L.g₂) / 4 / (L.weierstrassP z - L.weierstrassP t)) +
      L.derivWeierstrassP z *
        (L.derivWeierstrassP t / (2 * (L.weierstrassP z - L.weierstrassP t) ^ 2)) := by
    intro t ht
    have h := sub_ne_zero.mpr (eva_108 t ht)
    rw [weierstrass_p_cubic_identity L hz (hs.2.1 t ht).2 (eva_108 t ht)]
    field_simp
  rw [weierstrass_p_overlattice_sum hs, finite_rational_expression, Finset.sum_congr rfl h_loc_5629, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_weierstrass_deriv_quotient_eq_zero hs, mul_zero, add_zero]

end Corollaries_1.SubspaceDegree
