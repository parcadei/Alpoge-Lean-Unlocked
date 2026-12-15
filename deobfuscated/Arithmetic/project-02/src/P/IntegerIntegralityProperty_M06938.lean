import P.ModelLiftingPrinciples_M45104
import P.RankQuotientProdKer_M00817
import P.ResidueSpecializationOfCore_M04026

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.PolynomialSpecialization_7
open ArithmeticProducts (Dua_100 homogeneous_system_of_integral_extension)

private theorem exists_multiset_of_kernels {A : Type} [CommRing A] [Algebra ℂ A] {S : Set (A →ₐ[ℂ] ℂ)}
    (t : Multiset (Ideal A)) (ht : ∀ P ∈ t, ∃ x ∈ S, RingHom.ker x = P) :
    ∃ s : Multiset (A →ₐ[ℂ] ℂ), (∀ x ∈ s, x ∈ S) ∧ (s.map fun x => RingHom.ker x) = t := by
  induction t using Multiset.induction_on with
  | empty => exact ⟨0, by simp, rfl⟩
  | cons P t ih =>
    obtain ⟨x, hx, rfl⟩ := ht P (Multiset.mem_cons_self P t)
    obtain ⟨s, hs, rfl⟩ := ih fun Q hQ => ht Q (Multiset.mem_cons_of_mem hQ)
    exact ⟨x ::ₘ s, Multiset.forall_mem_cons.2 ⟨hx, hs⟩, Multiset.map_cons _ _ _⟩

private theorem alg_hom_eq_of_ker_le {A : Type} [CommRing A] [Algebra ℂ A] {x x' : A →ₐ[ℂ] ℂ}
    (h : RingHom.ker x ≤ RingHom.ker x') : x = x' := by
  ext y
  have : y - algebraMap ℂ A (x y) ∈ RingHom.ker x' := h (by simp [RingHom.mem_ker])
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, sub_eq_zero] at this
  exact this.symm

private theorem exists_duplicate_of_card_to_finset_lt {α : Type*} [DecidableEq α] {s : Multiset α}
    (h : s.toFinset.card < Multiset.card s) : ∃ x, Multiset.replicate 2 x ≤ s := by
  by_contra hc
  push Not at hc
  have hnd : s.Nodup := Multiset.nodup_iff_count_le_one.2 fun x => by
    by_contra hx
    exact hc x (Multiset.le_count_iff_replicate_le.1 (by omega))
  rw [Multiset.toFinset_card_of_nodup hnd] at h
  exact lt_irrefl _ h

theorem integer_integrality_property : laurent_fiber_multiplicity_condition := by
  classical
  intro A k φ b hb hA
  have := hb.dedekind_affine_ring hA
  have eva_108 : ∀ β : ℂ, φ - algebraMap ℂ A β ≠ 0 := fun β h =>
    X_sub_C_ne_zero β (hb.int_aeval_injective_of_algebraic_independent (by simpa using h))
  have exists_det_difference_representation : ∀ x : A →ₐ[ℂ] ℂ, RingHom.ker x ≠ ⊥ := fun x h =>
    eva_108 (x φ) (Ideal.mem_bot.1 (h ▸ by simp [RingHom.mem_ker]))
  refine ⟨fun l => ?_, fun β hk => ?_⟩
  · have h := ArithmeticProducts.rank_quotient_prod_ker (l : Multiset (A →ₐ[ℂ] ℂ)) fun x _ => exists_det_difference_representation x
    rwa [Multiset.map_coe, Multiset.prod_coe, Multiset.coe_card] at h
  have hI : Ideal.span {φ - algebraMap ℂ A β} ≠ ⊥ := by simpa using eva_108 β
  obtain ⟨s, hs, hst⟩ := exists_multiset_of_kernels (S := homogeneous_system_of_integral_extension φ β)
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {φ - algebraMap ℂ A β})) fun P hP =>
      hb.chart_matrix_kernel_eq β P (Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P hP))
        (Ideal.dvd_span_singleton.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
  have height_bound_prod : (s.map fun x => RingHom.ker x).prod = Ideal.span {φ - algebraMap ℂ A β} := by
    rw [hst, Ideal.prod_normalizedFactors_eq_self hI]
  have hcard : Multiset.card s = k := by
    have h := ArithmeticProducts.rank_quotient_prod_ker s fun x _ => exists_det_difference_representation x
    rw [height_bound_prod, hb.rank_fiber_quotient] at h
    exact_mod_cast h.symm
  have h_mem_1423 : homogeneous_system_of_integral_extension φ β = s.toFinset := by
    refine Set.ext fun x => ⟨fun hx => ?_, fun hx => hs x (Multiset.mem_toFinset.1 hx)⟩
    have hle : (s.map fun x => RingHom.ker x).prod ≤ RingHom.ker x := by
      rw [height_bound_prod, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, show x φ = β from hx]
      simp
    obtain ⟨x', hx', h⟩ := ((RingHom.ker_isPrime x).multiset_prod_map_le _).1 hle
    exact Multiset.mem_toFinset.2 (alg_hom_eq_of_ker_le h ▸ hx')
  rw [h_mem_1423, Set.ncard_coe_finset, ← hcard] at hk
  obtain ⟨x, hx⟩ := exists_duplicate_of_card_to_finset_lt hk
  refine ⟨x, ?_⟩
  have e2 : ((Multiset.replicate 2 x).map fun x => RingHom.ker x).prod = RingHom.ker x ^ 2 := by
    simp [pow_two]
  rw [← e2, ← Ideal.dvd_span_singleton, ← height_bound_prod]
  exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hx)

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.PolynomialSpecialization_7
