import Mathlib
import P.EncardGeOfShortVector_M51919
import P.MemCongruenceSubgroupIff_M45720

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace Local_1

namespace NumberRingIntegrals

open NumberField

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma is_unit_quotient_prime_pow_of_not_mem (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    IsUnit (Ideal.Quotient.mk (Q ^ k) y) := by
  have hlt : Q < Q ⊔ Ideal.span {y} :=
    lt_of_le_of_ne le_sup_left (fun h => hy (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)))
  have h1 : Q ⊔ Ideal.span {y} = ⊤ := hQ.out.2 _ hlt
  have h2 : IsCoprime Q (Ideal.span {y}) := Ideal.isCoprime_iff_sup_eq.mpr h1
  have h3 : Q ^ k ⊔ Ideal.span {y} = ⊤ := Ideal.isCoprime_iff_sup_eq.mp (h2.pow_left)
  have h4 : (1 : 𝓞 M) ∈ Q ^ k ⊔ Ideal.span {y} := h3 ▸ Submodule.mem_top
  obtain ⟨a, ha, z, hz, h_loc_21498⟩ := Submodule.mem_sup.mp h4
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have h0 : Ideal.Quotient.mk (Q ^ k) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have h5 : Ideal.Quotient.mk (Q ^ k) (a + c * y) = 1 := by rw [h_loc_21498, map_one]
  rw [map_add, h0, zero_add, map_mul, mul_comm] at h5
  exact isUnit_iff_exists_inv.mpr ⟨_, h5⟩

private noncomputable def bounded_doubled_coordinates (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    (𝓞 M ⧸ Q ^ k)ˣ :=
  (is_unit_quotient_prime_pow_of_not_mem Q hQ k y hy).unit

private lemma coe_quotient_unit_eq_mk (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    ((bounded_doubled_coordinates Q hQ k y hy : (𝓞 M ⧸ Q ^ k)ˣ) : 𝓞 M ⧸ Q ^ k) = Ideal.Quotient.mk (Q ^ k) y :=
  IsUnit.unit_spec _

private lemma differential_cover_transform (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (a : Mˣ) (ha : a ∈ prime_congruence_subgroup M Q 0) :
    ∃ binary_component : 𝓞 M × 𝓞 M, binary_component.1 ∉ Q ∧ binary_component.2 ∉ Q ∧ (a : M) * (binary_component.2 : M) = (binary_component.1 : M) := by
  have := hQ.isPrime
  obtain ⟨x, y, hx, hy, h, -⟩ := (mem_congruence_subgroup_iff (K := M) Q 0 a).mp ha
  exact ⟨(x, y), hx, hy, h⟩

private noncomputable def exists_specialization_algebra (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (a : Mˣ)
    (ha : a ∈ prime_congruence_subgroup M Q 0) : (𝓞 M ⧸ Q ^ k)ˣ :=
  bounded_doubled_coordinates Q hQ k (Classical.choose (differential_cover_transform Q hQ a ha)).1
      (Classical.choose_spec (differential_cover_transform Q hQ a ha)).1 /
    bounded_doubled_coordinates Q hQ k (Classical.choose (differential_cover_transform Q hQ a ha)).2
      (Classical.choose_spec (differential_cover_transform Q hQ a ha)).2.1

private lemma quotient_unit_div (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (a : Mˣ)
    (ha : a ∈ prime_congruence_subgroup M Q 0) (x y : 𝓞 M) (hx : x ∉ Q) (hy : y ∉ Q) (h : (a : M) * (y : M) = x) :
    exists_specialization_algebra Q hQ k a ha = bounded_doubled_coordinates Q hQ k x hx / bounded_doubled_coordinates Q hQ k y hy := by
  unfold exists_specialization_algebra
  obtain ⟨hx0, hy0, h0⟩ := Classical.choose_spec (differential_cover_transform Q hQ a ha)
  set x0 := (Classical.choose (differential_cover_transform Q hQ a ha)).1
  set frame_residual := (Classical.choose (differential_cover_transform Q hQ a ha)).2
  rw [div_eq_div_iff_mul_eq_mul]
  apply Units.ext
  simp only [Units.val_mul, coe_quotient_unit_eq_mk, ← map_mul]
  congr 1
  apply RingOfIntegers.coe_injective
  simp only [map_mul]
  change (x0 : M) * (y : M) = (x : M) * (frame_residual : M)
  rw [← h0, ← h]
  ring

private noncomputable def congruence_reduction_hom (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    prime_congruence_subgroup M Q 0 →* (𝓞 M ⧸ Q ^ k)ˣ where
  toFun a := exists_specialization_algebra Q hQ k a.1 a.2
  map_one' := by
    have h1 : (1 : 𝓞 M) ∉ Q := fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h)
    rw [quotient_unit_div Q hQ k _ _ 1 1 h1 h1 (by simp), div_self']
  map_mul' a b := by
    obtain ⟨⟨x, y⟩, hx, hy, h⟩ := differential_cover_transform Q hQ a.1 a.2
    obtain ⟨⟨x', y'⟩, hx', hy', h'⟩ := differential_cover_transform Q hQ b.1 b.2
    have := hQ.isPrime
    have hxx : x * x' ∉ Q := fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hx hx'
    have h_loc_7969 : y * y' ∉ Q := fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hy hy'
    have hab : ((a * b : prime_congruence_subgroup M Q 0) : Mˣ).1 * ((y * y' : 𝓞 M) : M) = ((x * x' : 𝓞 M) : M) := by
      simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
      change (a : Mˣ).1 * (b : Mˣ).1 * ((y : M) * (y' : M)) = (x : M) * (x' : M)
      rw [← h, ← h']
      ring
    show exists_specialization_algebra Q hQ k (a * b).1 (a * b).2 = exists_specialization_algebra Q hQ k a.1 a.2 * exists_specialization_algebra Q hQ k b.1 b.2
    rw [quotient_unit_div Q hQ k _ _ (x * x') (y * y') hxx h_loc_7969 hab, quotient_unit_div Q hQ k _ _ x y hx hy h,
      quotient_unit_div Q hQ k _ _ x' y' hx' hy' h', div_mul_div_comm]
    congr 1 <;> apply Units.ext <;> simp [coe_quotient_unit_eq_mk]

private lemma ker_congruence_reduction (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    (congruence_reduction_hom Q hQ k).ker = (prime_congruence_subgroup M Q k).subgroupOf (prime_congruence_subgroup M Q 0) := by
  have := hQ.isPrime
  ext a
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  change exists_specialization_algebra Q hQ k a.1 a.2 = 1 ↔ _
  constructor
  · intro h1
    obtain ⟨⟨x, y⟩, hx, hy, h⟩ := differential_cover_transform Q hQ a.1 a.2
    rw [quotient_unit_div Q hQ k _ _ x y hx hy h, div_eq_one] at h1
    have h2 := congrArg Units.val h1
    rw [coe_quotient_unit_eq_mk, coe_quotient_unit_eq_mk, Ideal.Quotient.eq] at h2
    exact (mem_congruence_subgroup_iff (K := M) Q k a.1).mpr ⟨x, y, hx, hy, h, h2⟩
  · intro h1
    obtain ⟨x, y, hx, hy, h, hxy⟩ := (mem_congruence_subgroup_iff (K := M) Q k a.1).mp h1
    rw [quotient_unit_div Q hQ k _ _ x y hx hy h, div_eq_one]
    apply Units.ext
    rw [coe_quotient_unit_eq_mk, coe_quotient_unit_eq_mk, Ideal.Quotient.eq]
    exact hxy

private lemma congruence_rel_index_ne_zero (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    (prime_congruence_subgroup M Q k).relIndex (prime_congruence_subgroup M Q 0) ≠ 0 := by
  have hbot : Q ≠ ⊥ := (Ideal.bot_lt_of_maximal Q (RingOfIntegers.not_isField M)).ne'
  have : Finite (𝓞 M ⧸ Q ^ k) := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero k hbot)
  rw [Subgroup.relIndex, ← ker_congruence_reduction Q hQ k]
  exact Subgroup.FiniteIndex.index_ne_zero

theorem finite_index_prime_congruence_intersection (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ) :
    ((⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), prime_congruence_subgroup M Q k).subgroupOf
      (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), prime_congruence_subgroup M Q 0)).FiniteIndex := by
  have := hp.isPrime
  have hfin : Finite {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} := by
    have hf := IsDedekindDomain.primesOver_finite p (𝓞 M)
    refine Finite.of_injective (β := p.primesOver (𝓞 M))
      (fun Q => ⟨Q.1, Q.2.1.isPrime, ⟨Q.2.2.symm⟩⟩) ?_
    · intro a b hab
      apply Subtype.ext
      have h := congrArg Subtype.val hab
      exact h
  constructor
  rw [← Subgroup.relIndex, iInf_subtype', iInf_subtype']
  refine Subgroup.relIndex_iInf_ne_zero (fun Q => ?_)
  exact mt (Subgroup.relIndex_eq_zero_of_le_right (iInf_le _ Q)) (congruence_rel_index_ne_zero Q.1 Q.2.1 k)

end NumberRingIntegrals

end Local_1

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
