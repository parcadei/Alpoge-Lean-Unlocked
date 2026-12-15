import P.VanishingOfCommonZeros_M18070
import P.AevalSmulOfIsHomogeneous_M14823
import P.MemChartVanishingIdealIff_M37218

namespace AbelianSetting_1

namespace generating_point_field_extension_condition

open MvPolynomial Corollaries_1.LogCotangent_1 intermediate_number_field_bound_1

section AnalyticLocalSection

variable {k : Type} [Field k] {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) k} {E : Type} [Field E]
  [Algebra k E]

private theorem poly_point_condition_smul (hρ : Homogeneous_1 ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) {y : Fin (r + 1) → E} (hy : poly_point_condition ρ S y) {u : E} (hu : u ≠ 0) :
    poly_point_condition ρ S (u • y) := by
  refine ⟨hy.1.smul hρ hu, fun p hp => ?_⟩
  obtain ⟨m, hm⟩ := hS p hp
  rw [aeval_smul_of_is_homogeneous hm, hy.2 p hp, mul_zero]

private def chart_vanishing_ideal_1 (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (S : Set (MvPolynomial (Fin (r + 1)) k))
    (E : Type) [Field E] [Algebra k E] (b : Fin (r + 1)) : Ideal (MvPolynomial (Fin (r + 1)) k) where
  carrier := {a | ∀ y : Fin (r + 1) → E, poly_point_condition ρ S y → y b = 1 → aeval y a = 0}
  add_mem' {a c} ha hc y hy hyb := by
    simp only [Set.mem_setOf_eq] at ha hc
    rw [map_add, ha y hy hyb, hc y hy hyb, add_zero]
  zero_mem' y _ _ := map_zero _
  smul_mem' c a ha y hy hyb := by
    simp only [Set.mem_setOf_eq] at ha
    rw [smul_eq_mul, map_mul, ha y hy hyb, mul_zero]

private theorem mem_chart_vanishing_ideal_iff {S : Set (MvPolynomial (Fin (r + 1)) k)} {b : Fin (r + 1)}
    {a : MvPolynomial (Fin (r + 1)) k} :
    a ∈ chart_vanishing_ideal_1 ρ S E b ↔ ∀ y : Fin (r + 1) → E, poly_point_condition ρ S y → y b = 1 → aeval y a = 0 :=
  Iff.rfl

private theorem chart_ideal_vanishes_at_point (hρ : Homogeneous_1 ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) {b : Fin (r + 1)} {q : MvPolynomial (Fin (r + 1)) k} {m : ℕ}
    (hq : q.IsHomogeneous m) (h_mem_1460 : q ∈ chart_vanishing_ideal_1 ρ S E b) {y : Fin (r + 1) → E} (hy : poly_point_condition ρ S y) :
    aeval y (X b * q) = 0 := by
  rw [map_mul, aeval_X]
  by_cases hyb : y b = 0
  · rw [hyb, zero_mul]
  · have h := mem_chart_vanishing_ideal_iff.1 h_mem_1460 _ (poly_point_condition_smul hρ hS hy (inv_ne_zero hyb)) (by simp [hyb])
    rw [aeval_smul_of_is_homogeneous hq] at h
    rw [(mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (inv_ne_zero hyb)), mul_zero]

private theorem chart_vanishing_ideal_is_prime (hρ : Homogeneous_1 ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) (hirr : polynomial_system_realizability ρ S E) {b : Fin (r + 1)}
    (hb : ∃ y : Fin (r + 1) → E, poly_point_condition ρ S y ∧ y b = 1) : (chart_vanishing_ideal_1 ρ S E b).IsPrime := by
  have h_le_6741 : ¬ ∀ y : Fin (r + 1) → E, poly_point_condition ρ S y → aeval y (X b : MvPolynomial (Fin (r + 1)) k) = 0 := by
    obtain ⟨y, hy, hyb⟩ := hb
    exact fun h => by simpa [hyb] using h y hy
  refine ⟨fun h => ?_, fun {a c} hac => ?_⟩
  · obtain ⟨y, hy, hyb⟩ := hb
    have := mem_chart_vanishing_ideal_iff.1 ((Ideal.eq_top_iff_one _).1 h) y hy hyb
    simp at this
  · obtain ⟨A, hA, hAa⟩ := exists_homogenization_of_total_degree_le a b a.totalDegree le_rfl
    obtain ⟨C, hC, h_loc_4856⟩ := exists_homogenization_of_total_degree_le c b c.totalDegree le_rfl
    have hAC : A * C ∈ chart_vanishing_ideal_1 ρ S E b := mem_chart_vanishing_ideal_iff.2 fun y hy hyb => by
      rw [map_mul, hAa E y hyb, h_loc_4856 E y hyb, ← map_mul]
      exact mem_chart_vanishing_ideal_iff.1 hac y hy hyb
    have h1 := hirr.2 (X b) (A * C) 1 _ (isHomogeneous_X k b) (hA.mul hC)
      fun y hy => chart_ideal_vanishes_at_point hρ hS (hA.mul hC) hAC hy
    refine (hirr.2 A C _ _ hA hC (h1.resolve_left h_le_6741)).imp (fun h => ?_) (fun h => ?_)
    · exact mem_chart_vanishing_ideal_iff.2 fun y hy hyb => by rw [← hAa E y hyb]; exact h y hy
    · exact mem_chart_vanishing_ideal_iff.2 fun y hy hyb => by rw [← h_loc_4856 E y hyb]; exact h y hy

private theorem chart_ideal_membership_criterion (hρ : Homogeneous_1 ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) (hirr : polynomial_system_realizability ρ S E) {b : Fin (r + 1)}
    (hb : ∃ y : Fin (r + 1) → E, poly_point_condition ρ S y ∧ y b = 1) {q : MvPolynomial (Fin (r + 1)) k} {m : ℕ}
    (hq : q.IsHomogeneous m) (h_mem_1460 : ¬ ∀ y : Fin (r + 1) → E, poly_point_condition ρ S y → aeval y q = 0) :
    q ∉ chart_vanishing_ideal_1 ρ S E b := fun h => by
  rcases hirr.2 (X b) q 1 m (isHomogeneous_X k b) hq fun y hy => chart_ideal_vanishes_at_point hρ hS hq h hy with h' | h'
  · obtain ⟨y, hy, hyb⟩ := hb
    simpa [hyb] using h' y hy
  · exact h_mem_1460 h'

private theorem aeval_of_common_zero [IsAlgClosed E] {S : Set (MvPolynomial (Fin (r + 1)) k)}
    {L : Type} [Field L] [Algebra k L] {b : Fin (r + 1)} {x : Fin (r + 1) → L} (hxb : x b = 1)
    (h_lt_1343 : ∀ i, aeval x (ρ i) = 0) (hxS : ∀ p ∈ S, aeval x p = 0) {a : MvPolynomial (Fin (r + 1)) k}
    (ha : a ∈ chart_vanishing_ideal_1 ρ S E b) : aeval x a = 0 := by
  refine vanishing_of_common_zeros (E := E) (S ∪ Set.range ρ ∪ {X b - 1}) x ?_ a fun y hy => ?_
  · rintro s ((hs | ⟨i, rfl⟩) | hs)
    · exact hxS s hs
    · exact h_lt_1343 i
    · rw [Set.mem_singleton_iff.1 hs]
      simp [hxb]
  · have hyb : y b = 1 := by
      have h := hy (X b - 1) (by simp)
      rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
    refine mem_chart_vanishing_ideal_iff.1 ha y ⟨⟨fun h => ?_, fun i => hy _ (by simp)⟩, fun p hp => hy p (by simp [hp])⟩ hyb
    have := congrFun h b
    simp [hyb] at this

private theorem quotient_trdeg_lt {N : ℕ} {P₀ P : Ideal (MvPolynomial (Fin N) k)} [P₀.IsPrime] [P.IsPrime]
    (h : P₀ < P) :
    Algebra.trdeg k (MvPolynomial (Fin N) k ⧸ P) < Algebra.trdeg k (MvPolynomial (Fin N) k ⧸ P₀) := by
  by_contra hle
  push_neg at hle
  haveI : Algebra.FiniteType k (MvPolynomial (Fin N) k ⧸ P₀) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P₀) (Ideal.Quotient.mkₐ_surjective k P₀)
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0_of_finiteType (R := k) (S := MvPolynomial (Fin N) k ⧸ P₀))
  exact h.ne (nonzero_polynomial_principle_of_degree_bound.exists_image_submodule_same_finrank.prime_eq_of_trdeg_bound h.le (by rw [← hd]; exact hle) hd.le)

open IntermediateField.algebraAdjoinAdjoin in
private theorem trdeg_intermediate_adjoin_eq_algebra_adjoin {L : Type} [Field L] [Algebra k L] (s : Set L) :
    Algebra.trdeg k (IntermediateField.adjoin k s) = Algebra.trdeg k (Algebra.adjoin k s) := by
  haveI : FaithfulSMul k (Algebra.adjoin k s) :=
    (faithfulSMul_iff_algebraMap_injective k _).2 (algebraMap k _).injective
  rw [← trdeg_add_eq k (Algebra.adjoin k s) (A := IntermediateField.adjoin k s),
    trdeg_eq_zero (R := Algebra.adjoin k s) (A := IntermediateField.adjoin k s), add_zero]

private theorem cardinal_add_one_le_of_lt {a b : Cardinal} (h : a < b) : a + 1 ≤ b :=
  (Cardinal.add_one_le_succ a).trans (Order.succ_le_of_lt h)

end AnalyticLocalSection

variable {k E : Type} [Field k] [Field E] [IsAlgClosed E] [Algebra k E] {r n n' : ℕ}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) k}

theorem homogeneous_coefficient_system_bound_1 (hρ : Homogeneous_1 ρ) (hirr : polynomial_system_realizability ρ ∅ E) {K : Type} [Field K] [Algebra k K]
    {ξ : Fin (r + 1) → K}
    (h_arg_1709 : ∀ i, aeval ξ (ρ i) = 0)
    (hξ : ∀ b, ξ b ≠ 0 → ∀ a : MvPolynomial (Fin (r + 1)) k,
      (aeval (fun l => ξ l / ξ b) a = 0 ↔ ∀ y : Fin (r + 1) → E, polynomial_system_at_point ρ y → y b = 1 → aeval y a = 0))
    (h_mem_584 : ∀ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → E, polynomial_system_at_point ρ y → aeval y q = 0))
    (σ : Fin n' → MvPolynomial (Fin (r + 1)) k) (hσ : Homogeneous_1 σ)
    (hW : ∀ S : Set (MvPolynomial (Fin (r + 1)) k), (∀ p ∈ S, ∃ m, p.IsHomogeneous m) → polynomial_system_realizability ρ S E →
      (∀ y : Fin (r + 1) → E, poly_point_condition ρ S y → ∀ i, aeval y (σ i) = 0) →
      ∃ S' : Set (MvPolynomial (Fin (r + 1)) k), (∀ p ∈ S', ∃ m, p.IsHomogeneous m) ∧ polynomial_system_realizability ρ S' E ∧
        (∀ y : Fin (r + 1) → E, poly_point_condition ρ S y → poly_point_condition ρ S' y) ∧
        (∃ y : Fin (r + 1) → E, poly_point_condition ρ S' y ∧ ¬ poly_point_condition ρ S y) ∧
        ∃ y : Fin (r + 1) → E, polynomial_system_at_point ρ y ∧ ¬ poly_point_condition ρ S' y)
    (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L) (hxb : x b = 1)
    (h_lt_1343 : ∀ i, aeval x (ρ i) = 0) (h_loc_17434 : ∀ i, aeval x (σ i) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Algebra.trdeg k K := by
  classical
  set induced_specialization : Set (MvPolynomial (Fin (r + 1)) k) := {p | (∃ m, p.IsHomogeneous m) ∧ aeval x p = 0}
  have h_exists_159 : ∀ p ∈ induced_specialization, ∃ m, p.IsHomogeneous m := fun p hp => hp.1
  have h_mem_655 : ∀ p ∈ induced_specialization, aeval x p = 0 := fun p hp => hp.2
  have h_mem_816 : ∀ q : MvPolynomial (Fin (r + 1)) k, (∀ y : Fin (r + 1) → E, poly_point_condition ρ induced_specialization y → aeval y q = 0) →
      aeval x q = 0 := fun q hq =>
    aeval_of_common_zero (E := E) (b := b) hxb h_lt_1343 h_mem_655 (mem_chart_vanishing_ideal_iff.2 fun y hy _ => hq y hy)
  have hy0 : ∃ y : Fin (r + 1) → E, poly_point_condition ρ induced_specialization y ∧ y b = 1 := by
    by_contra h
    push_neg at h
    have := aeval_of_common_zero (E := E) (ρ := ρ) (S := induced_specialization) (a := 1) hxb h_lt_1343 h_mem_655
      (mem_chart_vanishing_ideal_iff.2 fun y hy hyb => absurd hyb (h y hy))
    simp at this
  have h_loc_17523 : polynomial_system_realizability ρ induced_specialization E := by
    obtain ⟨y, hy, -⟩ := hy0
    refine ⟨⟨y, hy⟩, fun p q a c hp hq hpq => ?_⟩
    have hx := h_mem_816 _ hpq
    rw [map_mul] at hx
    rcases mul_eq_zero.1 hx with h | h
    · exact Or.inl fun y hy => hy.2 p ⟨⟨a, hp⟩, h⟩
    · exact Or.inr fun y hy => hy.2 q ⟨⟨c, hq⟩, h⟩
  obtain ⟨S', h_arg_1195, h_arg_6933, hsub, ⟨mixed_anticommutator_eq_scaled_delta, hy1, h_arg_13279⟩, ⟨y2, hy2, h_loc_14592⟩⟩ :=
    hW induced_specialization h_exists_159 h_loc_17523 fun y hy i => hy.2 _ ⟨hσ i, h_loc_17434 i⟩
  obtain ⟨frame_residual, h_loc_3570, h_arg_14455⟩ := hy0
  have hb' : ∃ y : Fin (r + 1) → E, poly_point_condition ρ S' y ∧ y b = 1 := ⟨frame_residual, hsub frame_residual h_loc_3570, h_arg_14455⟩
  have analytic_polynomial_condition_of_special_linear : ∃ y : Fin (r + 1) → E, poly_point_condition ρ ∅ y ∧ y b = 1 := ⟨frame_residual, ⟨h_loc_3570.1, by simp⟩, h_arg_14455⟩
  have h_loc_1283 : ∀ p ∈ S', aeval x p = 0 := fun p hp => h_mem_816 p fun y hy => (hsub y hy).2 p hp
  haveI := chart_vanishing_ideal_is_prime hρ (S := ∅) (by simp) hirr analytic_polynomial_condition_of_special_linear
  haveI := chart_vanishing_ideal_is_prime hρ h_arg_1195 h_arg_6933 hb'
  let f : MvPolynomial (Fin (r + 1)) k →ₐ[k] Algebra.adjoin k (Set.range x) :=
    (aeval x).codRestrict _ fun p => by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨s, hs⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hs
    obtain ⟨p, rfl⟩ := hs
    exact ⟨p, rfl⟩
  have h_mem_154 : ∀ a, a ∈ RingHom.ker f ↔ aeval x a = 0 := fun a => by
    rw [RingHom.mem_ker, ← Subalgebra.coe_eq_zero]
    rfl
  haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
  have h0 : chart_vanishing_ideal_1 ρ ∅ E b < chart_vanishing_ideal_1 ρ S' E b := by
    refine lt_of_le_of_ne (fun a ha => mem_chart_vanishing_ideal_iff.2 fun y hy hyb => mem_chart_vanishing_ideal_iff.1 ha y ⟨hy.1, by simp⟩ hyb)
      fun h => ?_
    obtain ⟨p, hp, hpy⟩ : ∃ p ∈ S', aeval y2 p ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact h_loc_14592 ⟨hy2, hc⟩
    obtain ⟨m, hm⟩ := h_arg_1195 p hp
    refine chart_ideal_membership_criterion hρ (S := ∅) (by simp) hirr analytic_polynomial_condition_of_special_linear hm (fun wed_100 => hpy (wed_100 y2 ⟨hy2, by simp⟩)) ?_
    rw [h]
    exact mem_chart_vanishing_ideal_iff.2 fun y hy _ => hy.2 p hp
  have h1 : chart_vanishing_ideal_1 ρ S' E b < RingHom.ker f := by
    refine lt_of_le_of_ne (fun a ha => (h_mem_154 a).2 (aeval_of_common_zero hxb h_lt_1343 h_loc_1283 ha)) fun h => ?_
    obtain ⟨p, hp, hpy⟩ : ∃ p ∈ induced_specialization, aeval mixed_anticommutator_eq_scaled_delta p ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact h_arg_13279 ⟨hy1.1, hc⟩
    obtain ⟨m, hm⟩ := hp.1
    refine chart_ideal_membership_criterion hρ h_arg_1195 h_arg_6933 hb' hm (fun wed_100 => hpy (wed_100 mixed_anticommutator_eq_scaled_delta hy1)) ?_
    rw [h, h_mem_154]
    exact hp.2
  have h_mem_1352 : ξ b ≠ 0 := by
    intro h
    have := (h_mem_584 (X b) 1 (isHomogeneous_X k b)).1 (by simp [h]) frame_residual h_loc_3570.1
    simp [h_arg_14455] at this
  have exists_det_difference_representation : ∀ a, a ∈ chart_vanishing_ideal_1 ρ ∅ E b ↔ aeval (fun l => ξ l / ξ b) a = 0 := fun a => by
    rw [mem_chart_vanishing_ideal_iff, hξ b h_mem_1352]
    exact ⟨fun h y hy hyb => h y ⟨hy, by simp⟩ hyb, fun h y hy hyb => h y hy.1 hyb⟩
  have hK : Algebra.trdeg k (MvPolynomial (Fin (r + 1)) k ⧸ chart_vanishing_ideal_1 ρ ∅ E b) ≤ Algebra.trdeg k K := by
    refine trdeg_le_of_injective (Ideal.Quotient.liftₐ _ (aeval fun l => ξ l / ξ b)
      fun a ha => (exists_det_difference_representation a).1 ha) ?_
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem, exists_det_difference_representation]
    exact hq
  rw [trdeg_intermediate_adjoin_eq_algebra_adjoin, ← (Ideal.quotientKerAlgEquivOfSurjective hf).trdeg_eq, ← one_add_one_eq_two, ← add_assoc]
  exact (add_le_add (cardinal_add_one_le_of_lt (quotient_trdeg_lt h1)) le_rfl).trans
    ((cardinal_add_one_le_of_lt (quotient_trdeg_lt h0)).trans hK)

end generating_point_field_extension_condition

end AbelianSetting_1
