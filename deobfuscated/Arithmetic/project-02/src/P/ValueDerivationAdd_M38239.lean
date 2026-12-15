import P.ModelLiftingPrinciples_M30599
import P.LaurentConditionOfNotMem_M61021
import P.TorusApproximationOfLinearMaps_M81413

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
open Genus_1

variable {R : Type} [CommRing R] {g : ℕ}

private theorem eventually_negative_coeff_zero (y : R⸨X⸩) : ∃ N : ℕ, ∀ l ≥ N, y.coeff (-(l : ℤ)) = 0 :=
  ⟨(-y.order).toNat + 1, fun _ _ => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

private theorem generating_point_derivation (p : ℕ → R) (y : R⸨X⸩) {N : ℕ} (hN : ∀ l ≥ N, y.coeff (-(l : ℤ)) = 0) :
    value_1 p y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) * p l := by
  unfold value_1
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra h
  exact hl (by simp [hN l (by omega)])

private theorem sum_derivation_det_eq_zero (p : ℕ → R) : value_1 p 0 = 0 := by
  simp [value_1]

private theorem value_derivation_add (p : ℕ → R) (y z : R⸨X⸩) : value_1 p (y + z) = value_1 p y + value_1 p z := by
  obtain ⟨M, hM⟩ := eventually_negative_coeff_zero y
  obtain ⟨N, hN⟩ := eventually_negative_coeff_zero z
  rw [generating_point_derivation p y (N := M + N) fun l hl => hM l (by omega),
    generating_point_derivation p z (N := M + N) fun l hl => hN l (by omega),
    generating_point_derivation p (y + z) (N := M + N) fun l hl => by
      rw [HahnSeries.coeff_add, hM l (by omega), hN l (by omega), add_zero],
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [HahnSeries.coeff_add, add_mul]

private theorem value_smul_of_weighted_homogeneous (p : ℕ → R) (a : R) (y : R⸨X⸩) : value_1 p (a • y) = a * value_1 p y := by
  obtain ⟨N, hN⟩ := eventually_negative_coeff_zero y
  rw [generating_point_derivation p y hN, generating_point_derivation p (a • y) (N := N) fun l hl => by
      rw [HahnSeries.coeff_smul, hN l hl, smul_zero], Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private def laurent_coefficient_pairing (p : ℕ → R) : R⸨X⸩ →ₗ[R] R where
  toFun := value_1 p
  map_add' := value_derivation_add p
  map_smul' := value_smul_of_weighted_homogeneous p

private theorem value_basis_eq {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {p : ℕ → R} (hp : ∀ j ∈ C.card_mul_error_le, p j = 0) (j : ℕ) :
    value_1 p (C.f j) = p j := by
  by_cases hj : j ∈ C.card_mul_error_le
  · rw [hC.zero j hj, hp j hj, sum_derivation_det_eq_zero]
  · unfold value_1
    rw [finsum_eq_single _ j fun l hl => ?_]
    · rw [hC.exists_optimal_coeff_minor j hj j hj]
      simp
    · by_cases hlg : l ∈ C.card_mul_error_le
      · rw [hp l hlg, mul_zero]
      · rw [hC.exists_optimal_coeff_minor j hj l hlg]
        simp [hl]

private theorem value_mul_of_mem_span {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {p : ℕ → R} (hp : DifferentialGenericPoint C p)
    {y z : R⸨X⸩} (hy : y ∈ Submodule.span R (Set.range C.f)) (hz : z ∈ Submodule.span R (Set.range C.f)) :
    value_1 p (y * z) = value_1 p y * value_1 p z := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [← hp.2.2 a b, value_basis_eq hC hp.2.1, value_basis_eq hC hp.2.1]
    | zero => rw [mul_zero, sum_derivation_det_eq_zero, mul_zero]
    | add u v _ _ hu wed_100 => rw [mul_add, value_derivation_add, value_derivation_add, hu, wed_100, mul_add]
    | smul c u _ hu =>
      rw [← HahnSeries.C_mul_eq_smul, mul_left_comm, HahnSeries.C_mul_eq_smul, value_smul_of_weighted_homogeneous,
        HahnSeries.C_mul_eq_smul, value_smul_of_weighted_homogeneous, hu, mul_left_comm]
  | zero => rw [zero_mul, sum_derivation_det_eq_zero, zero_mul]
  | add u v _ _ hu wed_100 => rw [add_mul, value_derivation_add, value_derivation_add, hu, wed_100, add_mul]
  | smul c u _ hu =>
    rw [← HahnSeries.C_mul_eq_smul, mul_assoc, HahnSeries.C_mul_eq_smul, value_smul_of_weighted_homogeneous, HahnSeries.C_mul_eq_smul,
      value_smul_of_weighted_homogeneous, hu, mul_assoc]

private theorem laurent_algebra_map_eq_constant (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.C r := by
  rw [HahnSeries.algebraMap_apply']
  simp

private theorem homogeneous_coeff_scalar_tower {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {p : ℕ → R} (hp : DifferentialGenericPoint C p) (r : R) :
    value_1 p (algebraMap R R⸨X⸩ r) = r := by
  rw [laurent_algebra_map_eq_constant, ← mul_one (HahnSeries.C r), HahnSeries.C_mul_eq_smul, value_smul_of_weighted_homogeneous, ← hC.one, value_basis_eq hC hp.2.1, hp.1, mul_one]

private def eval_at_generic_point (C : FixedPairDecomposition R g) (hC : C.theta_value_entry_nonvanishing) (p : ℕ → R) (hp : DifferentialGenericPoint C p) : C.ring →ₐ[R] R where
  toFun y := value_1 p y.1
  map_one' := by
    show value_1 p (1 : R⸨X⸩) = 1
    rw [← hC.one, value_basis_eq hC hp.2.1, hp.1]
  map_mul' y z := value_mul_of_mem_span hC hp ((FinsuppSpan_2.mem_ring_iff_mem_span_gap_basis hC _).1 y.2)
    ((FinsuppSpan_2.mem_ring_iff_mem_span_gap_basis hC _).1 z.2)
  map_zero' := sum_derivation_det_eq_zero p
  map_add' y z := value_derivation_add p y.1 z.1
  commutes' r := homogeneous_coeff_scalar_tower hC hp r

private theorem exists_generic_point_of_character {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (χ : C.ring →ₐ[R] R) :
    ∃ p, DifferentialGenericPoint C p ∧ ∀ y, χ y = value_1 p y.1 := by
  let e : ℕ → C.ring := fun j => ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let p : ℕ → R := fun j => χ (e j)
  have key : ∀ y : C.ring, χ y = value_1 p y.1 := by
    intro y
    obtain ⟨N, hN⟩ := eventually_negative_coeff_zero y.1
    have hy : y = ∑ l ∈ Finset.range N, y.1.coeff (-(l : ℤ)) • e l := by
      apply Subtype.ext
      refine ((FinsuppSpan_2.mem_prime_valuation_subring_iff hC y.1).1 y.2).trans ?_
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range N) fun l hl => ?_]
      · simp only [e, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Algebra.smul_def, laurent_algebra_map_eq_constant, HahnSeries.C_mul_eq_smul]
      · rw [Finset.mem_coe, Finset.mem_range]
        by_contra h
        exact hl (by simp [hN l (by omega)])
    rw [generating_point_derivation p y.1 hN]
    calc χ y = χ (∑ l ∈ Finset.range N, y.1.coeff (-(l : ℤ)) • e l) := congrArg χ hy
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, p]
  refine ⟨p, ⟨?_, fun j hj => ?_, fun a b => ?_⟩, key⟩
  · show χ (e 0) = 1
    rw [show e 0 = 1 from Subtype.ext hC.one, map_one]
  · show χ (e j) = 0
    rw [show e j = 0 from Subtype.ext (hC.zero j hj), map_zero]
  · show χ (e a) * χ (e b) = _
    rw [← map_mul, key]
    rfl

private theorem gap_basis_recurrence {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {p : ℕ → R} (hp : DifferentialGenericPoint C p) {j : ℕ}
    (hj : 4 * g + 1 < j) : p j = p (2 * g + 1) * p (j - (2 * g + 1)) -
      ∑ l ∈ Finset.range j, (C.f (2 * g + 1) * C.f (j - (2 * g + 1))).coeff (-(l : ℤ)) * p l := by
  have hm : laurent_series_condition j (C.f (2 * g + 1) * C.f (j - (2 * g + 1))) := by
    have h := FinsuppSpan_2.laurent_series_condition_mul (FinsuppSpan_2.laurent_condition_of_not_mem hC (j := 2 * g + 1) (by omega))
      (FinsuppSpan_2.laurent_condition_of_not_mem hC (j := j - (2 * g + 1)) (by omega))
    rwa [show 2 * g + 1 + (j - (2 * g + 1)) = j by omega] at h
  rw [hp.2.2, generating_point_derivation p _ (N := j + 1) fun l hl => hm.2 _ (by omega), Finset.sum_range_succ, hm.1, one_mul]
  ring

private theorem generic_point_eq_of_initial_values {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {p p' : ℕ → R} (hp : DifferentialGenericPoint C p)
    (hp' : DifferentialGenericPoint C p') (h : ∀ j ∈ Set.Icc 1 (4 * g + 1), p' j = p j) : p' = p := by
  funext j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.lt_or_ge (4 * g + 1) j with hj | hj
    · rw [gap_basis_recurrence hC hp hj, gap_basis_recurrence hC hp' hj, ih _ (by omega), ih _ (by omega)]
      exact congrArg _ (Finset.sum_congr rfl fun l hl => by rw [ih l (Finset.mem_range.1 hl)])
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hp.1, hp'.1]
      · exact h j ⟨hj0, hj⟩

private theorem mem_subring_of_initial_coeffs {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {p : ℕ → R} (hp : DifferentialGenericPoint C p) (S : Subring R)
    (hc : ∀ j w, C.c j w ∈ S) (h : ∀ j ∈ Set.Icc 1 (4 * g + 1), p j ∈ S) (j : ℕ) : p j ∈ S := by
  have hf : ∀ i n, (C.f i).coeff n ∈ S := fun i n => by
    simpa [FixedPairDecomposition.c] using hc i (n + i)
  have height_bound_prod : ∀ a b n, (C.f a * C.f b).coeff n ∈ S := fun a b n => by
    rw [HahnSeries.coeff_mul]
    exact S.sum_mem fun _ _ => S.mul_mem (hf _ _) (hf _ _)
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.lt_or_ge (4 * g + 1) j with hj | hj
    · rw [gap_basis_recurrence hC hp hj]
      exact S.sub_mem (S.mul_mem (ih _ (by omega)) (ih _ (by omega)))
        (S.sum_mem fun l hl => S.mul_mem (height_bound_prod _ _ _) (ih l (Finset.mem_range.1 hl)))
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hp.1]
        exact S.one_mem
      · exact h j ⟨hj0, hj⟩

private theorem value_map_of_derivation_compatibility {R' : Type} [CommRing R'] (ρ : R →+* R') (p : ℕ → R) (y : R⸨X⸩) :
    value_1 (ρ ∘ p) (y.map ρ) = ρ (value_1 p y) := by
  obtain ⟨N, hN⟩ := eventually_negative_coeff_zero y
  rw [generating_point_derivation p y hN, generating_point_derivation (ρ ∘ p) (y.map ρ) (N := N) fun l hl => by
      rw [HahnSeries.map_coeff, hN l hl, map_zero], map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [HahnSeries.map_coeff, map_mul, Function.comp_apply]

private theorem polynomial_relation_map {C : FixedPairDecomposition R g} {p : ℕ → R} (hp : DifferentialGenericPoint C p) {R' : Type} [CommRing R']
    (ρ : R →+* R') : DifferentialGenericPoint (C.map ρ) (ρ ∘ p) := by
  refine ⟨by rw [Function.comp_apply, hp.1, map_one], fun j hj => ?_, fun a b => ?_⟩
  · rw [Function.comp_apply, hp.2.1 j hj, map_zero]
  · rw [Function.comp_apply, Function.comp_apply, ← map_mul, hp.2.2, ← value_map_of_derivation_compatibility]
    congr 1
    exact map_mul (BaseChange.laurent_scalar_extension ρ) (C.f a) (C.f b)

private theorem generic_point_map_compatibility {C C' : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (hC' : C'.theta_value_entry_nonvanishing)
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = C'.ring) {p p' : ℕ → R} (hp : DifferentialGenericPoint C p)
    (hp' : DifferentialGenericPoint C' p') (h : ∀ j, p j = value_1 p' (Φ (C.f j))) : ∀ y ∈ C.ring, value_1 p y = value_1 p' (Φ y) := by
  have hmem : ∀ x ∈ C.ring, Φ x ∈ C'.ring := fun x hx => hΦ ▸ Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
  have hlo_136 : ∀ {D : FixedPairDecomposition R g}, D.theta_value_entry_nonvanishing → ∀ x ∈ D.ring, x ∈ Submodule.span R (Set.range D.f) :=
    fun hD x hx => (FinsuppSpan_2.mem_ring_iff_mem_span_gap_basis hD x).1 hx
  intro y hy
  have hy' : y ∈ Algebra.adjoin R (Set.range C.f) := hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [value_basis_eq hC hp.2.1, h]
  | algebraMap r => rw [AlgEquiv.commutes, homogeneous_coeff_scalar_tower hC hp, homogeneous_coeff_scalar_tower hC' hp']
  | add x z _ _ hx hz => rw [map_add, value_derivation_add, value_derivation_add, hx, hz]
  | mul x z hx' hz' hx hz =>
    rw [map_mul, value_mul_of_mem_span hC hp (hlo_136 hC x hx') (hlo_136 hC z hz'),
      value_mul_of_mem_span hC' hp' (hlo_136 hC' _ (hmem x hx')) (hlo_136 hC' _ (hmem z hz')), hx, hz]

private theorem generic_point_transport {C C' : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (hC' : C'.theta_value_entry_nonvanishing) {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.OrderedFamilyIso C' μ Φ) {p : ℕ → R} (hp : DifferentialGenericPoint C p) :
    (∃! p', DifferentialGenericPoint C' p' ∧ ∀ j, p j = value_1 p' (Φ (C.f j))) ∧
      ∀ p', DifferentialGenericPoint C' p' → (∀ j, p j = value_1 p' (Φ (C.f j))) → ∀ y ∈ C.ring, value_1 p y = value_1 p' (Φ y) := by
  have hΦ := hiso.2
  have hmem : ∀ x ∈ C.ring, Φ x ∈ C'.ring := fun x hx => hΦ ▸ Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
  let E : C.ring ≃ₐ[R] C'.ring := (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ hΦ)
  have hE : ∀ x (hx : x ∈ C.ring), E.symm ⟨Φ x, hmem x hx⟩ = ⟨x, hx⟩ := fun x hx => by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  obtain ⟨p', hp', wed_100⟩ := exists_generic_point_of_character hC' ((eval_at_generic_point C hC p hp).comp (E.symm : C'.ring →ₐ[R] C.ring))
  have key : ∀ x ∈ C.ring, value_1 p x = value_1 p' (Φ x) := fun x hx => by
    rw [← wed_100 ⟨Φ x, hmem x hx⟩, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hE x hx]
    rfl
  refine ⟨⟨p', ⟨hp', fun j => ?_⟩, fun p'' ⟨hp'', h''⟩ => ?_⟩,
    fun p'' hp'' h'' => generic_point_map_compatibility hC hC' hΦ hp hp'' h''⟩
  · rw [← key _ (Algebra.subset_adjoin ⟨j, rfl⟩), value_basis_eq hC hp.2.1]
  · have h_loc_19329 := generic_point_map_compatibility hC hC' hΦ hp hp'' h''
    funext j
    have hj : C'.f j ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) := hΦ ▸ Algebra.subset_adjoin ⟨j, rfl⟩
    obtain ⟨y, hy, h_loc_23498⟩ := Subalgebra.mem_map.1 hj
    rw [AlgEquiv.coe_toAlgHom] at h_loc_23498
    rw [← value_basis_eq hC' hp''.2.1, ← value_basis_eq hC' hp'.2.1, ← h_loc_23498, ← h_loc_19329 y hy, key y hy]

theorem finite_submodule_ring_criterion : witt_coordinate_ring_condition_1 := by
  intro _ R _ g C hC
  exact ⟨exists_generic_point_of_character hC, fun p hp => ⟨⟨eval_at_generic_point C hC p hp, fun _ => rfl⟩, value_basis_eq hC hp.2.1,
    fun _ hp' h => generic_point_eq_of_initial_values hC hp hp' h, fun S hc h => mem_subring_of_initial_coeffs hC hp S hc h,
    fun _ _ ρ => ⟨polynomial_relation_map hp ρ, fun y => value_map_of_derivation_compatibility ρ p y⟩,
    fun _ _ _ hC' hiso => generic_point_transport hC hC' hiso hp⟩⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
