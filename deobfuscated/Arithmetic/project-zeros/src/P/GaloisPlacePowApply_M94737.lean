import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.IntegralDifferentialTensorLattice_M98769
import P.AddHomExactSequenceBound_M74996
import P.IntegerEndApply_M94297
import P.IdealSetUnitSubgroup_M98714
import P.PermuteIntegerFunctionsMem_M49829

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace ScaleSeparationBounds

open NumberField NumberField.InfinitePlace FiniteGroupCounting_1

private theorem coe_restrict_pow_apply {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A)
    (H : AddSubgroup A) (h : ∀ x ∈ H, φ x ∈ H) (k : ℕ) (x : H) :
    (((restrict_add_end φ H h) ^ k) x : A) = (φ ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih (restrict_add_end φ H h x)

private theorem galois_place_pow_apply (K M : Type) [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (σ : Gal(M/K)) (k : ℕ) (w : InfinitePlace M) :
    ((infinite_place_perm K M σ) ^ k) w = (σ⁻¹ ^ k) • w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, mul_smul]
    rfl

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem permute_place_functions (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    endomorphism_level_condition (restrict_add_end (permute_integer_functions (infinite_place_perm K M σ)) (integer_relation_subgroup (InfinitePlace M))
        (permute_integer_functions_mem _)) (Module.finrank K M) ∧
      endomorphism_coefficient (restrict_add_end (permute_integer_functions (infinite_place_perm K M σ)) (integer_relation_subgroup (InfinitePlace M))
        (permute_integer_functions_mem _)) (Module.finrank K M) =
        (2 ^ (real_places_1 K M).card : ℚ) / Module.finrank K M := by
  classical
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  have hcard : Nat.card Gal(M/K) = Module.finrank K M := IsGalois.card_aut_eq_finrank K M
  have h_loc_10858 : infinite_place_perm K M σ ^ Module.finrank K M = 1 := by
    ext w
    rw [galois_place_pow_apply, ← hcard, pow_card_eq_one', one_smul]
    rfl
  have hc : ∀ w : InfinitePlace M, (infinite_place_perm K M σ w).comap (algebraMap K M) =
      w.comap (algebraMap K M) := fun w =>
    ((mem_orbit_iff (k := K)).mp (MulAction.mem_orbit w σ⁻¹)).symm
  have hsurj : Function.Surjective fun w : InfinitePlace M => w.comap (algebraMap K M) :=
    comap_surjective
  have h_loc_5323 : ∀ x y : InfinitePlace M, x.comap (algebraMap K M) = y.comap (algebraMap K M) →
      ∃ i : ℕ, (infinite_place_perm K M σ ^ i) x = y := by
    intro x y hxy
    obtain ⟨g, hg⟩ := exists_smul_eq_of_comap_eq (k := K) hxy
    have hg' : g ∈ Submonoid.powers σ⁻¹ := by
      rw [mem_powers_iff_mem_zpowers, Subgroup.zpowers_inv]
      exact hσ g
    obtain ⟨i, hi⟩ := hg'
    subst hi
    exact ⟨i, by rw [galois_place_pow_apply]; exact hg⟩
  obtain ⟨h_loc_19837, h_finite_41, h_loc_10351⟩ := cyclic_orbit_count (infinite_place_perm K M σ) (Module.finrank K M) hn h_loc_10858
    (fun w => w.comap (algebraMap K M)) hc hsurj h_loc_5323
  have h_loc_17855 : endomorphism_coefficient (permute_integer_functions (infinite_place_perm K M σ)) (Module.finrank K M) =
      ∏ v : InfinitePlace K, ((Module.finrank K M : ℕ) : ℚ) /
        Nat.card {w : InfinitePlace M // w.comap (algebraMap K M) = v} := h_loc_10351
  have hmem : ∀ b : InfinitePlace M → ℤ, b ∈ integer_relation_subgroup (InfinitePlace M) ↔ ∑ x, b x = 0 :=
    fun b => Iff.rfl
  let recursive_weight_coeff_sum : (InfinitePlace M → ℤ) →+ ℤ :=
    AddMonoidHom.mk' (fun f => ∑ x, f x) fun a b => by simp [Finset.sum_add_distrib]
  have h_loc_1094 : ∀ b, recursive_weight_coeff_sum b = ∑ x, b x := fun b => rfl
  have hex := add_hom_exact_sequence_bound
    (restrict_add_end (permute_integer_functions (infinite_place_perm K M σ)) (integer_relation_subgroup (InfinitePlace M))
      (permute_integer_functions_mem _)) (permute_integer_functions (infinite_place_perm K M σ)) (1 : AddMonoid.End ℤ)
    (Module.finrank K M) (integer_relation_subgroup (InfinitePlace M)).subtype recursive_weight_coeff_sum Subtype.val_injective
    (by
      intro k
      obtain ⟨w₀⟩ : Nonempty (InfinitePlace M) := inferInstance
      exact ⟨Pi.single w₀ k, by simp [h_loc_1094]⟩)
    (by
      intro b
      rw [h_loc_1094]
      constructor
      · intro hb
        exact ⟨⟨b, (hmem b).mpr hb⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact (hmem a).mp a.2)
    (fun a => rfl)
    (fun b => by
      show ∑ x, b (infinite_place_perm K M σ x) = ∑ x, b x
      exact Equiv.sum_comp _ b)
    (by
      refine AddMonoidHom.ext fun a => Subtype.ext ?_
      have h := coe_restrict_pow_apply (permute_integer_functions (infinite_place_perm K M σ)) (integer_relation_subgroup (InfinitePlace M))
        (permute_integer_functions_mem _) (Module.finrank K M) a
      rw [h_loc_19837] at h
      exact h)
    h_loc_19837 (one_pow _)
  obtain ⟨h_finite_10, hq⟩ := hex.2.2 h_finite_41 (integer_end_apply _ hn).1
  refine ⟨h_finite_10, ?_⟩
  rw [(integer_end_apply _ hn).2, h_loc_17855] at hq
  have key : ∀ v : InfinitePlace K, ((Module.finrank K M : ℕ) : ℚ) /
      Nat.card {w : InfinitePlace M // w.comap (algebraMap K M) = v} =
      if (v.IsReal ∧ ∃ w : InfinitePlace M, w.comap (algebraMap K M) = v ∧ w.IsComplex)
      then 2 else 1 := by
    intro v
    obtain ⟨w, hw⟩ := hsurj v
    subst hw
    have hlo_133 : Nat.card {w' : InfinitePlace M //
        w'.comap (algebraMap K M) = w.comap (algebraMap K M)} =
        Nat.card (MulAction.orbit Gal(M/K) w) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun w' => by rw [mem_orbit_iff (k := K), eq_comm])
    have height_one_of_maximal_1 : Nat.card (MulAction.stabilizer Gal(M/K) w) *
        Nat.card (MulAction.orbit Gal(M/K) w) = Module.finrank K M := by
      rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, Subgroup.card_mul_index, hcard]
    have hst := card_stabilizer (k := K) (w := w)
    have hiff : (IsReal (w.comap (algebraMap K M)) ∧ ∃ w' : InfinitePlace M,
        w'.comap (algebraMap K M) = w.comap (algebraMap K M) ∧ w'.IsComplex) ↔
        IsRamified K w := by
      rw [isRamified_iff]
      constructor
      · rintro ⟨hr, w', hw', hc'⟩
        obtain ⟨g, rfl⟩ := exists_smul_eq_of_comap_eq (k := K) hw'.symm
        exact ⟨isComplex_smul_iff.mp hc', hr⟩
      · rintro ⟨hc', hr⟩
        exact ⟨hr, w, rfl, hc'⟩
    show ((Module.finrank K M : ℕ) : ℚ) / Nat.card {w' : InfinitePlace M //
        w'.comap (algebraMap K M) = w.comap (algebraMap K M)} = _
    rw [hlo_133]
    by_cases hu : IsUnramified K w
    · have h1 : ¬ (IsReal (w.comap (algebraMap K M)) ∧ ∃ w' : InfinitePlace M,
          w'.comap (algebraMap K M) = w.comap (algebraMap K M) ∧ w'.IsComplex) :=
        fun h => (hiff.mp h) hu
      simp only [h1, reduceIte]
      simp only [hst, hu, reduceIte, one_mul] at height_one_of_maximal_1
      rw [height_one_of_maximal_1, div_self (Nat.cast_ne_zero.mpr hn.ne')]
    · simp only [hiff.mpr hu, and_self, reduceIte]
      simp only [hst, hu, reduceIte] at height_one_of_maximal_1
      have h0 : (Nat.card (MulAction.orbit Gal(M/K) w) : ℚ) ≠ 0 := by
        rw [Nat.cast_ne_zero]
        intro h0
        rw [h0] at height_one_of_maximal_1
        omega
      have h2 : ((Module.finrank K M : ℕ) : ℚ) = 2 * (Nat.card (MulAction.orbit Gal(M/K) w) : ℚ) := by
        exact_mod_cast height_one_of_maximal_1.symm
      rw [h2, mul_div_assoc, div_self h0, mul_one]
  have height_bound_prod : ∏ v : InfinitePlace K, ((Module.finrank K M : ℕ) : ℚ) /
      Nat.card {w : InfinitePlace M // w.comap (algebraMap K M) = v} =
      2 ^ (real_places_1 K M).card := by
    rw [Finset.prod_congr rfl fun v _ => key v, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one]
    congr 1
    rw [← Finset.card_map (Function.Embedding.subtype fun v : InfinitePlace K => v.IsReal)]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨hr, hw⟩
      refine ⟨⟨v, hr⟩, ?_, rfl⟩
      simp only [real_places_1, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hw
    · rintro ⟨v', hv', rfl⟩
      simp only [real_places_1, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
      exact ⟨v'.2, hv'⟩
  rw [height_bound_prod] at hq
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hn.ne'), hq]

end ScaleSeparationBounds

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
