import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242
import P.IdealCharacterSeriesExpansion_M72012
import P.ExistsCoprimeClassRepresentative_M23237
import P.ClassGroupRepresentativeSum_M53296
import P.IdealLatticeIndexFormula_M94951
import P.CharacterSumZeroOfNontrivial_M92828

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem exists_periodic_lattice_weights (c : IdealCharacterData K) :
    ∃ (n : ℕ) (Λ M : Fin n → FractionalIdeal (𝓞 K)⁰ K) (w : Fin n → K → ℂ) (a : Fin n → ℂ)
      (β : Fin n → ℝ) (B : ℝ),
      (∀ i, Λ i ≠ 0 ∧ M i ≠ 0 ∧ M i ≤ Λ i ∧ (∀ x ∈ Λ i, ∀ m ∈ M i, w i (x + m) = w i x) ∧
        (∀ x, ‖w i x‖ ≤ B) ∧
        (∀ (ε : (𝓞 K)ˣ) (x : K), w i ((ε : K) * x) * real_place_product c.real_places ((ε : 𝓞 K) : K) = w i x) ∧
        0 < β i) ∧
      (∀ s : ℂ, 1 < s.re → c.ideal_character_series_1 s =
        ∑ i, a i * (β i : ℂ) ^ s * weighted_dirichlet_series (Λ i : Set K) (fun x ↦ w i x * real_place_product c.real_places x) s) ∧
      (c.real_places = ∅ → ¬ c.ideal_character_condition → ∑ i, a i * w i 0 = 0) ∧
      (c.real_places = ∅ → ¬ c.ideal_character_condition → ∑ i, a i * (β i : ℂ) *
        weighted_lattice_coset_sum (Λ i : Submodule (𝓞 K) K).toAddSubgroup (M i : Submodule (𝓞 K) K).toAddSubgroup
          (w i) 0 / ((FractionalIdeal.absNorm (Λ i : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) = 0) := by
  classical
  have hrep : ∀ C : ClassGroup (𝓞 K), ∃ J : (Ideal (𝓞 K))⁰,
      ClassGroup.mk0 J = C ∧ IsCoprime (J : Ideal (𝓞 K)) c.modulus :=
    fun C ↦ exists_coprime_class_representative c.modulus c.modulus_ne_bot C
  choose R hR using hrep
  set e := Fintype.equivFin (ClassGroup (𝓞 K)) with he
  set J : Fin (Fintype.card (ClassGroup (𝓞 K))) → (Ideal (𝓞 K))⁰ := fun i ↦ R (e.symm i) with h_loc_2352
  have h_loc_13515 : Function.Bijective fun i ↦ ClassGroup.mk0 (J i) := by
    have : (fun i ↦ ClassGroup.mk0 (J i)) = e.symm := funext fun i ↦ (hR _).1
    rw [this]
    exact e.symm.bijective
  have hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) c.modulus := fun i ↦ (hR _).2
  have h_loc_4412 : ∀ i, (J i : Ideal (𝓞 K)) ≠ ⊥ := fun i ↦ by
    simpa using nonZeroDivisors.coe_ne_zero (J i)
  have h_loc_7048 : ∀ i, c.toFun (J i) ≠ 0 := fun i h ↦
    ((c.eq_zero_iff _ (h_loc_4412 i)).mp h) (hcop i)
  have hN : ∀ i, Ideal.absNorm (J i : Ideal (𝓞 K)) ≠ 0 := fun i h ↦
    h_loc_4412 i (Ideal.absNorm_eq_zero_iff.mp h)
  refine ⟨Fintype.card (ClassGroup (𝓞 K)),
    fun i ↦ ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
    fun i ↦ ((c.modulus * J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
    fun i ↦ ideal_character_value_1 c (J i), fun _ ↦ ((Units.torsionOrder K : ℕ) : ℂ)⁻¹,
    fun i ↦ (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℝ), ∑ i, ‖c.toFun (J i)‖⁻¹,
    fun i ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact FractionalIdeal.coeIdeal_ne_zero.mpr (h_loc_4412 i)
  · exact FractionalIdeal.coeIdeal_ne_zero.mpr (mul_ne_zero c.modulus_ne_bot (h_loc_4412 i))
  · exact (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr Ideal.mul_le_right
  · exact fun x hx m hm ↦ ideal_weight_periodic c (J i) hx hm
  · intro x
    refine (norm_ideal_weight_le c (J i) x).trans ?_
    exact Finset.single_le_sum (f := fun j ↦ ‖c.toFun (J j)‖⁻¹)
      (fun j _ ↦ inv_nonneg.mpr (norm_nonneg _)) (Finset.mem_univ i)
  · exact fun ε x ↦ ideal_weight_mul_unit c (J i) ε x
  · show (0 : ℝ) < (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℝ)
    exact_mod_cast Nat.pos_of_ne_zero (hN i)
  · intro s hs
    rw [ideal_character_series_expansion c J h_loc_13515 hcop hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  · intro hA hnp
    have h0 : ∀ i, ideal_character_value_1 c (J i) 0 = principal_character_value c 0 / c.toFun (J i) := fun i ↦ by
      simpa using ideal_character_coe c (J i) 0
    have h_loc_23187 : ∀ i, ideal_character_value_1 c (J i) 0 = (if c.modulus = ⊤ then 1 else 0) / c.toFun (J i) :=
      fun i ↦ by rw [h0]; simp [principal_character_value]
    simp only [h_loc_23187]
    by_cases htop : c.modulus = ⊤
    · simp only [htop, ↓reduceIte, one_div]
      rw [← Finset.mul_sum]
      have hc : ∀ a : 𝓞 K, a ≠ 0 → IsCoprime (Ideal.span {a}) c.modulus →
          c.toFun (Ideal.span {a}) = 1 := fun a ha _ ↦ by
        rw [c.map_span a ha (by rw [htop]; exact Submodule.mem_top), hA, Finset.prod_empty]
      rw [class_group_representative_sum c hc hnp J h_loc_13515 hcop, mul_zero]
    · simp [htop]
  · intro hA hnp
    have h_loc_5629 : ∀ i, ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ *
        (((Ideal.absNorm (J i : Ideal (𝓞 K)) : ℝ)) : ℂ) *
        weighted_lattice_coset_sum (((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :
            Submodule (𝓞 K) K).toAddSubgroup
          (((c.modulus * J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :
            Submodule (𝓞 K) K).toAddSubgroup (ideal_character_value_1 c (J i)) 0 /
        ((FractionalIdeal.absNorm ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) =
        ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ * ideal_character_value_2 c * (c.toFun (J i))⁻¹ := fun i ↦ by
      rw [ideal_lattice_index_formula c (J i) (hcop i), FractionalIdeal.coeIdeal_absNorm]
      have : ((Ideal.absNorm (J i : Ideal (𝓞 K)) : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hN i
      push_cast at this ⊢
      field_simp
    simp_rw [h_loc_5629]
    rw [← Finset.mul_sum]
    by_cases hκ : ideal_character_value_2 c = 0
    · rw [hκ, mul_zero, zero_mul]
    · have hc : ∀ a : 𝓞 K, a ≠ 0 → IsCoprime (Ideal.span {a}) c.modulus →
          c.toFun (Ideal.span {a}) = 1 := by
        intro a ha h_arg_5039
        by_contra h1
        apply hκ
        refine character_sum_zero_of_nontrivial c ha h_arg_5039 ?_
        rw [principal_character_value, hA, real_place_product_eq_one, mul_one]
        simp only [ha, ↓reduceIte]
        exact h1
      rw [class_group_representative_sum c hc hnp J h_loc_13515 hcop, mul_zero]

end graded_family_bound_2

end Deduction_1
