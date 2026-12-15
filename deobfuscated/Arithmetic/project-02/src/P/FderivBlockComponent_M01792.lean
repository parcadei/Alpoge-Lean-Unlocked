import P.PeriodPairSmul_M49963
import P.SeparatingFormFamily_M76739

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace prime_power_condition_holds

def G {Ω Y Y' ι : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y'] [Module Ω Y']
    (U : Submodule Ω Y) (p : ι → Y →ₗ[Ω] Y') (S : Set ι) : Submodule Ω Y :=
  U ⊓ ⨅ j ∈ S, LinearMap.ker (p j)

section
variable {Ω Y Y' ι : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y']
  [Module Ω Y'] {U : Submodule Ω Y} {p : ι → Y →ₗ[Ω] Y'}

theorem mem_weight_space_iff {S : Set ι} {φ : Y} : φ ∈ G U p S ↔ φ ∈ U ∧ ∀ j ∈ S, p j φ = 0 := by
  simp [G, Submodule.mem_iInf]

theorem vanishing_subspace_empty : G U p ∅ = U := by
  ext φ; simp [mem_weight_space_iff]

theorem vanishing_subspace_univ (h : ∀ φ ∈ U, (∀ i, p i φ = 0) → φ = 0) : G U p Set.univ = ⊥ := by
  ext φ
  simp only [mem_weight_space_iff, Set.mem_univ, true_implies, Submodule.mem_bot]
  exact ⟨fun h' => h φ h'.1 h'.2, fun h' => by subst h'; simp⟩

theorem vanishing_subspace_inf_ker [LinearOrder ι] (i : ι) :
    G U p {j | i < j} ⊓ LinearMap.ker (p i) = G U p {j | i ≤ j} := by
  ext φ
  simp only [Submodule.mem_inf, mem_weight_space_iff, Set.mem_setOf_eq, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨hU, h⟩, hi⟩
    exact ⟨hU, fun j hj => (lt_or_eq_of_le hj).elim (h j) fun e => e ▸ hi⟩
  · rintro ⟨hU, h⟩
    exact ⟨⟨hU, fun j hj => h j hj.le⟩, h i le_rfl⟩

theorem finrank_map_add_inf_ker_1 (W : Submodule Ω Y) [FiniteDimensional Ω W] (f : Y →ₗ[Ω] Y') :
    finrank Ω (W.map f) + finrank Ω (W ⊓ LinearMap.ker f : Submodule Ω Y) = finrank Ω W := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict W)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact h

end

theorem telescope {ι M : Type} [Fintype ι] [LinearOrder ι] [AddCommGroup M] (f : Set ι → M) :
    ∑ i, (f {j | i < j} - f {j | i ≤ j}) = f ∅ - f Set.univ := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n := ⟨_, rfl⟩
  let e : Fin n ≃o ι := Fintype.orderIsoFinOfCardEq ι hn
  let g : ℕ → M := fun k => f {j | k ≤ ((e.symm j : Fin n) : ℕ)}
  have h1 : ∀ i,
      {j | i < j} = {j | ((e.symm i : Fin n) : ℕ) + 1 ≤ ((e.symm j : Fin n) : ℕ)} := by
    intro i; ext j
    simp only [Set.mem_setOf_eq, Nat.add_one_le_iff, ← Fin.lt_iff_val_lt_val, e.symm.lt_iff_lt]
  have h2 : ∀ i,
      {j | i ≤ j} = {j | ((e.symm i : Fin n) : ℕ) ≤ ((e.symm j : Fin n) : ℕ)} := by
    intro i; ext j
    simp only [Set.mem_setOf_eq, ← Fin.le_iff_val_le_val, e.symm.le_iff_le]
  have h3 : {j : ι | n ≤ ((e.symm j : Fin n) : ℕ)} = ∅ := by
    ext j
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact (e.symm j).isLt
  have h4 : {j : ι | 0 ≤ ((e.symm j : Fin n) : ℕ)} = Set.univ := by
    ext j; simp
  calc ∑ i, (f {j | i < j} - f {j | i ≤ j})
      = ∑ i, (g (((e.symm i : Fin n) : ℕ) + 1) - g ((e.symm i : Fin n) : ℕ)) :=
        Finset.sum_congr rfl fun i _ => by rw [h1, h2]
    _ = ∑ k : Fin n, (g ((k : ℕ) + 1) - g k) :=
        Fintype.sum_equiv e.symm.toEquiv _ _ fun _ => rfl
    _ = ∑ k ∈ Finset.range n, (g (k + 1) - g k) :=
        Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) n
    _ = g n - g 0 := Finset.sum_range_sub g n
    _ = f ∅ - f Set.univ := by simp only [g, h3, h4]

theorem weighted_subspace_height_bot {L Ω Y : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup Y]
    [Module Ω Y] (hI : PositivePlaceFunctional (mul_volume_ball_le_lintegral_of_circle_average (L := L) (t := t))) (ν : AbsoluteValueExtensionPoint L t → Y → ℝ≥0) :
    weighted_subspace_height ν (⊥ : Submodule Ω Y) = 0 := by
  have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω Y))) := by rw [finrank_bot]; infer_instance
  have h : ∀ b : AbsoluteValueExtensionPoint L t, eta_100 (compact_chart_density_gluing Ω (ν b) (exists_valuation_adapted_coordinates (⊥ : Submodule Ω Y))) = 0 := by
    intro b
    simp [compact_chart_density_gluing, Finset.univ_eq_empty, multiplier_one]
  show mul_volume_ball_le_lintegral_of_circle_average (fun b => eta_100 (compact_chart_density_gluing Ω (ν b) (exists_valuation_adapted_coordinates (⊥ : Submodule Ω Y)))) = 0
  simp_rw [h]
  exact hI.exists_bounded_local_ideal_expansion

theorem fderiv_block_component {L Ω Y : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup Y]
    [Module Ω Y] {ν : AbsoluteValueExtensionPoint L t → Y → ℝ≥0} {W : Submodule Ω Y} (h : is_bounded_subspace ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, hs, -⟩ := h
  rw [← hs]
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

end prime_power_condition_holds

theorem prime_power_condition_holds : prime_power_condition_1 := by
  intro hB L Ω _ _ _ t ht Y Y' ι _ _ _ _ _ _ ν U p hU hinj
  have hD := hB.2.degree L Ω t ht Y Y' Y'
  have hI := (hB.2.mean L Ω t ht).valuation_extension_condition_77
  let F : ι → Submodule Ω Y := fun i => prime_power_condition_holds.G U p {j | i < j}
  have hF : ∀ i, is_bounded_subspace ν (F i) := fun i => hD.sub ν U _ hU inf_le_left
  have h_diff_80 : ∀ i, FiniteDimensional Ω (F i) := fun i => prime_power_condition_holds.fderiv_block_component (hF i)
  have pairwise_disjoint_1 : FiniteDimensional Ω U := prime_power_condition_holds.fderiv_block_component hU
  refine ⟨fun i b => exists_factor_cyclic_quotient (ν b) (p i) (F i), fun i => (F i).map (p i), ?_, ?_,
    fun i => ⟨(hD.derivation_ratio_eq_shift ν (p i) (F i) (hF i)).1, ?_, ?_⟩⟩
  · have key : ∀ i, (finrank Ω ((F i).map (p i)) : ℤ) =
        (finrank Ω (prime_power_condition_holds.G U p {j | i < j}) : ℤ) -
          finrank Ω (prime_power_condition_holds.G U p {j | i ≤ j}) := by
      intro i
      have := prime_power_condition_holds.finrank_map_add_inf_ker_1 (F i) (p i)
      rw [prime_power_condition_holds.vanishing_subspace_inf_ker] at this
      change (finrank Ω ((F i).map (p i)) : ℤ) = (finrank Ω (F i) : ℤ) - _
      omega
    have hs : ∑ i, ((finrank Ω (prime_power_condition_holds.G U p {j | i < j}) : ℤ) -
        finrank Ω (prime_power_condition_holds.G U p {j | i ≤ j})) =
        (finrank Ω (prime_power_condition_holds.G U p ∅) : ℤ) - finrank Ω (prime_power_condition_holds.G U p Set.univ) :=
      prime_power_condition_holds.telescope (fun S => (finrank Ω (prime_power_condition_holds.G U p S) : ℤ))
    rw [prime_power_condition_holds.vanishing_subspace_empty, prime_power_condition_holds.vanishing_subspace_univ hinj, finrank_bot, Nat.cast_zero, sub_zero,
      ← Finset.sum_congr rfl fun i _ => key i] at hs
    exact_mod_cast hs.symm
  · have key : ∀ i, weighted_subspace_height (fun b => exists_factor_cyclic_quotient (ν b) (p i) (F i)) ((F i).map (p i)) =
        weighted_subspace_height ν (prime_power_condition_holds.G U p {j | i < j}) - weighted_subspace_height ν (prime_power_condition_holds.G U p {j | i ≤ j}) := by
      intro i
      rw [(hD.derivation_ratio_eq_shift ν (p i) (F i) (hF i)).2, prime_power_condition_holds.vanishing_subspace_inf_ker]
    have hs := prime_power_condition_holds.telescope (fun S => weighted_subspace_height ν (prime_power_condition_holds.G U p S))
    simp only [← key, prime_power_condition_holds.vanishing_subspace_empty, prime_power_condition_holds.vanishing_subspace_univ hinj, prime_power_condition_holds.weighted_subspace_height_bot hI, sub_zero] at hs
    exact hs.symm
  · intro φ hφ wed_100
    have h_loc_4991 : φ ∈ F i := prime_power_condition_holds.mem_weight_space_iff.mpr ⟨hφ, wed_100⟩
    exact ⟨Submodule.mem_map_of_mem h_loc_4991, fun b => derivation_valuation_div_le (p i) h_loc_4991⟩
  · intro b a ha
    obtain ⟨v, wed_100, hva, heq⟩ :=
      ((hB.2.norm Ω Y Y' b.1).period_pair_map (ν b) (p i) (F i) ((hF i).1 b)).2 a ha
    obtain ⟨hvU, height_cons_one_le_sum⟩ := prime_power_condition_holds.mem_weight_space_iff.mp wed_100
    exact ⟨v, hvU, height_cons_one_le_sum, hva, heq⟩

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
