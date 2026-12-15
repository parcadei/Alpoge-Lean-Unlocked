module
public import P.MatrixBoundsOfEntrywiseApprox_M48802
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1
open intermediate_field_valuation_condition_39 _root_.w_arith.AbelianHeights_1.Dual

namespace IntermediateFieldPolynomial_6

theorem automorphism_fixes_coordinate_ratio {W ι : Type} {p : W → ι → ℂ} {σ : ℂ ≃+* ℂ} {b : W} (hp : p b ≠ 0)
    (h : paired_label_condition p σ b b) (i j : ι) : σ (p b i / p b j) = p b i / p b j := by
  obtain ⟨κ, hκ⟩ := h
  have hκ' : ∀ i, σ (p b i) = κ * p b i := fun i => by simpa using congrFun hκ i
  have h_loc_8506 : κ ≠ 0 := by
    rintro rfl
    exact hp (funext fun i => by simpa using hκ' i)
  rw [map_div₀, hκ', hκ', mul_div_mul_left _ _ h_loc_8506]

theorem paired_label_self {W ι : Type} {p : W → ι → ℂ} {B : Subfield ℂ} {σ : ℂ ≃+* ℂ} (hσ : ∀ y ∈ B, σ y = y) {b : W}
    (hp : p b ≠ 0) (hb : is_adapted_family p B b) : paired_label_condition p σ b b := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hp
  have h_ne_zero_124 : σ (p b j) ≠ 0 := by simpa using hj
  refine ⟨σ (p b j) / p b j, funext fun i => ?_⟩
  have h := hσ _ (hb i j)
  rw [map_div₀, div_eq_div_iff h_ne_zero_124 hj] at h
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hj]
  linear_combination h

theorem adapted_of_fixed_label (hA : dedekind_arithmetic_condition_2) {W ι : Type} {p : W → ι → ℂ} {B : Subfield ℂ} (hB : Countable B)
    {b : W} (hp : p b ≠ 0) (h : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ B, σ y = y) → paired_label_condition p σ b b) : is_adapted_family p B b :=
  fun i j => (hA B hB).2 _ fun σ hσ => automorphism_fixes_coordinate_ratio hp (h σ hσ) i j

theorem base_field_countable : Countable base_field := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ base_field).trans ?_
  simp

theorem countable_adjoin [Algebra base_field ℂ] {J : Type} [Finite J] (t : J → ℂ) :
    Countable (IntermediateField.adjoin base_field (Set.range t)) := by
  have := base_field_countable
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (IntermediateField.cardinalMk_adjoin_le base_field (Set.range t)).trans (max_le (max_le ?_ ?_) le_rfl)
  · exact Cardinal.mk_le_aleph0
  · exact (Set.finite_range t).countable.le_aleph0

theorem exists_complex_automorphism_fixing_base [Algebra base_field ℂ] (hA : dedekind_arithmetic_condition_2) {J : Type} [Finite J] {t u : J → ℂ} (ht : AlgebraicIndependent base_field t)
    (hu : AlgebraicIndependent base_field u) :
    ∃ σ : ℂ ≃+* ℂ, (∀ c, σ (algebraMap base_field ℂ c) = algebraMap base_field ℂ c) ∧ ∀ i, σ (t i) = u i := by
  set E := IntermediateField.adjoin base_field (Set.range t)
  let φ := ht.aevalEquivField.symm.trans hu.aevalEquivField
  let j : E.toSubfield →+* ℂ := (IntermediateField.val _).toRingHom.comp φ.toRingHom
  have hE : Countable E.toSubfield := countable_adjoin t
  obtain ⟨σ, hσ⟩ := (hA E.toSubfield hE).1 j
  refine ⟨σ, fun c => ?_, fun i => ?_⟩
  · have := hσ ⟨_, E.algebraMap_mem c⟩
    rw [this]
    exact congrArg Subtype.val (φ.commutes c)
  · have hX : (⟨t i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : E) =
        ht.aevalEquivField (algebraMap _ _ (MvPolynomial.X i)) :=
      Subtype.ext (by rw [ht.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X])
    have := hσ ⟨t i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
    rw [this]
    change (φ ⟨t i, _⟩ : ℂ) = u i
    rw [hX]
    simp [φ, hu.aevalEquivField_algebraMap_apply_coe]

end IntermediateFieldPolynomial_6

open IntermediateFieldPolynomial_6

theorem finite_algebra_of_witt_and_dedekind : WittHomogeneityHypotheses → dedekind_arithmetic_condition_2 → exists_compatible_character_at_point := by
  intro k hA _ K _ A L _ W ι _ _ G δ n 𝒞
  obtain ⟨hex, exists_ad_nilpotent_eigenvector_of_row_pairings, -, is_unit_of_matrix_base_change⟩ := k.finite_valuation_data K ℂ A (exists_valuation_adapted_coordinates K)
  have fixed : ∀ (σ : ℂ ≃+* ℂ) (P : A.poi_100 (exists_valuation_adapted_coordinates K)) (χ : A.coordinate_field_of_two_families →+* ℂ), rational_functions_take_values σ P P → point_character_compatible P χ → (σ : ℂ →+* ℂ).comp χ = χ := by
    rintro σ P χ ⟨h, hP⟩ hχ
    have := (is_unit_of_matrix_base_change ℂ (σ : ℂ →+* ℂ) (exists_valuation_adapted_coordinates K) h).2 P χ hχ
    rw [hP] at this
    exact (exists_ad_nilpotent_eigenvector_of_row_pairings P χ hχ).2 _ this
  refine ⟨fun B hB hL => ⟨?_, ?_, ?_⟩, fun u hu => ?_⟩
  · intro b χ hχ hb y
    refine (hA B hB).2 _ fun σ hσ => ?_
    have hs := 𝒞.differential_action_condition σ (fun c => hσ _ (hL c)) b b (paired_label_self hσ (𝒞.prime_cast_ne_zero b) hb)
    exact congrArg (fun ψ : A.coordinate_field_of_two_families →+* ℂ => ψ y) (fixed σ _ χ hs hχ)
  · intro a χ hχ hB'
    refine adapted_of_fixed_label hA hB (𝒞.prime_cast_ne_zero _) fun σ hσ => 𝒞.differential_map_condition_1 σ (fun c => hσ _ (hL c)) a a ?_
    have h_loc_16858 : (σ : ℂ →+* ℂ).comp χ = χ := RingHom.ext fun y => hσ _ (hB' y)
    have hK : (σ : ℂ →+* ℂ).comp (exists_valuation_adapted_coordinates K) = exists_valuation_adapted_coordinates K := by
      rw [← (exists_ad_nilpotent_eigenvector_of_row_pairings a χ hχ).1, ← RingHom.comp_assoc, h_loc_16858]
    refine ⟨hK, (hex χ (exists_ad_nilpotent_eigenvector_of_row_pairings a χ hχ).1).unique ?_ hχ⟩
    simpa [h_loc_16858] using (is_unit_of_matrix_base_change ℂ (σ : ℂ →+* ℂ) (exists_valuation_adapted_coordinates K) hK).2 a χ hχ
  · intro b c hb hc
    refine adapted_of_fixed_label hA hB (𝒞.prime_cast_ne_zero _) fun σ hσ => ?_
    have hF : preserves_edge_data σ L := fun c => hσ _ (hL c)
    exact 𝒞.geometric_map_condition σ hF b b c c (paired_label_self hσ (𝒞.prime_cast_ne_zero b) hb) (paired_label_self hσ (𝒞.prime_cast_ne_zero c) hc)
  · obtain ⟨b₀, χ₀, eva_108, hind, hχ₀⟩ := 𝒞.tangent_finrank_eq_trdeg_of_adjoin_eq_top
    obtain ⟨σ, h_loc_22762, hσ⟩ := exists_complex_automorphism_fixing_base hA hind hu
    have hF : preserves_edge_data σ L := fun c => h_loc_22762 _
    obtain ⟨b, κ, hκ⟩ := 𝒞.geometric_compatibility σ hF b₀
    have hκ' : ∀ i, σ (𝒞.p b₀ i) = κ * 𝒞.p b i := fun i => by simpa using congrFun hκ i
    have h_ne_zero_434 : σ (𝒞.p b₀ (𝒞.f none)) ≠ 0 := by simpa using eva_108
    have h_loc_8506 : κ ≠ 0 := fun h => h_ne_zero_434 (by rw [hκ', h, zero_mul])
    have hne_101 : 𝒞.p b (𝒞.f none) ≠ 0 := fun h => h_ne_zero_434 (by rw [hκ', h, mul_zero])
    obtain ⟨h, hP⟩ := 𝒞.differential_action_condition σ hF b₀ b ⟨κ, hκ⟩
    refine ⟨b, (σ : ℂ →+* ℂ).comp χ₀, hne_101, funext fun i => ?_, ?_⟩
    · rw [← hσ i]
      simp only [exists_embedding_transcendental_image, tangent_minor_cross_identity, map_div₀, hκ', mul_div_mul_left _ _ h_loc_8506]
    · rw [← hP]
      exact (is_unit_of_matrix_base_change ℂ (σ : ℂ →+* ℂ) (exists_valuation_adapted_coordinates K) h).2 _ χ₀ hχ₀

end w_arith.AbelianHeights_1.RelativeForm_1
