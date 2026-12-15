module
public import P.ExistsProjectiveImagePolynomials_M50905
public import P.EventuallySiegelFamilyEstimate_M90723

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open valuation_level_condition Matrix

namespace prime_bound_of_prime_matrix_condition

variable {k E Θ : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype Θ] {𝒮 : SmoothHomogeneousPresentation k} {𝒜 : PolynomialReconstructionConditions 𝒮}
  {Λ : invariant_pair_family 𝒮.Base E Θ 𝒮.dim}

private theorem sum_weighted_linear_combination {ι R : Type} [Fintype ι] [CommRing R] (X Y Z : ι → R) (a b : R) :
    ∑ i, X i * (a * Y i + b * Z i) = a * ∑ i, X i * Y i + b * ∑ i, X i * Z i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem sum_sub_mul_distrib {ι R : Type} [Fintype ι] [CommRing R] (X Y Z : ι → R) (a b : R) :
    ∑ i, (a * X i - b * Y i) * Z i = a * ∑ i, X i * Z i - b * ∑ i, Y i * Z i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem frame_reduction_bound (wed_100 : prime_matrix_condition_10) (p : ℕ) [Fact p.Prime] [CharP k p] (η : ReconstructionMatrixData 𝒜 Λ)
    {P₀ : DiscreteScaleBounds 𝒮 → 𝒮.Frame → E → 𝒮.Red} {P : DiscreteScaleBounds 𝒮 → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red}
    (hD : frame_reduction_condition η p P₀ P) (b : ℕ) (hb : 𝒮.rank * 𝒮.constant_zero + (𝒮.rank + 1) * 𝒮.degree_growth_parameter_bound = b)
    (t : kˣ) (z : k) (l : DiscreteScaleBounds 𝒮) (f : 𝒮.Frame) (e : E) :
    (𝒜.unit_action t).auxiliary_polynomial_8 (P₀ l f e) + z • ∑ i, (𝒜.unit_action t).auxiliary_polynomial_8 (P l f e i) * 𝒮.red (𝒮.frame f i) ^ p =
        (t : k) ^ (p * (𝒮.vanishing_1 + 1) + b) • P₀ l f e ∧
      ∀ i, (t : k) ^ p • (𝒜.unit_action t).auxiliary_polynomial_8 (P l f e i) =
        (t : k) ^ (p * (𝒮.vanishing_1 + 1) + b) • P l f e i := by
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap' k p
  have : CharP 𝒜.gen.Total p := charP_of_injective_ringHom 𝒜.gen.approximate_translations_of_small_range.injective p
  have hunit : ∀ d : ℤ, algebraMap k 𝒜.Gen ((t : k) ^ d) =
      ((Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t ^ d : 𝒜.Genˣ) : 𝒜.Gen) := fun d => by
    rw [← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val]; rfl
  have hfac : ((t : k) ^ 𝒮.constant_zero) ^ 𝒮.rank * ((t : k) ^ 𝒮.degree_growth_parameter_bound) ^ (𝒮.rank + 1) =
      (t : k) ^ b := by
    have h : (t ^ 𝒮.constant_zero) ^ 𝒮.rank * (t ^ 𝒮.degree_growth_parameter_bound) ^ (𝒮.rank + 1) = t ^ b := by
      rw [← _root_.zpow_natCast, ← _root_.zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add,
        ← _root_.zpow_natCast t b, ← hb]
      congr 1
      push_cast
      ring
    simpa [Units.val_zpow_eq_zpow_val] using congrArg Units.val h
  have hc := is_invertible_mod_prime.frobenius_derivation_of_unit_jacobian p 𝒜.gen f (𝒜.jacobian_coord_is_unit f)
    (𝒜.gen.coord ((𝒜.unit_action t).auxiliary_polynomial_8 (P₀ l f e) + z • ∑ i, (𝒜.unit_action t).auxiliary_polynomial_8 (P l f e i) * 𝒮.red (𝒮.frame f i) ^ p) -
      𝒜.gen.coord ((t : k) ^ (p * (𝒮.vanishing_1 + 1) + b) • P₀ l f e))
    (fun i => 𝒜.gen.coord ((t : k) ^ p • (𝒜.unit_action t).auxiliary_polynomial_8 (P l f e i)) - 𝒜.gen.coord ((t : k) ^ (p * (𝒮.vanishing_1 + 1) + b) • P l f e i))
    fun δ ϖ hδ hϖ => by
      obtain ⟨δ', prime_measure_eq_3, com_102, h_loc_17562⟩ := polynomial_relation_condition_for_sections exists_bijective_frobenius_derivation_pair derivation_compare_local_sections p _ _ _ _ _ _ _ _
        𝒜.gen.approximate_translations_of_small_range 𝒜.augmented_atlas_filtration (𝒜.unit_action t).toRootTranslationMorphism_1 (Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t)
        (algebraMap k 𝒜.Gen z) δ ϖ (fun d v wed_100 => by rw [(𝒜.unit_action t).polynomial_identity_12 d v wed_100, hunit]) hϖ
      have h₁ := wed_100 p k E 𝒜.Gen 𝒜.Gen 𝒮 𝒜.gen 𝒜.gen (𝒜.unit_action t).toRootTranslationMorphism_1 η.gen.η η.gen.η
        (algebraMap k 𝒜.Gen ((t : k) ^ 𝒮.constant_zero)) (algebraMap k 𝒜.Gen ((t : k) ^ 𝒮.degree_growth_parameter_bound))
        (algebraMap k 𝒜.Gen (t : k)) (fun l f e => 𝒜.gen.coord (P₀ l f e))
        (fun l f e i => 𝒜.gen.coord (P l f e i)) δ' ϖ hD.1 (𝒜.unit_action t).compatible
        (fun e => by rw [η.unit_action t e]; funext i; rw [Algebra.smul_def]) prime_measure_eq_3 h_loc_17562 l f e
      have h₂ := wed_100 p k E 𝒜.Gen 𝒜.Gen 𝒮 𝒜.gen 𝒜.gen (ApproximateRootTranslations.RootTranslationMorphism_1.exists_root_reflection_matrix _) η.gen.η η.gen.η 1 1 1
        (fun l f e => 𝒜.gen.coord (P₀ l f e)) (fun l f e i => 𝒜.gen.coord (P l f e i)) δ ϖ hD.1
        ⟨fun j => by simp [ApproximateRootTranslations.RootTranslationMorphism_1.exists_root_reflection_matrix], fun l ω => by
          rw [ApproximateRootTranslations.RootTranslationMorphism_1.push_eq_self]; simp [ApproximateRootTranslations.RootTranslationMorphism_1.exists_root_reflection_matrix]⟩
        (fun e => by simp [ApproximateRootTranslations.RootTranslationMorphism_1.exists_root_reflection_matrix]) hδ hϖ.exists_root_reflection_matrix l f e
      simp only [ApproximateRootTranslations.RootTranslationMorphism_1.exists_root_reflection_matrix, RingHom.id_apply, one_pow, one_mul] at h₂
      have h_loc_15598 := fun i => com_102 _ (𝒜.map_frame_mem_one f i)
      simp only [(𝒜.unit_action t).map_coord, h_loc_15598, 𝒜.gen.base_eq_coord_red,
        (𝒜.unit_action t).smul_on_grade _ _ (𝒮.reduced_jacobian_mem_grade f)] at h₁
      have hcoe : ((Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t : 𝒜.Genˣ) : 𝒜.Gen) = algebraMap k 𝒜.Gen t := rfl
      simp only [hcoe, map_add, map_sub, map_smul, map_sum, map_mul, map_pow, Algebra.smul_def,
        AlgHom.commutes] at h₁ ⊢
      have hf' := congrArg (algebraMap k 𝒜.Gen) hfac
      simp only [map_mul, map_pow] at hf'
      rw [sum_weighted_linear_combination] at h₁
      rw [sum_sub_mul_distrib]
      linear_combination h₁ - algebraMap k 𝒜.Gen (t : k) ^ (p * (𝒮.vanishing_1 + 1) + b) * h₂ + (algebraMap k 𝒜.Gen (t : k) ^ p *
        (algebraMap k 𝒜.Gen (t : k) ^ 𝒮.vanishing_1) ^ p * 𝒜.gen.coord (𝒮.red (𝒮.jacobian f)) ^ p *
        filtered_coordinate_map_1 𝒜.gen p l (η.gen.η e) ϖ) * hf'
  refine ⟨𝒜.generator_indices_eq (sub_eq_zero.1 hc.1), fun i => 𝒜.generator_indices_eq (sub_eq_zero.1 (hc.2 i))⟩

end prime_bound_of_prime_matrix_condition

open prime_bound_of_prime_matrix_condition in
public theorem prime_matrix_condition_holds_1 : prime_bound_of_prime_matrix_condition := by
  intro wed_100 p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _ P₀ P hD b hb l f e
  have aev_102 := fun t z => frame_reduction_bound wed_100 p η hD b hb t z l f e
  have hinf : (Set.univ : Set kˣ).Infinite := by
    have : Infinite (({0}ᶜ : Set k)) := Set.infinite_coe_iff.2 (Set.finite_singleton (0 : k)).infinite_compl
    refine Set.infinite_of_injective_forall_mem (f := fun x : ({0}ᶜ : Set k) => Units.mk0 x.1 x.2) ?_ ?_
    · intro x y h; exact Subtype.ext (congrArg Units.val h)
    · intro x; trivial
  have hPi : ∀ (t : kˣ) i, (𝒜.unit_action t).auxiliary_polynomial_8 (P l f e i) = (t : k) ^ (p * 𝒮.vanishing_1 + b) • P l f e i := by
    intro t i
    have h := (aev_102 t 0).2 i
    refine smul_right_injective 𝒮.Red (pow_ne_zero p t.ne_zero) ?_
    simp only [h, smul_smul, ← pow_add]
    ring_nf
  have hP₀ : ∀ t : kˣ, (𝒜.unit_action t).auxiliary_polynomial_8 (P₀ l f e) = (t : k) ^ (p * (𝒮.vanishing_1 + 1) + b) • P₀ l f e := by
    intro t; simpa using (aev_102 t 0).1
  have hom : ∀ (c : 𝒮.Red) (w : ℕ), (∀ t : kˣ, (𝒜.unit_action t).auxiliary_polynomial_8 c = (t : k) ^ w • c) → c ∈ 𝒮.grade w := by
    intro c w h
    rcases finite_submodule_field_property k 𝒮.Red 𝒮.grade Set.univ c w hinf fun t _ =>
      ⟨(𝒜.unit_action t).auxiliary_polynomial_8, (𝒜.unit_action t).smul_on_grade, by rw [h t, _root_.zpow_natCast]⟩ with h0 | ⟨d, hd, hc⟩
    · rw [h0]; exact Submodule.zero_mem _
    · rwa [← Nat.cast_inj.1 hd]
  refine ⟨hom _ _ hP₀, fun i => hom _ _ (hPi · i), ?_⟩
  have h1 := (aev_102 1 1).1
  simp only [hP₀ 1, hPi 1, Units.val_one, one_pow, one_smul] at h1
  simpa using h1

end w_arith.AbelianHeights_1.GradedOperatorExpansion
