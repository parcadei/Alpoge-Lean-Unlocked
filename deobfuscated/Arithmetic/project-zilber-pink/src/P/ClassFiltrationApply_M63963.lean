module
public import P.RealWeightKernel_M71284
public import P.FiniteFiberMapEqModification_M81457

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 weighted_atlas_transform

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {h_arg_10458 : Type}

open Classical in
def class_filtration {ι : Type} (cls : h_arg_10458 → OnePoint K) (scaled_pair_sum : h_arg_10458 → BoundedLieFiltration M) (y : ι → h_arg_10458) (v : OnePoint K) : BoundedLieFiltration M :=
  if h : ∃ i, cls (y i) = v then scaled_pair_sum (y h.choose) else 0

open Classical in
def filtration_scalar_extension {ι : Type} [Fintype ι] (cls : h_arg_10458 → OnePoint K) (scaled_pair_sum : h_arg_10458 → BoundedLieFiltration M) (y : ι → h_arg_10458) : scalar_extension_condition_1 p M :=
  linear_relation_space p (Finset.univ.image (cls ∘ y)) (class_filtration cls scaled_pair_sum y)

variable {p}

theorem class_filtration_apply {ι : Type} {cls : h_arg_10458 → OnePoint K} (scaled_pair_sum : h_arg_10458 → BoundedLieFiltration M) {y : ι → h_arg_10458}
    (hy : Function.Injective (cls ∘ y)) (i : ι) : class_filtration cls scaled_pair_sum y (cls (y i)) = scaled_pair_sum (y i) := by
  classical
  have h : ∃ i', cls (y i') = cls (y i) := ⟨i, rfl⟩
  unfold class_filtration
  rw [dif_pos h]
  have hi : h.choose = i := hy h.choose_spec
  rw [hi]

open Classical in
theorem sum_image_class_filtration {ι : Type} [Fintype ι] {cls : h_arg_10458 → OnePoint K} (scaled_pair_sum : h_arg_10458 → BoundedLieFiltration M) {y : ι → h_arg_10458}
    (hy : Function.Injective (cls ∘ y)) (f : OnePoint K → BoundedLieFiltration M → ℝ) :
    ∑ v ∈ Finset.univ.image (cls ∘ y), f v (class_filtration cls scaled_pair_sum y v) = ∑ i, f (cls (y i)) (scaled_pair_sum (y i)) := by
  classical
  rw [Finset.sum_image (fun a _ b _ h => hy h)]
  exact Finset.sum_congr rfl fun i _ => by simp only [Function.comp, class_filtration_apply scaled_pair_sum hy i]

open Classical in
theorem class_sum_dist_le {ι : Type} [Fintype ι] [DecidableEq ι] {cls : h_arg_10458 → OnePoint K} (scaled_pair_sum : h_arg_10458 → BoundedLieFiltration M) {y : ι → h_arg_10458}
    (hy : Function.Injective (cls ∘ y)) (i₀ : ι) :
    dist (filtration_scalar_extension p cls scaled_pair_sum y) (filtration_scalar_extension p cls scaled_pair_sum fun i : {i // i ≠ i₀} => y i) ≤ isi_100 (scaled_pair_sum (y i₀)) := by
  classical
  set y' : {i // i ≠ i₀} → h_arg_10458 := fun i => y i with hy'
  have h_inj_67 : Function.Injective (cls ∘ y') := fun a b h => Subtype.ext (hy h)
  set N := Finset.univ.image (cls ∘ y) with hN
  set N' := Finset.univ.image (cls ∘ y') with hN'
  set z' : OnePoint K → BoundedLieFiltration M := fun v => if v = cls (y i₀) then 0 else class_filtration cls scaled_pair_sum y v with hz'
  have hnot : cls (y i₀) ∉ N' := by
    simp only [N', Finset.mem_image, Finset.mem_univ, true_and, Function.comp, not_exists]
    intro i hi
    exact i.2 (hy hi)
  have h_mem_1598 : N = insert (cls (y i₀)) N' := by
    ext v
    simp only [N, N', Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases h : i = i₀
      · left; rw [h]
      · right; exact ⟨⟨i, h⟩, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨i₀, rfl⟩
      · exact ⟨i, rfl⟩
  have h_loc_19329 : ∀ v ∈ N', z' v = class_filtration cls scaled_pair_sum y' v := by
    intro v wed_100
    simp only [N', Finset.mem_image, Finset.mem_univ, true_and, Function.comp] at wed_100
    obtain ⟨i, rfl⟩ := wed_100
    have eva_108 : cls (y' i) ≠ cls (y i₀) := fun h => i.2 (hy h)
    simp only [z', if_neg eva_108]
    rw [class_filtration_apply scaled_pair_sum h_inj_67 i]
    exact class_filtration_apply scaled_pair_sum hy (i : ι)
  have h0 : z' (cls (y i₀)) = 0 := by simp [z']
  have h_loc_12608 : ∀ ξ : scalar_extension_condition_1 p M, TranscendentalParameter.PolynomialGrowthFiltration N z' ξ = TranscendentalParameter.PolynomialGrowthFiltration N' (class_filtration cls scaled_pair_sum y') ξ := by
    intro ξ
    unfold TranscendentalParameter.PolynomialGrowthFiltration
    rw [h_mem_1598, Finset.sum_insert hnot, h0, TranscendentalParameter.estimate_zero, zero_add,
      Finset.sum_congr rfl fun v wed_100 => by rw [h_loc_19329 v wed_100]]
  have H := transcendental_submodule_condition p N (class_filtration cls scaled_pair_sum y)
  have H' := transcendental_submodule_condition p N' (class_filtration cls scaled_pair_sum y')
  have H'' : TranscendentalParameter.ExtremalGrowthParameter N z' (linear_relation_space p N' (class_filtration cls scaled_pair_sum y')) :=
    ⟨H'.fin, fun ξ hξ => (h_loc_12608 ξ).le.trans (H'.le ξ hξ), (h_loc_12608 _).trans H'.eq⟩
  refine (H.dist_le_of_approx_minimizers H'').trans (le_of_eq ?_)
  rw [h_mem_1598, Finset.sum_insert hnot, h0]
  rw [Finset.sum_eq_zero (fun v wed_100 => ?_), add_zero]
  · rw [class_filtration_apply scaled_pair_sum hy i₀]
    rfl
  · have eva_108 : v ≠ cls (y i₀) := fun h => hnot (h ▸ wed_100)
    simp [z', if_neg eva_108]

open Classical in
theorem class_sum_norm_le {ι : Type} [Fintype ι] (cls : h_arg_10458 → OnePoint K) {scaled_pair_sum : h_arg_10458 → BoundedLieFiltration M} (y : ι → h_arg_10458) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (outside_exceptional_primes : ∀ θ, isi_100 (scaled_pair_sum θ) ≤ ℓ) : isi_100 (filtration_scalar_extension p cls scaled_pair_sum y) ≤ Fintype.card ι * ℓ := by
  classical
  unfold filtration_scalar_extension
  rw [finite_modification_invariant p _ _ OnePoint.infty]
  refine (finite_modification_le_sum p _ _ _).trans ?_
  have h1 : ∀ v ∈ Finset.univ.image (cls ∘ y), isi_100 (class_filtration cls scaled_pair_sum y v) ≤ ℓ := by
    intro v _
    unfold class_filtration
    split_ifs
    · exact outside_exceptional_primes _
    · simpa using hℓ
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul]
  have hc : ((Finset.univ.image (cls ∘ y)).card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Finset.card_image_le.trans (le_of_eq Finset.card_univ)
  exact mul_le_mul_of_nonneg_right hc hℓ

theorem expect_update_eq_expect {Θ : Type} [Fintype Θ] [Nonempty Θ] {k : ℕ} (j : Fin k) (F : (Fin k → Θ) → ℝ) :
    (𝔼 x : Fin k → Θ, 𝔼 θ : Θ, F (Function.update x j θ)) = 𝔼 x : Fin k → Θ, F x := by
  classical
  let e : (Fin k → Θ) × Θ ≃ (Fin k → Θ) × Θ :=
    { toFun := fun q => (Function.update q.1 j q.2, q.1 j)
      invFun := fun q => (Function.update q.1 j q.2, q.1 j)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have h1 : (∑ q : (Fin k → Θ) × Θ, F (Function.update q.1 j q.2)) = ∑ q : (Fin k → Θ) × Θ, F q.1 :=
    Equiv.sum_comp e (fun q => F q.1)
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have hΘ : (Fintype.card Θ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, h1]
  rw [← Finset.mul_sum]
  field_simp

end com_125
