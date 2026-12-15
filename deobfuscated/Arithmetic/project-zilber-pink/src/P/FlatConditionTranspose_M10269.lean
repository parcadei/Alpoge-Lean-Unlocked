module

public import P.ExistsBoundedCounterexampleCondition_M84136
import P.MatrixMeasureMulLe_M77114
import P.ExistsFieldExtensionOfIntegral_M67367
import P.AlgebraicOverAdjoin_M69368
import P.MulLowerLeError_M28002

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations

namespace FilteredMatrixGauge
variable {C R : Type} [Preorder C] [Preorder R] (r : FilteredMatrixGauge C R)
  {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem exists_integral_reindexing (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    r.N (b ∘ f) (a ∘ e) (m.submatrix f e) = r.N b a m :=
  ContinuousMatrixOperators.exists_integral_reindexing r b a m e f
theorem matrix_norm_le_sum (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) :
    (r.N b a m : ℝ) ≤ ∑ k, ∑ i, r.tendsto_of_flat_valuation_transfer (b k) (a i) :=
  ContinuousMatrixOperators.matrix_norm_le_sum r b a m
theorem exists_pointwise_approximation {S : Type} (𝒰 : Ultrafilter S) (r : S → FilteredMatrixGauge C R)
    (h : ∀ b a, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (r σ).tendsto_of_flat_valuation_transfer b a ≤ B) :
    ∃ r' : FilteredMatrixGauge C R, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C)
      (m : Matrix κ ι ℚ), Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 (r'.N b a m)) :=
  ContinuousMatrixOperators.exists_pointwise_approximation 𝒰 r h
end FilteredMatrixGauge

theorem FilteredMatrixGauge.MatrixNormScaling.flat_condition_transpose {C R : Type} {r : FinitelyGeneratedRelAlgClosedBase C R} (h : r.MatrixNormScaling) : r.flat_condition_transpose.MatrixNormScaling := by
  have n {D E : Type} (c : ℝ) (f : D → Tag E) :
      Tag.exi_106 ∘ (Tag.up c ∘ f) = Tag.up (-c) ∘ (Tag.exi_106 ∘ f) :=
    funext fun i => Tag.ext rfl (show -((f i).h + c) = -(f i).h + -c by ring)
  constructor <;> intros <;> simp only [FilteredMatrixGauge.dual_norm_eq_transpose, n]
  · rw [h.row, neg_neg]
  · rw [h.col]

section len
variable (M : CompleteStrictRank.{0} ℚ) {ι : Type} [Fintype ι]

structure SubobjectIntervalQuotient (A B : M.toint_102.Sub Unit) where
  N : Fin_101.{0} ℚ
  read : ∀ (ι : Type) [Fintype ι], M.toint_102.Sub ι →o N.Sub ι
  surj : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), ∃ S', B.pow ι ≤ S' ∧ S' ≤ A.pow ι ∧ read ι S' = S
  rel_read_eq : ∀ (ι : Type) [Fintype ι] (S T : M.toint_102.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι →
    B.pow ι ≤ T → T ≤ A.pow ι → N.rel (read ι S) (read ι T) = M.rel S T
  read_pow_eq_top : ∀ (ι : Type) [Fintype ι], read ι (A.pow ι) = ⊤
  read_pow_eq_bot : ∀ (ι : Type) [Fintype ι], read ι (B.pow ι) = ⊥
  subobject_pair_condition : ∀ (ι : Type) [Fintype ι] (S T : M.toint_102.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι →
    B.pow ι ≤ T → T ≤ A.pow ι → read ι (S ⊔ T) = read ι S ⊔ read ι T
  read_inf : ∀ (ι : Type) [Fintype ι] (S T : M.toint_102.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι →
    B.pow ι ≤ T → T ≤ A.pow ι → read ι (S ⊓ T) = read ι S ⊓ read ι T
  matrix_image_condition : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (S : M.toint_102.Sub ι),
    B.pow ι ≤ S → S ≤ A.pow ι → read κ (S.map t ⊔ B.pow κ) = (read ι S).map t
  matrix_map_of_pow_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (T : M.toint_102.Sub κ),
    B.pow κ ≤ T → T ≤ A.pow κ → read ι (A.pow ι ⊓ T.exi_108 t) = (read κ T).exi_108 t

open ContinuousMatrixOperators in
theorem exists_prime_rich_interval (A B : M.toint_102.Sub Unit) (h : B ≤ A) (hfin : M.rel A B ≠ ∞) :
    Nonempty (SubobjectIntervalQuotient M A B) :=
  ⟨{ N := M.sq_le_sum_norm_pow_sq A B h hfin, read := relative_differential_annulus_bound h hfin
     surj := fun _ _ S => ⟨exists_field_extension_of_integral S, power_le_extension_bound S, extension_le_pow S, restrict_extension_eq_self S⟩
     rel_read_eq := fun _ _ S T h₁ h₂ h₃ h₄ => by rw [relative_dimension_transport, extension_annulus_roundtrip h₁ h₂, extension_annulus_roundtrip h₃ h₄]
     read_pow_eq_top := fun _ _ => relative_lift_eq transfer_top
     read_pow_eq_bot := fun _ _ => relative_lift_eq extension_eq_minor_family
     subobject_pair_condition := fun _ _ S T h₁ h₂ h₃ h₄ => relative_lift_eq <| by
       rw [transfer_sup_1, extension_annulus_roundtrip h₁ h₂, extension_annulus_roundtrip h₃ h₄]
     read_inf := fun _ _ S T h₁ h₂ h₃ h₄ => relative_lift_eq <| by
       rw [map_inf_of_injective, extension_annulus_roundtrip h₁ h₂, extension_annulus_roundtrip h₃ h₄]
     matrix_image_condition := fun t S h₁ h₂ => relative_lift_eq <| by rw [map_submodule_eq_sup_of_surjective, extension_annulus_roundtrip h₁ h₂]
     matrix_map_of_pow_le := fun t T h₁ h₂ => relative_lift_eq <| by rw [comap_inf_eq, extension_annulus_roundtrip h₁ h₂, inf_comm] }⟩
end len

namespace MonotoneSubspacePair
variable {C R : Type} [Preorder C] [Preorder R] {r r' : FilteredMatrixGauge C R} (ρ : MonotoneSubspacePair r)
  {ι κ μ ν infinite_place_bounds_1 : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype infinite_place_bounds_1]

theorem high_low_pairing (a : ι → C) (b : κ → R) :
    ρ.M.rel (ρ.high a) (ρ.low b) = ENNReal.ofReal (r.filtered_matrix_bound b a) := by
  rw [ContinuousMatrixOperators.high_low_pairing, FilteredMatrixGauge.filtered_matrix_bound, ENNReal.ofReal_coe_nnreal]
theorem eval_relations_eq_zero_iff (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = ENNReal.ofReal (r.tendsto_of_flat_valuation_transfer b a) := by
  rw [ContinuousMatrixOperators.eval_relations_eq_zero_iff, FilteredMatrixGauge.tendsto_of_flat_valuation_transfer, ENNReal.ofReal_coe_nnreal]
theorem SubspaceCorrespondence.subspace_comparison_of_norm_scaling {ρ : MonotoneSubspacePair r} {ρ' : MonotoneSubspacePair r'} {b₀ : infinite_place_bounds_1 → R} {c : ℝ≥0}
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : SubspaceCorrespondence ρ ρ' b₀ ι A A') (hB : SubspaceCorrespondence ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B :=
  ContinuousMatrixOperators.subspace_correspondence_pair hN hA hB
end MonotoneSubspacePair

namespace MonotoneSubspacePair
variable {C R : Type} {r r' : FinitelyGeneratedRelAlgClosedBase C R} (ρ : MonotoneSubspacePair r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem regular_upper_le_sup {u u₀ : C} (h : r.regular_function_pair_condition u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b :=
  ContinuousMatrixOperators.regular_upper_le_sup ρ h c b
theorem inf_high_le_regular_kernel {τ t₀ : R} (h : r.regular_parameter_condition τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ :=
  ContinuousMatrixOperators.inf_high_le_regular_kernel ρ h c a
theorem is_glb_ray_sup (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.mat_100 k₀ γ c b) :=
  ContinuousMatrixOperators.is_glb_ray_sup ρ k₀ γ c b
theorem local_approximation_error_le (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
      ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.mat_100 k₀ γ c b) ≤ ε :=
  ContinuousMatrixOperators.local_approximation_error_le ρ k₀ γ c b hε
theorem local_mean_square_mono (k₀ : Tag R) (γ : ℝ → C) {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.mat_100 k₀ γ c b ≤ ρ.mat_100 k₀ γ c' b' :=
  ContinuousMatrixOperators.local_mean_square_mono ρ k₀ γ hc hb
theorem is_glb_of_matrix_norm_scaling (h : r.MatrixNormScaling) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ b' < b, A = ρ.mat_100 k₀ γ c b'} (ρ.mat_100 k₀ γ c b) :=
  ContinuousMatrixOperators.is_glb_of_matrix_norm_scaling ρ k₀ γ c b h
theorem local_scale_comparison (ρ' : MonotoneSubspacePair r') (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    SubspaceCorrespondence ρ ρ' (fun _ : Unit => k₀) Unit (ρ.mat_100 k₀ γ c b) (ρ'.mat_100 k₀ γ c b) :=
  ContinuousMatrixOperators.local_scale_comparison ρ k₀ γ c b ρ'
end MonotoneSubspacePair
end Ari_102.FiniteConfigurations
