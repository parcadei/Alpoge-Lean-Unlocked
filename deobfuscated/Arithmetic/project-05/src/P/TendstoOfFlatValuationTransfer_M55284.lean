module

public import P.SquareCornerBounds_M42219
import P.WeightedNormMulLe_M18493

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open Fintype (card)
noncomputable section

def finite_family_count_condition (D i : ℕ) (p : MonomialParameters) (u m : ℕ) {X A : Type} [Fintype A] (f : X → DifferentialHeightData) (f' : X → A → DifferentialHeightData)
    (n : X → A → Bool → ℕ) : Prop :=
  ∀ x, ∃ (Y U : Type) (_ : Fintype Y) (_ : Fintype U) (L : Y → DifferentialHeightData) (I : Y → U → Prop) (g : Y → U → finite_support_data → DifferentialHeightData),
    card U ≤ u ∧ (∀ y, LieSupportProjector 0 i (L y)) ∧ ∑ y, isi_100 D (L y) ≤ 2 ^ m ∧ (∀ y v, IndicatorDecomposition D i p (I y v) (g y v)) ∧
    f x = ∑ y, L y * ∏ v, algebraic_independent_of_adjoin_eq_top (I y v) ∧
    ∀ k : Bool → ℕ, ∑ y, L y * ∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (∀ c, #{v | st v = some c} = k c) * ∏ v, g y v (st v) =
      ∑ a, algebraic_independent_of_adjoin_eq_top (n x a = k) * f' x a

namespace finite_family_count_condition
variable {D i u u' m m' : ℕ} {p : MonomialParameters} {X X' A A' B J : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype J]
  {f : X → DifferentialHeightData} {f' : X → A → DifferentialHeightData} {n : X → A → Bool → ℕ}

private lemma exists_invertible_matrix_of_composition (h : finite_family_count_condition D i p u m f f' n) (x : X) : weighted_state_count_identity D i p (Fin u) m (f x) (f' x) (n x) := by
  obtain ⟨Y, U, iY, iU, L, I, g, hU, hL, hn, hg, hf, hk⟩ := h x
  refine weighted_state_count_identity.fin (U := U) ⟨Y, iY, L, I, g, hL, hn, hg, hf, fun G => ?_⟩ hU
  have h_loc_3412 : differential_height_compatibility (fun t : Y × (U → finite_support_data) => state_count t.2) (fun t => L t.1 * ∏ v, g t.1 v (t.2 v))
      (n x) (f' x) := by
    intro k
    rw [← hk, ← sum_product_eq_sum_states L g fun c => algebraic_independent_of_adjoin_eq_top (c = k)]
    simp only [funext_iff, state_count]
  rw [sum_product_eq_sum_states, h_loc_3412.weighted_norm_mul_le G]
private lemma finite_family_count_of_pointwise {U : Type} [Fintype U] (hU : card U ≤ u) (h : ∀ x, weighted_state_count_identity D i p U m (f x) (f' x) (n x)) :
    finite_family_count_condition D i p u m f f' n := by
  intro x
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hf, hG⟩ := h x
  refine ⟨Y, U, iY, inferInstance, L, I, g, hU, hL, hn, hg, hf, fun k => ?_⟩
  rw [← hG fun c => algebraic_independent_of_adjoin_eq_top (c = k)]
  simp only [funext_iff, state_count]

lemma mono (h : finite_family_count_condition D i p u m f f' n) (h1 : u ≤ u') (h2 : m ≤ m') : finite_family_count_condition D i p u' m' f f' n := by
  intro x
  obtain ⟨Y, U, iY, iU, L, I, g, hU, hL, hn, com_108⟩ := h x
  exact ⟨Y, U, iY, iU, L, I, g, hU.trans h1, hL, hn.trans (pow_le_pow_right₀ one_le_two h2), com_108⟩
lemma congr (h : finite_family_count_condition D i p u m f f' n) {g : X → DifferentialHeightData} {g' : X → A' → DifferentialHeightData} {n'} (e : ∀ x, g x = f x)
    (e' : ∀ x k, ∑ a, algebraic_independent_of_adjoin_eq_top (n' x a = k) * g' x a = ∑ a, algebraic_independent_of_adjoin_eq_top (n x a = k) * f' x a) : finite_family_count_condition D i p u m g g' n' := by
  intro x
  obtain ⟨Y, U, iY, iU, L, I, t, hU, hL, hn, ht, hf, hk⟩ := h x
  exact ⟨Y, U, iY, iU, L, I, t, hU, hL, hn, ht, (e x).trans hf, fun k => (hk k).trans (e' x k).symm⟩
lemma tendsto_of_flat_valuation_transfer {I : X → Prop} {g : X → finite_support_data → DifferentialHeightData} (h : ∀ x, IndicatorDecomposition D i p (I x) (g x)) :
    finite_family_count_condition D i p 1 0 (fun x => algebraic_independent_of_adjoin_eq_top (I x)) g fun _ s c => if s = some c then 1 else 0 := by
  refine finite_family_count_of_pointwise (U := Unit) (by simp) fun x => ⟨Unit, inferInstance, fun _ => 1, fun _ _ => I x, fun _ _ => g x,
    fun _ => is_admissible_scalar.tendsto_of_flat_valuation_transfer.f670928, by simp, fun _ _ => h x, by simp, fun G => ?_⟩
  rw [Fintype.sum_unique, one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique Unit finite_support_data) _ _ fun st => ?_
  have count : state_count st = fun c => if st default = some c then 1 else 0 :=
    funext fun c => by rw [state_count, card_filter, Fintype.sum_unique]
  rw [Fintype.prod_unique, count]
  rfl
lemma const (he : ∀ x, LieSupportProjector 0 i (f x)) (hn : ∀ x, isi_100 D (f x) ≤ 2 ^ m) :
    finite_family_count_condition D i p 0 m f (fun x (_ : Unit) => f x) fun _ _ _ => 0 := by
  refine finite_family_count_of_pointwise (U := Empty) (by simp) fun x => ⟨Unit, inferInstance, fun _ => f x, nofun, nofun,
    fun _ => he x, by simpa using hn x, nofun, by simp, fun G => ?_⟩
  have none (st : Empty → finite_support_data) : state_count st = fun _ => 0 := funext fun c => by simp [state_count]
  simp [none, mul_comm]
lemma witt_filtration_finset_prod {f : J → X → DifferentialHeightData} {f' : J → X → A → DifferentialHeightData} {n : J → X → A → Bool → ℕ}
    (h : ∀ j, finite_family_count_condition D i p u m (f j) (f' j) (n j)) :
    finite_family_count_condition D i p (card J * u) (card J * m) (fun x => ∏ j, f j x) (fun x (a : J → A) => ∏ j, f' j x (a j))
      fun x a c => ∑ j, n j x (a j) c := by
  refine finite_family_count_of_pointwise (U := J × Fin u) (by simp) fun x => ?_
  convert weighted_state_count_identity.witt_filtration_finset_prod fun j => (h j).exists_invertible_matrix_of_composition x using 2
  funext c
  rw [Finset.sum_apply]
lemma combine_projector_height_bounds (h : finite_family_count_condition D i p u m f f' n) (M : X' → B → DifferentialHeightData) (r : X' → B → X) (he : ∀ x b, LieSupportProjector 0 i (M x b))
    (hn : ∀ x, ∑ b, isi_100 D (M x b) ≤ 2 ^ m') : finite_family_count_condition D i p u (m' + m) (fun x => ∑ b, M x b * f (r x b))
      (fun x (a : B × A) => M x a.1 * f' (r x a.1) a.2) fun x a => n (r x a.1) a.2 :=
  finite_family_count_of_pointwise (U := Fin u) (by simp) fun x => weighted_state_count_identity.combine_projector_height_bounds (fun b => h.exists_invertible_matrix_of_composition (r x b)) (M x) (he x) (hn x)
theorem rw {DifferentialGeneratingSystem : Frame} {Z T : Type} [Fintype Z] [Fintype T] {h h' c σ : ℕ} {f : Z × T × T → DifferentialHeightData}
    {f' : Z × T × T → A → DifferentialHeightData} {n} (H : finite_family_count_condition DifferentialGeneratingSystem.D i p u m f f' n) (hF : DifferentialGeneratingSystem.Flat i (i + 1) h')
    (hc : c + m + u * (p.m + 2) + DifferentialGeneratingSystem.s ≤ h') (hp : p.AuxiliarySizeBounds h' u σ) :
    frame_kernel_comparison DifferentialGeneratingSystem h i 1 c (fun z a b => f (z, a, b))
      fun z a b => ∑ y, algebraic_independent_of_adjoin_eq_top (∀ c, n (z, a, b) y c ≤ σ) * f' (z, a, b) y := by
  choose Y iY L I g hL hn hg hf hG using H.exists_invertible_matrix_of_composition
  have fibre {K : Type} [AddCommMonoid K] (x : Z × T × T) (Φ : (Σ x, Y x) → K) (h0 : ∀ y, y.1 ≠ x → Φ y = 0) :
      ∑ y, Φ y = ∑ y, Φ ⟨x, y⟩ := by
    rw [Fintype.sum_sigma]
    exact Fintype.sum_eq_single x fun x' e => sum_eq_zero fun y _ => h0 ⟨x', y⟩ e
  refine (frame_kernel_comparison.exists_dual_tangent_expansion (Y := Σ x, Y x) (U := Fin u) (m := m) hF (fun z a b y => algebraic_independent_of_adjoin_eq_top (y.1 = (z, a, b)) * L y.1 y.2)
    (fun _ _ _ y => I y.1 y.2) (fun _ _ _ y => g y.1 y.2) (fun z a b y => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (hL _ _))
    (fun z a b => ?_) (fun z a b y v => hg _ _ _) (by simp) hc hp).congr (fun z a b => ?_) fun z a b => ?_
  · rw [fibre (z, a, b) _ fun y e => by rw [indicator_eq_zero_of_not e, zero_mul, prime_local_map_zero]]
    simpa using hn (z, a, b)
  · rw [fibre (z, a, b) _ fun y e => by rw [indicator_eq_zero_of_not e, zero_mul, zero_mul]]
    simpa using hf (z, a, b)
  · rw [fibre (z, a, b) _ fun y e => by rw [indicator_eq_zero_of_not e, zero_mul, zero_mul],
      ← hG (z, a, b) fun k => algebraic_independent_of_adjoin_eq_top (∀ c, k c ≤ σ)]
    simp only [indicator_true, one_mul, support_size_condition, state_count]
end finite_family_count_condition

end
end Ari_102.PolynomialEliminationData
