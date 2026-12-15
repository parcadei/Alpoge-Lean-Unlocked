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

private lemma fiber_count_condition_eq {U : Type} [Fintype U] (st : U → finite_support_data) (k : Bool → ℕ) :
    (algebraic_independent_of_adjoin_eq_top (state_count st = k) : DifferentialHeightData) = algebraic_independent_of_adjoin_eq_top (∀ c, #{v | st v = some c} = k c) :=
  indicator_congr funext_iff

private lemma sum_sigma_indicator_eq_fiber_sum {K Q : Type} [CommRing K] [Fintype Q] {Y : Q → Type} [∀ q, Fintype (Y q)] (q : Q)
    (F : ∀ q, Y q → K) : ∑ y : (Σ q, Y q), algebraic_independent_of_adjoin_eq_top (y.1 = q) * F y.1 y.2 = ∑ y, F q y := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single q]
  · simp
  · intro q' _ hq; simp [indicator_eq_zero_of_not hq]
  · simp

private lemma indicator_mul_norm (P : Prop) (w : DifferentialHeightData) : isi_100 D (algebraic_independent_of_adjoin_eq_top P * w) = algebraic_independent_of_adjoin_eq_top P * isi_100 D w := by
  by_cases hP : P <;> simp [indicator_eq_one_of_true, indicator_eq_zero_of_not, hP]

private lemma exists_invertible_matrix_of_composition (h : finite_family_count_condition D i p u m f f' n) (x : X) : weighted_state_count_identity D i p (Fin u) m (f x) (f' x) (n x) := by
  obtain ⟨Y, U, _, _, L, I, g, hU, h1, h2, h3, h4, h5⟩ := h x
  refine weighted_state_count_identity.fin ⟨Y, inferInstance, L, I, g, h1, h2, h3, h4, fun G => ?_⟩ hU
  have hT : differential_height_compatibility (fun t : Y × (U → finite_support_data) => state_count t.2) (fun t => L t.1 * ∏ v, g t.1 v (t.2 v)) (n x) (f' x) := by
    intro k
    have e := sum_product_eq_sum_states L g fun h => algebraic_independent_of_adjoin_eq_top (h = k)
    beta_reduce at e
    rw [← h5 k, ← e]
    simp only [fiber_count_condition_eq]
  rw [sum_product_eq_sum_states, hT.weighted_norm_mul_le]
private lemma finite_family_count_of_pointwise {U : Type} [Fintype U] (hU : card U ≤ u) (h : ∀ x, weighted_state_count_identity D i p U m (f x) (f' x) (n x)) :
    finite_family_count_condition D i p u m f f' n := by
  intro x
  obtain ⟨Y, _, L, I, g, h1, h2, h3, h4, h5⟩ := h x
  refine ⟨Y, U, inferInstance, inferInstance, L, I, g, hU, h1, h2, h3, h4, fun k => ?_⟩
  simpa only [fiber_count_condition_eq] using h5 fun h => algebraic_independent_of_adjoin_eq_top (h = k)

lemma mono (h : finite_family_count_condition D i p u m f f' n) (h1 : u ≤ u') (h2 : m ≤ m') : finite_family_count_condition D i p u' m' f f' n := by
  intro x
  obtain ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, he, hk⟩ := h x
  exact ⟨Y, U, _, _, L, I, g, hU.trans h1, hL, hn.trans (pow_le_pow_right₀ one_le_two h2), hg, he, hk⟩
lemma congr (h : finite_family_count_condition D i p u m f f' n) {g : X → DifferentialHeightData} {g' : X → A' → DifferentialHeightData} {n'} (e : ∀ x, g x = f x)
    (e' : ∀ x k, ∑ a, algebraic_independent_of_adjoin_eq_top (n' x a = k) * g' x a = ∑ a, algebraic_independent_of_adjoin_eq_top (n x a = k) * f' x a) : finite_family_count_condition D i p u m g g' n' := by
  intro x
  obtain ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, he, hk⟩ := h x
  exact ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, (e x).trans he, fun k => (hk k).trans (e' x k).symm⟩
lemma tendsto_of_flat_valuation_transfer {I : X → Prop} {g : X → finite_support_data → DifferentialHeightData} (h : ∀ x, IndicatorDecomposition D i p (I x) (g x)) :
    finite_family_count_condition D i p 1 0 (fun x => algebraic_independent_of_adjoin_eq_top (I x)) g fun _ s c => if s = some c then 1 else 0 := by
  refine finite_family_count_of_pointwise (U := Unit) (by simp) fun x => ⟨Unit, inferInstance, fun _ => 1, fun _ _ => I x, fun _ _ => g x,
    fun _ => by simpa using LieSupportProjector.power_series_condition_map (lo := 0) (hi := i) 1, by simp, fun _ _ => h x, by simp, fun G => ?_⟩
  rw [Fintype.sum_unique, one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique Unit finite_support_data) _ _ fun st => ?_
  simp only [Fintype.prod_unique, Equiv.funUnique_apply]
  congr 2
  funext c
  simp only [state_count, Finset.univ_unique, PUnit.default_eq_unit, Finset.filter_singleton]
  split_ifs <;> rfl
lemma const (he : ∀ x, LieSupportProjector 0 i (f x)) (hn : ∀ x, isi_100 D (f x) ≤ 2 ^ m) :
    finite_family_count_condition D i p 0 m f (fun x (_ : Unit) => f x) fun _ _ _ => 0 := by
  refine finite_family_count_of_pointwise (U := Empty) (by simp) fun x => ⟨Unit, inferInstance, fun _ => f x, fun _ v => v.elim,
    fun _ v => v.elim, fun _ => he x, by simpa using hn x, fun _ v => v.elim, by simp, fun G => ?_⟩
  have e : ∀ st : Empty → finite_support_data, state_count st = fun _ => 0 := fun st => funext fun c => by simp [state_count]
  simp [e, mul_comm]
lemma witt_filtration_finset_prod {f : J → X → DifferentialHeightData} {f' : J → X → A → DifferentialHeightData} {n : J → X → A → Bool → ℕ}
    (h : ∀ j, finite_family_count_condition D i p u m (f j) (f' j) (n j)) :
    finite_family_count_condition D i p (card J * u) (card J * m) (fun x => ∏ j, f j x) (fun x (a : J → A) => ∏ j, f' j x (a j))
      fun x a c => ∑ j, n j x (a j) c := by
  have e : (fun x (a : J → A) (c : Bool) => ∑ j, n j x (a j) c) = fun x a => ∑ j, n j x (a j) := by
    funext x a c; simp [Finset.sum_apply]
  rw [e]
  exact finite_family_count_of_pointwise (U := J × Fin u) (by simp) fun x => weighted_state_count_identity.witt_filtration_finset_prod fun j => exists_invertible_matrix_of_composition (h j) x
lemma combine_projector_height_bounds (h : finite_family_count_condition D i p u m f f' n) (M : X' → B → DifferentialHeightData) (r : X' → B → X) (he : ∀ x b, LieSupportProjector 0 i (M x b))
    (hn : ∀ x, ∑ b, isi_100 D (M x b) ≤ 2 ^ m') : finite_family_count_condition D i p u (m' + m) (fun x => ∑ b, M x b * f (r x b))
      (fun x (a : B × A) => M x a.1 * f' (r x a.1) a.2) fun x a => n (r x a.1) a.2 :=
  finite_family_count_of_pointwise (U := Fin u) (by simp) fun x => weighted_state_count_identity.combine_projector_height_bounds (fun b => exists_invertible_matrix_of_composition h (r x b)) (M x) (he x) (hn x)
theorem rw {DifferentialGeneratingSystem : Frame} {Z T : Type} [Fintype Z] [Fintype T] {h h' c σ : ℕ} {f : Z × T × T → DifferentialHeightData}
    {f' : Z × T × T → A → DifferentialHeightData} {n} (H : finite_family_count_condition DifferentialGeneratingSystem.D i p u m f f' n) (hF : DifferentialGeneratingSystem.Flat i (i + 1) h')
    (hc : c + m + u * (p.m + 2) + DifferentialGeneratingSystem.s ≤ h') (hp : p.AuxiliarySizeBounds h' u σ) :
    frame_kernel_comparison DifferentialGeneratingSystem h i 1 c (fun z a b => f (z, a, b))
      fun z a b => ∑ y, algebraic_independent_of_adjoin_eq_top (∀ c, n (z, a, b) y c ≤ σ) * f' (z, a, b) y := by
  have hN := fun q => exists_invertible_matrix_of_composition H q
  unfold weighted_state_count_identity at hN
  choose Y iY L I g hL hn hg he hG using hN
  refine (frame_kernel_comparison.exists_dual_tangent_expansion (Y := Σ q, Y q) (U := Fin u) hF (fun z a b y => algebraic_independent_of_adjoin_eq_top (y.1 = (z, a, b)) * L y.1 y.2)
    (fun _ _ _ y => I y.1 y.2) (fun _ _ _ y => g y.1 y.2) (fun z a b y => ?_) (fun z a b => ?_)
    (fun _ _ _ y v => hg y.1 y.2 v) (by simp) hc hp).congr (fun z a b => ?_) fun z a b => ?_
  · by_cases hy : y.1 = (z, a, b)
    · simpa [indicator_eq_one_of_true hy] using hL y.1 y.2
    · simpa [indicator_eq_zero_of_not hy] using (LieSupportProjector.exists_bounded_local_ideal_expansion : LieSupportProjector 0 i 0)
  · simp only [indicator_mul_norm]
    exact (sum_sigma_indicator_eq_fiber_sum (z, a, b) fun q y => isi_100 DifferentialGeneratingSystem.D (L q y)).trans_le (hn _)
  · simp only [mul_assoc]
    exact (he _).trans (sum_sigma_indicator_eq_fiber_sum (z, a, b) fun q y => L q y * ∏ v, algebraic_independent_of_adjoin_eq_top (I q y v)).symm
  · have h1 := hG (z, a, b) fun k => algebraic_independent_of_adjoin_eq_top (∀ c, k c ≤ σ)
    have h2 := sum_sigma_indicator_eq_fiber_sum (z, a, b) fun q y => L q y * ∑ st : Fin u → finite_support_data, algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * ∏ v, g q y v (st v)
    simp only [mul_assoc]
    exact h1.symm.trans h2.symm
end finite_family_count_condition

end
end Ari_102.PolynomialEliminationData
