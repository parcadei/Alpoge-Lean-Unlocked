module

public import P.FgAdjoinAndIsTranscendenceBasis_M02841
import P.IteratedKernelAction_M94825
import P.IndicatorEqOneIff_M41147

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open Fintype (card)
noncomputable section
open W (F)

def Frame.ρ (DifferentialGeneratingSystem : Frame) (h i : ℕ) : ℝ := 2 * (2 * (DifferentialGeneratingSystem.D * h) + 1) ^ i

section
variable {Z T normalization_eq tower_specialization_condition : Type} [Fintype Z] [Fintype T]
structure BoundedCoefficientFamily (D i c : ℕ) (n : ℝ) (L : normalization_eq → tower_specialization_condition → Z → T → T → DifferentialHeightData) : Prop where
  f670928 : ∀ xl real_coordinates z tendsto_coeff_sum_smul tr, LieSupportProjector 0 i (L xl real_coordinates z tendsto_coeff_sum_smul tr)
  norm : ∀ xl real_coordinates, ∑ z, ∑ tendsto_coeff_sum_smul, ∑ tr, isi_100 D (L xl real_coordinates z tendsto_coeff_sum_smul tr) ≤ 2 ^ c
  left : weighted_order_ideal n fun (p : normalization_eq × T) (q : tower_specialization_condition × Z × T) => L p.1 q.1 q.2.1 p.2 q.2.2
  right : weighted_order_ideal n fun (p : normalization_eq × Z × T) (q : tower_specialization_condition × T) => L p.1 q.1 p.2.1 p.2.2 q.2
def combined_differential_height (L : normalization_eq → tower_specialization_condition → Z → T → T → DifferentialHeightData) (Φ : Z → T → T → DifferentialHeightData) (xl : normalization_eq) (real_coordinates : tower_specialization_condition) : DifferentialHeightData :=
  ∑ z, ∑ tendsto_coeff_sum_smul, ∑ tr, L xl real_coordinates z tendsto_coeff_sum_smul tr * Φ z tendsto_coeff_sum_smul tr
end

def SquareCornerBounds {normalization_eq tower_specialization_condition : Type} [Fintype tower_specialization_condition] (s h k : ℕ) (r : ℝ) (A B : normalization_eq → tower_specialization_condition → ℚ) : Prop :=
  ∃ auxiliary_matrix_minor : Matrix normalization_eq tower_specialization_condition ℚ, (auxiliary_matrix_minor.rank : ℝ) ≤ r ∧ (∀ x y, |auxiliary_matrix_minor x y| ≤ k * 2 ^ (h + 1)) ∧
    ∀ x y, congruent_at_prime (2 * k / 2 ^ s) (A x y) (B x y + auxiliary_matrix_minor x y)

namespace SquareCornerBounds
variable {normalization_eq tower_specialization_condition : Type} [Fintype tower_specialization_condition] {s h k k' : ℕ} {r r' : ℝ} {A B C : normalization_eq → tower_specialization_condition → ℚ}
lemma mono (H : SquareCornerBounds s h k r A B) (e : r ≤ r') : SquareCornerBounds s h k r' A B := by
  obtain ⟨auxiliary_matrix_minor, h1, h2, h3⟩ := H
  exact ⟨auxiliary_matrix_minor, h1.trans e, h2, h3⟩
lemma square_corner_bounds_of_pairwise (hr : 0 ≤ r) (H : ∀ x y, congruent_at_prime (2 * k / 2 ^ s) (A x y) (B x y)) : SquareCornerBounds s h k r A B :=
    by
  exact ⟨0, by simpa using hr, fun _ _ => by rw [Matrix.zero_apply, abs_zero]; positivity,
    fun x y => by simpa using H x y⟩
lemma ideal_morphism_transport (hr : 0 ≤ r) (H : ∀ x y, A x y = B x y) : SquareCornerBounds s h k r A B := by
  exact square_corner_bounds_of_pairwise hr fun x y => by rw [H]; exact congruent_at_prime.exists_root_reflection_matrix (by positivity) _
lemma congr {A' B' : normalization_eq → tower_specialization_condition → ℚ} (H : SquareCornerBounds s h k r A B) (e : ∀ x y, A' x y = A x y) (e' : ∀ x y, B'
    x y = B x y) :
    SquareCornerBounds s h k r A' B' := by
  obtain ⟨auxiliary_matrix_minor, h1, h2, h3⟩ := H
  exact ⟨auxiliary_matrix_minor, h1, h2, fun x y => by rw [e, e']; exact h3 x y⟩
lemma trans (H : SquareCornerBounds s h k r A B) (H' : SquareCornerBounds s h k' r' B C) : SquareCornerBounds s h (k + k') (r + r') A C := by
  obtain ⟨D1, r1, evr_100, c1⟩ := H
  obtain ⟨D2, r2, blm_100, c2⟩ := H'
  refine ⟨D1 + D2, ?_, fun x y => ?_, fun x y => ?_⟩
  · exact (Nat.cast_le.2 (rank_add_le_1 D1 D2)).trans (by push_cast; exact add_le_add r1 r2)
  · rw [Matrix.add_apply]
    refine (abs_add_le _ _).trans ?_
    have := evr_100 x y
    have := blm_100 x y
    push_cast
    linarith
  · convert (c1 x y).trans ((c2 x y).leading_term_add_of_vanish (D1 x y)) using 1
    all_goals first | (rw [Matrix.add_apply]; ring) | (push_cast; ring)
end SquareCornerBounds

lemma Frame.rho_monotone_right (DifferentialGeneratingSystem : Frame) (h : ℕ) {i j : ℕ} (e : i ≤ j) : DifferentialGeneratingSystem.ρ h i ≤ DifferentialGeneratingSystem.ρ h j := by
  unfold Frame.ρ
  gcongr
  exact le_add_of_nonneg_left (by positivity)

section
variable {Z T normalization_eq tower_specialization_condition : Type} [Fintype Z] [Fintype T] {D i i' c c' m : ℕ} {n : ℝ} {L : normalization_eq → tower_specialization_condition → Z → T
    → T → DifferentialHeightData}
  {Φ : Z → T → T → DifferentialHeightData}
lemma BoundedCoefficientFamily.mono (H : BoundedCoefficientFamily D i c n L) (e : i ≤ i') (e' : c ≤ c') : BoundedCoefficientFamily D i' c' n L := by
  exact ⟨fun _ _ _ _ _ => (H.f670928 _ _ _ _ _).mono le_rfl e,
    fun xl real_coordinates => (H.norm xl real_coordinates).trans (pow_le_pow_right₀ one_le_two e'), H.left, H.right⟩
lemma BoundedCoefficientFamily.nonneg_of_invariant_approximation (H : BoundedCoefficientFamily D i c n L) : 0 ≤ n := by
  exact H.left.nonneg_of_invariant_approximation
private lemma BoundedCoefficientFamily.height_bound_nonneg (H : BoundedCoefficientFamily D i c n L) (DifferentialGeneratingSystem : Frame) (h j k : ℕ) :
    0 ≤ k * DifferentialGeneratingSystem.ρ h j * n * card T / 2 ^ DifferentialGeneratingSystem.Δ := by
  have := H.nonneg_of_invariant_approximation
  unfold Frame.ρ
  positivity
lemma BoundedCoefficientFamily.lie_support_projector_of_coordinates (H : BoundedCoefficientFamily D i c n L) (e : i ≤ i') (he : ∀ z a b, LieSupportProjector 0 i' (Φ z a b)) (xl real_coordinates) :
    LieSupportProjector 0 i' (combined_differential_height L Φ xl real_coordinates) := by
  unfold combined_differential_height
  exact LieSupportProjector.pol_100 fun z _ => LieSupportProjector.pol_100 fun a _ => LieSupportProjector.pol_100 fun b _ => ((H.f670928 _ _ _ _ _).mono le_rfl e).mul
      (he z a b)
lemma BoundedCoefficientFamily.combined_differential_height_bound (H : BoundedCoefficientFamily D i c n L) (hn : ∀ z a b, isi_100 D (Φ z a b) ≤ 2 ^ m) (xl real_coordinates) :
    isi_100 D (combined_differential_height L Φ xl real_coordinates) ≤ 2 ^ (c + m) := by
  unfold combined_differential_height
  refine ((differential_height_data_sum_le _ _).trans (sum_le_sum fun z _ => (differential_height_data_sum_le _ _).trans
    (sum_le_sum fun a _ => differential_height_data_sum_le _ _))).trans ?_
  have := double_product_sum_le_pow_add (D := D) (L := fun a : Z × T × T => L xl real_coordinates a.1 a.2.1 a.2.2)
    (M := fun a (_ : Unit) => Φ a.1 a.2.1 a.2.2)
    (by simpa only [Fintype.sum_prod_type] using H.norm xl real_coordinates) fun a => by simpa using hn _ _ _
  simpa [Fintype.sum_prod_type] using this
private lemma sum_linear_weights {Y : Type} [Fintype Y] (M G : Z → T → T → Y → DifferentialHeightData) (xl real_coordinates) :
    combined_differential_height L (fun z a b => ∑ y, M z a b y * G z a b y) xl real_coordinates = ∑ q : (Z × T × T) × Y,
      L xl real_coordinates q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2 * G q.1.1 q.1.2.1 q.1.2.2 q.2 :=
          by
  simp only [combined_differential_height, Fintype.sum_prod_type, mul_sum, mul_assoc]
private lemma BoundedCoefficientFamily.integral_local_product_estimate {Y : Type} [Fintype Y] (H : BoundedCoefficientFamily D i c n L) {M : Z → T → T → Y → DifferentialHeightData}
    (hn : ∀ z a b, ∑ y, isi_100 D (M z a b y) ≤ 2 ^ m) (xl real_coordinates) : ∑ q : (Z × T × T) × Y,
      isi_100 D (L xl real_coordinates q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2) ≤ 2 ^ (c + m) := by
  rw [Fintype.sum_prod_type]
  exact double_product_sum_le_pow_add (L := fun a : Z × T × T => L xl real_coordinates a.1 a.2.1 a.2.2)
    (M := fun a y => M a.1 a.2.1 a.2.2 y) (by simpa only [Fintype.sum_prod_type] using H.norm xl real_coordinates)
    fun a => hn _ _ _
private lemma BoundedCoefficientFamily.weighted_order_ideal_contract_left {n' : ℝ} (H : BoundedCoefficientFamily D i c n L) (hl : weighted_order_ideal n' fun a (q : Z × T) => Φ q.1 a q.2)
    :
    weighted_order_ideal (n * n') (combined_differential_height L Φ) := by
  refine ((H.left.mul (hl.comp Prod.snd Prod.snd)).pol_100).congr fun x y => ?_
  simp only [combined_differential_height, Fintype.sum_prod_type]
  exact sum_comm
private lemma BoundedCoefficientFamily.weighted_order_ideal_contract_right {n' : ℝ} (H : BoundedCoefficientFamily D i c n L) (hr : weighted_order_ideal n' fun (q : Z × T) b => Φ q.1 q.2
    b) :
    weighted_order_ideal (n * n') (combined_differential_height L Φ) := by
  refine ((H.right.mul (hr.comp Prod.snd Prod.snd)).pol_100).congr fun x y => ?_
  simp only [combined_differential_height, Fintype.sum_prod_type]
private lemma BoundedCoefficientFamily.auxiliary_form_bound [Fintype normalization_eq] [Fintype tower_specialization_condition] {H : ℕ → ℕ} {h : ℕ} {n' : ℝ} (hL : BoundedCoefficientFamily D i c n L) (hD
    : 0 < D)
    (hi : 1 ≤ i) (he : ∀ z a b, LieSupportProjector 0 i (Φ z a b)) (hn : ∀ z a b, isi_100 D (Φ z a b) ≤ 2 ^ m) (hc : c +
        m ≤ h)
    (hw : weighted_order_ideal n' (combined_differential_height L Φ)) :
    ((Matrix.of fun x y => local_derivation_defect_le H i (combined_differential_height L Φ x y)).rank : ℝ) ≤ (2 * (D * h) + 1) ^ i * n' ∧
      ∀ x y, |local_derivation_defect_le H i (combined_differential_height L Φ x y)| ≤ 2 ^ h := by
  have f670928 := fun x y => hL.lie_support_projector_of_coordinates le_rfl he x y
  have nb : ∀ x y, isi_100 D (combined_differential_height L Φ x y) ≤ 2 ^ h := fun x y =>
    (hL.combined_differential_height_bound hn x y).trans (pow_le_pow_right₀ one_le_two hc)
  refine ⟨?_, fun x y => by exact_mod_cast (abs_derivation_defect_le hi (f670928 x y)).trans (nb x y)⟩
  have := rank_polynomial_matrix_le (determinant_equation_bound H i) _ hw f670928 fun x y e he => exponential_scale_bound hD (nb x y) he
  push_cast at this
  exact this
end

section
variable {Z Z' T T' A normalization_eq tower_specialization_condition : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T'] [Fintype A] {D
    i c m : ℕ}
  {n : ℝ} {L : normalization_eq → tower_specialization_condition → Z' → T' × T → T' × T → DifferentialHeightData} {M : Z' → T' → T' → A → DifferentialHeightData}
private def differential_height_entry (L : normalization_eq → tower_specialization_condition → Z' → T' × T → T' × T → DifferentialHeightData) (M : Z' → T' → T' → A → DifferentialHeightData)
    (r : Z' → T' → T' → A → Z) (xl : normalization_eq) (real_coordinates : tower_specialization_condition) (z : Z) (a b : T) : DifferentialHeightData :=
  fiber_height_data (fun q : (Z' × T' × T') × A => L xl real_coordinates q.1.1 (q.1.2.1, a) (q.1.2.2, b) * M q.1.1 q.1.2.1
      q.1.2.2 q.2)
    (fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) z

private lemma combined_differential_height_reindex (r : Z' → T' → T' → A → Z) (Φ : Z → T → T → DifferentialHeightData) (xl real_coordinates) :
    combined_differential_height L (fun z a b => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2) xl real_coordinates = combined_differential_height (differential_height_entry L M
        r) Φ xl real_coordinates := by
  refine (sum_linear_weights (L := L) (fun z a b y => M z a.1 b.1 y) (fun z a b y => Φ (r z a.1 b.1 y) a.2
      b.2)
    xl real_coordinates).trans ?_
  rw [sum_product_rearrange]
  conv_rhs => rw [combined_differential_height, sum_triple_rotate]
  simp only [differential_height_entry, weighted_sum_pushforward]

private lemma BoundedCoefficientFamily.combine_projector_height_bounds (H : BoundedCoefficientFamily D i c n L) (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, LieSupportProjector 0 i (M z a
    b y))
    (hn : ∀ z a b, ∑ y, isi_100 D (M z a b y) ≤ 2 ^ m) : BoundedCoefficientFamily D i (c + m) (card T' * n) (differential_height_entry L M r) :=
        by
  refine ⟨fun xl real_coordinates z a b => fiber_sum_support_projector (fun q => (H.f670928 _ _ _ _ _).mul (he _ _ _ _)) _ _, fun xl real_coordinates =>
      ?_, ?_, ?_⟩
  · unfold differential_height_entry
    rw [sum_triple_rotate]
    refine (sum_le_sum fun a _ => sum_le_sum fun b _ => fiber_sum_local_test_le _ _).trans ?_
    have := H.integral_local_product_estimate (M := fun z a b y => M z a.1 b.1 y) (fun z a b => hn z a.1 b.1) xl real_coordinates
    rw [sum_product_rearrange] at this
    exact this
  · refine (weighted_order_ideal.valuation_monomial_lt_comparison fun t : T' => ((H.left.comp (fun x : normalization_eq × T => (x.1, (t, x.2)))
      fun y : (tower_specialization_condition × Z × T) × (Z' × T' × A) => (y.1.1, y.2.1, (y.2.2.1, y.1.2.2))).weighted_homogeneous_pair_rule
      fun y => M y.2.1 t y.2.2.1 y.2.2.2 * algebraic_independent_of_adjoin_eq_top (y.1.2.1 = r y.2.1 t y.2.2.1
          y.2.2.2)).weighted_order_ideal_sum).congr
      fun x y => ?_
    simp only [differential_height_entry, fiber_height_data, Fintype.sum_prod_type]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  · refine (weighted_order_ideal.valuation_monomial_lt_comparison fun t : T' => ((H.right.swap.comp (fun y : tower_specialization_condition × T => (y.1, (t, y.2)))
      fun x : (normalization_eq × Z × T) × (Z' × T' × A) => (x.1.1, x.2.1, (x.2.2.1, x.1.2.2))).weighted_homogeneous_pair_rule
      fun x => M x.2.1 x.2.2.1 t x.2.2.2 * algebraic_independent_of_adjoin_eq_top (x.1.2.1 = r x.2.1 x.2.2.1 t
          x.2.2.2)).weighted_order_ideal_sum.swap).congr
      fun x y => ?_
    simp only [differential_height_entry, fiber_height_data, Fintype.sum_prod_type]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end

def frame_kernel_comparison (DifferentialGeneratingSystem : Frame) (h i k c : ℕ) {Z T : Type} [Fintype Z] [Fintype T] (Φ Φ' : Z → T → T → DifferentialHeightData) :
    Prop :=
  ∀ (normalization_eq tower_specialization_condition : Type) [Fintype normalization_eq] [Fintype tower_specialization_condition] (n : ℝ) (L : normalization_eq → tower_specialization_condition → Z → T → T → DifferentialHeightData), BoundedCoefficientFamily DifferentialGeneratingSystem.D i c n L
      →
    SquareCornerBounds DifferentialGeneratingSystem.s h k (k * DifferentialGeneratingSystem.ρ h (i + k) * n * card T / 2 ^ DifferentialGeneratingSystem.Δ)
      (fun xl real_coordinates => local_derivation_defect_le DifferentialGeneratingSystem.H i (combined_differential_height L Φ xl real_coordinates)) fun xl real_coordinates => local_derivation_defect_le DifferentialGeneratingSystem.H (i + k) (combined_differential_height L Φ' xl real_coordinates)

namespace frame_kernel_comparison
variable {DifferentialGeneratingSystem : Frame} {h i k k' c c' : ℕ} {Z Z' T T' : Type} [Fintype Z] [Fintype Z'] [Fintype T]
    [Fintype T']
  {Φ Φ' h_arg_899 : Z → T → T → DifferentialHeightData}
lemma exists_root_reflection_matrix (Φ : Z → T → T → DifferentialHeightData) : frame_kernel_comparison DifferentialGeneratingSystem h i 0 c Φ Φ := by
  intro _ _ _ _ _ _ _
  exact SquareCornerBounds.ideal_morphism_transport (by simp) fun _ _ => rfl
lemma mono (H : frame_kernel_comparison DifferentialGeneratingSystem h i k c Φ Φ') (e : c' ≤ c) : frame_kernel_comparison DifferentialGeneratingSystem h i k c' Φ Φ' := by
  intro _ _ _ _ n L hL
  exact H _ _ n L (hL.mono le_rfl e)
lemma congr {Ψ h_loc_7724} (H : frame_kernel_comparison DifferentialGeneratingSystem h i k c Φ Φ') (e : ∀ z a b, Ψ z a b = Φ z a b) (e' : ∀ z a b, h_loc_7724 z a b
    = Φ' z a b) :
    frame_kernel_comparison DifferentialGeneratingSystem h i k c Ψ h_loc_7724 := by
  rwa [funext₃ e, funext₃ e']
lemma trans (H : frame_kernel_comparison DifferentialGeneratingSystem h i k c Φ Φ') (H' : frame_kernel_comparison DifferentialGeneratingSystem h (i + k) k' c Φ' h_arg_899) : frame_kernel_comparison DifferentialGeneratingSystem h i (k + k') c Φ h_arg_899
    := by
  intro normalization_eq tower_specialization_condition _ _ n L hL
  have h1 := H normalization_eq tower_specialization_condition n L hL
  have h2 := H' normalization_eq tower_specialization_condition n L (hL.mono (Nat.le_add_right _ _) le_rfl)
  rw [← add_assoc]
  refine (h1.trans h2).mono ?_
  have := hL.nonneg_of_invariant_approximation
  have := DifferentialGeneratingSystem.rho_monotone_right h (Nat.le_add_right (i + k) k')
  rw [Nat.cast_add, add_mul, add_mul, add_mul, add_div]
  gcongr
lemma prime_measure_scale_estimate {h'} (hF : DifferentialGeneratingSystem.Flat i (i + k) h') (he : ∀ z a b, LieSupportProjector 0 i (Φ z a b)) : frame_kernel_comparison DifferentialGeneratingSystem h i k c Φ Φ :=
    by
  intro _ _ _ _ n L hL
  exact SquareCornerBounds.ideal_morphism_transport (hL.height_bound_nonneg DifferentialGeneratingSystem h _ k) fun x y => (derivation_defect_add_stable hF (hL.lie_support_projector_of_coordinates le_rfl he x
      y)).symm
lemma flat_step_of_bounded_projectors {m h'} (hF : DifferentialGeneratingSystem.Flat i (i + 1) h') (hE : ∀ z a b, height_data_comparison i (Φ' z a b) (Φ z a b))
    (he : ∀ z a b, LieSupportProjector 0 (i + 1) (Φ' z a b)) (hn : ∀ z a b, isi_100 DifferentialGeneratingSystem.D (Φ' z a b) ≤ 2 ^ m) (hc : c + m
        + DifferentialGeneratingSystem.s ≤ h') :
    frame_kernel_comparison DifferentialGeneratingSystem h i 1 c Φ Φ' := by
  intro _ _ _ _ n L hL
  refine SquareCornerBounds.square_corner_bounds_of_pairwise (hL.height_bound_nonneg DifferentialGeneratingSystem h _ 1) fun x y => ?_
  have e : height_data_comparison i (combined_differential_height L Φ' x y) (combined_differential_height L Φ x y) := by
    unfold combined_differential_height
    exact height_data_comparison.pol_100 fun z _ => height_data_comparison.pol_100 fun a _ => height_data_comparison.pol_100 fun b _ => (height_data_comparison.exists_root_reflection_matrix _).mul (hE z a b)
  have := e.local_derivation_defect_le (H := DifferentialGeneratingSystem.H) 1
  rw [one_mul, one_mul] at this
  rw [← this]
  refine (trunc (s := DifferentialGeneratingSystem.s) (hL.lie_support_projector_of_coordinates (Nat.le_succ i) he x y) (hL.combined_differential_height_bound hn x y) ?_).mono ?_
  · rw [hF.2.2 i le_rfl (Nat.lt_succ_self i)]; omega
  · rw [div_le_div_iff_of_pos_right (by positivity)]
    norm_num
lemma exists_dual_tangent_expansion {Y U : Type} [Fintype Y] [Fintype U] {m u σ h' : ℕ} {p : MonomialParameters} (hF : DifferentialGeneratingSystem.Flat i (i + 1)
    h')
    (L : Z → T → T → Y → DifferentialHeightData) (I : Z → T → T → Y → U → Prop) (g : Z → T → T → Y → U → finite_support_data → DifferentialHeightData)
    (hL : ∀ z a b y, LieSupportProjector 0 i (L z a b y)) (hn : ∀ z a b, ∑ y, isi_100 DifferentialGeneratingSystem.D (L z a b y) ≤ 2 ^ m)
    (hg : ∀ z a b y u, IndicatorDecomposition DifferentialGeneratingSystem.D i p (I z a b y u) (g z a b y u)) (hU : card U ≤ u)
    (hc : c + m + u * (p.m + 2) + DifferentialGeneratingSystem.s ≤ h') (hp : p.AuxiliarySizeBounds h' u σ) :
    frame_kernel_comparison DifferentialGeneratingSystem h i 1 c (fun z a b => ∑ y, L z a b y * ∏ u, algebraic_independent_of_adjoin_eq_top (I z a b y u))
      fun z a b => ∑ y, L z a b y * ∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * ∏ u, g z a b y u (st u) := by
  intro _ _ _ _ n CompatibleTorsionAction hC
  obtain ⟨tez_100, twm_100, analytic_tensor_entry⟩ := hF.weight_sequence_bounds le_rfl (Nat.lt_succ_self i)
  refine SquareCornerBounds.square_corner_bounds_of_pairwise (hC.height_bound_nonneg DifferentialGeneratingSystem h _ 1) fun x y => ?_
  rw [sum_linear_weights, sum_linear_weights]
  exact (height_interval_estimate (fun q : (Z × T × T) × Y => CompatibleTorsionAction x y q.1.1 q.1.2.1 q.1.2.2 * L q.1.1 q.1.2.1 q.1.2.2
      q.2)
    (fun q => I q.1.1 q.1.2.1 q.1.2.2 q.2) (fun q => g q.1.1 q.1.2.1 q.1.2.2 q.2) tez_100 twm_100 analytic_tensor_entry
    (fun q => (hC.f670928 _ _ _ _ _).mul (hL _ _ _ _)) (hC.integral_local_product_estimate hn x y) (fun q => hg _ _ _ _) hU
        (by omega) hp).mono
    (by simp)
lemma drop {m : ℕ} {BoundedTranscendenceData DualDerivationBasis : Z → T → T → DifferentialHeightData} (hF : DifferentialGeneratingSystem.Flat i (i + 1) h)
    (e : ∀ z a b, Φ z a b = Φ' z a b + BoundedTranscendenceData z a b + DualDerivationBasis z a b)
    (he : ∀ z a b, LieSupportProjector 0 i (Φ' z a b) ∧ LieSupportProjector 0 i (BoundedTranscendenceData z a b) ∧ LieSupportProjector 0 i (DualDerivationBasis z a b))
    (hn : ∀ z a b, isi_100 DifferentialGeneratingSystem.D (BoundedTranscendenceData z a b) ≤ 2 ^ m ∧ isi_100 DifferentialGeneratingSystem.D (DualDerivationBasis z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hl : weighted_order_ideal (card T / 2 ^ DifferentialGeneratingSystem.Δ) fun a (q : Z × T) => BoundedTranscendenceData q.1 a q.2)
    (hr : weighted_order_ideal (card T / 2 ^ DifferentialGeneratingSystem.Δ) fun (q : Z × T) b => DualDerivationBasis q.1 q.2 b) : frame_kernel_comparison DifferentialGeneratingSystem h i 1 c Φ Φ' := by
  intro _ _ _ _ n L hL
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := hL.auxiliary_form_bound DifferentialGeneratingSystem.chain_degree_pos hF.1 (fun z a b => (he z a b).2.1) (fun z a b => (hn z a b).1)
      hc
    (hL.weighted_order_ideal_contract_left hl)
  obtain ⟨r1, r2⟩ := hL.auxiliary_form_bound DifferentialGeneratingSystem.chain_degree_pos hF.1 (fun z a b => (he z a b).2.2) (fun z a b => (hn z a b).2)
      hc
    (hL.weighted_order_ideal_contract_right hr)
  refine ⟨Matrix.of (fun x y => local_derivation_defect_le DifferentialGeneratingSystem.H i (combined_differential_height L BoundedTranscendenceData x y)) + Matrix.of fun x y => local_derivation_defect_le DifferentialGeneratingSystem.H i
      (combined_differential_height L DualDerivationBasis x y),
    ?_, fun x y => ?_, fun x y => ?_⟩
  · have h3 : 0 ≤ n * (card T / 2 ^ DifferentialGeneratingSystem.Δ) := mul_nonneg hL.nonneg_of_invariant_approximation (by positivity)
    calc _ ≤ ((Matrix.of fun x y => local_derivation_defect_le DifferentialGeneratingSystem.H i (combined_differential_height L BoundedTranscendenceData x y)).rank : ℝ) +
          (Matrix.of fun x y => local_derivation_defect_le DifferentialGeneratingSystem.H i (combined_differential_height L DualDerivationBasis x y)).rank := by
          exact_mod_cast rank_add_le_1 _ _
      _ ≤ _ := add_le_add l1 r1
      _ = DifferentialGeneratingSystem.ρ h i * (n * (card T / 2 ^ DifferentialGeneratingSystem.Δ)) := by unfold Frame.ρ; ring
      _ ≤ DifferentialGeneratingSystem.ρ h (i + 1) * (n * (card T / 2 ^ DifferentialGeneratingSystem.Δ)) :=
          mul_le_mul_of_nonneg_right (DifferentialGeneratingSystem.rho_monotone_right h (Nat.le_succ i)) h3
      _ = _ := by ring
  · rw [Matrix.add_apply, Matrix.of_apply, Matrix.of_apply]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (2 : ℚ) ^ h + 2 ^ h := add_le_add (exists_square_decomposition_of_quartic x y) (r2 x y)
      _ = _ := by push_cast; ring
  · have : combined_differential_height L Φ x y = combined_differential_height L Φ' x y + combined_differential_height L BoundedTranscendenceData x y + combined_differential_height L DualDerivationBasis x y := by
      simp only [combined_differential_height, e, mul_add, sum_add_distrib]
    dsimp only
    rw [derivation_defect_add_stable hF (hL.lie_support_projector_of_coordinates le_rfl (fun z a b => (he z a b).1) x y), this]
    simp only [local_derivation_defect_le, differential_weight_add, Matrix.add_apply, Matrix.of_apply, add_assoc]
    exact congruent_at_prime.exists_root_reflection_matrix (by positivity) _
lemma combine_projector_height_bounds {A : Type} [Fintype A] {m : ℕ} (H : frame_kernel_comparison DifferentialGeneratingSystem h i k (c + m) Φ Φ') (M : Z' → T' → T' → A →
    DifferentialHeightData)
    (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, LieSupportProjector 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, isi_100 DifferentialGeneratingSystem.D (M z a b y) ≤ 2 ^ m) :
    frame_kernel_comparison DifferentialGeneratingSystem h i k c (fun z (a b : T' × T) => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2)
      fun z a b => ∑ y, M z a.1 b.1 y * Φ' (r z a.1 b.1 y) a.2 b.2 := by
  intro _ _ _ _ n L hL
  have e : (k : ℝ) * DifferentialGeneratingSystem.ρ h (i + k) * n * card (T' × T) / 2 ^ DifferentialGeneratingSystem.Δ =
      k * DifferentialGeneratingSystem.ρ h (i + k) * (card T' * n) * card T / 2 ^ DifferentialGeneratingSystem.Δ := by
    rw [Fintype.card_prod]; push_cast; ring
  rw [e]
  exact (H _ _ _ _ (hL.combine_projector_height_bounds r he hn)).congr (fun x y => by rw [combined_differential_height_reindex r Φ])
    fun x y => by rw [combined_differential_height_reindex r Φ']
lemma generating_system_reindex (H : frame_kernel_comparison DifferentialGeneratingSystem h i k c Φ Φ') (e : T' ≃ T) :
    frame_kernel_comparison DifferentialGeneratingSystem h i k c (fun z a b => Φ z (e a) (e b)) fun z a b => Φ' z (e a) (e b) := by
  intro normalization_eq tower_specialization_condition _ _ n L hL
  have hL' : BoundedCoefficientFamily DifferentialGeneratingSystem.D i c n fun xl real_coordinates z a b => L xl real_coordinates z (e.symm a) (e.symm b) :=
    ⟨fun _ _ _ _ _ => hL.f670928 _ _ _ _ _, fun xl real_coordinates => Eq.trans_le (sum_congr rfl fun z _ => (sum_congr
        rfl fun a _ =>
      e.symm.sum_comp fun b => isi_100 DifferentialGeneratingSystem.D (L xl real_coordinates z (e.symm a) b)).trans
      (e.symm.sum_comp fun a => ∑ b, isi_100 DifferentialGeneratingSystem.D (L xl real_coordinates z a b))) (hL.norm xl real_coordinates),
      hL.left.comp (fun p : normalization_eq × T => (p.1, e.symm p.2)) fun q : tower_specialization_condition × Z × T => (q.1, q.2.1, e.symm
          q.2.2),
      hL.right.comp (fun p : normalization_eq × Z × T => (p.1, p.2.1, e.symm p.2.2)) fun q : tower_specialization_condition × T => (q.1,
          e.symm q.2)⟩
  rw [Fintype.card_congr e]
  refine (H _ _ n _ hL').congr (fun x y => ?_) fun x y => ?_ <;> simp only [combined_differential_height] <;> congr 1 <;>
    exact sum_congr rfl fun z _ => Fintype.sum_equiv e _ _ fun a => Fintype.sum_equiv e _ _ fun b =>
        by simp
end frame_kernel_comparison

def exists_branched_fibers_and_pullback {Γ Adj_101 O T normalization_eq tower_specialization_condition : Type} [Fintype Γ] [Fintype Adj_101] {B : ℕ} (e : Fin B → (Adj_101 ≃ O × T))
    (Ll : Γ → normalization_eq → Adj_101 → DifferentialHeightData) (Lr : Γ → tower_specialization_condition → Adj_101 → DifferentialHeightData) (ind_102 : Fin B → Γ × O × O → T → T → DifferentialHeightData) (xl : normalization_eq)
        (real_coordinates : tower_specialization_condition) : DifferentialHeightData :=
  ∑ γ, ∑ sg : Fin (B + 1) → Adj_101, Ll γ xl (sg 0) * Lr γ real_coordinates (sg (.last B)) *
    ∏ c, ind_102 c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg
        c.succ)).2

section
variable {Γ Adj_101 O T normalization_eq tower_specialization_condition : Type} [Fintype Γ] [Fintype Adj_101] [Fintype O] [Fintype T]
private def one_le_valuation_of_integral_ratios (e : Adj_101 ≃ O × T) (C : Γ × O × O → T → T → DifferentialHeightData) (γ : Γ) (s s' : Adj_101) : DifferentialHeightData :=
  C (γ, (e s).1, (e s').1) (e s).2 (e s').2
private def tower_pair_weight (e : Adj_101 ≃ O × T) (Ll : Γ → normalization_eq → Adj_101 → DifferentialHeightData) (R : Γ → tower_specialization_condition → Adj_101 → DifferentialHeightData) (xl : normalization_eq) (real_coordinates :
    tower_specialization_condition)
    (z : Γ × O × O) (a b : T) : DifferentialHeightData := Ll z.1 xl (e.symm (z.2.1, a)) * R z.1 real_coordinates (e.symm (z.2.2, b))

private lemma sum_reindex_equiv_pair {K : Type} [AddCommMonoid K] (e : Adj_101 ≃ O × T) (G : Γ → Adj_101 → Adj_101 → K) :
    ∑ z : Γ × O × O, ∑ a, ∑ b, G z.1 (e.symm (z.2.1, a)) (e.symm (z.2.2, b)) = ∑ γ, ∑ s, ∑ s', G γ s
        s' := by
  simp only [← e.symm.sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

private lemma real_coordinate_sum_expansion (e : Adj_101 ≃ O × T) (Ll : Γ → normalization_eq → Adj_101 → DifferentialHeightData) (R : Γ → tower_specialization_condition → Adj_101 → DifferentialHeightData)
    (C : Γ × O × O → T → T → DifferentialHeightData) (xl real_coordinates) :
    combined_differential_height (tower_pair_weight e Ll R) C xl real_coordinates = ∑ γ, ∑ s', (∑ s, Ll γ xl s * one_le_valuation_of_integral_ratios e C γ s s') * R γ real_coordinates s' := by
  have := sum_reindex_equiv_pair e fun γ s s' => Ll γ xl s * R γ real_coordinates s' * one_le_valuation_of_integral_ratios e C γ s s'
  simp only [one_le_valuation_of_integral_ratios, Equiv.apply_symm_apply, Prod.mk.eta] at this
  simp only [combined_differential_height, tower_pair_weight, one_le_valuation_of_integral_ratios, sum_mul]
  rw [this]
  exact sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      by ring)

private lemma kernel_factor_support_bound {D i g a b : ℕ} (e : Adj_101 ≃ O × T) {Ll : Γ → normalization_eq → Adj_101 → DifferentialHeightData} {R : Γ → tower_specialization_condition → Adj_101 →
    DifferentialHeightData}
    (e1 : ∀ γ x s, LieSupportProjector 0 i (Ll γ x s)) (e2 : ∀ γ x s, LieSupportProjector 0 i (R γ x s)) (n1 : ∀ γ x s, isi_100 D (Ll γ x
        s) ≤ 2 ^ a)
    (power_growth_estimate_of_le_pow : ∀ γ x s, isi_100 D (R γ x s) ≤ 2 ^ b) (hΓ : card Γ ≤ 2 ^ g) (hS : card Adj_101 ≤ 2 ^ g) :
    BoundedCoefficientFamily D i (g + g + g + (a + b)) (card (Γ × O)) (tower_pair_weight e Ll R) := by
  refine ⟨fun _ _ z _ _ => (e1 _ _ _).mul (e2 _ _ _), fun xl real_coordinates => ?_,
    weighted_order_ideal.index (fun (j : Γ × O) (p : normalization_eq × T) => Ll j.1 p.1 (e.symm (j.2, p.2)))
      (fun q : tower_specialization_condition × (Γ × O × O) × T => R q.2.1.1 q.1 (e.symm (q.2.1.2.2, q.2.2))) fun q => (q.2.1.1,
          q.2.1.2.1),
    (weighted_order_ideal.index (fun (j : Γ × O) (q : tower_specialization_condition × T) => R j.1 q.1 (e.symm (j.2, q.2)))
      (fun p : normalization_eq × (Γ × O × O) × T => Ll p.2.1.1 p.1 (e.symm (p.2.1.2.1, p.2.2)))
      fun p => (p.2.1.1, p.2.1.2.2)).swap.congr fun _ _ => mul_comm _ _⟩
  refine (sum_reindex_equiv_pair e fun γ s s' => isi_100 D (Ll γ xl s * R γ real_coordinates s')).trans_le ?_
  have := sum_size_le_pow_two (D := D) (f := fun p : Γ × Adj_101 × Adj_101 => Ll p.1 xl p.2.1 * R p.1 real_coordinates p.2.2)
    (g := g + g + g) (m := a + b) (by
      rw [Fintype.card_prod, Fintype.card_prod]
      exact (Nat.mul_le_mul hΓ (Nat.mul_le_mul hS hS)).trans_eq (by ring))
    fun p => height_mul_le_pow_add (n1 _ _ _) (power_growth_estimate_of_le_pow _ _ _)
  simpa only [Fintype.sum_prod_type] using this

private lemma frame_product_estimate {DifferentialGeneratingSystem : Frame} [Fintype normalization_eq] [Fintype tower_specialization_condition] {B h i k c l m g : ℕ} (e : Fin B →
    (Adj_101 ≃ O × T))
    (Ll : Γ → normalization_eq → Adj_101 → DifferentialHeightData) (Lr : Γ → tower_specialization_condition → Adj_101 → DifferentialHeightData) (ind_102 h_arg_2887 : Fin B → Γ × O × O → T → T → DifferentialHeightData)
    (H : ∀ j, frame_kernel_comparison DifferentialGeneratingSystem h (i + j.1 * k) k c (ind_102 j) (h_arg_2887 j))
    (e1 : ∀ γ x s, LieSupportProjector 0 i (Ll γ x s)) (e2 : ∀ γ x s, LieSupportProjector 0 i (Lr γ x s)) (spe_100 : ∀ j z a b, LieSupportProjector 0 i (ind_102
        j z a b))
    (finite_prime_condition_of_max_valuation_diff : ∀ j z a b, LieSupportProjector 0 (i + (j.1 + 1) * k) (h_arg_2887 j z a b))
    (n1 : ∀ γ x s, isi_100 DifferentialGeneratingSystem.D (Ll γ x s) ≤ 2 ^ l) (power_growth_estimate_of_le_pow : ∀ γ x s, isi_100 DifferentialGeneratingSystem.D (Lr γ x s) ≤ 2 ^ m)
    (polynomial_bound_by_sixth_power : ∀ j z a b, isi_100 DifferentialGeneratingSystem.D (ind_102 j z a b) ≤ 2 ^ m) (eight_mul_sq_le_add_three_cube : ∀ j z a b, isi_100 DifferentialGeneratingSystem.D (h_arg_2887 j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card Adj_101 ≤ 2 ^ g) (hc : l + 2 * g + B * (g + m) ≤ c) :
    SquareCornerBounds DifferentialGeneratingSystem.s h (B * k) (B * k * DifferentialGeneratingSystem.ρ h (i + B * k) * card Γ * card Adj_101 / 2 ^ DifferentialGeneratingSystem.Δ)
      (fun xl real_coordinates => local_derivation_defect_le DifferentialGeneratingSystem.H i (∑ γ, ∑ s, Ll γ xl s * iterated_kernel_action (fun j => one_le_valuation_of_integral_ratios (e j) (ind_102 j) γ) (Lr γ
          real_coordinates) s))
      fun xl real_coordinates => local_derivation_defect_le DifferentialGeneratingSystem.H (i + B * k)
        (∑ γ, ∑ s, Ll γ xl s * iterated_kernel_action (fun j => one_le_valuation_of_integral_ratios (e j) (h_arg_2887 j) γ) (Lr γ real_coordinates) s) := by
  induction B generalizing i l Ll with
  | zero => exact SquareCornerBounds.ideal_morphism_transport (by simp) fun _ _ => by simp [iterated_kernel_action]
  | succ B ih =>
    have hsg : card Adj_101 = card O * card T := by rw [Fintype.card_congr (e 0), Fintype.card_prod]
    have h_loc_12115 : ∀ z a b, LieSupportProjector 0 (i + k) (h_arg_2887 0 z a b) := by simpa using finite_prime_condition_of_max_valuation_diff 0
    have h0 := H 0 _ _ _ _ ((kernel_factor_support_bound (e 0) (R := fun γ x => iterated_kernel_action (fun j => one_le_valuation_of_integral_ratios (e j.succ) (ind_102
        j.succ) γ) (Lr γ x))
      e1 (fun γ x s => iterated_kernel_preserves_support (fun j _ _ => spe_100 _ _ _ _) (e2 γ x) s) n1
      (fun γ x s => iterated_kernel_size_bound hS (fun j _ _ => polynomial_bound_by_sixth_power _ _ _ _) (power_growth_estimate_of_le_pow γ x) s) hΓ hS).mono (Nat.le_add_right
          _ _)
      (by rw [add_one_mul] at hc; linarith))
    simp only [Fin.val_zero, zero_mul, add_zero] at h0
    have h1 := h0.congr (fun x y => by simp only [real_coordinate_sum_expansion, iterated_kernel_action_step])
      (A' := fun xl real_coordinates => local_derivation_defect_le DifferentialGeneratingSystem.H i (∑ γ, ∑ s, Ll γ xl s * iterated_kernel_action (fun j => one_le_valuation_of_integral_ratios (e j) (ind_102 j) γ)
          (Lr γ real_coordinates) s))
      (B' := fun xl real_coordinates => local_derivation_defect_le DifferentialGeneratingSystem.H (i + k) (∑ γ, ∑ s', (∑ s, Ll γ xl s * one_le_valuation_of_integral_ratios (e 0) (h_arg_2887 0) γ s s')
          *
        iterated_kernel_action (fun j => one_le_valuation_of_integral_ratios (e j.succ) (ind_102 j.succ) γ) (Lr γ real_coordinates) s')) fun x y =>
            by simp only [real_coordinate_sum_expansion]
    have ih' := ih (i := i + k) (l := g + l + m) (e := fun j => e j.succ) (ind_102 := fun j => ind_102 j.succ)
      (h_arg_2887 := fun j => h_arg_2887 j.succ) (Ll := fun γ x s' => ∑ s, Ll γ x s * one_le_valuation_of_integral_ratios (e 0) (h_arg_2887 0) γ s s')
      (fun j => by
        have := H j.succ
        rwa [Fin.val_succ, show i + (j.1 + 1) * k = i + k + j.1 * k by ring] at this)
      (fun γ x s' => LieSupportProjector.pol_100 fun s _ => ((e1 γ x s).mono le_rfl (Nat.le_add_right i k)).mul (h_loc_12115 _ _
          _))
      (fun γ x s => (e2 γ x s).mono le_rfl (Nat.le_add_right i k))
      (fun j z a b => (spe_100 j.succ z a b).mono le_rfl (Nat.le_add_right i k))
      (fun j z a b => by
        have := finite_prime_condition_of_max_valuation_diff j.succ z a b
        rwa [Fin.val_succ, show i + (j.1 + 1 + 1) * k = i + k + (j.1 + 1) * k by ring] at this)
      (fun γ x s' => (differential_height_data_sum_le _ _).trans ((sum_size_le_pow_two hS fun s =>
        height_mul_le_pow_add (n1 γ x s) (eight_mul_sq_le_add_three_cube 0 _ _ _)).trans_eq (by rw [add_assoc])))
      (fun j => polynomial_bound_by_sixth_power j.succ) (fun j => eight_mul_sq_le_add_three_cube j.succ) (by rw [add_one_mul] at hc; linarith)
    rw [show i + (B + 1) * k = i + k + B * k by ring, show (B + 1) * k = k + B * k by ring]
    have hρ := DifferentialGeneratingSystem.rho_monotone_right h (Nat.le_add_right (i + k) (B * k))
    have hY : (k : ℝ) * DifferentialGeneratingSystem.ρ h (i + k) * ↑(card (Γ × O)) * card T / 2 ^ DifferentialGeneratingSystem.Δ ≤
        k * DifferentialGeneratingSystem.ρ h (i + k + B * k) * card Γ * card Adj_101 / 2 ^ DifferentialGeneratingSystem.Δ :=
      calc _ = (k * (card Γ * card Adj_101) / 2 ^ DifferentialGeneratingSystem.Δ : ℝ) * DifferentialGeneratingSystem.ρ h (i + k) := by
            rw [Fintype.card_prod, hsg]; push_cast; ring
        _ ≤ (k * (card Γ * card Adj_101) / 2 ^ DifferentialGeneratingSystem.Δ : ℝ) * DifferentialGeneratingSystem.ρ h (i + k + B * k) := by gcongr
        _ = _ := by ring
    refine ((h1.trans ih').congr (fun _ _ => rfl) fun x y => by simp only [iterated_kernel_action_step]).mono
      ((add_le_add hY le_rfl).trans_eq ?_)
    push_cast
    ring
end

theorem orbit_kernel_product_bound {DifferentialGeneratingSystem : Frame} {Γ Adj_101 O T normalization_eq tower_specialization_condition : Type} [Fintype Γ] [Fintype Adj_101] [Fintype O] [Fintype
    T] [Fintype normalization_eq]
    [Fintype tower_specialization_condition] {B h i k c m g : ℕ} (e : Fin B → (Adj_101 ≃ O × T)) (Ll : Γ → normalization_eq → Adj_101 → DifferentialHeightData) (Lr : Γ → tower_specialization_condition
        → Adj_101 → DifferentialHeightData)
    (ind_102 h_arg_2887 : Fin B → Γ × O × O → T → T → DifferentialHeightData) (H : ∀ j, frame_kernel_comparison DifferentialGeneratingSystem h (i + j.1 * k) k c (ind_102 j) (h_arg_2887 j))
    (e1 : ∀ γ x s, LieSupportProjector 0 i (Ll γ x s)) (e2 : ∀ γ x s, LieSupportProjector 0 i (Lr γ x s)) (spe_100 : ∀ j z a b, LieSupportProjector 0 i (ind_102
        j z a b))
    (finite_prime_condition_of_max_valuation_diff : ∀ j z a b, LieSupportProjector 0 (i + (j.1 + 1) * k) (h_arg_2887 j z a b))
    (n1 : ∀ γ x s, isi_100 DifferentialGeneratingSystem.D (Ll γ x s) ≤ 2 ^ m) (power_growth_estimate_of_le_pow : ∀ γ x s, isi_100 DifferentialGeneratingSystem.D (Lr γ x s) ≤ 2 ^ m)
    (polynomial_bound_by_sixth_power : ∀ j z a b, isi_100 DifferentialGeneratingSystem.D (ind_102 j z a b) ≤ 2 ^ m) (eight_mul_sq_le_add_three_cube : ∀ j z a b, isi_100 DifferentialGeneratingSystem.D (h_arg_2887 j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card Adj_101 ≤ 2 ^ g) (hc : (B + 2) * (g + m) ≤ c) :
    SquareCornerBounds DifferentialGeneratingSystem.s h (B * k) (B * k * DifferentialGeneratingSystem.ρ h (i + B * k) * card Γ * card Adj_101 / 2 ^ DifferentialGeneratingSystem.Δ)
      (fun xl real_coordinates => local_derivation_defect_le DifferentialGeneratingSystem.H i (exists_branched_fibers_and_pullback e Ll Lr ind_102 xl real_coordinates))
      fun xl real_coordinates => local_derivation_defect_le DifferentialGeneratingSystem.H (i + B * k) (exists_branched_fibers_and_pullback e Ll Lr h_arg_2887 xl real_coordinates) := by
  refine (frame_product_estimate e Ll Lr ind_102 h_arg_2887 H e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff n1 power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power eight_mul_sq_le_add_three_cube hΓ hS
    (le_trans (by rw [add_mul]; omega) hc)).congr (fun x y => ?_) fun x y => ?_ <;>
    simp only [exists_branched_fibers_and_pullback, ← sum_paths_eq_iterated_kernel, one_le_valuation_of_integral_ratios]

def lie_102 {R : Type} [Fintype R] (scaled_pair_sum : R → Option (ℕ × Bool)) (κ : R → F) (j : ℕ × Bool) : ℕ :=
  #{r | scaled_pair_sum r = some j ∧ κ r = 1}

structure IndexedFrame where
  DifferentialGeneratingSystem : Frame
  h : ℕ
  i₀ : ℕ
  Q : ℕ
  c : ℕ
  σ : ℕ

def finite_matrix_family_condition (p : IndexedFrame) (k : ℕ) {X R : Type} [Fintype X] [Fintype R] (f : X → DifferentialHeightData) (scaled_pair_sum : R → Option (ℕ ×
    Bool))
    (V : (R → F) → X → DifferentialHeightData) : Prop :=
  (∀ r j, scaled_pair_sum r = some j → p.i₀ ≤ j.1 ∧ j.1 < p.i₀ + k) ∧
  ∀ (Q : Type) [Fintype Q], card Q ≤ p.Q → ∀ L : (Q → X) → DifferentialHeightData, (∀ x, LieSupportProjector 0 p.i₀ (L x)) →
    ∑ x, isi_100 p.DifferentialGeneratingSystem.D (L x) ≤ 2 ^ p.c →
    congruent_at_prime (2 * k / 2 ^ p.DifferentialGeneratingSystem.s) (local_derivation_defect_le p.DifferentialGeneratingSystem.H p.i₀ (∑ x, L x * ∏ q, f (x q)))
      (local_derivation_defect_le p.DifferentialGeneratingSystem.H (p.i₀ + k) (∑ x, L x * ∑ κ : Q → R → F, algebraic_independent_of_adjoin_eq_top (∀ j, ∑ q, lie_102 scaled_pair_sum (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (x q)))

namespace finite_matrix_family_condition
variable {p : IndexedFrame} {k : ℕ} {X R R' : Type} [Fintype X] [Fintype R] [Fintype R'] {f : X → DifferentialHeightData}
  {scaled_pair_sum : R → Option (ℕ × Bool)} {V : (R → F) → X → DifferentialHeightData}
lemma exists_root_reflection_matrix (f : X → DifferentialHeightData) : finite_matrix_family_condition p 0 (R := Empty) f nofun fun _ => f := by
  refine ⟨nofun, fun Q _ _ L _ _ => ?_⟩
  simpa [lie_102, algebraic_independent_of_adjoin_eq_top] using congruent_at_prime.exists_root_reflection_matrix le_rfl (local_derivation_defect_le p.DifferentialGeneratingSystem.H p.i₀ (∑ x, L x * ∏ q, f (x q)))
lemma prime_measure_scale_estimate (H : finite_matrix_family_condition p k f scaled_pair_sum V) (hF : p.DifferentialGeneratingSystem.Flat p.i₀ (p.i₀ + k + 1) p.h) (he : ∀ κ x, LieSupportProjector 0 (p.i₀ +
    k) (V κ x)) :
    finite_matrix_family_condition p (k + 1) f scaled_pair_sum V := by
  refine ⟨fun r j hr => (H.1 r j hr).imp_right Nat.lt_succ_of_lt, fun Q _ hQ L hL hn => ?_⟩
  obtain ⟨tez_100, twm_100, analytic_tensor_entry⟩ := hF.weight_sequence_bounds (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  rw [← add_assoc, derivation_defect_succ_eq tez_100 ?_ (twm_100.trans analytic_tensor_entry)]
  · exact (H.2 Q hQ L hL hn).mono (by gcongr; omega)
  · exact LieSupportProjector.pol_100 fun x _ => ((hL x).mono le_rfl (Nat.le_add_right _ _)).mul
      (LieSupportProjector.pol_100 fun κ _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (LieSupportProjector.witt_filtration_finset_prod fun q _ => he _ _))
private lemma extended_index_count_eq {U B : Type} [Fintype U] [Fintype B] (scaled_pair_sum : R → Option (ℕ × Bool)) (n : ℕ)
    (ω : R ⊕ U × (Bool ⊕ B) → F) (j : ℕ × Bool) :
    lie_102 (Sum.elim scaled_pair_sum fun r => r.2.elim (fun c => some (n, c)) fun _ => none) ω j =
      lie_102 scaled_pair_sum (fun r => ω (.inl r)) j + if j.1 = n then #{u | ω (.inr (u, .inl j.2)) = 1} else 0 :=
              by
  rcases j with ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩
  simp only [lie_102, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl,
      Sum.elim_inr]
  congr 1
  by_cases h : derivation_coordinate_eq_sum = n
  · subst h; simp [ite_and, -sum_boole]
  · simp [h, Ne.symm h]
private lemma extended_index_count_bound {Q U B : Type} [Fintype Q] [Fintype U] [Fintype B] {n σ : ℕ}
    (hl : ∀ r j, scaled_pair_sum r = some j → j.1 < n) (ω : Q → R ⊕ U × (Bool ⊕ B) → F) :
    (∀ j, ∑ q, lie_102 (Sum.elim scaled_pair_sum fun r => r.2.elim (fun c => some (n, c)) fun _ => none) (ω q) j ≤
        σ) ↔
      (∀ j, ∑ q, lie_102 scaled_pair_sum (fun r => ω q (.inl r)) j ≤ σ) ∧
        ∀ c, #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} ≤ σ := by
  have h0 : ∀ q c, lie_102 scaled_pair_sum (fun r => ω q (.inl r)) (n, c) = 0 := fun q c =>
    card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ h => (hl r _ h.1).false)
  have hc : ∀ c, ∑ q, #{u | ω q (.inr (u, .inl c)) = 1} = #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) =
      1} :=
    fun c => by simp only [card_filter, Fintype.sum_prod_type]
  simp only [extended_index_count_eq, sum_add_distrib]
  constructor
  · intro H'
    refine ⟨fun j => le_self_add.trans (H' j), fun c => ?_⟩
    simpa [h0, hc] using H' (n, c)
  · rintro ⟨h1, h2⟩ ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩
    by_cases hj : derivation_coordinate_eq_sum = n
    · subst hj; simpa [h0, hc] using h2 deriv_eq_sub_base_value
    · simpa [hj] using h1 (derivation_coordinate_eq_sum, deriv_eq_sub_base_value)
theorem con_101 (H : finite_matrix_family_condition p k f scaled_pair_sum V) {A U B : Type} [Fintype A] [Fintype U] [Fintype B] {m u : ℕ} {t :
    MonomialParameters}
    (hF : p.DifferentialGeneratingSystem.Flat p.i₀ (p.i₀ + k + 1) p.h) (M : (R → F) → X → A → DifferentialHeightData) (I : (R → F) → X → A → U →
        Prop)
    (g : (R → F) → X → A → U → finite_support_data → DifferentialHeightData) (g' : (R → F) → X → A → U → (Bool ⊕ B → F) → DifferentialHeightData)
    (hV : ∀ κ x, V κ x = ∑ a, M κ x a * ∏ u, algebraic_independent_of_adjoin_eq_top (I κ x a u))
    (hM : ∀ κ x a, LieSupportProjector 0 (p.i₀ + k) (M κ x a)) (hn : ∀ x, ∑ κ, ∑ a, isi_100 p.DifferentialGeneratingSystem.D (M κ x a) ≤ 2 ^ m)
    (hg : ∀ κ x a u, IndicatorDecomposition p.DifferentialGeneratingSystem.D (p.i₀ + k) t (I κ x a u) (g κ x a u))
    (hg' : ∀ κ x a u s, g κ x a u s = ∑ b : Bool ⊕ B → F, algebraic_independent_of_adjoin_eq_top (∀ c, b (.inl c) = algebraic_independent_of_adjoin_eq_top (s = some c)) *
        g' κ x a u b)
    (hz : ∀ κ x a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ x a u b = 0)
    (hU : card U ≤ u) (hc : p.c + p.Q * m + p.Q * u * (t.m + 2) + p.DifferentialGeneratingSystem.s ≤ p.h) (ht : t.AuxiliarySizeBounds p.h
        (p.Q * u) p.σ) :
    finite_matrix_family_condition p (k + 1) (R := R ⊕ U × (Bool ⊕ B)) f
      (Sum.elim scaled_pair_sum fun r => r.2.elim (fun c => some (p.i₀ + k, c)) fun _ => none)
      fun ω x => ∑ a, M (fun r => ω (.inl r)) x a * ∏ u, g' (fun r => ω (.inl r)) x a u fun b => ω
          (.inr (u, b)) := by
  refine ⟨fun r j hr => ?_, fun Q _ hQ L hL h_le_4045 => ?_⟩
  · rcases r with r | ⟨u, c | b⟩ <;> simp at hr
    · exact (H.1 r j hr).imp_right Nat.lt_succ_of_lt
    · subst hr; simp
  obtain ⟨tez_100, twm_100, analytic_tensor_entry⟩ := hF.weight_sequence_bounds (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  have hl : ∀ r j, scaled_pair_sum r = some j → j.1 < p.i₀ + k := fun r j h => (H.1 r j h).2
  have hS : ∀ (x : Q → X) (κ : Q → R → F) (α : Q → A),
      ∑ st : Q × U → finite_support_data, algebraic_independent_of_adjoin_eq_top (support_size_condition p.σ st) * ∏ v, g (κ v.1) (x v.1) (α v.1) v.2 (st v) =
        ∑ β : Q × U → Bool ⊕ B → F, algebraic_independent_of_adjoin_eq_top (∀ c, #{v | β v (.inl c) = 1} ≤ p.σ) *
          ∏ v, g' (κ v.1) (x v.1) (α v.1) v.2 (β v) := fun x κ α =>
    sum_over_boolean_support p.σ _ _ (fun v s => hg' _ _ _ _ s) fun v b => hz _ _ _ _ b
  have hO : ∀ x : Q → X, ∑ ω : Q → R ⊕ U × (Bool ⊕ B) → F,
      algebraic_independent_of_adjoin_eq_top (∀ j, ∑ q, lie_102 (Sum.elim scaled_pair_sum fun r => r.2.elim (fun c => some (p.i₀ + k, c)) fun _ =>
              none) (ω q) j
        ≤ p.σ) * ∏ q, ∑ a, M (fun r => ω q (.inl r)) (x q) a *
          ∏ u, g' (fun r => ω q (.inl r)) (x q) a u (fun b => ω q (.inr (u, b))) =
      ∑ κ : Q → R → F, ∑ β : Q × U → Bool ⊕ B → F, algebraic_independent_of_adjoin_eq_top (∀ j, ∑ q, lie_102 scaled_pair_sum (κ q) j ≤ p.σ) * algebraic_independent_of_adjoin_eq_top (∀ c,
          #{v : Q × U | β v (.inl c) = 1} ≤ p.σ) *
        ∑ α : Q → A, ∏ q, (M (κ q) (x q) (α q) * ∏ u, g' (κ q) (x q) (α q) u (β (q, u))) := fun x =>
            by
    rw [← sum_split_assignments]
    refine sum_congr rfl fun ω _ => ?_
    rw [extended_index_count_bound hl, ← indicator_mul_indicator, ← sum_pi_prod_eq_prod_sum]
  refine (congruent_at_prime.trans (ε' := 2 / 2 ^ p.DifferentialGeneratingSystem.s) (H.2 Q hQ L hL h_le_4045) ?_).mono (le_of_eq
      (by push_cast; ring))
  convert height_interval_estimate (D := p.DifferentialGeneratingSystem.D) (H := p.DifferentialGeneratingSystem.H) (s := p.DifferentialGeneratingSystem.s) (σ := p.σ) (u := p.Q * u) (c := p.c + p.Q
      * m)
      (p := t) (fun y : (Q → X) × (Q → R → F) × (Q → A) => L y.1 * (algebraic_independent_of_adjoin_eq_top (∀ j, ∑ q, lie_102 scaled_pair_sum (y.2.1 q)
          j ≤ p.σ) *
        ∏ q, M (y.2.1 q) (y.1 q) (y.2.2 q)))
      (fun y (v : Q × U) => I (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2)
      (fun y v => g (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2) tez_100 twm_100 analytic_tensor_entry
      (fun y => ((hL y.1).mono le_rfl (Nat.le_add_right _ _)).mul
        ((is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (LieSupportProjector.witt_filtration_finset_prod fun q _ => hM _ _ _)))
      (by
        rw [Fintype.sum_prod_type]
        dsimp only
        refine double_product_sum_le_pow_add (L := L) (M := fun x (z : (Q → R → F) × (Q → A)) =>
          algebraic_independent_of_adjoin_eq_top (∀ j, ∑ q, lie_102 scaled_pair_sum (z.1 q) j ≤ p.σ) * ∏ q, M (z.1 q) (x q) (z.2 q)) h_le_4045 fun x => ?_
        refine (sum_le_sum fun z _ => ?_).trans (sum_assignment_products_le (M := fun q κ a => M κ (x q) a) hQ
            fun q => hn (x q))
        exact nonarchimedean_matrix_mul_bound.trans ((mul_le_of_le_one_left (matrix_norm_nonneg _ _) (integral_bound_le_one _)).trans
            (size_prod_le _ _)))
      (fun y v => hg _ _ _ _) (by rw [Fintype.card_prod]; exact Nat.mul_le_mul hQ hU) hc ht using 2
  · simp only [hV, ← sum_pi_prod_eq_prod_sum, prod_mul_distrib, mul_sum, Fintype.sum_prod_type,
      Fintype.prod_prod_type,
      mul_assoc]
  · simp only [Fintype.sum_prod_type, hS, hO, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun κ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
    simp only [prod_mul_distrib, Fintype.prod_prod_type]
    ring
theorem rw (H : finite_matrix_family_condition p k f scaled_pair_sum V) {Z T Y Q : Type} [Fintype Z] [Fintype T] [Fintype Y] [Fintype Q] {h
    c m : ℕ}
    (hQ : card Q ≤ p.Q) (M : Z → T → T → Y → DifferentialHeightData) (r : Z → T → T → Y → Q → X)
    (he : ∀ z a b y, LieSupportProjector 0 p.i₀ (M z a b y)) (hn : ∀ z a b, ∑ y, isi_100 p.DifferentialGeneratingSystem.D (M z a b y) ≤ 2 ^ m) (hc
        : c + m ≤ p.c) :
    frame_kernel_comparison p.DifferentialGeneratingSystem h p.i₀ k c (fun z a b => ∑ y, M z a b y * ∏ q, f (r z a b y q))
      fun z a b => ∑ y, M z a b y * ∑ κ : Q → R → F, algebraic_independent_of_adjoin_eq_top (∀ j, ∑ q, lie_102 scaled_pair_sum (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (r z a b y q) := by
  intro _ _ _ _ n CompatibleTorsionAction hC
  refine SquareCornerBounds.square_corner_bounds_of_pairwise (hC.height_bound_nonneg p.DifferentialGeneratingSystem h _ k) fun x y => ?_
  have := H.2 Q hQ (fiber_height_data (fun q : (Z × T × T) × Y => CompatibleTorsionAction x y q.1.1 q.1.2.1 q.1.2.2 * M q.1.1
      q.1.2.1 q.1.2.2 q.2)
    fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) (fiber_sum_support_projector (fun q => (hC.f670928 _ _ _ _ _).mul (he _ _ _ _)) _)
    ((fiber_sum_local_test_le _ _).trans ((hC.integral_local_product_estimate hn x y).trans (pow_le_pow_right₀ one_le_two hc)))
  rw [weighted_sum_pushforward, weighted_sum_pushforward] at this
  rwa [sum_linear_weights, sum_linear_weights]
end finite_matrix_family_condition

end
end Ari_102.PolynomialEliminationData
