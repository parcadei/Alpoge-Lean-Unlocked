module

public import P.FgAdjoinAndIsTranscendenceBasis_M78752
public import P.TendstoOfFlatValuationTransfer_M55284
public import P.ExistsSignLabeling_M17604
import P.GenericPointDegreeComparison_M44891
import P.NonnegOfInvariantApproximation_M55494

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {ι κ κ' : Type} {T : ℕ}

structure FiniteCountingParameters where
  f670928 : ℕ
  cm : ℕ
  s : ℕ
  α : ℕ
  S : ℕ
instance : Add FiniteCountingParameters := ⟨fun p q => ⟨p.f670928 + q.f670928, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩⟩
def FiniteCountingParameters.Le (p q : FiniteCountingParameters) : Prop := p.f670928 ≤ q.f670928 ∧ p.cm ≤ q.cm ∧ p.s ≤ q.s ∧ p.α ≤ q.α ∧ p.S ≤ q.S

def polynomial_matrix_induction_step {S : Type} (z : modular_matrix_space T → ι → F) (a b : modular_matrix_space T → S → F) : modular_matrix_space T → ι ⊕ Bool × S → F :=
  fun g => Sum.elim (z g) fun p => cond p.1 (b g p.2) (a g p.2)

def Box [Val] (DifferentialGeneratingSystem : Frame) (h i : ℕ) (p : FiniteCountingParameters) [Fintype ι] (f : (modular_matrix_space T → ι → F) → DifferentialHeightData) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (B : (modular_matrix_space T → ι ⊕ Bool × S → F) → DifferentialHeightData), card S ≤ p.S ∧ differential_height_functional_condition p.s p.α B ∧
    (∀ x, isi_100 DifferentialGeneratingSystem.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ LieSupportProjector 0 (i + p.f670928) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + DifferentialGeneratingSystem.s ≤ h →
      frame_kernel_comparison DifferentialGeneratingSystem h i p.f670928 c (fun z (a b : modular_matrix_space T → S → F) => f z * algebraic_independent_of_adjoin_eq_top (a = b)) fun z a b => B (polynomial_matrix_induction_step z a b)

def joint_complexity_bound (s α a : ℕ) (f : (modular_matrix_space T → ι → F) → DifferentialHeightData) (g : (modular_matrix_space T → κ → F) → DifferentialHeightData) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (modular_matrix_space T → ι ⊕ A → F) → DifferentialHeightData) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧
    @differential_height_functional_condition Val.aeval_zero_of_universal_vanishing _ _ s α L ∧ (∀ x, is_admissible_scalar (L x)) ∧ (∀ k, depends_on_one_coordinate (r · k)) ∧
    ∀ x, f x = ∑ u : modular_matrix_space T → A → F, L (fun g => Sum.elim (x g) (u g)) * g fun h => r (Sum.elim (x h) (u h))

def modular_differential_height {Q J PrimeAdicLiftingHypotheses Kv : Type} [Fintype Q] (x : modular_matrix_space T → Q × J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F) : DifferentialHeightData :=
  ∏ g, ∏ q, IntegralFieldRealization fun p => x g (q, p)
def differential_height_of_family {Q J PrimeAdicLiftingHypotheses Kv : Type} [Fintype Q] (x : modular_matrix_space T → Q × J × (PrimeAdicLiftingHypotheses ⊕ Kv) → F) : DifferentialHeightData :=
  ∏ g, ∏ q, Deduction_1 fun p => x g (q, p)
def indexed_differential_height_data {J PrimeAdicLiftingHypotheses Kv : Type} (x : modular_matrix_space T → J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F) : DifferentialHeightData :=
  IntegralFieldRealization (J := modular_matrix_space T × J) fun p => x p.1.1 (p.1.2, p.2)
def both (f : (modular_matrix_space T → ι → F) → DifferentialHeightData) (g : (modular_matrix_space T → κ → F) → DifferentialHeightData) (x : modular_matrix_space T → ι ⊕ κ → F) : DifferentialHeightData :=
  f (fun h i => x h (.inl i)) * g fun h i => x h (.inr i)

section
variable [V : Val] (DifferentialGeneratingSystem : Frame) (T h i : ℕ) (p : FiniteCountingParameters)
def weighted_norm_bound (W N τ v : ℕ) : Prop := ∀ (Q J PrimeAdicLiftingHypotheses Kv : Type) [Fintype Q] [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card PrimeAdicLiftingHypotheses ≤ τ → card Kv ≤ v → Box DifferentialGeneratingSystem h i p (modular_differential_height (T := T) (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
def finite_size_condition_1 (W N b : ℕ) : Prop := ∀ (Q J PrimeAdicLiftingHypotheses Kv : Type) [Fintype Q] [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card PrimeAdicLiftingHypotheses + card Kv ≤ b → Box DifferentialGeneratingSystem h i p (differential_height_of_family (T := T) (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
def fin_108 (N τ v : ℕ) : Prop := ∀ (J PrimeAdicLiftingHypotheses Kv : Type) [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv],
  card J ≤ N → card PrimeAdicLiftingHypotheses ≤ τ → card Kv ≤ v → Box DifferentialGeneratingSystem h i p (indexed_differential_height_data (T := T) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
end

def frame_parameter_condition (V : Val) (DifferentialGeneratingSystem : Frame) (x C T h i₀ i₁ v₀ K n : ℕ) : Prop :=
  DifferentialGeneratingSystem.Flat i₀ i₁ h ∧ DifferentialGeneratingSystem.Δ ≤ v₀ * 2 ^ T ∧ 10 ^ 8 ≤ T ∧ 0 < n ∧ n ≤ T ∧ 0 < K ∧ ∃ C₀ C₀' β φ, sign_labeling_condition (x + 1) K C₀ C₀' β n φ ∧
    (∀ j, i₀ ≤ j → j < i₁ → V.BaseChangeCompatibility j φ) ∧ 256 * C * h ≤ C₀ * v₀ * 2 ^ T ∧ 512 * C ^ 2 ≤ C₀ ∧
    256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀' ∧ (C₀ + C₀' + β) * n ≤ DifferentialGeneratingSystem.D

section
variable {s s' α α' a a' : ℕ} {f : (modular_matrix_space T → ι → F) → DifferentialHeightData} {g : (modular_matrix_space T → κ → F) → DifferentialHeightData} {k : (modular_matrix_space T → κ' → F) → DifferentialHeightData}
lemma joint_complexity_bound.mono (H : joint_complexity_bound s α a f g) (h1 : s ≤ s') (h2 : α ≤ α') (h3 : a ≤ a') : joint_complexity_bound s' α' a' f g :=
  let ⟨A, _, L, r, hA, hL, H⟩ := H
  ⟨A, _, L, r, hA.trans h3, @differential_height_family_condition.mono Val.aeval_zero_of_universal_vanishing _ _ _ _ _ _ _ _ _ hL h1 h2 fun _ _ => rfl, H⟩
lemma joint_complexity_bound.trans (H : joint_complexity_bound s α a f g) (H' : joint_complexity_bound s' α' a' g k) : joint_complexity_bound (s + s') (α + α') (a + a') f k := by
  let := Val.aeval_zero_of_universal_vanishing
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  let ρ : ι ⊕ A → ι ⊕ (A ⊕ A') := Sum.map id .inl
  let φ (x : ι ⊕ (A ⊕ A') → F) : κ ⊕ A' → F := Sum.elim (r (x ∘ ρ)) fun j => x (.inr (.inr j))
  have hφ : ∀ j, depends_on_one_coordinate (φ · j) := by
    rintro (j | j)
    exacts [(hr j).exists_polynomial_lift_with_support ρ, .exists_complex_lattice_realization _]
  have h_loc_24581 (x : ι → F) (u : A → F) (u' : A' → F) : Sum.elim x (Sum.elim u u') ∘ ρ = Sum.elim x u := by
    ext (j | j) <;> rfl
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => x g ∘ ρ) * L' fun g => φ (x g), fun x => r' (φ x),
    by rw [Fintype.card_sum]; omega, (hL.exists_polynomial_lift_with_support ρ).mul (hL'.comp φ hφ), fun x => (hs _).mul (hs' _),
    fun j => depends_on_one_coordinate_comp (hr' j) hφ, fun x => ?_⟩
  simp only [e, e', sum_fun_sum_equiv, mul_sum, mul_assoc, φ, h_loc_24581, Sum.elim_inr]
lemma joint_complexity_bound.comp (r : (ι → F) → κ → F) (hr : ∀ j, depends_on_one_coordinate (r · j)) : joint_complexity_bound 0 0 0 (fun x => g fun h => r (x h)) g := by
  let := Val.aeval_zero_of_universal_vanishing
  refine ⟨Empty, inferInstance, fun _ => 1, fun x => r fun j => x (.inl j), by simp,
    (differential_height_family_condition.exists_column_choice_for_det_product joint_weight_filtration_one).mono le_rfl le_rfl fun _ _ => prod_const_one, fun _ => .tendsto_of_flat_valuation_transfer, fun j => (hr j).exists_polynomial_lift_with_support _, fun x => ?_⟩
  simp
variable [V : Val] [Fintype ι] [Fintype κ] {DifferentialGeneratingSystem : Frame} {h i i₁ : ℕ} {p q : FiniteCountingParameters}
private lemma Box.weighted_complexity_le (H : Box DifferentialGeneratingSystem h i p f) (e : p.Le q) (he : q.f670928 = p.f670928) : Box DifferentialGeneratingSystem h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := e
  have := Nat.mul_le_mul_right (2 ^ T) e1
  rw [Box, he]
  exact ⟨S, _, B, hS.trans finite_prime_condition_of_max_valuation_diff, hB.mono e2 spe_100 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (pow_le_pow_right₀ one_le_two this), (hn x).2⟩, fun c hc => hR c (by omega)⟩
lemma Box.mono (H : Box DifferentialGeneratingSystem h i p f) (e : p.Le q) (hF : DifferentialGeneratingSystem.Flat i (i + q.f670928) h) : Box DifferentialGeneratingSystem h i q f := by
  refine Box.weighted_complexity_le (p := { p with f670928 := q.f670928 }) ?_ ⟨le_rfl, e.2⟩ rfl
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le e.1
  refine ⟨S, _, B, hS, hB, fun x => ⟨(hn x).1, (hn x).2.mono le_rfl (by simp only; omega)⟩, fun c hc => ?_⟩
  simp only [hk]
  exact (hR c hc).trans (.prime_measure_scale_estimate (hF.fg_adjoin_and_is_transcendence_basis (by omega) (by omega) (by omega)) fun _ _ _ => (hn _).2)
lemma Box.congr {f'} (H : Box DifferentialGeneratingSystem h i p f) (e : ∀ x, f' x = f x) : Box DifferentialGeneratingSystem h i p f' := by rwa [funext e]
lemma Box.reindex_bounded_family (H : @differential_height_functional_condition Val.aeval_zero_of_universal_vanishing _ _ s α f) (hf : ∀ x, is_admissible_scalar (f x)) : Box DifferentialGeneratingSystem h i ⟨0, 0, s, α, 0⟩ f :=
  ⟨Empty, inferInstance, fun x => f fun g j => x g (.inl j), by simp, (differential_height_family_condition.finite_family_condition_transfer H).exists_polynomial_lift_with_support _,
    fun x => ⟨by simpa using (hf _).exists_uniform_weight_power_bound, (hf _).f670928⟩, fun c _ =>
      (frame_kernel_comparison.exists_root_reflection_matrix _).congr (fun _ _ _ => rfl) fun z a b => by simp [polynomial_matrix_induction_step, Subsingleton.elim a b]⟩

section
variable {S S' : Type}
private def extend_sum_index : ι ⊕ Bool × S → ι ⊕ Bool × (S ⊕ S') := Sum.map id (Prod.map id .inl)
omit V in
private lemma sum_domain_left_component (z : modular_matrix_space T → ι → F) (a b : modular_matrix_space T → S ⊕ S' → F) (g : modular_matrix_space T) :
    polynomial_matrix_induction_step z a b g ∘ extend_sum_index = polynomial_matrix_induction_step z (sum_domain_arrow_equiv_prod _ S S' a).1 (sum_domain_arrow_equiv_prod _ S S' b).1 g := by
  ext (j | ⟨_ | _, s⟩) <;> rfl
omit V in
private lemma sum_domain_right_component (w : modular_matrix_space T → κ → F) (z : modular_matrix_space T → ι → F) (a b : modular_matrix_space T → S ⊕ S' → F) :
    (fun g => Sum.elim (w g) fun p : Bool × S' => polynomial_matrix_induction_step z a b g (.inr (p.1, .inr p.2))) =
      polynomial_matrix_induction_step w (sum_domain_arrow_equiv_prod _ S S' a).2 (sum_domain_arrow_equiv_prod _ S S' b).2 := by
  ext g (j | ⟨_ | _, s⟩) <;> rfl
end

lemma Box.exists_log_bound_of_flat {S A : Type} [Fintype S] [Fintype A] {e m : ℕ} (L : (modular_matrix_space T → (ι ⊕ Bool × S) ⊕ A → F) → DifferentialHeightData)
    (r : ((ι ⊕ Bool × S) ⊕ A → F) → κ → F) (hr : ∀ j, depends_on_one_coordinate (r · j)) (hL : differential_height_functional_condition s α L)
    (hn : ∀ x, isi_100 DifferentialGeneratingSystem.D (L x) ≤ 2 ^ (m * 2 ^ T) ∧ LieSupportProjector 0 (i + e) (L x))
    (H : ∀ c, c + m * 2 ^ T + DifferentialGeneratingSystem.s ≤ h → frame_kernel_comparison DifferentialGeneratingSystem h i e c (fun z (a b : modular_matrix_space T → S → F) => f z * algebraic_independent_of_adjoin_eq_top (a = b))
      fun z a b => ∑ u : modular_matrix_space T → A → F, L (fun g => Sum.elim (polynomial_matrix_induction_step z a b g) (u g)) *
        g fun h => r (Sum.elim (polynomial_matrix_induction_step z a b h) (u h))) (H' : Box DifferentialGeneratingSystem h (i + e) p g) :
    Box DifferentialGeneratingSystem h i (⟨e, m + card A, s + card A, α, card S⟩ + p) f := by
  obtain ⟨S', _, B, hS, hB, h_le_952, hR⟩ := H'
  let ρ : (ι ⊕ Bool × S) ⊕ A → (ι ⊕ Bool × (S ⊕ S')) ⊕ A := Sum.map extend_sum_index id
  let φ (x : (ι ⊕ Bool × (S ⊕ S')) ⊕ A → F) : κ ⊕ Bool × S' → F :=
    Sum.elim (r (x ∘ ρ)) fun p => x (.inl (.inr (p.1, .inr p.2)))
  have hφ : ∀ j, depends_on_one_coordinate (φ · j) := by
    rintro (j | j)
    exacts [(hr j).exists_polynomial_lift_with_support ρ, .exists_complex_lattice_realization _]
  have h_loc_24581 (x : ι ⊕ Bool × (S ⊕ S') → F) (u : A → F) : Sum.elim x u ∘ ρ = Sum.elim (x ∘ extend_sum_index) u := by
    ext (j | j) <;> rfl
  refine ⟨S ⊕ S', inferInstance, fun x => ∑ u : modular_matrix_space T → A → F,
    L (fun g => Sum.elim (x g) (u g) ∘ ρ) * B fun g => φ (Sum.elim (x g) (u g)), ?_, ?_, fun x => ⟨?_, ?_⟩,
    fun c hc => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add_left hS _
  · refine ((hL.exists_polynomial_lift_with_support ρ).mul (hB.comp φ hφ)).pol_100.mono (le_of_eq ?_) le_rfl fun _ _ => rfl
    change _ = s + card A + p.s
    omega
  · refine (differential_height_data_sum_le _ _).trans ((sum_le_double_exponential (m := m + p.cm) fun u => ?_).trans (le_of_eq ?_))
    · rw [add_mul]
      exact height_mul_le_pow_add (hn _).1 (h_le_952 _).1
    · rw [add_right_comm]
      rfl
  · change LieSupportProjector 0 (i + (e + p.f670928)) _
    rw [← add_assoc]
    exact LieSupportProjector.pol_100 fun u _ => ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (h_le_952 _).2
  change c + (m + card A + p.cm) * 2 ^ T + DifferentialGeneratingSystem.s ≤ h at hc
  rw [add_mul] at hc
  have first := ((H c (by rw [add_mul] at hc; omega)).generic_point_degree_comparison (modular_matrix_space T → S' → F)).generating_system_reindex (sum_domain_arrow_equiv_prod _ S S')
  have second := ((hR (c + (m + card A) * 2 ^ T) (by omega)).combine_projector_height_bounds
    (fun z (a b : modular_matrix_space T → S → F) (u : modular_matrix_space T → A → F) => L fun g => Sum.elim (polynomial_matrix_induction_step z a b g) (u g))
    (fun z a b u g => r (Sum.elim (polynomial_matrix_induction_step z a b g) (u g))) (fun _ _ _ _ => (hn _).2)
    fun _ _ _ => sum_le_double_exponential fun _ => (hn _).1).generating_system_reindex (sum_domain_arrow_equiv_prod _ S S')
  refine (first.trans (second.congr (fun z a b => ?_) fun _ _ _ => rfl)).congr (fun z a b => ?_) fun z a b => ?_
  · simp only [sum_mul, mul_assoc]
  · rw [sum_domain_equiv_snd_eq, mul_assoc]
  · simp only [φ, h_loc_24581, sum_domain_left_component, Sum.elim_inl, sum_domain_right_component]
lemma Box.use (H : joint_complexity_bound s α a f g) (H' : Box DifferentialGeneratingSystem h i p g) : Box DifferentialGeneratingSystem h i (p + ⟨0, a, s + a, α, 0⟩) f := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  let ρ : ι ⊕ A → (ι ⊕ Bool × Empty) ⊕ A := Sum.map .inl id
  have h_loc_24581 (z : modular_matrix_space T → ι → F) (a b : modular_matrix_space T → Empty → F) (g : modular_matrix_space T) (u : A → F) :
      Sum.elim (polynomial_matrix_induction_step z a b g) u ∘ ρ = Sum.elim (z g) u := by
    ext (j | j) <;> rfl
  refine (Box.exists_log_bound_of_flat (e := 0) (m := 0) (fun x => L fun g => x g ∘ ρ) (fun x => r (x ∘ ρ))
    (fun j => (hr j).exists_polynomial_lift_with_support ρ) ((differential_height_family_condition.finite_family_condition_transfer hL).exists_polynomial_lift_with_support ρ)
    (fun x => ⟨by simpa using (hs _).exists_uniform_weight_power_bound, (hs _).f670928⟩)
    (fun c _ => (frame_kernel_comparison.exists_root_reflection_matrix _).congr (fun _ _ _ => rfl) fun z a b => ?_) H').weighted_complexity_le ?_ (add_comm _ _)
  · simp only [h_loc_24581, e z, Subsingleton.elim a b, indicator_true, mul_one]
  · change 0 + p.f670928 ≤ p.f670928 + 0 ∧ 0 + card A + p.cm ≤ p.cm + a ∧ s + card A + p.s ≤ p.s + (s + a) ∧
      α + p.α ≤ p.α + α ∧ card Empty + p.S ≤ p.S + 0
    rw [Fintype.card_empty]
    omega
lemma Box.both (H : Box DifferentialGeneratingSystem h i p f) (H' : Box DifferentialGeneratingSystem h (i + p.f670928) q g) (hf : ∀ x, is_admissible_scalar (f x)) (hg : ∀ x, is_admissible_scalar (g x))
    (hF : DifferentialGeneratingSystem.Flat i (i + (p.f670928 + q.f670928)) h) : Box DifferentialGeneratingSystem h i (p + q) (both f g) := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  let ρ : ι ⊕ Bool × S → ((ι ⊕ κ) ⊕ Bool × S) ⊕ Empty := fun j => .inl (j.map .inl id)
  have h_loc_24581 (z : modular_matrix_space T → ι ⊕ κ → F) (a b : modular_matrix_space T → S → F) (u : modular_matrix_space T → Empty → F) :
      (fun g j => Sum.elim (polynomial_matrix_induction_step z a b g) (u g) (ρ j)) = polynomial_matrix_induction_step (fun g j => z g (.inl j)) a b := by
    ext g (j | j) <;> rfl
  refine (Box.exists_log_bound_of_flat (A := Empty) (fun x => B fun g j => x g (ρ j)) (fun x j => x (.inl (.inl (.inr j))))
    (fun j => .exists_complex_lattice_realization _) (hB.exists_polynomial_lift_with_support ρ) (fun x => hn _) (fun c hc => ((hR c hc).adjoint_compatibility_of_pos_def (fun z g j => z g (.inl j))
      fun z => hg fun g j => z g (.inr j)).congr (fun z a b => ?_) fun z a b => ?_) H').weighted_complexity_le ?_ rfl
  · exact mul_right_comm _ _ _
  · simp only [h_loc_24581, Fintype.sum_unique]
    rfl
  · change p.f670928 + q.f670928 ≤ p.f670928 + q.f670928 ∧ p.cm + card Empty + q.cm ≤ p.cm + q.cm ∧
      p.s + card Empty + q.s ≤ p.s + q.s ∧ p.α + q.α ≤ p.α + q.α ∧ card S + q.S ≤ p.S + q.S
    rw [Fintype.card_empty]
    omega
lemma Box.generic_point_degree_comparison (H : Box DifferentialGeneratingSystem h i p f) (S : Type) [Fintype S] (hS : p.S ≤ card S) :
    ∃ B : (modular_matrix_space T → ι ⊕ Bool × S → F) → DifferentialHeightData, differential_height_functional_condition (p.s + card S) p.α B ∧
    (∀ x, isi_100 DifferentialGeneratingSystem.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ LieSupportProjector 0 (i + p.f670928) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + DifferentialGeneratingSystem.s ≤ h →
      frame_kernel_comparison DifferentialGeneratingSystem h i p.f670928 c (fun z (a b : modular_matrix_space T → S → F) => f z * algebraic_independent_of_adjoin_eq_top (a = b)) fun z a b => B (polynomial_matrix_induction_step z a b) := by
  obtain ⟨S₀, _, B, h_loc_5334, hB, hn, hR⟩ := H
  obtain ⟨emb⟩ : Nonempty (S₀ ↪ S) := Function.Embedding.nonempty_of_card_le (h_loc_5334.trans hS)
  let R := {s // s ∉ Set.range emb}
  let e : S₀ ⊕ R ≃ S := (Equiv.sumCongr emb.toEquivRange (.refl R)).trans (.sumCompl _)
  let ρ : ι ⊕ Bool × S₀ → ι ⊕ Bool × S := Sum.map id (Prod.map id fun s => e (.inl s))
  let E : (modular_matrix_space T → S → F) ≃ (modular_matrix_space T → S₀ → F) × (modular_matrix_space T → R → F) :=
    (Equiv.piCongrRight fun _ => e.symm.arrowCongr (.refl F)).trans (sum_domain_arrow_equiv_prod _ S₀ R)
  have h_loc_24581 (z : modular_matrix_space T → ι → F) (a b : modular_matrix_space T → S → F) :
      (fun g j => polynomial_matrix_induction_step z a b g (ρ j)) = polynomial_matrix_induction_step z (E a).1 (E b).1 := by
    ext g (j | ⟨_ | _, s⟩) <;> rfl
  refine ⟨fun x => B (fun g j => x g (ρ j)) * algebraic_independent_of_adjoin_eq_top ((fun g (s : R) => x g (.inr (false, e (.inr s)))) =
    fun g s => x g (.inr (true, e (.inr s)))), ?_, fun x => ⟨?_, (hn _).2.mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928⟩, fun c hc => ?_⟩
  · exact ((hB.exists_polynomial_lift_with_support ρ).mul (coordinate_equality_condition _ _)).mono (Nat.add_le_add_left (Fintype.card_subtype_le _) _) le_rfl
      fun _ _ => rfl
  · exact height_mul_le_pow_add (m := 0) (hn _).1 (by simpa using integral_bound_le_one _)
  · refine (((hR c hc).generic_point_degree_comparison (modular_matrix_space T → R → F)).generating_system_reindex E).congr (fun z a b => ?_) fun z a b => ?_
    · rw [mul_assoc, indicator_mul_indicator, ← Prod.ext_iff, E.apply_eq_iff_eq]
    · simp only [h_loc_24581]
      rfl
end

end
end Ari_102.PolynomialEliminationData
