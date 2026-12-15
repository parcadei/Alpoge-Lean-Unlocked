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
  ∃ (S : Type) (_ : Fintype S) (B : (modular_matrix_space T → ι ⊕ Bool × S → F) → DifferentialHeightData),
    card S ≤ p.S ∧ differential_height_functional_condition p.s p.α B ∧
    (∀ x, isi_100 DifferentialGeneratingSystem.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ LieSupportProjector 0 (i + p.f670928) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + DifferentialGeneratingSystem.s ≤ h →
      frame_kernel_comparison DifferentialGeneratingSystem h i p.f670928 c (fun z (a b : modular_matrix_space T → S → F) => f z * algebraic_independent_of_adjoin_eq_top (a = b))
        fun z a b => B (polynomial_matrix_induction_step z a b)

def joint_complexity_bound (s α a : ℕ) (f : (modular_matrix_space T → ι → F) → DifferentialHeightData) (g : (modular_matrix_space T → κ → F) → DifferentialHeightData) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (modular_matrix_space T → ι ⊕ A → F) → DifferentialHeightData) (r : (ι ⊕ A → F) → κ → F),
    card A ≤ a ∧
    @differential_height_functional_condition Val.aeval_zero_of_universal_vanishing _ _ s α L ∧ (∀ x, is_admissible_scalar (L x)) ∧ (∀ k, depends_on_one_coordinate (r · k)) ∧
    ∀ x, f x = ∑ u : modular_matrix_space T → A → F,
      L (fun g => Sum.elim (x g) (u g)) * g fun h => r (Sum.elim (x h) (u h))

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
def weighted_norm_bound (W N τ v : ℕ) : Prop :=
  ∀ (Q J PrimeAdicLiftingHypotheses Kv : Type) [Fintype Q] [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card PrimeAdicLiftingHypotheses ≤ τ → card Kv ≤ v →
    Box DifferentialGeneratingSystem h i p (modular_differential_height (T := T) (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
def finite_size_condition_1 (W N b : ℕ) : Prop := ∀ (Q J PrimeAdicLiftingHypotheses Kv : Type) [Fintype Q] [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card PrimeAdicLiftingHypotheses + card Kv ≤ b →
    Box DifferentialGeneratingSystem h i p (differential_height_of_family (T := T) (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
def fin_108 (N τ v : ℕ) : Prop := ∀ (J PrimeAdicLiftingHypotheses Kv : Type) [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv],
  card J ≤ N → card PrimeAdicLiftingHypotheses ≤ τ → card Kv ≤ v →
    Box DifferentialGeneratingSystem h i p (indexed_differential_height_data (T := T) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
end

def frame_parameter_condition (V : Val) (DifferentialGeneratingSystem : Frame) (x C T h i₀ i₁ v₀ K n : ℕ) : Prop :=
  DifferentialGeneratingSystem.Flat i₀ i₁ h ∧ DifferentialGeneratingSystem.Δ ≤ v₀ * 2 ^ T ∧ 10 ^ 8 ≤ T ∧ 0 < n ∧ n ≤ T ∧ 0 < K ∧
    ∃ C₀ C₀' β φ, sign_labeling_condition (x + 1) K C₀ C₀' β n φ ∧
    (∀ j, i₀ ≤ j → j < i₁ → V.BaseChangeCompatibility j φ) ∧ 256 * C * h ≤ C₀ * v₀ * 2 ^ T ∧ 512 * C ^ 2 ≤ C₀ ∧
    256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀' ∧ (C₀ + C₀' + β) * n ≤ DifferentialGeneratingSystem.D

private lemma FiniteCountingParameters.counting_parameters_add (p q : FiniteCountingParameters) :
    p + q = ⟨p.f670928 + q.f670928, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩ := rfl

section
variable {s s' α α' a a' : ℕ} {f : (modular_matrix_space T → ι → F) → DifferentialHeightData} {g : (modular_matrix_space T → κ → F) → DifferentialHeightData}
  {k : (modular_matrix_space T → κ' → F) → DifferentialHeightData}
lemma joint_complexity_bound.mono (H : joint_complexity_bound s α a f g) (h1 : s ≤ s') (h2 : α ≤ α') (h3 : a ≤ a') :
    joint_complexity_bound s' α' a' f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  letI := Val.aeval_zero_of_universal_vanishing
  exact ⟨A, _, L, r, hA.trans h3, hL.mono h1 h2 fun _ _ => rfl, hs, hr, e⟩
lemma joint_complexity_bound.trans (H : joint_complexity_bound s α a f g) (H' : joint_complexity_bound s' α' a' g k) :
    joint_complexity_bound (s + s') (α + α') (a + a') f k := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  letI := Val.aeval_zero_of_universal_vanishing
  have hφ : ∀ j, depends_on_one_coordinate ((fun y : ι ⊕ A ⊕ A' → F =>
      Sum.elim (r (y ∘ Sum.map id .inl)) ((y ∘ Sum.inr) ∘ Sum.inr)) · j) := fun
    | .inl j => (hr j).exists_polynomial_lift_with_support _
    | .inr b => depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr (Sum.inr b) : ι ⊕ A ⊕ A')
  have hX : ∀ (x : ι → F) (u : A → F) (u' : A' → F),
      Sum.elim x (Sum.elim u u') ∘ Sum.map id .inl = Sum.elim x u := fun x u u' => by
    funext j; rcases j with _ | _ <;> rfl
  refine ⟨A ⊕ A', inferInstance, fun z => L (fun g => z g ∘ Sum.map id .inl) *
      L' fun g => Sum.elim (r (z g ∘ Sum.map id .inl)) ((z g ∘ Sum.inr) ∘ Sum.inr),
    fun y => r' (Sum.elim (r (y ∘ Sum.map id .inl)) ((y ∘ Sum.inr) ∘ Sum.inr)),
    by rw [Fintype.card_sum]; omega, (hL.exists_polynomial_lift_with_support _).mul (hL'.comp _ hφ), fun x => (hs _).mul (hs' _),
    fun j => depends_on_one_coordinate_comp (hr' j) hφ, fun x => ?_⟩
  rw [e, sum_fun_sum_equiv]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [e', Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' _ => ?_
  simp only [hX, mul_assoc]
  rfl
lemma joint_complexity_bound.comp (r : (ι → F) → κ → F) (hr : ∀ j, depends_on_one_coordinate (r · j)) :
    joint_complexity_bound 0 0 0 (fun x => g fun h => r (x h)) g := by
  letI := Val.aeval_zero_of_universal_vanishing
  refine ⟨Empty, inferInstance, fun x => ∏ g : modular_matrix_space T, (1 : DifferentialHeightData), fun y => r (y ∘ Sum.inl), by simp,
    differential_height_family_condition.exists_column_choice_for_det_product joint_weight_filtration_one, fun _ => is_admissible_scalar.witt_filtration_finset_prod fun _ => is_admissible_scalar.tendsto_of_flat_valuation_transfer, fun k => (hr k).exists_polynomial_lift_with_support _, fun x => ?_⟩
  simp [Fintype.sum_unique]
variable [V : Val] [Fintype ι] [Fintype κ] {DifferentialGeneratingSystem : Frame} {h i i₁ : ℕ} {p q : FiniteCountingParameters}
private lemma Box.weighted_complexity_le (H : Box DifferentialGeneratingSystem h i p f) (e : p.Le q) (he : q.f670928 = p.f670928) : Box DifferentialGeneratingSystem h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  have hc : p.cm * 2 ^ T ≤ q.cm * 2 ^ T := Nat.mul_le_mul_right _ e.2.1
  exact ⟨S, _, B, hS.trans e.2.2.2.2, hB.mono e.2.2.1 e.2.2.2.1 fun _ _ => rfl, fun x =>
    ⟨(hn x).1.trans (pow_le_pow_right₀ (by norm_num) hc), he ▸ (hn x).2⟩,
    fun c hc' => he ▸ hR c (by omega)⟩
lemma Box.mono (H : Box DifferentialGeneratingSystem h i p f) (e : p.Le q) (hF : DifferentialGeneratingSystem.Flat i (i + q.f670928) h) :
    Box DifferentialGeneratingSystem h i q f := by
  have e1 := e.1
  refine Box.weighted_complexity_le (p := {p with f670928 := q.f670928}) ?_ ⟨le_rfl, e.2⟩ rfl
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  refine ⟨S, _, B, hS, hB, fun x => ⟨(hn x).1, (hn x).2.mono le_rfl (by dsimp only; omega)⟩,
    fun c hc => ?_⟩
  have hk : q.f670928 = p.f670928 + (q.f670928 - p.f670928) := by omega
  show frame_kernel_comparison DifferentialGeneratingSystem h i q.f670928 c _ _
  rw [hk]
  exact (hR c hc).trans (frame_kernel_comparison.prime_measure_scale_estimate (hF.fg_adjoin_and_is_transcendence_basis (by omega) (by omega) (by omega)) fun z a b => (hn _).2)
lemma Box.congr {f'} (H : Box DifferentialGeneratingSystem h i p f) (e : ∀ x, f' x = f x) : Box DifferentialGeneratingSystem h i p f' := by
  rwa [show f' = f from funext e]
lemma Box.reindex_bounded_family (H : @differential_height_functional_condition Val.aeval_zero_of_universal_vanishing _ _ s α f) (hf : ∀ x, is_admissible_scalar (f x)) :
    Box DifferentialGeneratingSystem h i ⟨0, 0, s, α, 0⟩ f := by
  refine ⟨Empty, inferInstance, fun z => f fun g i => z g (.inl i), by simp, (differential_height_family_condition.finite_family_condition_transfer H).exists_polynomial_lift_with_support _,
    fun x => ⟨by simpa using (hf _).exists_uniform_weight_power_bound, (hf _).f670928⟩, fun c _ =>
      (frame_kernel_comparison.exists_root_reflection_matrix (fun z (a b : modular_matrix_space T → Empty → F) => f z)).congr
        (fun z a b => by simp [Subsingleton.elim a b]) fun _ _ _ => rfl⟩

section
variable {S S' : Type}
private def extend_sum_index : ι ⊕ Bool × S → ι ⊕ Bool × (S ⊕ S') := Sum.map id (Prod.map id .inl)
omit V in
private lemma sum_domain_left_component (z : modular_matrix_space T → ι → F) (a b : modular_matrix_space T → S ⊕ S' → F) (g : modular_matrix_space T) :
    polynomial_matrix_induction_step z a b g ∘ extend_sum_index = polynomial_matrix_induction_step z (sum_domain_arrow_equiv_prod _ S S' a).1 (sum_domain_arrow_equiv_prod _ S S' b).1 g := by
  funext j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
omit V in
private lemma sum_domain_right_component (w : modular_matrix_space T → κ → F) (z : modular_matrix_space T → ι → F) (a b : modular_matrix_space T → S ⊕ S' → F) :
    (fun g => Sum.elim (w g) fun p : Bool × S' => polynomial_matrix_induction_step z a b g (.inr (p.1, .inr p.2))) =
      polynomial_matrix_induction_step w (sum_domain_arrow_equiv_prod _ S S' a).2 (sum_domain_arrow_equiv_prod _ S S' b).2 := by
  funext g j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
end

lemma Box.exists_log_bound_of_flat {S A : Type} [Fintype S] [Fintype A] {e m : ℕ}
    (L : (modular_matrix_space T → (ι ⊕ Bool × S) ⊕ A → F) → DifferentialHeightData)
    (r : ((ι ⊕ Bool × S) ⊕ A → F) → κ → F) (hr : ∀ j, depends_on_one_coordinate (r · j)) (hL : differential_height_functional_condition s α L)
    (hn : ∀ x, isi_100 DifferentialGeneratingSystem.D (L x) ≤ 2 ^ (m * 2 ^ T) ∧ LieSupportProjector 0 (i + e) (L x))
    (H : ∀ c, c + m * 2 ^ T + DifferentialGeneratingSystem.s ≤ h →
      frame_kernel_comparison DifferentialGeneratingSystem h i e c (fun z (a b : modular_matrix_space T → S → F) => f z * algebraic_independent_of_adjoin_eq_top (a = b))
      fun z a b => ∑ u : modular_matrix_space T → A → F, L (fun g => Sum.elim (polynomial_matrix_induction_step z a b g) (u g)) *
        g fun h => r (Sum.elim (polynomial_matrix_induction_step z a b h) (u h))) (H' : Box DifferentialGeneratingSystem h (i + e) p g) :
    Box DifferentialGeneratingSystem h i (⟨e, m + card A, s + card A, α, card S⟩ + p) f := by
  obtain ⟨S', _, B, hS', hB, hn', hR⟩ := H'
  have hφ : ∀ j, depends_on_one_coordinate ((fun y : (ι ⊕ Bool × (S ⊕ S')) ⊕ A → F =>
      Sum.elim (r (y ∘ Sum.map extend_sum_index id)) fun q : Bool × S' => y (.inl (.inr (q.1, .inr q.2))))
        · j) := fun
    | .inl j => (hr j).exists_polynomial_lift_with_support _
    | .inr q => depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inl (.inr (q.1, .inr q.2)) : (ι ⊕ Bool × (S ⊕ S')) ⊕ A)
  have e1 : (m + card A + p.cm) * 2 ^ T = m * 2 ^ T + card A * 2 ^ T + p.cm * 2 ^ T := by ring
  have e2 : (m + card A) * 2 ^ T = m * 2 ^ T + card A * 2 ^ T := by ring
  refine ⟨S ⊕ S', inferInstance, fun x => ∑ u : modular_matrix_space T → A → F,
      L (fun g => Sum.elim (x g) (u g) ∘ Sum.map extend_sum_index id) *
      B fun g => Sum.elim (r (Sum.elim (x g) (u g) ∘ Sum.map extend_sum_index id))
        fun q => x g (.inr (q.1, .inr q.2)),
    by simp only [FiniteCountingParameters.counting_parameters_add, Fintype.card_sum]; omega,
    ((hL.exists_polynomial_lift_with_support _).mul (hB.comp _ hφ)).pol_100.mono (by simp only [FiniteCountingParameters.counting_parameters_add]; omega)
      (by simp only [FiniteCountingParameters.counting_parameters_add]; omega) fun _ _ => rfl,
    fun x => ⟨?_, LieSupportProjector.pol_100 fun u _ => ((hn _).2.mono le_rfl (by simp only [FiniteCountingParameters.counting_parameters_add]; omega)).mul
      ((hn' _).2.mono le_rfl (by simp only [FiniteCountingParameters.counting_parameters_add]; omega))⟩, fun c hc => ?_⟩
  · refine (differential_height_data_sum_le _ _).trans ((sum_le_double_exponential (m := m + p.cm) fun u =>
      (height_mul_le_pow_add (hn _).1 (hn' _).1).trans_eq (by rw [add_mul])).trans_eq ?_)
    simp only [FiniteCountingParameters.counting_parameters_add]
    rw [Nat.add_right_comm m]
  have hc' : c + (m + card A + p.cm) * 2 ^ T + DifferentialGeneratingSystem.s ≤ h := by simpa only [FiniteCountingParameters.counting_parameters_add] using hc
  have h1 := ((H c (by omega)).generic_point_degree_comparison (modular_matrix_space T → S' → F)).generating_system_reindex (sum_domain_arrow_equiv_prod (modular_matrix_space T) S S')
  have h2 := ((hR (c + (m + card A) * 2 ^ T) (by omega)).combine_projector_height_bounds
    (fun z (a b : modular_matrix_space T → S → F) (u : modular_matrix_space T → A → F) => L fun g => Sum.elim (polynomial_matrix_induction_step z a b g) (u g))
    (fun z a b u g => r (Sum.elim (polynomial_matrix_induction_step z a b g) (u g))) (fun _ _ _ _ => (hn _).2)
    fun _ _ _ => sum_le_double_exponential fun _ => (hn _).1).generating_system_reindex (sum_domain_arrow_equiv_prod (modular_matrix_space T) S S')
  refine (h1.trans (h2.congr (fun z a b => by simp only [Finset.sum_mul, mul_assoc])
    fun _ _ _ => rfl)).congr
    (fun z a b => by rw [sum_domain_equiv_snd_eq, mul_assoc]) fun z a b => ?_
  have hX : ∀ g (u : A → F), Sum.elim (polynomial_matrix_induction_step z a b g) u ∘ Sum.map extend_sum_index id =
      Sum.elim (polynomial_matrix_induction_step z (sum_domain_arrow_equiv_prod _ S S' a).1 (sum_domain_arrow_equiv_prod _ S S' b).1 g) u := fun g u => by
    funext j; rcases j with (_ | ⟨_ | _, _⟩) | _ <;> rfl
  simp only [hX]
  rfl
lemma Box.use (H : joint_complexity_bound s α a f g) (H' : Box DifferentialGeneratingSystem h i p g) :
    Box DifferentialGeneratingSystem h i (p + ⟨0, a, s + a, α, 0⟩) f := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine Box.weighted_complexity_le (Box.exists_log_bound_of_flat (S := Empty) (e := 0) (m := 0)
    (fun x => L fun g => x g ∘ Sum.map Sum.inl id)
    (fun y => r (y ∘ Sum.map Sum.inl id)) (fun j => (hr j).exists_polynomial_lift_with_support _) ((differential_height_family_condition.finite_family_condition_transfer hL).exists_polynomial_lift_with_support _)
    (fun x => ⟨by simpa using (hs _).exists_uniform_weight_power_bound, (hs _).f670928⟩)
    (fun c _ => (frame_kernel_comparison.exists_root_reflection_matrix _).congr (fun z a b => ?_) fun _ _ _ => rfl) H') ?_ ?_
  · have hX : ∀ g (u : A → F), Sum.elim (polynomial_matrix_induction_step z a b g) u ∘ Sum.map Sum.inl id = Sum.elim (z g) u :=
        fun g u => by
      funext j; rcases j with _ | _ <;> rfl
    simp only [hX]
    rw [e, Subsingleton.elim a b]
    simp
  · simp only [FiniteCountingParameters.Le, FiniteCountingParameters.counting_parameters_add, Fintype.card_empty]; omega
  · simp only [FiniteCountingParameters.counting_parameters_add]; omega
lemma Box.both (H : Box DifferentialGeneratingSystem h i p f) (H' : Box DifferentialGeneratingSystem h (i + p.f670928) q g) (hf : ∀ x, is_admissible_scalar (f x))
    (hg : ∀ x, is_admissible_scalar (g x)) (hF : DifferentialGeneratingSystem.Flat i (i + (p.f670928 + q.f670928)) h) :
    Box DifferentialGeneratingSystem h i (p + q) (both f g) := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  refine Box.weighted_complexity_le (Box.exists_log_bound_of_flat (A := Empty) (S := S) (e := p.f670928) (m := p.cm)
    (fun x => B fun g => (x g ∘ Sum.inl) ∘ Sum.map Sum.inl id) (fun y k => y (.inl (.inl (.inr k))))
    (fun k => depends_on_one_coordinate.exists_complex_lattice_realization _) (hB.exists_polynomial_lift_with_support _) (fun x => hn _)
    (fun c hc => ((hR c hc).adjoint_compatibility_of_pos_def (fun z g i => z g (.inl i))
      (M := fun z => g fun g' k => z g' (.inr k))
      fun _ => hg _).congr (fun z a b => ?_) fun z a b => ?_) H') ?_ ?_
  all_goals first
    | (simp only [PolynomialEliminationData.both]; exact mul_right_comm _ _ _)
    | (simp only [FiniteCountingParameters.Le, FiniteCountingParameters.counting_parameters_add, Fintype.card_empty]; omega)
    | (simp only [FiniteCountingParameters.counting_parameters_add]; done)
    | (rw [Fintype.sum_unique]; congr 2; funext g j; rcases j with _ | _ <;> rfl)
lemma Box.generic_point_degree_comparison (H : Box DifferentialGeneratingSystem h i p f) (S : Type) [Fintype S] (hS : p.S ≤ card S) :
    ∃ B : (modular_matrix_space T → ι ⊕ Bool × S → F) → DifferentialHeightData, differential_height_functional_condition (p.s + card S) p.α B ∧
    (∀ x, isi_100 DifferentialGeneratingSystem.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ LieSupportProjector 0 (i + p.f670928) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + DifferentialGeneratingSystem.s ≤ h →
      frame_kernel_comparison DifferentialGeneratingSystem h i p.f670928 c (fun z (a b : modular_matrix_space T → S → F) => f z * algebraic_independent_of_adjoin_eq_top (a = b))
        fun z a b => B (polynomial_matrix_induction_step z a b) := by
  obtain ⟨S₀, _, B, h_loc_5334, hB, hn, hR⟩ := H
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (h_loc_5334.trans hS)
  let E : (modular_matrix_space T → S → F) ≃ (modular_matrix_space T → S₀ → F) × (modular_matrix_space T → {s // s ∉ Set.range em} → F) :=
    (Equiv.piCongrRight fun _ => Equiv.arrowCongr ((Equiv.sumCongr em.toEquivRange
      (Equiv.refl _)).trans (Equiv.sumCompl _)).symm (Equiv.refl F)).trans (sum_domain_arrow_equiv_prod _ _ _)
  refine ⟨fun x => B (fun g => x g ∘ Sum.map id (Prod.map id em)) *
      algebraic_independent_of_adjoin_eq_top ((fun g (s : {s // s ∉ Set.range em}) => x g (.inr (false, s.1))) =
        fun g s => x g (.inr (true, s.1))),
    ((hB.exists_polynomial_lift_with_support _).mul (coordinate_equality_condition _ _)).mono
      (by have := Fintype.card_subtype_le (· ∉ Set.range em); omega) le_rfl fun _ _ => rfl,
    fun x => ⟨(height_mul_le_pow_add (hn _).1 ((integral_bound_le_one _).trans_eq (pow_zero (2 : ℝ)).symm)).trans_eq
      (by rw [add_zero]), (hn _).2.mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928⟩,
    fun c hc => (((hR c hc).generic_point_degree_comparison (modular_matrix_space T → {s // s ∉ Set.range em} → F)).generating_system_reindex E).congr
      (fun z a b => ?_) fun z a b => ?_⟩
  · simp only [E, Equiv.trans_apply]
    rw [mul_assoc, ← sum_domain_equiv_snd_eq, EmbeddingLike.apply_eq_iff_eq]
  · dsimp only
    congr 2
    funext g j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
end

end
end Ari_102.PolynomialEliminationData
