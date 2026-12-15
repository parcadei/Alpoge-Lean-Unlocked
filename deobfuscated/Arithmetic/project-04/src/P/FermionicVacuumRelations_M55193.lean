module

public import P.PadicComplexValuation_M36468
public import P.ProjectiveGeneratorsTrdegBound_M88508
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

def FermionicVacuumRelations [Val] (DifferentialGeneratingSystem : Frame) (i c : ℕ) (p : FiniteCountingParameters) [Fintype ι] (f : (modular_matrix_space T → ι → F) → DifferentialHeightData)
    (g : (modular_matrix_space T → κ → F) → DifferentialHeightData) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (modular_matrix_space T → ι ⊕ A → F) → DifferentialHeightData) (r : (ι ⊕ A → F) → κ → F), card A ≤ p.S ∧
    differential_height_functional_condition p.s p.α L ∧ (∀ x, isi_100 DifferentialGeneratingSystem.D (L x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ LieSupportProjector 0 (i + p.f670928) (L x)) ∧ (∀ k, depends_on_one_coordinate (r · k)) ∧
    ∀ h, frame_kernel_comparison DifferentialGeneratingSystem h i p.f670928 c (fun z (_ _ : Unit) => f z) fun z _ _ => ∑ u : modular_matrix_space T → A → F,
      L (fun g => Sum.elim (z g) (u g)) * g fun h => r (Sum.elim (z h) (u h))

private lemma depends_on_one_coordinate_comp_1 {φ : (κ → F) → F} {r : (ι → F) → κ → F} (hφ : depends_on_one_coordinate φ) (hr : ∀ k, depends_on_one_coordinate (r · k)) :
    depends_on_one_coordinate fun x => φ (r x) := by
  obtain ⟨k, ψ, e⟩ := hφ
  simpa only [e] using (hr k).map ψ

private lemma binary_function_space_card_le {A : Type} [Fintype A] {a : ℕ} (h : card A ≤ a) :
    card (modular_matrix_space T → A → F) ≤ 2 ^ (a * 2 ^ T) := by
  have : card (modular_matrix_space T → A → F) = 2 ^ (card A * 2 ^ T) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
  rw [this]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ h)

private lemma sum_norm_le_pow {A : Type} [Fintype A] {D a m : ℕ} (h : card A ≤ a) {w : (modular_matrix_space T → A → F) → DifferentialHeightData}
    (hw : ∀ u, isi_100 D (w u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, isi_100 D (w u) ≤ 2 ^ ((a + m) * 2 ^ T) := by
  rw [add_mul]
  exact sum_size_le_pow_two (binary_function_space_card_le h) hw

private lemma scaled_power_le_two_pow {m m' : ℕ} (h : m ≤ m') : (2 : ℝ) ^ (m * 2 ^ T) ≤ 2 ^ (m' * 2 ^ T) :=
  pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ h)

private lemma frame_kernel_comparison.differential_height_comparison_1 {DifferentialGeneratingSystem : Frame} {h i k c m : ℕ} {Z Z' A : Type} [Fintype Z] [Fintype Z'] [Fintype A]
    {Φ Φ' : Z → DifferentialHeightData} (H : frame_kernel_comparison DifferentialGeneratingSystem h i k (c + m) (fun z (_ _ : Unit) => Φ z) fun z _ _ => Φ' z) (M : Z' → A → DifferentialHeightData)
    (r : Z' → A → Z) (he : ∀ z y, LieSupportProjector 0 i (M z y)) (hn : ∀ z, ∑ y, isi_100 DifferentialGeneratingSystem.D (M z y) ≤ 2 ^ m) :
    frame_kernel_comparison DifferentialGeneratingSystem h i k c (fun z (_ _ : Unit) => ∑ y, M z y * Φ (r z y)) fun z _ _ => ∑ y, M z y * Φ' (r z y) :=
  (H.combine_projector_height_bounds (T' := Unit) (fun z _ _ => M z) (fun z _ _ => r z) (fun z _ _ => he z) fun z _ _ => hn z).generating_system_reindex
    (Equiv.punitProd Unit).symm

private lemma Box.box_mono_of_eq [Val] [Fintype ι] {DifferentialGeneratingSystem : Frame} {h i : ℕ} {p q : FiniteCountingParameters} {f : (modular_matrix_space T → ι → F) → DifferentialHeightData}
    (H : Box DifferentialGeneratingSystem h i p f) (h0 : p.f670928 = q.f670928) (e : p.Le q) : Box DifferentialGeneratingSystem h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := e
  refine ⟨S, _, B, hS.trans finite_prime_condition_of_max_valuation_diff, hB.mono e2 spe_100 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (scaled_power_le_two_pow e1), h0 ▸ (hn x).2⟩, fun c hc => h0 ▸ hR c ?_⟩
  have := Nat.mul_le_mul_right (2 ^ T) e1
  omega

section
variable [V : Val] [Fintype ι] [Fintype κ] [Fintype κ'] {DifferentialGeneratingSystem : Frame} {i c c' s α a : ℕ} {p q : FiniteCountingParameters}
  {f : (modular_matrix_space T → ι → F) → DifferentialHeightData} {g : (modular_matrix_space T → κ → F) → DifferentialHeightData} {k : (modular_matrix_space T → κ' → F) → DifferentialHeightData}
lemma FermionicVacuumRelations.mono (H : FermionicVacuumRelations DifferentialGeneratingSystem i c p f g) (hc : c' ≤ c) (h0 : p.f670928 = q.f670928) (h : p.Le q) : FermionicVacuumRelations DifferentialGeneratingSystem i c' q f g := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨-, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := h
  exact ⟨A, _, L, r, hA.trans finite_prime_condition_of_max_valuation_diff, hL.mono e2 spe_100 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (scaled_power_le_two_pow e1), h0 ▸ (hn x).2⟩, hr, fun h => h0 ▸ (hR h).mono hc⟩

lemma FermionicVacuumRelations.reindex_bounded_family (H : joint_complexity_bound s α a f g) : FermionicVacuumRelations DifferentialGeneratingSystem i c ⟨0, 0, s, α, a⟩ f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  exact ⟨A, _, L, r, hA, differential_height_family_condition.lift' (V := Val.aeval_zero_of_universal_vanishing) (fun t => Empty.elim t) hL,
    fun x => ⟨by simpa using (hs x).exists_uniform_weight_power_bound, (hs x).f670928⟩, hr,
    fun h => (frame_kernel_comparison.exists_root_reflection_matrix _).congr (fun z _ _ => e z) fun _ _ _ => rfl⟩

lemma FermionicVacuumRelations.trans (H : FermionicVacuumRelations DifferentialGeneratingSystem i c p f g) (H' : FermionicVacuumRelations DifferentialGeneratingSystem (i + p.f670928) (c + (p.S + p.cm) * 2 ^ T) q g k) :
    FermionicVacuumRelations DifferentialGeneratingSystem i c (p + q) f k := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hn', hr', hR'⟩ := H'
  let fst (x : ι ⊕ A ⊕ A' → F) (j : ι ⊕ A) : F := x (j.map id .inl)
  let snd (x : ι ⊕ A ⊕ A' → F) : κ ⊕ A' → F := Sum.elim (r (fst x)) fun j => x (.inr (.inr j))
  have h_loc_24699 z u v : fst (Sum.elim z (Sum.elim u v)) = Sum.elim z u := by ext (j | j) <;> rfl
  have h_loc_16910 z u v : snd (Sum.elim z (Sum.elim u v)) = Sum.elim (r (Sum.elim z u)) v := by
    simp only [snd, h_loc_24699, Sum.elim_inr]
  have h_loc_3984 : ∀ j, depends_on_one_coordinate (snd · j) := by
    rintro (j | j)
    exacts [(hr j).exists_polynomial_lift_with_support _, .exists_complex_lattice_realization _]
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => fst (x g)) * L' fun g => snd (x g), fun x => r' (snd x), ?_,
    (hL.exists_polynomial_lift_with_support _).mul (hL'.comp snd h_loc_3984), fun x => ⟨?_, ?_⟩, fun j => depends_on_one_coordinate_comp_1 (hr' j) h_loc_3984, fun h => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add hA hA'
  · exact (height_mul_le_pow_add (hn _).1 (hn' _).1).trans (le_of_eq (by rw [← add_mul]; rfl))
  · show LieSupportProjector 0 (i + (p.f670928 + q.f670928)) _
    rw [← add_assoc]
    exact ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (hn' _).2
  · have second := (hR' h).differential_height_comparison_1
      (fun (z : modular_matrix_space T → ι → F) (u : modular_matrix_space T → A → F) => L fun g => Sum.elim (z g) (u g))
      (fun z u g => r (Sum.elim (z g) (u g))) (fun z u => (hn _).2) fun z => sum_norm_le_pow hA fun u => (hn _).1
    refine ((hR h).trans second).congr (fun _ _ _ => rfl) fun z _ _ => ?_
    simp only [sum_fun_sum_equiv, h_loc_24699, h_loc_16910, mul_sum, mul_assoc]

lemma FermionicVacuumRelations.both (H : FermionicVacuumRelations DifferentialGeneratingSystem i c p f g) (hk : ∀ x, is_admissible_scalar (k x)) : FermionicVacuumRelations DifferentialGeneratingSystem i c p (both k f) (both k g) := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  let own (x : (κ' ⊕ ι) ⊕ A → F) (j : ι ⊕ A) : F := x (j.map .inr id)
  have h_loc_6319 z u : own (Sum.elim z u) = Sum.elim (fun j => z (.inr j)) u := by ext (j | j) <;> rfl
  refine ⟨A, _, fun x => L fun g => own (x g), fun x => Sum.elim (fun j => x (.inl (.inl j))) (r (own x)), hA,
    hL.exists_polynomial_lift_with_support _, fun x => hn _, ?_, fun h => ?_⟩
  · rintro (j | j)
    exacts [.exists_complex_lattice_realization _, (hr j).exists_polynomial_lift_with_support _]
  · have extend_valuation_transfer := frame_kernel_comparison.differential_height_comparison_1 (c := c) (m := 0) (hR h)
      (fun (z : modular_matrix_space T → κ' ⊕ ι → F) (_ : Unit) => k fun g j => z g (.inl j)) (fun z _ g j => z g (.inr j))
      (fun z _ => (hk _).f670928) fun z => by simpa using (hk _).exists_uniform_weight_power_bound
    refine extend_valuation_transfer.congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp only [PolynomialEliminationData.both, Fintype.sum_unique]
    · simp only [PolynomialEliminationData.both, Fintype.sum_unique, h_loc_6319, Sum.elim_inl, Sum.elim_inr, mul_sum, mul_left_comm]
end

lemma joint_differential_height_bound (𝓛 : FiniteAdditiveEncoding) (Φ : (modular_matrix_space 𝓛.T → 𝓛.complex_parameter_condition_1 × 𝓛.differential_family_bound → F) → DifferentialHeightData) :
    joint_complexity_bound (card 𝓛.complex_parameter_condition_1 * card 𝓛.EvenHeightInequalities * 2 ^ (𝓛.l + 1)) 0 (card 𝓛.complex_parameter_condition_1 * card 𝓛.EvenHeightInequalities * 2 ^ (𝓛.l + 1)) (𝓛.one_le_valuation_of_integral_ratios Φ)
      (both (indexed_differential_height_data (J := 𝓛.complex_scalar_tuple_condition) (PrimeAdicLiftingHypotheses := 𝓛.PrimeAdicLiftingHypotheses) (Kv := modular_matrix_space (𝓛.l + 1))) Φ) := by
  let A := (𝓛.complex_parameter_condition_1 × 𝓛.EvenHeightInequalities) × modular_matrix_space (𝓛.l + 1)
  have hA : card A = card 𝓛.complex_parameter_condition_1 * card 𝓛.EvenHeightInequalities * 2 ^ (𝓛.l + 1) := by
    simp only [A, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨A, inferInstance,
    fun x => ∏ g, algebraic_independent_of_adjoin_eq_top (∀ a : A, x g (.inl (.inl (.inr (.inl a.1, .inl true)))) = 0 → x g (.inr a) = 0),
    fun x => Sum.elim
      (fun p => p.2.elim (fun k => x (.inl (.inl (.inr (p.1, k)))))
        (𝓛.modular_coordinate_value (fun j => x (.inl j)) (fun a => x (.inr a)) p.1))
      fun p => p.2.elim (fun k => x (.inl (.inl (.inl (p.1, k))))) fun s => x (.inr ((p.1, s.1), s.2)),
    hA.le, ?_, fun x => is_admissible_scalar.witt_filtration_finset_prod fun g => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _, ?_, fun x => ?_⟩
  · let _ := Val.aeval_zero_of_universal_vanishing
    have v (j : 𝓛.IterateGrowthBounds ⊕ A) : depends_on_one_coordinate fun x : 𝓛.IterateGrowthBounds ⊕ A → F => x j := .exists_complex_lattice_realization j
    exact differential_height_family_condition.exists_column_choice_for_det_product (growth_le_of_power_bound (joint_weight_filtration_forall fun a : A => joint_weight_filtration_ternary (v (.inl (.inl (.inr (.inl a.1, .inl true))))) (v (.inr a))
      (v (.inr a)) fun b w _ => b = 0 → w = 0) (by rw [hA, mul_one]))
  · rintro (⟨s | q | u, k | j⟩ | ⟨w, k | s⟩) <;> exact .exists_complex_lattice_realization _
  · simp only [FiniteAdditiveEncoding.one_le_valuation_of_integral_ratios, both, indexed_differential_height_data, prod_indicator_eq_indicator_forall, A, Prod.forall, Sum.elim_inl, Sum.elim_inr]

def differential_counting_bound [Val] (DifferentialGeneratingSystem : Frame) (𝓛 : FiniteAdditiveEncoding) (E : (𝓛.differential_family_bound → F) → DifferentialHeightData) (h i₁ k₁ c m i₂ r : ℕ) (p : FiniteCountingParameters) : Prop :=
  ∃ mid : (modular_matrix_space 𝓛.T → 𝓛.IterateGrowthBounds → F) → DifferentialHeightData,
    frame_kernel_comparison DifferentialGeneratingSystem h i₁ k₁ c (fun z (_ _ : Unit) => 𝓛.one_le_valuation_of_integral_ratios (indexed_height_data E) z) (fun z _ _ => mid z) ∧
    (∀ x, isi_100 DifferentialGeneratingSystem.D (mid x) ≤ 2 ^ (m * 2 ^ 𝓛.T) ∧ LieSupportProjector 0 (i₁ + k₁) (mid x)) ∧
    ∀ i, i₂ ≤ i → i + p.f670928 ≤ r → Box DifferentialGeneratingSystem h i p mid

theorem indexed_height_estimate [Val] {DifferentialGeneratingSystem : Frame} {𝓛 : FiniteAdditiveEncoding} {E : (𝓛.differential_family_bound → F) → DifferentialHeightData} [Fintype κ] {g : (modular_matrix_space 𝓛.T → κ → F) → DifferentialHeightData}
    {h i₁ c i₂ r : ℕ} {p q : FiniteCountingParameters} (H : FermionicVacuumRelations DifferentialGeneratingSystem i₁ c p (𝓛.one_le_valuation_of_integral_ratios (indexed_height_data E)) g) (hg : ∀ x, is_admissible_scalar (g x))
    (hi : i₁ + p.f670928 ≤ i₂) (B : ∀ i, i₂ ≤ i → i + q.f670928 ≤ r → Box DifferentialGeneratingSystem h i q g) :
    differential_counting_bound DifferentialGeneratingSystem 𝓛 E h i₁ p.f670928 c (p.S + p.cm) i₂ r (q + ⟨0, p.S + p.cm, p.s + p.S, p.α, 0⟩) := by
  obtain ⟨A, _, L, ρ, hA, hL, hn, hr, hR⟩ := H
  refine ⟨_, hR h, fun x => ⟨(differential_height_data_sum_le _ _).trans (sum_norm_le_pow hA fun u => ?_), LieSupportProjector.pol_100 fun u _ => ?_⟩,
    fun i h1 h2 => ?_⟩
  · exact nonarchimedean_matrix_mul_bound.trans ((mul_le_of_le_one_right (matrix_norm_nonneg _ _) (hg _).exists_uniform_weight_power_bound).trans (hn _).1)
  · exact (hn _).2.mul (hg _).f670928
  let own (x : (𝓛.IterateGrowthBounds ⊕ Bool × Empty) ⊕ A → F) (j : 𝓛.IterateGrowthBounds ⊕ A) : F := x (j.map .inl id)
  have h_loc_13711 z a b u g : own (Sum.elim (polynomial_matrix_induction_step (T := 𝓛.T) z a b g) u) = Sum.elim (z g) u := by ext (j | j) <;> rfl
  refine (Box.exists_log_bound_of_flat (S := Empty) (e := 0) (m := p.cm) (fun x => L fun g => own (x g)) (fun x => ρ (own x))
    (fun j => (hr j).exists_polynomial_lift_with_support _) (hL.exists_polynomial_lift_with_support _) (fun x => ⟨(hn _).1, (hn _).2.mono le_rfl (hi.trans h1)⟩)
    (fun c _ => (frame_kernel_comparison.exists_root_reflection_matrix _).congr (fun z a b => ?_) fun _ _ _ => rfl)
    (B i h1 h2)).box_mono_of_eq (Nat.zero_add _) ⟨(Nat.zero_add _).le, ?_, ?_, ?_, ?_⟩
  · simp only [h_loc_13711, indicator_eq_one_of_true (Subsingleton.elim a b), mul_one]
  · show p.cm + card A + q.cm ≤ q.cm + (p.S + p.cm)
    omega
  · show p.s + card A + q.s ≤ q.s + (p.s + p.S)
    omega
  · exact (add_comm _ _).le
  · show card Empty + q.S ≤ q.S + 0
    simp

lemma joint_complexity_zero {Q differential_family_bound : Type} [Fintype Q] {t : ℕ} (E : (differential_family_bound → F) → DifferentialHeightData) :
    joint_complexity_bound 0 0 0 (indexed_height_data (T := T) (J := Q × modular_matrix_space t) E)
      (indexed_height_data (J := Q) fun x : modular_matrix_space t × differential_family_bound → F => ∏ g, E fun k => x (g, k)) := by
  convert joint_complexity_bound.comp (T := T) (g := indexed_height_data (J := Q) fun x : modular_matrix_space t × differential_family_bound → F => ∏ g, E fun k => x (g, k))
    (fun (x : (Q × modular_matrix_space t) × differential_family_bound → F) p => x ((p.1, p.2.1), p.2.2)) (fun _ => .exists_complex_lattice_realization _) using 2 with x
  simp only [indexed_height_data, Fintype.prod_prod_type]

end
end Ari_102.PolynomialEliminationData
