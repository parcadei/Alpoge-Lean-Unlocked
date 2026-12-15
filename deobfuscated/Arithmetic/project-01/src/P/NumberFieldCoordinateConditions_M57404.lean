module

public import P.ExistsRelationWithNonzeroConstant_M29512

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure GradedEtaleSubstitutionSystem where
  W : Type
  [ist_101 : Fintype W] [ite_101 : Zero W]
  EtaleSolution : ℕ → ∀ Λ : Type, ((Λ → W) → DifferentialHeightData) → Prop
  exists_polynomial_lift_with_support : ∀ {i Λ Λ' f}, EtaleSolution i Λ f → ∀ r : Λ → Option Λ', EtaleSolution i Λ' fun a => f fun j => (r j).elim 0 a
  eq : ∀ {i Λ} (j k : Λ), EtaleSolution i Λ fun a => algebraic_independent_of_adjoin_eq_top (a j = a k)
  algebraic_relation_of_cofinite_specializations : ∀ {i Λ} (c : DifferentialHeightData), c = 0 ∨ c = 1 → EtaleSolution i Λ fun _ => c
  mono : ∀ {i i' Λ f}, i ≤ i' → EtaleSolution i Λ f → EtaleSolution i' Λ f
  D : ℕ
  local_congruence_of_intertwining : ℕ
  lw : ℕ
  f670928 : ∀ {i Λ f}, EtaleSolution i Λ f → ∀ a, LieSupportProjector 0 i (f a)
  isi_100 : ∀ {i Λ f}, EtaleSolution i Λ f → ∀ a, isi_100 D (f a) ≤ 2 ^ local_congruence_of_intertwining
  card : card W ≤ 2 ^ lw
attribute [instance] GradedEtaleSubstitutionSystem.ist_101 GradedEtaleSubstitutionSystem.ite_101
abbrev GradedEtaleSubstitutionSystem.at (𝓕 : GradedEtaleSubstitutionSystem) (i : ℕ) : EtaleSubstitutionSystem := ⟨𝓕.W, 𝓕.EtaleSolution i, 𝓕.exists_polynomial_lift_with_support, 𝓕.eq, 𝓕.algebraic_relation_of_cofinite_specializations⟩

structure PeriodDomainRepresentation where
  𝓕 : GradedEtaleSubstitutionSystem
  RationalMatrixFamilyBounds : Type
  [fin : Fintype RationalMatrixFamilyBounds]
  z : ℕ
  [hz : Fact (2 ≤ z)]
  Γ : BlockMatrixModel (Fin z) z
  P : IndexedFrame
  p : MonomialParameters
  k : ℕ
  km : ℕ
  σ₁ : ℕ
  nb : ℕ
  f : (RationalMatrixFamilyBounds → 𝓕.W) → DifferentialHeightData
attribute [instance] PeriodDomainRepresentation.hz PeriodDomainRepresentation.fin
abbrev PeriodDomainRepresentation.period_domain_finite_data (𝒜 : PeriodDomainRepresentation) : EtaleSubstitutionSystem := 𝒜.𝓕.at (𝒜.P.i₀ + 𝒜.k)
abbrev PeriodDomainRepresentation.W (𝒜 : PeriodDomainRepresentation) := 𝒜.𝓕.W
abbrev PeriodDomainRepresentation.EtaleSolution (𝒜 : PeriodDomainRepresentation) := 𝒜.𝓕.EtaleSolution (𝒜.P.i₀ + 𝒜.k)
abbrev PeriodDomainRepresentation.up (𝒜 : PeriodDomainRepresentation) (c : ℕ) : PeriodDomainRepresentation := { 𝒜 with Γ := 𝒜.Γ.up c }
abbrev PeriodDomainRepresentation.next (𝒜 : PeriodDomainRepresentation) (e : ℕ) : PeriodDomainRepresentation := { 𝒜 with k := 𝒜.k + e }
def PeriodDomainRepresentation.AffineRelationSystem (𝒜 : PeriodDomainRepresentation) : Prop := 𝒜.𝓕.D = 𝒜.P.DifferentialGeneratingSystem.D ∧ 𝒜.P.DifferentialGeneratingSystem.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.km) 𝒜.P.h ∧
  𝒜.P.c + 𝒜.P.Q * 𝒜.nb * (𝒜.𝓕.lw + 𝒜.𝓕.local_congruence_of_intertwining + 𝒜.p.m + 3) + 𝒜.P.DifferentialGeneratingSystem.s ≤ 𝒜.P.h ∧ 𝒜.p.AuxiliarySizeBounds 𝒜.P.h (𝒜.P.Q * 𝒜.nb) 𝒜.P.σ
def Num_100 {R : Type} [Fintype R] (σ₁ : ℕ) (scaled_pair_sum : R → Option (ℕ × Bool)) (κ : R → F) : Prop := ∀ j, lie_102 scaled_pair_sum κ j ≤ σ₁

variable {𝒜 : PeriodDomainRepresentation} {X X' R R' Λ : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ]
  {c c' N N' : ℕ}

def RationalBoxApproximation (𝒜 : PeriodDomainRepresentation) (c N : ℕ) (PairedRepresentationBounds : (R → F) → Prop) (V : (R → F) → (𝒜.RationalMatrixFamilyBounds → 𝒜.W) → DifferentialHeightData)
    (ProjectiveBoxChart : (R → F) → (X → Λ → 𝒜.W) → DifferentialHeightData) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (st : X → Λ → (R → F) → Option (Option 𝒜.RationalMatrixFamilyBounds))
    (op : X → C → (R → F) → (Λ → 𝒜.W) → DifferentialHeightData), card Λ ≤ 𝒜.Γ.hom_100 c ∧ card C ≤ 𝒜.Γ.hom_100 c ∧
    (∀ v i, algebraic_valuation_subring 𝒜.Γ c (st v i)) ∧ (∀ v j, algebraic_valuation_subring 𝒜.Γ c (op v j)) ∧ (∀ v j κ, 𝒜.EtaleSolution _ (op v j κ)) ∧
    (∀ κ, PairedRepresentationBounds κ → ∑ v, (o097893 (st v · κ ≠ none) + o097893 (op v · κ ≠ 1)) ≤ N) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some o)) ∧
    ∀ κ x, V κ x = ∑ a : X → Λ → 𝒜.W,
      (∏ v, algebraic_independent_of_adjoin_eq_top (∀ i, IsSaturated_1 x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * ProjectiveBoxChart κ a

variable {ProjectiveBoxChart : (R → F) → (X → Λ → 𝒜.W) → DifferentialHeightData} {PairedRepresentationBounds : (R → F) → Prop} {V : (R → F) → (𝒜.RationalMatrixFamilyBounds → 𝒜.W) → DifferentialHeightData}
lemma RationalBoxApproximation.mono (h : RationalBoxApproximation 𝒜 c N PairedRepresentationBounds V ProjectiveBoxChart) (hc : c ≤ c') (hN : N ≤ N') : RationalBoxApproximation 𝒜 c' N' PairedRepresentationBounds V ProjectiveBoxChart := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, abv_100, h7⟩ := h
  exact ⟨C, _, st, op, h1.trans (homogeneous_vanishing_bound_mono hc), h2.trans (homogeneous_vanishing_bound_mono hc), fun v i => (h3 v i).mono hc,
    fun v i => (h4 v i).mono hc, h5, fun κ hκ => (abv_100 κ hκ).trans hN, h7⟩
lemma RationalBoxApproximation.up (h : RationalBoxApproximation 𝒜 c N PairedRepresentationBounds V ProjectiveBoxChart) : RationalBoxApproximation (𝒜.up c) 0 N PairedRepresentationBounds V ProjectiveBoxChart := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5⟩ := h
  exact ⟨C, _, st, op, h1.trans (by simp [BlockMatrixModel.up, BlockMatrixModel.hom_100]), h2.trans (by simp [BlockMatrixModel.up, BlockMatrixModel.hom_100]),
    fun v i => (h3 v i).up, fun v i => (h4 v i).up, h5⟩
lemma RationalBoxApproximation.congr (h : RationalBoxApproximation 𝒜 c N PairedRepresentationBounds V ProjectiveBoxChart) {h_loc_1363} (e : ∀ ω a, h_loc_1363 ω a = ProjectiveBoxChart ω a) : RationalBoxApproximation 𝒜 c N PairedRepresentationBounds V h_loc_1363 := by
  rwa [funext₂ e]
lemma left_index_bound_le_sum_index_bound (scaled_pair_sum : R → Option (ℕ × Bool)) (extend_pair_index : R' → Option (ℕ × Bool)) (ω : R ⊕ R' → F) (j : ℕ × Bool) :
    lie_102 scaled_pair_sum (fun r => ω (.inl r)) j ≤ lie_102 (Sum.elim scaled_pair_sum extend_pair_index) ω j :=
  card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn
lemma Num_100.prime_power_window_inl {σ₁ : ℕ} {scaled_pair_sum : R → Option (ℕ × Bool)} {extend_pair_index : R' → Option (ℕ × Bool)} {ω : R ⊕ R' → F}
    (h : Num_100 σ₁ (Sum.elim scaled_pair_sum extend_pair_index) ω) : Num_100 σ₁ scaled_pair_sum fun r => ω (.inl r) :=
  fun j => (left_index_bound_le_sum_index_bound scaled_pair_sum extend_pair_index ω j).trans (h j)
lemma Num_100.exists_bounded_local_ideal_expansion (σ₁ : ℕ) (scaled_pair_sum : R → Option (ℕ × Bool)) : Num_100 σ₁ scaled_pair_sum 0 := fun j => by simp [lie_102]

private lemma operator_product_norm_bound {𝓕 : GradedEtaleSubstitutionSystem} {i : ℕ} {C : Type} [Fintype C] (t : X → Prop) (q : Prop)
    (op : X → C → (Λ → 𝓕.W) → DifferentialHeightData) (h : ∀ v j, 𝓕.EtaleSolution i _ (op v j)) (a : X → Λ → 𝓕.W) :
    isi_100 𝓕.D ((∏ v, algebraic_independent_of_adjoin_eq_top (t v) * ∏ j, op v j (a v)) * algebraic_independent_of_adjoin_eq_top q) ≤ 2 ^ (card X * card C * 𝓕.local_congruence_of_intertwining) := by
  have node : ∀ v, isi_100 𝓕.D (algebraic_independent_of_adjoin_eq_top (t v) * ∏ j, op v j (a v)) ≤ 2 ^ (card C * 𝓕.local_congruence_of_intertwining) := fun v =>
    calc _ ≤ isi_100 𝓕.D (algebraic_independent_of_adjoin_eq_top (t v)) * isi_100 𝓕.D (∏ j, op v j (a v)) := nonarchimedean_matrix_mul_bound
      _ ≤ 1 * ∏ j, isi_100 𝓕.D (op v j (a v)) :=
        mul_le_mul (integral_bound_le_one _) (size_prod_le ..) (matrix_norm_nonneg ..) zero_le_one
      _ ≤ 1 * ∏ _j : C, (2 : ℝ) ^ 𝓕.local_congruence_of_intertwining :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => matrix_norm_nonneg ..) fun j _ => 𝓕.isi_100 (h v j) _) zero_le_one
      _ = _ := by rw [one_mul, prod_const, card_univ, ← pow_mul, mul_comm]
  calc _ ≤ isi_100 𝓕.D (∏ v, algebraic_independent_of_adjoin_eq_top (t v) * ∏ j, op v j (a v)) * isi_100 𝓕.D (algebraic_independent_of_adjoin_eq_top q) := nonarchimedean_matrix_mul_bound
    _ ≤ (∏ v, isi_100 𝓕.D (algebraic_independent_of_adjoin_eq_top (t v) * ∏ j, op v j (a v))) * 1 :=
      mul_le_mul (size_prod_le ..) (integral_bound_le_one _) (matrix_norm_nonneg ..) (prod_nonneg fun _ _ => matrix_norm_nonneg ..)
    _ ≤ (∏ _v : X, (2 : ℝ) ^ (card C * 𝓕.local_congruence_of_intertwining)) * 1 :=
      mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => matrix_norm_nonneg ..) fun v _ => node v) zero_le_one
    _ = _ := by rw [mul_one, prod_const, card_univ, ← pow_mul, mul_comm, mul_assoc]

private lemma substitution_data_card_bound (𝓕 : GradedEtaleSubstitutionSystem) :
    card (R → F) * card (X → Λ → 𝓕.W) ≤ 2 ^ (card R + card X * card Λ * 𝓕.lw) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, ZMod.card, pow_add, ← pow_mul, mul_comm _ 𝓕.lw,
    pow_mul 2 𝓕.lw, mul_comm (card X)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left 𝓕.card _)

theorem RationalBoxApproximation.con_101 {U B : Type} [Fintype U] [Fintype B] {scaled_pair_sum : R → Option (ℕ × Bool)} (ok : 𝒜.AffineRelationSystem) (hk : 𝒜.k < 𝒜.km)
    (hR : finite_matrix_family_condition 𝒜.P 𝒜.k 𝒜.f scaled_pair_sum V) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (I : (R → F) → (X → Λ → 𝒜.W) → U → Prop)
    (g : (R → F) → (X → Λ → 𝒜.W) → U → finite_support_data → DifferentialHeightData) (g' : (R → F) → (X → Λ → 𝒜.W) → U → (Bool ⊕ B → F) → DifferentialHeightData)
    (hg : ∀ κ a u, IndicatorDecomposition 𝒜.P.DifferentialGeneratingSystem.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (I κ a u) (g κ a u))
    (hg' : ∀ κ a u s, g κ a u s = ∑ b : Bool ⊕ B → F, algebraic_independent_of_adjoin_eq_top (∀ c, b (.inl c) = algebraic_independent_of_adjoin_eq_top (s = some c)) * g' κ a u b)
    (hz : ∀ κ a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ a u b = 0)
    (h1 : card R ≤ 𝒜.nb) (h2 : card X * 𝒜.Γ.hom_100 c ≤ 𝒜.nb) (h3 : card U ≤ 𝒜.nb)
    (h : RationalBoxApproximation 𝒜 c N (Num_100 𝒜.σ₁ scaled_pair_sum) V fun κ a => algebraic_independent_of_adjoin_eq_top (q κ a) * ∏ u, algebraic_independent_of_adjoin_eq_top (I κ a u)) :
    ∃ V', finite_matrix_family_condition 𝒜.P (𝒜.k + 1) (R := R ⊕ U × (Bool ⊕ B)) 𝒜.f
        (Sum.elim scaled_pair_sum fun r => r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none) V' ∧
      RationalBoxApproximation (𝒜.next 1) c N (Num_100 𝒜.σ₁ (Sum.elim scaled_pair_sum fun r : U × (Bool ⊕ B) =>
        r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none)) V'
        fun ω a => algebraic_independent_of_adjoin_eq_top (q (fun r => ω (.inl r)) a) * ∏ u, g' (fun r => ω (.inl r)) a u fun b => ω (.inr (u, b)) := by
  obtain ⟨C, _, st, op, hΛ, hC, def_101, ist_100, h_loc_14065, hN, h_arg_12684, hV⟩ := h
  obtain ⟨hD, hF, hc, h_loc_15316⟩ := ok
  let M : (R → F) → (𝒜.RationalMatrixFamilyBounds → 𝒜.W) → (X → Λ → 𝒜.W) → DifferentialHeightData := fun κ x a =>
    (∏ v, algebraic_independent_of_adjoin_eq_top (∀ i, IsSaturated_1 x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * algebraic_independent_of_adjoin_eq_top (q κ a)
  have hep : ∀ κ x a, LieSupportProjector 0 (𝒜.P.i₀ + 𝒜.k) (M κ x a) := fun κ x a =>
    (LieSupportProjector.witt_filtration_finset_prod fun v _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (LieSupportProjector.witt_filtration_finset_prod fun j _ => 𝒜.𝓕.f670928 (h_loc_14065 v j κ) _)).mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928
  have h_le_5375 : card X * card Λ ≤ 𝒜.nb := (Nat.mul_le_mul_left _ hΛ).trans h2
  have hXC : card X * card C ≤ 𝒜.nb := (Nat.mul_le_mul_left _ hC).trans h2
  have h_loc_6445 : ∀ x, ∑ κ, ∑ a, isi_100 𝒜.P.DifferentialGeneratingSystem.D (M κ x a) ≤ 2 ^ (𝒜.nb * (1 + 𝒜.𝓕.lw + 𝒜.𝓕.local_congruence_of_intertwining)) := fun x =>
    calc _ ≤ ∑ _κ : R → F, ∑ _a : X → Λ → 𝒜.W, (2 : ℝ) ^ (card X * card C * 𝒜.𝓕.local_congruence_of_intertwining) :=
          sum_le_sum fun κ _ => sum_le_sum fun a _ => hD ▸ operator_product_norm_bound _ _ (op · · κ) (h_loc_14065 · · κ) a
      _ = (card (R → F) * card (X → Λ → 𝒜.W) : ℕ) * 2 ^ (card X * card C * 𝒜.𝓕.local_congruence_of_intertwining) := by
          simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      _ ≤ 2 ^ (card R + card X * card Λ * 𝒜.𝓕.lw) * 2 ^ (card X * card C * 𝒜.𝓕.local_congruence_of_intertwining) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast substitution_data_card_bound 𝒜.𝓕) (by positivity)
      _ ≤ _ := by
          rw [← pow_add, mul_add, mul_add, mul_one]
          exact pow_le_pow_right₀ one_le_two
            (add_le_add (add_le_add h1 (Nat.mul_le_mul_right _ h_le_5375)) (Nat.mul_le_mul_right _ hXC))
  have hF' : 𝒜.P.DifferentialGeneratingSystem.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.k + 1) 𝒜.P.h := hF.fg_adjoin_and_is_transcendence_basis le_rfl (by omega) (by omega)
  refine ⟨_, hR.con_101 hF' M (fun κ _ => I κ) (fun κ _ => g κ) (fun κ _ => g' κ)
    (fun κ x => by simp only [hV, M, mul_assoc]) hep h_loc_6445 (fun κ _ => hg κ) (fun κ _ => hg' κ) (fun κ _ => hz κ) h3
    (le_of_eq_of_le (by ring) hc) h_loc_15316, C, inferInstance, fun v i ω => st v i fun r => ω (.inl r),
    fun v j ω => op v j fun r => ω (.inl r), hΛ, hC, fun v i => Pol_101.comp (def_101 v i) Sum.inl,
    fun v j => Pol_101.comp (ist_100 v j) Sum.inl, fun v j ω => 𝒜.𝓕.mono (Nat.le_succ _) (h_loc_14065 ..),
    fun ω hω => hN _ hω.prime_power_window_inl, fun ω => h_arg_12684 _, fun ω x => ?_⟩
  simp only [M, mul_assoc]

lemma count_prod_eq_sum {α β : Type} [Fintype α] [Fintype β] (p : α × β → Prop) : o097893 p = ∑ a, o097893 fun b => p (a, b) := by
  simp only [count_eq_sum_indicator, Fintype.sum_prod_type]
lemma count_sum_type {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop) :
    o097893 p = o097893 (fun a => p (.inl a)) + o097893 fun b => p (.inr b) := by simp only [count_eq_sum_indicator, Fintype.sum_sum_type]
lemma bounded_lift_relation_mono {α : Type} [Fintype α] {p q : α → Prop} (h : ∀ a, p a → q a) : o097893 p ≤ o097893 q :=
  card_le_of_surj_on id fun a ha => ⟨a, h a ha, rfl⟩

lemma height_data_reindex {Y S U : Type} [Fintype Y] [Fintype S] [Fintype U] {W : Type} [Fintype W] [Inhabited W] (d : W)
    (pl : Y → X × S) (hi : pl.Injective) (T : Y → (U → W) → DifferentialHeightData) (T' : X × S → (U → W) → DifferentialHeightData)
    (h1 : ∀ y, T' (pl y) = T y) (h2 : ∀ s, (¬ ∃ y, pl y = s) → ∀ w, T' s w = algebraic_independent_of_adjoin_eq_top (∀ u, w u = d))
    (G : (Y → U → W) → DifferentialHeightData) : ∑ a : Y → U → W, (∏ y, T y (a y)) * G a = ∑ a : X → S × U → W,
      (∏ x, ∏ s, T' (x, s) fun u => a x (s, u)) * G fun y u => a (pl y).1 ((pl y).2, u) := by
  rw [sum_function_uncurry, ← sum_extend_relation_terms (fun _ => d) _ hi]
  refine sum_congr rfl fun a _ => ?_
  rw [← Fintype.prod_prod_type fun s => T' s (a s), ← mul_assoc, ← prod_indicator_eq_indicator_forall,
    Fintype.prod_of_injective pl hi _ (fun s => if ∃ y, pl y = s then T' s (a s) else 1)
      (fun s hs => ite_eq_right hs) fun y => by rw [ite_eq_left ⟨y, rfl⟩, h1], ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun s _ => by split_ifs with h <;> simp [h, h2 s, funext_iff]
lemma double_sum_le_of_fibre_bound {Y S : Type} [Fintype Y] [Fintype S] (pl : Y → X × S) (hi : pl.Injective) (m : Y → ℕ)
    (m' : X → S → ℕ) (h1 : ∀ y, m' (pl y).1 (pl y).2 ≤ m y) (h2 : ∀ x s, (¬ ∃ y, pl y = (x, s)) → m' x s = 0) :
    ∑ x, ∑ s, m' x s ≤ ∑ y, m y := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_of_injective pl hi _ _ (fun s => h2 _ _) fun _ => rfl]
  exact sum_le_sum fun y _ => h1 y

lemma RationalBoxApproximation.exists_alg_closed_valuation_extension {S : Type} [Fintype S] (h : RationalBoxApproximation 𝒜 c N PairedRepresentationBounds V ProjectiveBoxChart) (pl : (R → F) → X → X' × S)
    (cand : X' × S → X) (hc : ∀ ω x, cand (pl ω x) = x) (ho : ∀ y, fin_orthonormal_basis 𝒜.Γ c' fun ω => pl ω (cand y) = y) :
    RationalBoxApproximation 𝒜 (card S + c + 2 * c' + 414) N PairedRepresentationBounds V fun ω (a : X' → S × Λ → 𝒜.W) =>
      ProjectiveBoxChart ω fun x l => a (pl ω x).1 ((pl ω x).2, l) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582⟩ := h
  have hi : ∀ ω, (pl ω).Injective := fun ω => Function.LeftInverse.injective (hc ω)
  have k : ∀ m, m ≤ 𝒜.Γ.hom_100 c → card S * m ≤ 𝒜.Γ.hom_100 (card S + c + 2 * c' + 414) := fun m h =>
    (Nat.mul_le_mul_left _ h).trans ((arithmetic_descent_of_local_bounds _).trans (homogeneous_vanishing_bound_mono (by omega)))
  refine ⟨S × C, inferInstance, _, _, by simpa using k _ h1, by simpa using k _ h2,
    fun v i => ((h3 (cand (v, i.1)) i.2).computable_ite (ho (v, i.1)) id none).mono (by omega),
    fun v j => ((h4 (cand (v, j.1)) j.2).computable_ite (ho (v, j.1))
      (fun f (a : S × Λ → _) => f fun l => a (j.1, l)) 1).mono (by omega),
    fun v j κ => ?_, fun κ hκ => le_trans ?_ (abv_100 κ hκ), fun κ o => ?_, fun κ x => ?_⟩
  ·
    split_ifs
    exacts [EtaleSubstitutionSystem.comp (𝓦 := 𝒜.period_domain_finite_data) (h5 ..) _, 𝒜.𝓕.algebraic_relation_of_cofinite_specializations 1 (.inr rfl)]
  ·
    simp only [count_prod_eq_sum, ← sum_add_distrib]
    refine double_sum_le_of_fibre_bound _ (hi κ) _ _ (fun y => ?_) fun x s h => ?_
    · simp only [Prod.mk.eta, hc, ite_true]
      exact add_le_add le_rfl (bounded_lift_relation_mono fun j => mt fun e => by rw [e]; rfl)
    · simp [not_exists.1 h _]
  ·
    obtain ⟨p, a, b⟩ := h7 κ o
    refine ⟨((pl κ p.1).1, (pl κ p.1).2, p.2), by simpa [hc] using a, fun q hq => ?_⟩
    dsimp only at hq
    split_ifs at hq with e
    cases b (_, _) hq
    rw [e]
  ·
    have : Inhabited 𝒜.W := ⟨0⟩
    rw [h_loc_9582, height_data_reindex 0 _ (hi κ) (fun v w => algebraic_independent_of_adjoin_eq_top (∀ i, IsSaturated_1 x (st v i κ) (w i)) * ∏ j, op v j κ w) (fun s w => algebraic_independent_of_adjoin_eq_top (∀ i,
      IsSaturated_1 x (if pl κ (cand s) = s then st (cand s) i κ else none) (w i)) * ∏ j, if pl κ (cand s) = s then
      op (cand s) j κ w else 1) (by simp [hc]) fun s h w => by simp [not_exists.1 h _, IsSaturated_1]]
    simp only [prod_mul_distrib, prod_indicator_eq_indicator_forall, Fintype.prod_prod_type, Prod.forall, id, ite_apply, Pi.one_apply]

variable {Q local_valuation_ring linear_projection_condition P : Type} [Fintype Q] [Fintype local_valuation_ring] [Fintype linear_projection_condition] [Fintype P] {en : P → Bool → linear_projection_condition} {c₁ c₂ : ℕ}
def projection_height_condition {𝓦 : EtaleSubstitutionSystem} {Λ U C : Type} [Fintype U] [Fintype C] (N : ℕ) (g : (linear_projection_condition → Λ → 𝓦.W) → DifferentialHeightData)
    (g' : (linear_projection_condition → Λ ⊕ U → 𝓦.W) → Prop) (lv : linear_projection_condition → U → Prop) (op : linear_projection_condition → C → (Λ ⊕ U → 𝓦.W) → DifferentialHeightData) : Prop :=
  (∀ v c, 𝓦.EtaleSolution _ (op v c)) ∧ ∑ v, (o097893 (lv v) + o097893 (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y : linear_projection_condition → U → 𝓦.W, (∏ v, algebraic_independent_of_adjoin_eq_top (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v))) * algebraic_independent_of_adjoin_eq_top (g' fun v => Sum.elim (x v) (y v))
lemma RationalBoxApproximation.finite_projection_reduction {U C' : Type} [Fintype U] [Fintype C'] (hU : WeightedIrreducibilityBounds 𝒜.z c₂ U) (hC : WeightedIrreducibilityBounds 𝒜.z c₂ C')
    (filtered_prime_power_condition : Q → linear_projection_condition → local_valuation_ring → X) (wed_100 : ∀ q v, (filtered_prime_power_condition q v).Injective)
    {g : Q → local_valuation_ring → (R → F) → (linear_projection_condition → Λ → 𝒜.W) → DifferentialHeightData} {g' : Q → local_valuation_ring → (R → F) → (linear_projection_condition → Λ ⊕ U → 𝒜.W) → Prop}
    {m : Q → local_valuation_ring → (R → F) → ℕ}
    {lv : Q → local_valuation_ring → (R → F) → linear_projection_condition → U → Prop} {op' : Q → local_valuation_ring → (R → F) → linear_projection_condition → C' → (Λ ⊕ U → 𝒜.W) → DifferentialHeightData}
    (def_101 : ∀ q o v u, fin_orthonormal_basis 𝒜.Γ c₁ (lv q o · v u)) (ist_100 : ∀ q o v u, fin_orthonormal_basis 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, projection_height_condition (𝓦 := 𝒜.period_domain_finite_data) (m q o ω) (g q o ω) (g' q o ω) (lv q o ω) (op' q o ω))
    (hm : ∀ ω, PairedRepresentationBounds ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : RationalBoxApproximation 𝒜 c N PairedRepresentationBounds V fun ω a => ProjectiveBoxChart ω a * ∏ q, ∏ o, g q o ω fun v => a (filtered_prime_power_condition q v o)) :
    RationalBoxApproximation 𝒜 (c + card (Q × linear_projection_condition) + c₁ + c₂ + 2) (N + N') PairedRepresentationBounds V
      fun ω (a : X → Λ ⊕ (Q × linear_projection_condition) × U → 𝒜.W) => ProjectiveBoxChart ω (fun x l => a x (.inl l)) *
        algebraic_independent_of_adjoin_eq_top (∀ q o, g' q o ω fun v l => a (filtered_prime_power_condition q v o) (l.map id ((q, v), ·))) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582⟩ := h
  let pl : (Q × local_valuation_ring) × linear_projection_condition → X × Q × linear_projection_condition := fun s => (filtered_prime_power_condition s.1.1 s.2 s.1.2, s.1.1, s.2)
  have hi : pl.Injective := by
    rintro ⟨⟨q, o⟩, v⟩ ⟨⟨q', o'⟩, v'⟩ h
    obtain ⟨h, rfl, rfl⟩ : filtered_prime_power_condition q v o = filtered_prime_power_condition q' v' o' ∧ q = q' ∧ v = v' := by simpa [pl] using h
    rw [wed_100 _ _ h]
  have k : ∀ (A B : Type) [Fintype A] [Fintype B], card A ≤ 𝒜.Γ.hom_100 c → WeightedIrreducibilityBounds 𝒜.z c₂ B →
      card (A ⊕ (Q × linear_projection_condition) × B) ≤ 𝒜.Γ.hom_100 (c + card (Q × linear_projection_condition) + c₁ + c₂ + 2) := fun A B _ _ a b => by
    rw [Fintype.card_sum]
    exact (integral_polynomial_comparison a (le_trans ((WeightedIrreducibilityBounds.algebraic_relation_of_cofinite_specializations _).witt_filtration_finset_prod b) pow_le_homogeneous_vanishing_bound)).trans (homogeneous_vanishing_bound_mono (by omega))
  obtain ⟨L, L1, L2⟩ : ∃ L : X × Q × linear_projection_condition → (R → F) → (U → Prop) × (C' → (Λ ⊕ U → 𝒜.W) → DifferentialHeightData),
      (∀ s, L (pl s) = fun ω => (lv s.1.1 s.1.2 ω s.2, op' s.1.1 s.1.2 ω s.2)) ∧
      ∀ y, (¬ ∃ s, pl s = y) → L y = fun _ => (fun _ => False, fun _ => 1) :=
    ⟨Function.extend pl _ _, hi.extend_apply _ _, fun y => Function.extend_apply' _ _ _⟩
  have period_coordinate_list : ∀ y, (∀ u, fin_orthonormal_basis 𝒜.Γ c₁ fun ω => (L y ω).1 u) ∧ (∀ u, fin_orthonormal_basis 𝒜.Γ c₁ fun ω => (L y ω).2 u) ∧
      ∀ ω u, 𝒜.EtaleSolution _ ((L y ω).2 u) := fun y => by
    by_cases e : ∃ s, pl s = y
    · obtain ⟨s, rfl⟩ := e; rw [L1]; exact ⟨def_101 _ _ _, ist_100 _ _ _, fun ω => (hg ..).1 _⟩
    · rw [L2 y e]; exact ⟨fun _ => fin_orthonormal_basis.const _, fun _ => fin_orthonormal_basis.const _, fun _ _ => 𝒜.𝓕.algebraic_relation_of_cofinite_specializations 1 (.inr rfl)⟩
  refine ⟨C ⊕ (Q × linear_projection_condition) × C', inferInstance, fun v => Sum.elim (st v) fun i ω =>
    if (L (v, i.1) ω).1 i.2 then some none else none, fun v => Sum.elim (fun j ω a => op v j ω fun l => a (.inl l))
    fun j ω a => (L (v, j.1) ω).2 j.2 fun l => a (l.map id (j.1, ·)), k _ _ h1 hU, k _ _ h2 hC, ?_, ?_, ?_,
    fun κ hκ => ?_, fun κ o => ?_, fun ω x => ?_⟩
  ·
    rintro v (i | i)
    exacts [(h3 ..).mono (by omega), (((period_coordinate_list _).1 _).map fun p => if p then some none else none).option_equiv_left_rename_some.mono (by omega)]
  ·
    rintro v (i | i)
    exacts [algebraic_valuation_subring.mono (Pol_101.map (h4 ..) fun f (a : _ ⊕ _ → _) => f fun l => a (.inl l)) (by omega),
      (((period_coordinate_list _).2.1 _).map fun f (a : _ ⊕ _ → _) => f fun l => a (l.map id (i.1, ·))).option_equiv_left_rename_some.mono (by omega)]
  ·
    rintro v (i | i) κ
    exacts [EtaleSubstitutionSystem.comp (𝓦 := 𝒜.period_domain_finite_data) (h5 ..) _, EtaleSubstitutionSystem.comp (𝓦 := 𝒜.period_domain_finite_data) ((period_coordinate_list _).2.2 _ _) _]
  ·
    simp only [count_sum_type, count_prod_eq_sum (α := Q × linear_projection_condition), Sum.elim_inl, Sum.elim_inr]
    rw [sum_congr rfl fun v _ => by rw [add_add_add_comm, ← sum_add_distrib], sum_add_distrib]
    refine add_le_add (le_trans (sum_le_sum fun v _ => add_le_add le_rfl
      (bounded_lift_relation_mono fun j => mt fun e => by rw [e]; rfl)) (abv_100 κ hκ)) (le_trans (double_sum_le_of_fibre_bound pl hi (fun s =>
      o097893 (lv s.1.1 s.1.2 κ s.2) + o097893 (op' s.1.1 s.1.2 κ s.2 · ≠ 1)) _ (fun y => ?_) fun x s h => ?_)
      (le_trans ?_ (hm κ hκ)))
    · simp only [Prod.mk.eta, L1]
      exact add_le_add (bounded_lift_relation_mono (by simp)) (bounded_lift_relation_mono fun j => mt fun e => by rw [e]; rfl)
    · simp [L2 _ h, funext_iff]
    · simp only [Fintype.sum_prod_type]
      exact sum_le_sum fun q _ => sum_le_sum fun o _ => (hg ..).2.1
  ·
    obtain ⟨p, a, b⟩ := h7 κ o
    refine ⟨(p.1, .inl p.2), a, ?_⟩
    rintro ⟨v, i | i⟩ hq
    · cases b (_, _) hq; rfl
    · simp at hq
  have e1 : ∀ G : (X → Λ ⊕ (Q × linear_projection_condition) × U → 𝒜.W) → DifferentialHeightData,
      ∑ a, G a = ∑ a : X → Λ → 𝒜.W, ∑ y : X → _ → 𝒜.W, G fun x => Sum.elim (a x) (y x) := fun G => by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun a => (fun x l => a x (.inl l), fun x l => a x (.inr l)),
      fun p x => Sum.elim (p.1 x) (p.2 x), fun a => by ext x (l | l) <;> rfl, fun _ => rfl⟩ _ _
      fun a => by congr 1; ext x (l | l) <;> rfl
  rw [h_loc_9582, e1]
  refine sum_congr rfl fun a _ => ?_
  simp only [(hg _ _ _).2.2]
  rw [← Fintype.prod_prod_type' (fun (q : Q) (o : local_valuation_ring) => _), ← sum_pi_prod_eq_prod_sum, ← sum_curry_eq_sum]
  have : Inhabited 𝒜.W := ⟨0⟩
  have := height_data_reindex 0 pl hi _ (fun s w => algebraic_independent_of_adjoin_eq_top (∀ u, ¬ (L s ω).1 u → w u = 0) * ∏ j, (L s ω).2 j (Sum.elim (a s.1) w))
    (fun _ => rfl) (fun s h w => by simp [L2 s h])
    fun y => ∏ s : Q × local_valuation_ring, algebraic_independent_of_adjoin_eq_top (g' s.1 s.2 ω fun v => Sum.elim (a (filtered_prime_power_condition s.1 v s.2)) (y (s, v)))
  simp only [L1, Fintype.prod_prod_type (α₁ := Q × local_valuation_ring), ← prod_mul_distrib] at this
  rw [this, mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have e2 : ∀ v s, (fun l => Sum.elim (a v) (y v) (Sum.map id (s, ·) l)) = Sum.elim (a v) fun u => y v (s, u) :=
    fun v s => by ext (l | l) <;> rfl
  have spe_100 : ∀ (p : Prop) w, IsSaturated_1 x (if p then some none else none) w ↔ (¬ p → w = 0) := fun p w => by
    by_cases p <;> simp [*, IsSaturated_1]
  simp only [Sum.forall, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, e2, spe_100, ← indicator_mul_indicator, prod_mul_distrib,
    Fintype.prod_prod_type (α₁ := Q × linear_projection_condition), Prod.forall (α := Q × linear_projection_condition), ← prod_indicator_eq_indicator_forall (X := Q × linear_projection_condition),
    Fintype.prod_prod_type (α₁ := Q) (α₂ := local_valuation_ring), ← prod_indicator_eq_indicator_forall (X := Q), ← prod_indicator_eq_indicator_forall (X := local_valuation_ring), pl]
  rw [prod_congr rfl fun q _ => prod_congr rfl fun o _ => congrArg (fun w => algebraic_independent_of_adjoin_eq_top (g' q o ω w))
    (funext fun v => e2 (filtered_prime_power_condition q v o) (q, v))]
  ring

lemma RationalBoxApproximation.weighted_coloring_bound {U C' : Type} [Fintype U] [Fintype C'] (hU : WeightedIrreducibilityBounds 𝒜.z c₂ U) (hC : WeightedIrreducibilityBounds 𝒜.z c₂ C')
    (filtered_prime_power_condition : Q → linear_projection_condition → local_valuation_ring → X) (wed_100 : ∀ q v, (filtered_prime_power_condition q v).Injective) (cl : P × Fin 𝒜.z → U)
    {g : Q → local_valuation_ring → (R → F) → (linear_projection_condition → Λ → 𝒜.W) → DifferentialHeightData} {ld : Q → local_valuation_ring → (R → F) → P → ℕ} {m : Q → local_valuation_ring → (R → F) → ℕ}
    {lv : Q → local_valuation_ring → (R → F) → linear_projection_condition → U → Prop} {op' : Q → local_valuation_ring → (R → F) → linear_projection_condition → C' → (Λ ⊕ U → 𝒜.W) → DifferentialHeightData}
    (def_101 : ∀ q o v u, fin_orthonormal_basis 𝒜.Γ c₁ (lv q o · v u)) (ist_100 : ∀ q o v u, fin_orthonormal_basis 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, differential_height_operator_expansion (𝓦 := 𝒜.period_domain_finite_data) (m q o ω) en (ld q o ω) (g q o ω) cl (lv q o ω) (op' q o ω))
    (hm : ∀ ω, PairedRepresentationBounds ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : RationalBoxApproximation 𝒜 c N PairedRepresentationBounds V fun ω a => ProjectiveBoxChart ω a * ∏ q, ∏ o, g q o ω fun v => a (filtered_prime_power_condition q v o)) :
    RationalBoxApproximation 𝒜 (c + card (Q × linear_projection_condition) + c₁ + c₂ + 2) (N + N') PairedRepresentationBounds V
      fun ω (a : X → Λ ⊕ (Q × linear_projection_condition) × U → 𝒜.W) => ProjectiveBoxChart ω (fun x l => a x (.inl l)) *
        algebraic_independent_of_adjoin_eq_top (∀ q o, GradedFractionGenerators en (ld q o ω) fun v s => a (filtered_prime_power_condition q v o) (.inr ((q, v), cl s))) :=
  RationalBoxApproximation.finite_projection_reduction (g' := fun q o ω w => GradedFractionGenerators en (ld q o ω) fun v s => w v (.inr (cl s))) hU hC filtered_prime_power_condition wed_100 def_101 ist_100 hg hm h

lemma RationalBoxApproximation.rw {T : Type} (filtered_prime_power_condition : Q → linear_projection_condition → local_valuation_ring → X) (wed_100 : ∀ q v, (filtered_prime_power_condition q v).Injective)
    {ν : Q → local_valuation_ring → (R → F) → T} (hν : ∀ q o, fin_orthonormal_basis 𝒜.Γ c₁ (ν q o))
    (g : Q → T → (linear_projection_condition → Λ → 𝒜.W) → DifferentialHeightData) (ld : Q → T → P → ℕ) (m : Q → T → ℕ)
    (hg : ∀ q o ω, (∀ p, ld q (ν q o ω) p ≤ 𝒜.z) ∧ m q (ν q o ω) ≤ 𝒜.z ∧
      LieRepresentationData (𝓦 := 𝒜.period_domain_finite_data) (m q (ν q o ω)) en (ld q (ν q o ω)) (g q (ν q o ω)))
    (hm : ∀ ω, PairedRepresentationBounds ω → ∑ q, ∑ o, m q (ν q o ω) ≤ N')
    (h : RationalBoxApproximation 𝒜 c N PairedRepresentationBounds V fun ω a => ProjectiveBoxChart ω a * ∏ q, ∏ o, g q (ν q o ω) fun v => a (filtered_prime_power_condition q v o)) :
    RationalBoxApproximation 𝒜 (c + card (Q × linear_projection_condition) + c₁ + card P + 5) (N + card linear_projection_condition * N') PairedRepresentationBounds V
      fun ω (a : X → Λ ⊕ (Q × linear_projection_condition) × (P × Fin 𝒜.z ⊕ Fin 𝒜.z) → 𝒜.W) => ProjectiveBoxChart ω (fun x l => a x (.inl l)) *
        algebraic_independent_of_adjoin_eq_top (∀ q o, GradedFractionGenerators en (ld q (ν q o ω)) fun v s => a (filtered_prime_power_condition q v o) (.inr ((q, v), .inl s))) := by
  choose lv op H using fun q n => show ∃ lv, ∃ op : linear_projection_condition → Fin 𝒜.z → _, (∃ o ω, ν q o ω = n) →
      differential_height_operator_expansion (𝓦 := 𝒜.period_domain_finite_data) (U := P × Fin 𝒜.z ⊕ Fin 𝒜.z) (card linear_projection_condition * m q n) en (ld q n) (g q n) Sum.inl lv op by
    by_cases hn : ∃ o ω, ν q o ω = n
    · obtain ⟨o, ω, rfl⟩ := hn
      obtain ⟨lv, op, h⟩ := (hg q o ω).2.2.differential_elimination_bound (hg q o ω).1 (hg q o ω).2.1
      exact ⟨lv, op, fun _ => h⟩
    · exact ⟨default, default, fun h => absurd h hn⟩
  exact RationalBoxApproximation.weighted_coloring_bound (((WeightedIrreducibilityBounds.algebraic_relation_of_cofinite_specializations P).witt_filtration_finset_prod WeightedIrreducibilityBounds.fin).pol_100 WeightedIrreducibilityBounds.fin) (WeightedIrreducibilityBounds.fin.mono (by omega)) filtered_prime_power_condition wed_100 _
    (fun q o v u => (hν q o).map (lv q · v u)) (fun q o v u => (hν q o).map (op q · v u))
    (fun q o ω => H _ _ ⟨o, ω, rfl⟩)
    (fun ω hω => by simp only [← mul_sum]; exact Nat.mul_le_mul_left _ (hm ω hω)) h
end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
