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
  𝒜.P.c + 𝒜.P.Q * 𝒜.nb * (𝒜.𝓕.lw + 𝒜.𝓕.local_congruence_of_intertwining + 𝒜.p.m + 3) + 𝒜.P.DifferentialGeneratingSystem.s ≤ 𝒜.P.h ∧ 𝒜.p.AuxiliarySizeBounds 𝒜.P.h (𝒜.P.Q *
      𝒜.nb) 𝒜.P.σ
def Num_100 {R : Type} [Fintype R] (σ₁ : ℕ) (scaled_pair_sum : R → Option (ℕ × Bool)) (κ : R → F) : Prop := ∀ j,
    lie_102 scaled_pair_sum κ j ≤ σ₁

variable {𝒜 : PeriodDomainRepresentation} {X X' R R' Λ : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype
    Λ]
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
    fun v j => (h4 v j).mono hc, h5, fun κ hκ => (abv_100 κ hκ).trans hN, h7⟩
lemma RationalBoxApproximation.up (h : RationalBoxApproximation 𝒜 c N PairedRepresentationBounds V ProjectiveBoxChart) : RationalBoxApproximation (𝒜.up c) 0 N PairedRepresentationBounds V ProjectiveBoxChart := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5⟩ := h
  exact ⟨C, _, st, op, h1.trans (by simp [BlockMatrixModel.up, BlockMatrixModel.hom_100]), h2.trans (by simp [BlockMatrixModel.up, BlockMatrixModel.hom_100]),
      fun v i => (h3 v i).up, fun v j => (h4 v j).up, h5⟩
lemma RationalBoxApproximation.congr (h : RationalBoxApproximation 𝒜 c N PairedRepresentationBounds V ProjectiveBoxChart) {h_loc_1363} (e : ∀ ω a, h_loc_1363 ω a = ProjectiveBoxChart ω a) : RationalBoxApproximation 𝒜 c N PairedRepresentationBounds V h_loc_1363 := by
  exact funext₂ e ▸ h
lemma Num_100.prime_power_window_inl {σ₁ : ℕ} {scaled_pair_sum : R → Option (ℕ × Bool)} {extend_pair_index : R' → Option (ℕ × Bool)} {ω : R ⊕ R' →
    F}
    (h : Num_100 σ₁ (Sum.elim scaled_pair_sum extend_pair_index) ω) : Num_100 σ₁ scaled_pair_sum fun r => ω (.inl r) := by
  exact fun j => le_trans (by
    unfold lie_102; exact card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr)
        Sum.inl_injective.injOn) (h j)
lemma Num_100.exists_bounded_local_ideal_expansion (σ₁ : ℕ) (scaled_pair_sum : R → Option (ℕ × Bool)) : Num_100 σ₁ scaled_pair_sum 0 := by
  intro j; simp [lie_102]

private lemma operator_product_norm_bound {𝓕 : GradedEtaleSubstitutionSystem} {i : ℕ} {C : Type} [Fintype C] (t : X → Prop) (q : Prop)
    (op : X → C → (Λ → 𝓕.W) → DifferentialHeightData) (h : ∀ v j, 𝓕.EtaleSolution i _ (op v j)) (a : X → Λ → 𝓕.W) :
    isi_100 𝓕.D ((∏ v, algebraic_independent_of_adjoin_eq_top (t v) * ∏ j, op v j (a v)) * algebraic_independent_of_adjoin_eq_top q) ≤ 2 ^ (card X * card C * 𝓕.local_congruence_of_intertwining) := by
  have hp : ∀ {ι : Type} [Fintype ι] (f : ι → DifferentialHeightData) (b : ℝ), (∀ i, isi_100 𝓕.D (f i) ≤ b) →
      isi_100 𝓕.D (∏ i, f i) ≤ b ^ card ι := fun f b h =>
    (size_prod_le _ _).trans ((prod_le_prod₀ (fun i _ => matrix_norm_nonneg _ _) fun i _ => h i).trans_eq
        (by simp))
  rw [pow_mul', pow_mul']
  refine nonarchimedean_matrix_mul_bound.trans ((mul_le_of_le_one_right (matrix_norm_nonneg _ _) (integral_bound_le_one q)).trans ?_)
  exact hp _ _ fun v => nonarchimedean_matrix_mul_bound.trans ((mul_le_of_le_one_left (matrix_norm_nonneg _ _) (integral_bound_le_one
      _)).trans
    (hp _ _ fun j => 𝓕.isi_100 (h v j) (a v)))

private lemma substitution_data_card_bound (𝓕 : GradedEtaleSubstitutionSystem) :
    card (R → F) * card (X → Λ → 𝓕.W) ≤ 2 ^ (card R + card X * card Λ * 𝓕.lw) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, pow_add]
  refine Nat.mul_le_mul (by simp) ?_
  calc (card 𝓕.W ^ card Λ) ^ card X ≤ ((2 ^ 𝓕.lw) ^ card Λ) ^ card X := by gcongr; exact 𝓕.card
    _ = _ := by rw [← pow_mul, ← pow_mul]; ring

theorem RationalBoxApproximation.con_101 {U B : Type} [Fintype U] [Fintype B] {scaled_pair_sum : R → Option (ℕ × Bool)} (ok : 𝒜.AffineRelationSystem) (hk
    : 𝒜.k < 𝒜.km)
    (hR : finite_matrix_family_condition 𝒜.P 𝒜.k 𝒜.f scaled_pair_sum V) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (I : (R → F) → (X → Λ → 𝒜.W)
        → U → Prop)
    (g : (R → F) → (X → Λ → 𝒜.W) → U → finite_support_data → DifferentialHeightData) (g' : (R → F) → (X → Λ → 𝒜.W) → U → (Bool ⊕ B → F)
        → DifferentialHeightData)
    (hg : ∀ κ a u, IndicatorDecomposition 𝒜.P.DifferentialGeneratingSystem.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (I κ a u) (g κ a u))
    (hg' : ∀ κ a u s, g κ a u s = ∑ b : Bool ⊕ B → F, algebraic_independent_of_adjoin_eq_top (∀ c, b (.inl c) = algebraic_independent_of_adjoin_eq_top (s = some c)) * g'
        κ a u b)
    (hz : ∀ κ a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ a u b = 0)
    (h1 : card R ≤ 𝒜.nb) (h2 : card X * 𝒜.Γ.hom_100 c ≤ 𝒜.nb) (h3 : card U ≤ 𝒜.nb)
    (h : RationalBoxApproximation 𝒜 c N (Num_100 𝒜.σ₁ scaled_pair_sum) V fun κ a => algebraic_independent_of_adjoin_eq_top (q κ a) * ∏ u, algebraic_independent_of_adjoin_eq_top (I κ a u)) :
    ∃ V', finite_matrix_family_condition 𝒜.P (𝒜.k + 1) (R := R ⊕ U × (Bool ⊕ B)) 𝒜.f
        (Sum.elim scaled_pair_sum fun r => r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none) V' ∧
      RationalBoxApproximation (𝒜.next 1) c N (Num_100 𝒜.σ₁ (Sum.elim scaled_pair_sum fun r : U × (Bool ⊕ B) =>
        r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none)) V'
        fun ω a => algebraic_independent_of_adjoin_eq_top (q (fun r => ω (.inl r)) a) * ∏ u, g' (fun r => ω (.inl r)) a u fun b => ω
            (.inr (u, b)) := by
  obtain ⟨C, _, st, op, h_loc_21736, h2', h_loc_24669, h_loc_2751, h5, abv_100, h7, h_loc_9582⟩ := h
  refine ⟨_, hR.con_101 (m := 𝒜.nb * (1 + 𝒜.𝓕.lw + 𝒜.𝓕.local_congruence_of_intertwining)) (ok.2.1.fg_adjoin_and_is_transcendence_basis le_rfl (by omega) (by omega))
    (fun κ x a => (∏ v, algebraic_independent_of_adjoin_eq_top (∀ i, IsSaturated_1 x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * algebraic_independent_of_adjoin_eq_top (q κ a))
    (fun κ _ => I κ) (fun κ _ => g κ) (fun κ _ => g' κ)
    (fun κ x => by simp only [h_loc_9582, mul_assoc])
    (fun κ x a => (LieSupportProjector.witt_filtration_finset_prod fun v _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (LieSupportProjector.witt_filtration_finset_prod fun j _ => 𝒜.𝓕.f670928 (h5 v j κ) (a
        v))).mul
      (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928) (fun x => ?_) (fun κ _ => hg κ) (fun κ _ => hg' κ) (fun κ _ => hz κ) h3
    (le_of_eq_of_le (by ring) ok.2.2.1) ok.2.2.2, C, _, fun v i ω => st v i fun r => ω (.inl r),
    fun v j ω => op v j fun r => ω (.inl r), h_loc_21736, h2', fun v i => Pol_101.comp (h_loc_24669 v i) Sum.inl,
    fun v j => Pol_101.comp (h_loc_2751 v j) Sum.inl, fun v j κ => 𝒜.𝓕.mono (Nat.le_succ _) (h5 v j _),
    fun κ hκ => abv_100 _ hκ.prime_power_window_inl, fun κ o => h7 _ o, fun ω x => by simp only [mul_assoc]⟩
  rw [← ok.1]
  refine (sum_le_sum fun κ _ => sum_le_sum fun a _ =>
    operator_product_norm_bound _ _ (fun v j => op v j κ) (fun v j => h5 v j κ) a).trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (c := (2 : ℝ) ^ (card R + card X * card Λ * 𝒜.𝓕.lw))
    (by exact_mod_cast substitution_data_card_bound 𝒜.𝓕) (by positivity)).trans ?_
  rw [← pow_add]
  refine pow_le_pow_right₀ one_le_two ?_
  have := Nat.add_le_add (Nat.add_le_add h1 (Nat.mul_le_mul_right 𝒜.𝓕.lw ((Nat.mul_le_mul_left _
      h_loc_21736).trans h2)))
    (Nat.mul_le_mul_right 𝒜.𝓕.local_congruence_of_intertwining ((Nat.mul_le_mul_left _ h2').trans h2))
  linarith

lemma count_prod_eq_sum {α β : Type} [Fintype α] [Fintype β] (p : α × β → Prop) : o097893 p = ∑ a, o097893 fun b => p
    (a, b) := by
  simp only [count_eq_sum_indicator, Fintype.sum_prod_type]
lemma count_sum_type {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop) :
    o097893 p = o097893 (fun a => p (.inl a)) + o097893 fun b => p (.inr b) := by
  simp only [count_eq_sum_indicator, Fintype.sum_sum_type]
lemma bounded_lift_relation_mono {α : Type} [Fintype α] {p q : α → Prop} (h : ∀ a, p a → q a) : o097893 p ≤ o097893 q := by
  exact card_le_of_surj_on id fun a ha => ⟨a, h a ha, rfl⟩

lemma height_data_reindex {Y S U : Type} [Fintype Y] [Fintype S] [Fintype U] {W : Type} [Fintype W] [Inhabited W]
    (d : W)
    (pl : Y → X × S) (hi : pl.Injective) (T : Y → (U → W) → DifferentialHeightData) (T' : X × S → (U → W) → DifferentialHeightData)
    (h1 : ∀ y, T' (pl y) = T y) (h2 : ∀ s, (¬ ∃ y, pl y = s) → ∀ w, T' s w = algebraic_independent_of_adjoin_eq_top (∀ u, w u = d))
    (G : (Y → U → W) → DifferentialHeightData) : ∑ a : Y → U → W, (∏ y, T y (a y)) * G a = ∑ a : X → S × U → W,
      (∏ x, ∏ s, T' (x, s) fun u => a x (s, u)) * G fun y u => a (pl y).1 ((pl y).2, u) := by
  conv_rhs => rw [sum_function_uncurry]
  rw [← sum_extend_relation_terms (fun _ => d) pl hi]
  refine Fintype.sum_congr _ _ fun b => ?_
  show _ = (∏ x, ∏ s, T' (x, s) (b (x, s))) * G fun y => b (pl y)
  rw [← Fintype.prod_prod_type', Fintype.prod_of_injective pl hi (fun y => T y (b (pl y)))
    (fun p => if ∃ y, pl y = p then T' p (b p) else 1) (fun p hp => if_neg hp)
    fun y => by rw [if_pos ⟨y, rfl⟩, h1], ← prod_indicator_eq_indicator_forall, ← mul_assoc, ← prod_mul_distrib]
  congr 1
  refine Fintype.prod_congr _ _ fun p => ?_
  by_cases hp : ∃ y, pl y = p
  · simp [hp]
  · simp [hp, h2 p hp, funext_iff]
lemma double_sum_le_of_fibre_bound {Y S : Type} [Fintype Y] [Fintype S] (pl : Y → X × S) (hi : pl.Injective) (m : Y → ℕ)
    (m' : X → S → ℕ) (h1 : ∀ y, m' (pl y).1 (pl y).2 ≤ m y) (h2 : ∀ x s, (¬ ∃ y, pl y = (x, s)) →
        m' x s = 0) :
    ∑ x, ∑ s, m' x s ≤ ∑ y, m y := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective pl hi (fun y => m' (pl y).1 (pl y).2) (fun p => m' p.1 p.2)
    (fun p hp => h2 _ _ fun ⟨y, e⟩ => hp ⟨y, e⟩) fun _ => rfl).symm.trans_le ?_
  exact sum_le_sum fun y _ => h1 y

lemma RationalBoxApproximation.exists_alg_closed_valuation_extension {S : Type} [Fintype S] (h : RationalBoxApproximation 𝒜 c N PairedRepresentationBounds V ProjectiveBoxChart) (pl : (R → F) → X → X' × S)
    (cand : X' × S → X) (hc : ∀ ω x, cand (pl ω x) = x) (ho : ∀ y, fin_orthonormal_basis 𝒜.Γ c' fun ω => pl ω (cand y)
        = y) :
    RationalBoxApproximation 𝒜 (card S + c + 2 * c' + 414) N PairedRepresentationBounds V fun ω (a : X' → S × Λ → 𝒜.W) =>
      ProjectiveBoxChart ω fun x l => a (pl ω x).1 ((pl ω x).2, l) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582⟩ := h
  have hi : ∀ ω, (pl ω).Injective := fun ω a b e => by rw [← hc ω a, e, hc]
  haveI : Inhabited 𝒜.W := ⟨0⟩
  refine ⟨S × C, inferInstance, fun v p ω => @ite _ (pl ω (cand (v, p.1)) = (v, p.1))
      (Classical.propDecidable _)
      (st (cand (v, p.1)) p.2 ω) none,
    fun v p ω => @ite _ (pl ω (cand (v, p.1)) = (v, p.1)) (Classical.propDecidable _)
      (fun b : S × Λ → 𝒜.W => op (cand (v, p.1)) p.2 ω fun l => b (p.1, l)) fun _ => 1, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_⟩
  · exact (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul_left _ h1).trans ((arithmetic_descent_of_local_bounds _).trans (homogeneous_vanishing_bound_mono
      (by omega))))
  · exact (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul_left _ h2).trans ((arithmetic_descent_of_local_bounds _).trans (homogeneous_vanishing_bound_mono
      (by omega))))
  · exact fun v p => ((h3 (cand (v, p.1)) p.2).computable_ite (ho (v, p.1)) id none).mono (by omega)
  · exact fun v p => ((h4 (cand (v, p.1)) p.2).computable_ite (ho (v, p.1))
      (fun f (b : S × Λ → 𝒜.W) => f fun l => b (p.1, l)) fun _ => 1).mono (by omega)
  · intro v p κ; dsimp only; split_ifs
    exacts [𝒜.𝓕.exists_polynomial_lift_with_support (h5 (cand (v, p.1)) p.2 κ) fun l => some (p.1, l), 𝒜.𝓕.algebraic_relation_of_cofinite_specializations 1 (Or.inr rfl)]
  · intro κ hκ
    simp only [count_prod_eq_sum, ← sum_add_distrib]
    refine (double_sum_le_of_fibre_bound (pl κ) (hi κ) (fun y => o097893 (st y · κ ≠ none) + o097893 (op y · κ ≠ 1)) _ (fun y =>
        ?_)
      fun x s hn => ?_).trans (abv_100 κ hκ)
    · simp only [Prod.mk.eta, hc, if_true]
      exact Nat.add_le_add le_rfl (bounded_lift_relation_mono fun j hj e => hj (by rw [e]; rfl))
    · simp [show ¬ pl κ (cand (x, s)) = (x, s) from fun e => hn ⟨_, e⟩, funext_iff]
  · intro κ o
    obtain ⟨⟨x, l⟩, e, u⟩ := h7 κ o
    refine ⟨((pl κ x).1, (pl κ x).2, l), by simp [hc, e], fun ⟨x', s, l'⟩ e' => ?_⟩
    by_cases hx : pl κ (cand (x', s)) = (x', s)
    · cases u (cand (x', s), l') (by simpa [hx] using e'); rw [hx]
    · simp [hx] at e'
  · intro κ x
    refine (h_loc_9582 κ x).trans ((height_data_reindex (0 : 𝒜.W) (pl κ) (hi κ)
      (fun v w => algebraic_independent_of_adjoin_eq_top (∀ i, IsSaturated_1 x (st v i κ) (w i)) * ∏ j, op v j κ w)
      (fun p w => if pl κ (cand p) = p then algebraic_independent_of_adjoin_eq_top (∀ i, IsSaturated_1 x (st (cand p) i κ) (w i)) * ∏ j, op
          (cand p) j κ w
        else algebraic_independent_of_adjoin_eq_top (∀ u, w u = 0)) (fun y => by simp [hc]) (fun p hp w => if_neg fun e => hp ⟨_, e⟩)
      (ProjectiveBoxChart κ)).trans ?_)
    refine Fintype.sum_congr _ _ fun a => congrArg (· * _) (Fintype.prod_congr _ _ fun v => ?_)
    simp only [Prod.forall, Fintype.prod_prod_type]
    conv_rhs => rw [← prod_indicator_eq_indicator_forall, ← prod_mul_distrib]
    refine Fintype.prod_congr _ _ fun s => ?_
    by_cases hs : pl κ (cand (v, s)) = (v, s) <;> simp [hs, IsSaturated_1]

variable {Q local_valuation_ring linear_projection_condition P : Type} [Fintype Q] [Fintype local_valuation_ring] [Fintype linear_projection_condition] [Fintype P] {en : P → Bool → linear_projection_condition}
    {c₁ c₂ : ℕ}
def projection_height_condition {𝓦 : EtaleSubstitutionSystem} {Λ U C : Type} [Fintype U] [Fintype C] (N : ℕ) (g : (linear_projection_condition → Λ → 𝓦.W) → DifferentialHeightData)
    (g' : (linear_projection_condition → Λ ⊕ U → 𝓦.W) → Prop) (lv : linear_projection_condition → U → Prop) (op : linear_projection_condition → C → (Λ ⊕ U → 𝓦.W) → DifferentialHeightData) : Prop
        :=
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
  obtain ⟨pl, hp⟩ : ∃ pl : (Q × local_valuation_ring) × linear_projection_condition → X × (Q × linear_projection_condition), ∀ y, pl y = (filtered_prime_power_condition y.1.1 y.2 y.1.2, y.1.1,
      y.2) :=
    ⟨_, fun _ => rfl⟩
  have hi : pl.Injective := by
    rintro ⟨⟨q, o⟩, v⟩ ⟨⟨q', o'⟩, v'⟩ e
    simp only [hp, Prod.mk.injEq] at e
    obtain ⟨e1, rfl, rfl⟩ := e
    rw [wed_100 q v e1]
  let h_loc_21413 := Function.extend pl (fun y u ω => lv y.1.1 y.1.2 ω y.2 u) fun _ _ _ => False
  let iterated_cyclotomic_operator := Function.extend pl (fun y j ω => op' y.1.1 y.1.2 ω y.2 j) fun _ _ _ _ => 1
  have hL : ∀ p, (∀ u, fin_orthonormal_basis 𝒜.Γ c₁ (h_loc_21413 p u)) ∧ (∀ j, fin_orthonormal_basis 𝒜.Γ c₁ (iterated_cyclotomic_operator p j)) ∧ ∀ j ω, 𝒜.EtaleSolution _ (iterated_cyclotomic_operator p j
      ω) := by
    intro p; by_cases hp' : ∃ y, pl y = p
    · obtain ⟨y, rfl⟩ := hp'; simp only [h_loc_21413, iterated_cyclotomic_operator, hi.extend_apply]
      exact ⟨def_101 _ _ _, ist_100 _ _ _, fun j ω => (hg _ _ ω).1 _ j⟩
    · simp only [h_loc_21413, iterated_cyclotomic_operator, Function.extend_apply' _ _ _ hp']
      exact ⟨fun _ => fin_orthonormal_basis.const _, fun _ => fin_orthonormal_basis.const _, fun _ _ => 𝒜.𝓕.algebraic_relation_of_cofinite_specializations 1 (Or.inr rfl)⟩
  have hc1 : ∀ (A B : Type) [Fintype A] [Fintype B], card A ≤ 𝒜.Γ.hom_100 c → WeightedIrreducibilityBounds 𝒜.z c₂ B →
      card (A ⊕ (Q × linear_projection_condition) × B) ≤ 𝒜.Γ.hom_100 (c + card (Q × linear_projection_condition) + c₁ + c₂ + 2) := fun A B _ _ hA hB =>
    Fintype.card_sum.trans_le ((integral_polynomial_comparison hA (le_trans ((WeightedIrreducibilityBounds.algebraic_relation_of_cofinite_specializations (Q × linear_projection_condition)).witt_filtration_finset_prod hB) pow_le_homogeneous_vanishing_bound)).trans (homogeneous_vanishing_bound_mono (by
        omega)))
  refine ⟨C ⊕ (Q × linear_projection_condition) × C', inferInstance,
    fun x => Sum.elim (st x) fun p ω => if h_loc_21413 (x, p.1) p.2 ω then some none else none,
    fun x => Sum.elim (fun j ω b => op x j ω fun l => b (.inl l))
      fun p ω b => iterated_cyclotomic_operator (x, p.1) p.2 ω fun l => b (l.map id (p.1, ·)),
    hc1 _ _ h1 hU, hc1 _ _ h2 hC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x (l | p)
    · exact (h3 x l).mono (by omega)
    · exact (((hL _).1 p.2).map fun b => if b then some none else none).option_equiv_left_rename_some.mono
        (by omega)
  · rintro x (j | p)
    · exact algebraic_valuation_subring.mono (Pol_101.map (h4 x j) fun f (b : Λ ⊕ (Q × linear_projection_condition) × U → 𝒜.W) => f fun l => b (.inl l))
        (by omega)
    · exact (((hL _).2.1 p.2).map fun f (b : Λ ⊕ (Q × linear_projection_condition) × U → 𝒜.W) =>
        f fun l => b (l.map id (p.1, ·))).option_equiv_left_rename_some.mono (by omega)
  · rintro x (j | p) κ
    · exact 𝒜.𝓕.exists_polynomial_lift_with_support (h5 x j κ) fun l => some (Sum.inl l)
    · exact 𝒜.𝓕.exists_polynomial_lift_with_support ((hL _).2.2 p.2 κ) fun l => some (l.map id (p.1, ·))
  · intro κ hκ
    refine (sum_le_sum fun x _ => (?_ : _ ≤ (o097893 (st x · κ ≠ none) + o097893 (op x · κ ≠ 1)) +
      ∑ coordinate_lift_mul_vec, (o097893 (h_loc_21413 (x, coordinate_lift_mul_vec) · κ) + o097893 (iterated_cyclotomic_operator (x, coordinate_lift_mul_vec) · κ ≠ 1)))).trans ?_
    · simp only [count_sum_type, count_prod_eq_sum, Sum.elim_inl, Sum.elim_inr, ne_eq, ite_eq_right_iff,
        reduceCtorEq, imp_false,
        not_not, sum_add_distrib]
      rw [add_add_add_comm]
      gcongr <;> exact bounded_lift_relation_mono fun j hj e => hj (by rw [e]; rfl)
    · refine sum_add_distrib.le.trans (Nat.add_le_add (abv_100 κ hκ) ((double_sum_le_of_fibre_bound pl hi
        (fun y => o097893 (lv y.1.1 y.1.2 κ y.2) + o097893 (op' y.1.1 y.1.2 κ y.2 · ≠ 1)) _ (fun y => ?_)
        fun x s hs => ?_).trans ?_))
      · simp only [Prod.mk.eta, h_loc_21413, iterated_cyclotomic_operator, hi.extend_apply, le_refl]
      · simp [h_loc_21413, iterated_cyclotomic_operator, Function.extend_apply' _ _ _ hs, funext_iff]
      · simp only [Fintype.sum_prod_type]
        exact (sum_le_sum fun q _ => sum_le_sum fun o _ => (hg q o κ).2.1).trans (hm κ hκ)
  · intro κ o
    obtain ⟨⟨x, l⟩, e, u⟩ := h7 κ o
    refine ⟨(x, .inl l), e, ?_⟩
    rintro ⟨x', l' | p⟩ e'
    · cases u (x', l') e'; rfl
    · by_cases hc : h_loc_21413 (x', p.1) p.2 κ <;> simp [hc] at e'
  · intro κ x
    have hS : ∀ P (w : 𝒜.W), IsSaturated_1 x (if P then some none else none) w = (¬ P → w = 0) := fun P w =>
        by
      by_cases hP : P <;> simp [IsSaturated_1, hP]
    have hsplit : ∀ Mie_100 : (X → Λ ⊕ (Q × linear_projection_condition) × U → 𝒜.W) → DifferentialHeightData, ∑ a', Mie_100 a' =
        ∑ a : X → _, ∑ b : X → _, Mie_100 fun x => Sum.elim (a x) (b x) := fun Mie_100 => by
      rw [← Fintype.sum_prod_type']
      exact (((Equiv.piCongrRight fun _ => Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)).symm.sum_comp Mie_100).symm
    haveI : Inhabited 𝒜.W := ⟨0⟩
    rw [h_loc_9582 κ x, hsplit]
    refine Fintype.sum_congr _ _ fun a => ?_
    beta_reduce
    rw [← Fintype.prod_prod_type' (f := fun q o => g q o κ fun v => a (filtered_prime_power_condition q v o))]
    simp only [(hg _ _ κ).2.2]
    rw [← sum_pi_prod_eq_prod_sum, ← sum_curry_eq_sum (A := Q × local_valuation_ring) (B := linear_projection_condition), mul_sum, mul_sum]
    refine (Fintype.sum_congr _ _ fun Z => ?_).trans ((height_data_reindex 0 pl hi
      (fun y w => algebraic_independent_of_adjoin_eq_top (∀ u, ¬ lv y.1.1 y.1.2 κ y.2 u → w u = 0) *
        ∏ j, op' y.1.1 y.1.2 κ y.2 j (Sum.elim (a (filtered_prime_power_condition y.1.1 y.2 y.1.2)) w))
      (fun p w => algebraic_independent_of_adjoin_eq_top (∀ u, ¬ h_loc_21413 p u κ → w u = 0) * ∏ j, iterated_cyclotomic_operator p j κ (Sum.elim (a p.1) w))
      (fun y => funext fun w => by simp only [h_loc_21413, iterated_cyclotomic_operator, hi.extend_apply]; simp only [hp])
      (fun p hp' w => by simp [h_loc_21413, iterated_cyclotomic_operator, Function.extend_apply' _ _ _ hp'])
      fun Z => (∏ v, algebraic_independent_of_adjoin_eq_top (∀ i, IsSaturated_1 x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * (ProjectiveBoxChart κ a *
        ∏ measure_index_size : Q × local_valuation_ring, algebraic_independent_of_adjoin_eq_top (g' measure_index_size.1 measure_index_size.2 κ fun v => Sum.elim (a (filtered_prime_power_condition measure_index_size.1 v measure_index_size.2)) (Z (measure_index_size,
            v))))).trans
      (Fintype.sum_congr _ _ fun b => ?_))
    · simp only [Fintype.prod_prod_type, prod_mul_distrib]; ring
    · simp only [hp, hS, Fintype.prod_sum_type, Fintype.prod_prod_type, Sum.forall, Prod.forall,
        Sum.elim_inl, Sum.elim_inr, Sum.elim_map, Function.comp_def, id_eq, ← indicator_mul_indicator, ← prod_indicator_eq_indicator_forall,
        prod_mul_distrib]
      ring

lemma RationalBoxApproximation.weighted_coloring_bound {U C' : Type} [Fintype U] [Fintype C'] (hU : WeightedIrreducibilityBounds 𝒜.z c₂ U) (hC : WeightedIrreducibilityBounds 𝒜.z c₂ C')
    (filtered_prime_power_condition : Q → linear_projection_condition → local_valuation_ring → X) (wed_100 : ∀ q v, (filtered_prime_power_condition q v).Injective) (cl : P × Fin 𝒜.z → U)
    {g : Q → local_valuation_ring → (R → F) → (linear_projection_condition → Λ → 𝒜.W) → DifferentialHeightData} {ld : Q → local_valuation_ring → (R → F) → P → ℕ} {m : Q → local_valuation_ring → (R →
        F) → ℕ}
    {lv : Q → local_valuation_ring → (R → F) → linear_projection_condition → U → Prop} {op' : Q → local_valuation_ring → (R → F) → linear_projection_condition → C' → (Λ ⊕ U → 𝒜.W) → DifferentialHeightData}
    (def_101 : ∀ q o v u, fin_orthonormal_basis 𝒜.Γ c₁ (lv q o · v u)) (ist_100 : ∀ q o v u, fin_orthonormal_basis 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, differential_height_operator_expansion (𝓦 := 𝒜.period_domain_finite_data) (m q o ω) en (ld q o ω) (g q o ω) cl (lv q o ω) (op' q o ω))
    (hm : ∀ ω, PairedRepresentationBounds ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : RationalBoxApproximation 𝒜 c N PairedRepresentationBounds V fun ω a => ProjectiveBoxChart ω a * ∏ q, ∏ o, g q o ω fun v => a (filtered_prime_power_condition q v o)) :
    RationalBoxApproximation 𝒜 (c + card (Q × linear_projection_condition) + c₁ + c₂ + 2) (N + N') PairedRepresentationBounds V
      fun ω (a : X → Λ ⊕ (Q × linear_projection_condition) × U → 𝒜.W) => ProjectiveBoxChart ω (fun x l => a x (.inl l)) *
        algebraic_independent_of_adjoin_eq_top (∀ q o, GradedFractionGenerators en (ld q o ω) fun v s => a (filtered_prime_power_condition q v o) (.inr ((q, v), cl s))) := by
  exact RationalBoxApproximation.finite_projection_reduction (g' := fun q o ω y => GradedFractionGenerators en (ld q o ω) fun v s => y v (.inr (cl s))) hU hC filtered_prime_power_condition wed_100 def_101
      ist_100 hg hm h

lemma RationalBoxApproximation.rw {T : Type} (filtered_prime_power_condition : Q → linear_projection_condition → local_valuation_ring → X) (wed_100 : ∀ q v, (filtered_prime_power_condition q v).Injective)
    {ν : Q → local_valuation_ring → (R → F) → T} (hν : ∀ q o, fin_orthonormal_basis 𝒜.Γ c₁ (ν q o))
    (g : Q → T → (linear_projection_condition → Λ → 𝒜.W) → DifferentialHeightData) (ld : Q → T → P → ℕ) (m : Q → T → ℕ)
    (hg : ∀ q o ω, (∀ p, ld q (ν q o ω) p ≤ 𝒜.z) ∧ m q (ν q o ω) ≤ 𝒜.z ∧
      LieRepresentationData (𝓦 := 𝒜.period_domain_finite_data) (m q (ν q o ω)) en (ld q (ν q o ω)) (g q (ν q o ω)))
    (hm : ∀ ω, PairedRepresentationBounds ω → ∑ q, ∑ o, m q (ν q o ω) ≤ N')
    (h : RationalBoxApproximation 𝒜 c N PairedRepresentationBounds V fun ω a => ProjectiveBoxChart ω a * ∏ q, ∏ o, g q (ν q o ω) fun v => a (filtered_prime_power_condition q v o)) :
    RationalBoxApproximation 𝒜 (c + card (Q × linear_projection_condition) + c₁ + card P + 5) (N + card linear_projection_condition * N') PairedRepresentationBounds V
      fun ω (a : X → Λ ⊕ (Q × linear_projection_condition) × (P × Fin 𝒜.z ⊕ Fin 𝒜.z) → 𝒜.W) => ProjectiveBoxChart ω (fun x l => a x (.inl
          l)) *
        algebraic_independent_of_adjoin_eq_top (∀ q o, GradedFractionGenerators en (ld q (ν q o ω)) fun v s => a (filtered_prime_power_condition q v o) (.inr ((q, v), .inl s))) := by
  have key : ∀ q t, ∃ lv op, (∃ o ω, ν q o ω = t) → differential_height_operator_expansion (𝓦 := 𝒜.period_domain_finite_data) (C := Fin 𝒜.z) (card linear_projection_condition * m q
      t) en
      (ld q t) (g q t) (Sum.inl (β := Fin 𝒜.z)) lv op := fun q t => by
    by_cases hex : ∃ o ω, ν q o ω = t
    · obtain ⟨o, ω, rfl⟩ := hex
      exact (LieRepresentationData.differential_elimination_bound (hg q o ω).2.2 (hg q o ω).1 (hg q o ω).2.1).imp fun _ => .imp fun _ h _ => h
    · exact ⟨fun _ _ => False, fun _ _ _ => 1, fun h => (hex h).elim⟩
  choose CanonicalHeights_1 h_le_2840 h_loc_20689 using key
  refine (RationalBoxApproximation.weighted_coloring_bound (((WeightedIrreducibilityBounds.algebraic_relation_of_cofinite_specializations P).witt_filtration_finset_prod WeightedIrreducibilityBounds.fin).pol_100 WeightedIrreducibilityBounds.fin) (WeightedIrreducibilityBounds.fin.mono (by omega)) filtered_prime_power_condition wed_100 Sum.inl
    (fun q o v u => (hν q o).map fun t => CanonicalHeights_1 q t v u) (fun q o v u => (hν q o).map fun t => h_le_2840 q t
        v u)
    (fun q o ω => h_loc_20689 q _ ⟨o, ω, rfl⟩) (fun ω hω => ?_) h).mono (by omega) le_rfl
  simp only [← mul_sum]; exact Nat.mul_le_mul_left _ (hm ω hω)
end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
