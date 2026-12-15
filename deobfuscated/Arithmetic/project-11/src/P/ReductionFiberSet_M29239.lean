module

public import P.ComputableCoordinatePredicates_M31369

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace FiniteFamilies_5
variable {𝓦 : EtaleSubstitutionSystem} {V P Λ Λ' U U₀ : Type} [Fintype V] [Fintype P] [Fintype U] [Fintype U₀] {N z : ℕ}
  {en : P → Bool → V} {n : P → ℕ}

lemma lie_representation_reindex {g : (V → Λ → 𝓦.W) → DifferentialHeightData} (h : LieRepresentationData N en n g) (e : Λ → Λ') :
    LieRepresentationData N en n fun x : V → Λ' → 𝓦.W => g fun v l => x v (e l) := by
  obtain ⟨Θ, C, _, _, k, h, A, h1, h2, h3, h4, h5⟩ := h
  have he : ∀ (x : Λ' → 𝓦.W) (θ : Θ → 𝓦.W), (fun j => Sum.elim x θ (Sum.map e id j)) = Sum.elim (fun l => x (e l)) θ :=
    fun x θ => by ext (j | j) <;> rfl
  exact ⟨Θ, C, _, _, k, h, fun c w => A c fun j => w (j.map e id), h1, h2, fun c => EtaleSubstitutionSystem.comp (h3 c) _,
    fun c x θ θ' H => by simp only [he]; exact h4 _ _ _ _ H, fun x => by simp only [he]; exact h5 _⟩

lemma sum_functions_sum_type {W : Type} [Fintype W] (Φ : (V → U ⊕ U₀ → W) → DifferentialHeightData) :
    ∑ y, Φ y = ∑ y : V → U → W, ∑ y' : V → U₀ → W, Φ fun v => Sum.elim (y v) (y' v) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun y => (fun v u => y v (.inl u), fun v u => y v (.inr u)),
    fun p v => Sum.elim (p.1 v) (p.2 v), fun y => by ext v (u | u) <;> rfl, fun _ => rfl⟩ _ _
    fun y => congrArg Φ (by ext v (u | u) <;> rfl)

lemma lie_representation_sum_auxiliary {g : (V → Λ ⊕ U₀ → 𝓦.W) → DifferentialHeightData} (h : LieRepresentationData N en n g) (hn : ∀ p, n p ≤ z) (hN : N ≤ z) (e : U₀ ↪ U)
    (T : (V → U₀ → 𝓦.W) → Prop) {f : (V → Λ → 𝓦.W) → DifferentialHeightData}
    (hf : ∀ x, f x = ∑ y : V → U₀ → 𝓦.W, g (fun v => Sum.elim (x v) (y v)) * algebraic_independent_of_adjoin_eq_top (T y)) :
    ∃ lv, ∃ op : V → Fin z → _, projection_height_condition (U := U ⊕ (P × Fin z ⊕ Fin z)) (card V * (card U₀ + N)) f
      (fun w => GradedFractionGenerators en n (fun v s => w v (.inr (.inr (.inl s)))) ∧ T fun v u => w v (.inr (.inl (e u)))) lv op := by
  obtain ⟨lv, op, h1, h2, h3⟩ := (lie_representation_reindex h (Sum.map id e)).differential_elimination_bound hn hN
  let ρ : (Λ ⊕ U) ⊕ (P × Fin z ⊕ Fin z) → Λ ⊕ U ⊕ (P × Fin z ⊕ Fin z) := Equiv.sumAssoc ..
  refine ⟨fun v => Sum.elim (fun u => ∃ a, e a = u) (lv v), fun v c w => op v c fun l => w (ρ l),
    fun v c => EtaleSubstitutionSystem.comp (h1 v c) _, ?_, fun x => ?_⟩
  · rw [mul_add]
    simp only [count_sum_type, Sum.elim_inl, Sum.elim_inr, add_assoc]
    rw [sum_add_distrib]
    refine add_le_add (sum_le_card_nsmul _ _ _ fun v _ => ?_) (le_trans (sum_le_sum fun v _ => ?_) h2)
    · exact (card_le_of_surj_on e fun u ⟨a, h⟩ => ⟨a, trivial, h⟩).trans_eq count_true_eq_card
    · rw [← add_assoc, ← count_sum_type (lv v)]
      exact Nat.add_le_add_left (bounded_lift_relation_mono fun c hc h => hc (by rw [h]; rfl)) _
  have hi : Function.Injective (Prod.map (id : V → V) e) := Function.injective_id.prodMap e.injective
  rw [hf, ← sum_curry_eq_sum, ← sum_extend_relation_terms (0 : 𝓦.W) _ hi, sum_functions_sum_type, ← sum_curry_eq_sum]
  refine sum_congr rfl fun y _ => ?_
  have k := h3 fun v => Sum.elim (x v) fun u => y (v, u)
  have e1 : (fun v l => Sum.elim (x v) (fun u => y (v, u)) (Sum.map id e l)) =
      fun v => Sum.elim (x v) fun u => y (Prod.map id e (v, u)) := by ext v (l | l) <;> rfl
  have e2 : ∀ (y' : V → P × Fin z ⊕ Fin z → 𝓦.W) v, (fun l => Sum.elim (x v) (Sum.elim (fun u => y (v, u)) (y' v))
      (ρ l)) = Sum.elim (Sum.elim (x v) fun u => y (v, u)) (y' v) := fun y' v => by ext ((l | l) | l) <;> rfl
  simp only [e1] at k
  rw [k, sum_mul, mul_sum]
  refine sum_congr rfl fun y' _ => ?_
  simp only [e2, Sum.forall, Sum.elim_inl, Sum.elim_inr, ← indicator_mul_indicator, prod_mul_distrib, prod_indicator_eq_indicator_forall, Prod.forall,
    Prod.exists, Prod.map_apply, id, Prod.mk.injEq, exists_and_left, exists_eq_left]
  ring

variable {H G₁ : Type} [Fintype H] [Fintype G₁] [AddCommGroup H] {f₁ : G₁ → Equiv.Perm H} {d β ld lam : ℕ}

abbrev reduction_fiber_set (z β : ℕ) (H G₁ : Type) := ((Fin z × H) × Bool × Fin β) ⊕ ((H × G₁) × Fin z ⊕ Fin z)

def permutation_exponent_condition {P₀ : Type} [Fintype P₀] (f₁ : G₁ → Equiv.Perm H) (h_arg_3838 : P₀ → Bool → H) (β C : ℕ) (al : P₀ → ℕ) (r : ℕ)
    (be : H × G₁ → ℕ) : Prop :=
  ∀ (𝓦 : EtaleSubstitutionSystem) (Λ : Type) (z : ℕ) (cl : P₀ → Bool → Fin z → Λ), (∀ p, al p ≤ z) → C * (∑ p, al p + 1) ≤ z →
    ∃ lv, ∃ op : H → Fin z → _, projection_height_condition (𝓦 := 𝓦) (U := reduction_fiber_set z β H G₁)
      (card H * (2 * β * card H + 1) * (C * (∑ p, al p + 1)))
      (fun x : H → Λ → 𝓦.W => algebraic_independent_of_adjoin_eq_top (∀ p (j : Fin z), j < al p →
        x (h_arg_3838 p false) (cl p false j) = x (h_arg_3838 p true) (cl p true j)))
      (fun w => GradedFractionGenerators (action_endpoint f₁) be (fun v s => w v (.inr (.inr (.inl s)))) ∧
        ComputableCoordinatePredicates (fun _ u t => Sum.inr (Sum.inl (u, t))) r w) lv op

lemma exists_bounded_multiplicities {P₀ : Type} [Fintype P₀] {h_arg_3838 : P₀ → Bool → H} {h : ℕ} (hC : SubspaceDivisorData f₁ d β ld lam)
    (hh : ∀ b u, #{p | h_arg_3838 p b = u} ≤ h) : ∃ C : ℕ, ∀ al : P₀ → ℕ, ∃ (r : ℕ) (be : H × G₁ → ℕ),
    r ≤ C * (∑ p, al p + 1) ∧ (∀ p, be p ≤ C * (∑ p, al p + 1)) ∧
    card G₁ * ∑ u, ∑ i, be (u, i) ^ 2 + d * (card H * (d * (r * card H * ld) ^ 2)) ≤
      2 * lam * h * ∑ p, al p ^ 2 + C ∧ permutation_exponent_condition f₁ h_arg_3838 β C al r be := by
  obtain ⟨C, hC⟩ := hC
  refine ⟨C, fun al => ?_⟩
  obtain ⟨r, be, h0, h1, h2, h3⟩ := hC (Σ p, Fin (al p)) (h_arg_3838 ·.1 false) (h_arg_3838 ·.1 true)
  simp only [Fintype.card_sigma, Fintype.card_fin] at h0 h1 h3
  refine ⟨r, be, h0, h1, h2.trans ?_, fun 𝓦 Λ z cl hz hz' => ?_⟩
  · have k : ∀ b, ∑ u, o097893 (fun t : Σ p, Fin (al p) => h_arg_3838 t.1 b = u) ^ 2 ≤ h * ∑ p, al p ^ 2 := fun b => by
      rw [← Nat.cast_le (α := ℝ)]
      push_cast
      refine (sum_le_sum fun u _ => (le_of_eq ?_).trans ((square_sum_le_card_mul_sum_sq (h_arg_3838 · b = u) fun p => (al p : ℝ)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hh b u)) (sum_nonneg fun _ _ => by positivity)))).trans
        (le_of_eq ?_)
      · rw [count_eq_sum_indicator, Fintype.sum_sigma]; simp [apply_ite Finset.card]
      · rw [← mul_sum, sum_comm]; simp
    nlinarith [Nat.mul_le_mul_left lam (add_le_add (k false) (k true))]
  obtain ⟨g, hg, he⟩ := h3 𝓦 Λ (fun t => cl t.1 false (t.2.castLE (hz _))) fun t => cl t.1 true (t.2.castLE (hz _))
  have hr := h0.trans hz'
  obtain ⟨lv, op, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := lie_representation_sum_auxiliary hg (fun p => (h1 p).trans hz') hz'
    (((Fin.castLEEmb hr).prodMap (.refl H)).prodMap (.refl (Bool × Fin β)))
    (fun y => ∀ (q : Fin r × H) v t, y v (q, true, t) = y (v + q.2) (q, false, t))
    (f := fun x => algebraic_independent_of_adjoin_eq_top (∀ p (j : Fin z), j < al p → x (h_arg_3838 p false) (cl p false j) = x (h_arg_3838 p true) (cl p true j)))
    fun x => by
      simp only [prod_indicator_eq_indicator_forall] at he
      refine Eq.trans (indicator_congr ⟨fun h t => ?_, fun h p j hj => ?_⟩) (he x)
      exacts [h _ _ t.2.2, h ⟨p, j, hj⟩]
  refine ⟨lv, op, shifted_commutator_sandwich_eq_zero, mul_106.trans ?_, fun x => (ad_mul_vec_eq_inclusion_mul_ad_mul_projection x).trans (sum_congr rfl fun y _ => ?_)⟩
  · rw [mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (2 * β * card H) h0]
  · exact congrArg _ (indicator_congr (and_congr Iff.rfl
      ⟨fun H u hu => H (⟨u.1, hu⟩, u.2), fun H q => H (q.1.castLE hr, q.2) q.1.2⟩))

lemma orthonormal_basis_dependent_comp [Fact (2 ≤ z)] {Γ : BlockMatrixModel (Fin z) z} {R T α : Type} {c : ℕ} {ν : (R → F) → T} (h : fin_orthonormal_basis Γ c ν)
    {p : T → Prop} (hp : ∀ ω, p (ν ω)) (g : ∀ s, p s → α) : fin_orthonormal_basis Γ c fun ω => g (ν ω) (hp ω) :=
  (h.map fun s => if hs : p s then g s hs else g (ν 0) (hp 0)).congr fun ω => by simp [hp ω]

lemma period_domain_cusp_estimate {P₀ : Type} [Fintype P₀] {h_arg_3838 : P₀ → Bool → H} {C : ℕ} {cusp_norm_bounds : (P₀ → ℕ) → ℕ}
    {be : (P₀ → ℕ) → H × G₁ → ℕ} (hp : ∀ al, permutation_exponent_condition f₁ h_arg_3838 β C al (cusp_norm_bounds al) (be al)) {𝒜 : PeriodDomainRepresentation} {X X' R Λ : Type}
    [Fintype X] [Fintype X'] [Fintype R] [Fintype Λ] (ε : X' × H ≃ X) {c c₁ N N' : ℕ} {PairedRepresentationBounds : (R → F) → Prop}
    {V : (R → F) → (𝒜.RationalMatrixFamilyBounds → 𝒜.W) → DifferentialHeightData} {q : (R → F) → (X → Λ → 𝒜.W) → Prop} {al : X' → (R → F) → P₀ → ℕ}
    (ho : ∀ o, fin_orthonormal_basis 𝒜.Γ c₁ (al o)) {cl : X' → P₀ → Bool → Fin 𝒜.z → Λ} (h1 : ∀ o ω p, al o ω p ≤ 𝒜.z)
    (h2 : ∀ o ω, C * (∑ p, al o ω p + 1) ≤ 𝒜.z) (hN : ∀ ω, PairedRepresentationBounds ω → ∑ o, C * (∑ p, al o ω p + 1) ≤ N')
    (h : RationalBoxApproximation 𝒜 c N PairedRepresentationBounds V fun ω a => algebraic_independent_of_adjoin_eq_top (q ω a ∧ ∀ o p (j : Fin 𝒜.z), j < al o ω p →
      a (ε (o, h_arg_3838 p false)) (cl o p false j) = a (ε (o, h_arg_3838 p true)) (cl o p true j))) :
    ∃ (Λ' : Type) (_ : Fintype Λ') (μ : Λ → Λ') (bounded_weighted_family_estimate : H → (H × G₁) × Fin 𝒜.z → Λ')
      (eventually_one_le_weighted_norm_sq : H → Fin 𝒜.z × H → Bool × Fin β → Λ'),
      RationalBoxApproximation 𝒜 (c + c₁ + (2 * card H + 2 * β + card (H × G₁) + 9)) (N + card H * (2 * β * card H + 1) * N') PairedRepresentationBounds V
        fun ω (a : X → Λ' → 𝒜.W) => algebraic_independent_of_adjoin_eq_top ((q ω (fun x l => a x (μ l)) ∧
          ∀ o, GradedFractionGenerators (action_endpoint f₁) (be (al o ω)) fun v s => a (ε (o, v)) (bounded_weighted_family_estimate v s)) ∧
          ∀ o, ComputableCoordinatePredicates eventually_one_le_weighted_norm_sq (cusp_norm_bounds (al o ω)) fun v => a (ε (o, v))) := by
  choose lv op hg using fun o (s : P₀ → ℕ) (hs : (∀ p, s p ≤ 𝒜.z) ∧ C * (∑ p, s p + 1) ≤ 𝒜.z) =>
    hp s 𝒜.period_domain_finite_data Λ 𝒜.z (cl o) hs.1 hs.2
  have hU : WeightedIrreducibilityBounds 𝒜.z (card H + 2 * β + card (H × G₁) + 6) (reduction_fiber_set 𝒜.z β H G₁) :=
    (WeightedIrreducibilityBounds.pol_100 (WeightedIrreducibilityBounds.witt_filtration_finset_prod (WeightedIrreducibilityBounds.witt_filtration_finset_prod WeightedIrreducibilityBounds.fin (WeightedIrreducibilityBounds.algebraic_relation_of_cofinite_specializations H)) (WeightedIrreducibilityBounds.algebraic_relation_of_cofinite_specializations _)) (WeightedIrreducibilityBounds.pol_100 (WeightedIrreducibilityBounds.witt_filtration_finset_prod (WeightedIrreducibilityBounds.algebraic_relation_of_cofinite_specializations _) WeightedIrreducibilityBounds.fin) WeightedIrreducibilityBounds.fin)).mono
      (by simp; omega)
  have s := RationalBoxApproximation.finite_projection_reduction (Q := Unit) (ProjectiveBoxChart := fun ω a => algebraic_independent_of_adjoin_eq_top (q ω a)) (N' := card H * (2 * β * card H + 1) * N') hU
    (WeightedIrreducibilityBounds.fin.mono (by omega)) (fun _ v o => ε (o, v)) (fun _ _ _ _ h => congrArg Prod.fst (ε.injective h))
    (fun _ o v u => orthonormal_basis_dependent_comp (ho o) (fun ω => ⟨h1 o ω, h2 o ω⟩) fun s hs => lv o s hs v u)
    (fun _ o v u => orthonormal_basis_dependent_comp (ho o) (fun ω => ⟨h1 o ω, h2 o ω⟩) fun s hs => op o s hs v u)
    (fun _ o ω => hg o (al o ω) ⟨h1 o ω, h2 o ω⟩)
    (fun ω hω => by rw [Fintype.sum_unique, ← mul_sum]; exact Nat.mul_le_mul_left _ (hN ω hω))
    (h.congr fun ω a => by simp only [Fintype.prod_unique, prod_indicator_eq_indicator_forall, indicator_mul_indicator])
  refine ⟨_, _, Sum.inl, fun v s => .inr (((), v), .inr (.inl s)), fun v u t => .inr (((), v), .inl (u, t)),
    (s.mono (by rw [Fintype.card_prod Unit, Fintype.card_unit]; omega) le_rfl).congr fun ω a => ?_⟩
  simp only [indicator_mul_indicator, Unique.forall_iff, forall_and, and_assoc]
  rfl

end FiniteFamilies_5

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
