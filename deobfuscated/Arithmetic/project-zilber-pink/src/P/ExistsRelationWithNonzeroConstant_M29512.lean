module

public import P.ExistsUniformTraceBound_M08877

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

def o097893 {α : Type} [Fintype α] (p : α → Prop) : ℕ := #{x | p x}
lemma prime_index_count_eq_card {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] : o097893 p = #{x | p x} := by
  unfold o097893; congr
lemma count_eq_sum_indicator {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    o097893 p = ∑ x, if p x then 1 else 0 := by
  rw [prime_index_count_eq_card, card_filter]
lemma count_eq_card_subtype {α : Type} [Fintype α] (p : α → Prop) [Fintype {x // p x}] :
    o097893 p = card {x // p x} := by
  rw [o097893, Fintype.card_of_subtype] <;> simp
lemma card_le_of_surj_on {α β : Type} [Fintype α] [Fintype β] {p : α → Prop} {q : β → Prop} (f : β → α)
    (h : ∀ a, p a → ∃ b, q b ∧ f b = a) : o097893 p ≤ o097893 q :=
  card_le_card_of_surjOn f fun a ha => by simpa using h a (by simpa using ha)
@[simp] lemma count_true_eq_card {α : Type} [Fintype α] : o097893 (fun _ : α => True) = card α := by
  simp [o097893]
@[simp] lemma count_false_eq_zero {α : Type} [Fintype α] : o097893 (fun _ : α => False) = 0 := by
  simp [o097893]
lemma sum_eq_inl_or_inr {α β : Type} (x : α ⊕ β) : (∃ a, x = .inl a) ∨ ∃ b, x = .inr b := by
  cases x <;> simp

structure EtaleSubstitutionSystem where
  W : Type
  [ist_101 : Fintype W] [ite_101 : Zero W]
  EtaleSolution : ∀ Λ : Type, ((Λ → W) → DifferentialHeightData) → Prop
  exists_polynomial_lift_with_support : ∀ {Λ Λ' f}, EtaleSolution Λ f → ∀ r : Λ → Option Λ', EtaleSolution Λ' fun a => f fun i => (r i).elim 0 a
  eq : ∀ {Λ} (i j : Λ), EtaleSolution Λ fun a => algebraic_independent_of_adjoin_eq_top (a i = a j)
  algebraic_relation_of_cofinite_specializations : ∀ {Λ} (c : DifferentialHeightData), c = 0 ∨ c = 1 → EtaleSolution Λ fun _ => c
attribute [instance] EtaleSubstitutionSystem.ist_101 EtaleSubstitutionSystem.ite_101
variable {𝓦 : EtaleSubstitutionSystem} {Λ Λ' ι V P J : Type} [Fintype V] {N N' : ℕ} {en : P → Bool → V}
  {n n' : P → ℕ} {g g' : (V → Λ → 𝓦.W) → DifferentialHeightData}
lemma EtaleSubstitutionSystem.comp {f} (h : 𝓦.EtaleSolution Λ f) (r : Λ → Λ') : 𝓦.EtaleSolution Λ' fun a => f fun i => a (r i) :=
  𝓦.exists_polynomial_lift_with_support h (some ∘ r)

def exi_102 (en : P → Bool → V) (k : P ⊕ V) (v : V) : Prop :=
  k.elim (fun p => ∃ b, en p b = v) (· = v)
def LieRepresentationData (N : ℕ) (en : P → Bool → V) (n : P → ℕ) (g : (V → Λ → 𝓦.W) → DifferentialHeightData) : Prop :=
  ∃ (Θ C : Type) (_ : Fintype Θ) (_ : Fintype C) (k : Θ → P ⊕ V) (h : C → V)
    (A : C → (Λ ⊕ Θ → 𝓦.W) → DifferentialHeightData),
    card Θ + card C ≤ N ∧ (∀ p, o097893 (k · = .inl p) ≤ n p) ∧ (∀ c, 𝓦.EtaleSolution _ (A c)) ∧
    (∀ c x θ θ', (∀ t, exi_102 en (k t) (h c) → θ t = θ' t) →
      A c (Sum.elim x θ) = A c (Sum.elim x θ')) ∧
    ∀ x, g x = ∑ θ : Θ → 𝓦.W, ∏ c, A c (Sum.elim (x (h c)) θ)

lemma LieRepresentationData.mono (h : LieRepresentationData N en n g) (hc : N ≤ N') (hn : ∀ p, n p ≤ n' p) : LieRepresentationData N' en n' g :=
  let ⟨Θ, C, i, i', k, hh, A, h1, h2, h3⟩ := h
  ⟨Θ, C, i, i', k, hh, A, h1.trans hc, fun p => (h2 p).trans (hn p), h3⟩
lemma LieRepresentationData.congr (h : LieRepresentationData N en n g) (e : ∀ x, g' x = g x) : LieRepresentationData N en n g' :=
  let ⟨Θ, C, i, i', k, hh, A, h1, h2, h3, h4, h5⟩ := h
  ⟨Θ, C, i, i', k, hh, A, h1, h2, h3, h4, fun x => (e x).trans (h5 x)⟩
lemma LieRepresentationData.witt_filtration_finset_prod [Fintype ι] {g : ι → (V → Λ → 𝓦.W) → DifferentialHeightData} {n : ι → P → ℕ} {N : ι → ℕ}
    (h : ∀ i, LieRepresentationData (N i) en (n i) (g i)) :
    LieRepresentationData (∑ i, N i) en (fun p => ∑ i, n i p) fun x => ∏ i, g i x := by
  unfold LieRepresentationData at h
  choose Θ C _ _ k hh A h1 h2 h3 h4 h5 using h
  refine ⟨Σ i, Θ i, Σ i, C i, inferInstance, inferInstance, fun t => k t.1 t.2,
    fun c => hh c.1 c.2, fun c a => A c.1 c.2 (a ∘ Sum.map id (Sigma.mk c.1)), ?_, fun p => ?_,
    fun c => EtaleSubstitutionSystem.comp (h3 c.1 c.2) _, fun c x θ θ' e => ?_, fun x => ?_⟩
  · simpa [← sum_add_distrib] using sum_le_sum fun i _ => h1 i
  · simp only [count_eq_sum_indicator, Fintype.sum_sigma] at h2 ⊢; exact sum_le_sum fun i _ => h2 i p
  · simp only [Sum.elim_comp_map, Function.comp_id]; exact h4 _ _ x _ _ fun t ht => e ⟨_, t⟩ ht
  · simp only [h5, Fintype.prod_sigma, ← sum_sigma_functions_prod_eq_prod_sum, Sum.elim_comp_map, Function.comp_id]; rfl
lemma LieRepresentationData.mul (h : LieRepresentationData N en n g) (h' : LieRepresentationData N' en n' g') :
    LieRepresentationData (N + N') en (fun p => n p + n' p) fun x => g x * g' x := by
  refine ((LieRepresentationData.witt_filtration_finset_prod (ι := Bool) (N := fun b => cond b N N') (n := fun b => cond b n n')
    (g := fun b => cond b g g') fun b => ?_).mono (by simp)
    fun p => by simp).congr fun x => by simp
  cases b; exacts [h', h]
lemma LieRepresentationData.exists_column_choice_for_det_product (v : V) {f : (Λ → 𝓦.W) → DifferentialHeightData} (h : 𝓦.EtaleSolution _ f) : LieRepresentationData 1 en n fun x => f (x v) := by
  exact ⟨Empty, Unit, inferInstance, inferInstance, nofun, fun _ => v, fun _ a => f (a ∘ .inl),
    by simp, fun p => by simp [o097893], fun _ => EtaleSubstitutionSystem.comp h _, fun _ _ _ _ _ => rfl, fun x => by simp⟩
lemma LieRepresentationData.sum_auxiliary_coordinates_bound [Fintype Λ'] {g : (V → Λ ⊕ Λ' → 𝓦.W) → DifferentialHeightData} (h : LieRepresentationData N en n g) (hm : Λ' → V) :
    LieRepresentationData (card Λ' + N) en n fun x => ∑ y : Λ' → 𝓦.W,
      g fun v => Sum.elim (x v) fun l => if hm l = v then y l else 0 := by
  obtain ⟨Θ, C, _, _, k, hh, A, h1, h2, h3, h4, h5⟩ := h
  let R (c : C) : (Λ ⊕ Λ') ⊕ Θ → Option (Λ ⊕ (Λ' ⊕ Θ)) := Sum.elim (Sum.elim (some ∘ .inl)
    fun l => if hm l = hh c then some (.inr (.inl l)) else none) (some ∘ .inr ∘ .inr)
  have hR (c x θ) : A c (fun i => (R c i).elim 0 (Sum.elim x θ)) =
      A c (Sum.elim (Sum.elim x fun l => if hm l = hh c then θ (.inl l) else 0) (θ ∘ .inr)) :=
    congrArg (A c) (funext fun i => by
      rcases i with (l | l) | t <;> simp [R] <;> split_ifs <;> rfl)
  refine ⟨Λ' ⊕ Θ, C, inferInstance, inferInstance, Sum.elim (fun l => .inr (hm l)) k, hh,
    fun c a => A c fun i => (R c i).elim 0 a, by simp; omega, fun p => ?_,
    fun c => 𝓦.exists_polynomial_lift_with_support (h3 c) (R c), fun c x θ θ' hθ => ?_, fun x => ?_⟩
  · exact (card_le_of_surj_on Sum.inr fun t ht => by cases t <;> simp_all).trans (h2 p)
  · beta_reduce; rw [hR, hR, show (fun l => if hm l = hh c then θ (.inl l) else 0) =
      fun l => if hm l = hh c then θ' (.inl l) else 0 from funext fun l => by
        split_ifs with hl; exacts [hθ (.inl l) hl, rfl]]
    exact h4 c _ _ _ fun s hs => hθ (.inr s) hs
  · rw [sum_pi_sum_type_mul]; simp only [h5, hR, Sum.elim_inl, Sum.elim_comp_inr]
lemma LieRepresentationData.split {P' : Type} [Fintype P'] {m : ℕ} {e : Bool → V} {n' : P' → ℕ}
    (h : LieRepresentationData N (fun _ : Unit => e) (fun _ => m) g) (hm : m ≤ ∑ p, n' p) :
    LieRepresentationData N (fun _ : P' => e) n' g := by
  obtain ⟨Θ, C, _, _, k, hh, A, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := {t // k t = .inl ()})
    (β := Σ p, Fin (n' p)) (by simpa [← count_eq_card_subtype] using (h2 ()).trans hm)
  refine ⟨Θ, C, _, _, fun t => if ht : k t = .inl () then .inl (f ⟨t, ht⟩).1
    else .inr ((k t).elim (fun _ => e false) id), hh, A, h1, fun p => ?_, h3,
    fun c x θ θ' hθ => h4 c x θ θ' fun t ht => hθ t ?_, h5⟩
  on_goal 2 => cases h : k t <;> simpa [exi_102, h] using ht
  refine (card_le_of_surj_on (q := fun s : {t // k t = .inl ()} => (f s).1 = p) Subtype.val
    fun t ht => ?_).trans ?_
  · by_cases h : k t = .inl () <;> simp [h] at ht
    exact ⟨⟨t, h⟩, ht, rfl⟩
  · unfold o097893
    refine (card_le_card_of_injOn f (t := univ.map ⟨Sigma.mk p, sigma_mk_injective⟩)
      (fun s hs => ?_) f.injective.injOn).trans (by simp)
    obtain rfl : (f s).1 = p := by simpa using hs
    exact mem_map.2 ⟨(f s).2, mem_univ _, rfl⟩

def CompatibleLieCongruences (𝓦 : EtaleSubstitutionSystem) (N : ℕ) (en : P → Bool → V) (n : P → ℕ) (a b : J → V) : Prop :=
  ∀ (Λ : Type) (cl h_loc_25144 : J → Λ),
    LieRepresentationData N en n fun x : V → Λ → 𝓦.W => algebraic_independent_of_adjoin_eq_top (∀ j, x (a j) (cl j) = x (b j) (h_loc_25144 j))
variable {a b c : J → V} [Fintype J]
lemma CompatibleLieCongruences.mono (h : CompatibleLieCongruences 𝓦 N en n a b) (hc : N ≤ N') (hn : ∀ p, n p ≤ n' p) :
    CompatibleLieCongruences 𝓦 N' en n' a b :=
  fun Λ cl h_loc_25144 => (h Λ cl h_loc_25144).mono hc hn
lemma CompatibleLieCongruences.trans (h : CompatibleLieCongruences 𝓦 N en n a b) (h' : CompatibleLieCongruences 𝓦 N' en n' b c) :
    CompatibleLieCongruences 𝓦 (card J + (N + N')) en (fun p => n p + n' p) a c := by
  intro Λ cl h_loc_25144
  refine (((h (Λ ⊕ J) (.inl ∘ cl) .inr).mul (h' (Λ ⊕ J) .inr (.inl ∘ h_loc_25144))).sum_auxiliary_coordinates_bound b).congr
    fun x => ?_
  simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, indicator_mul_indicator]
  exact (sum_indicator_eq_indicator (fun y hy j => (hy.1 j).trans (hy.2 j)) fun hp =>
    ⟨fun j => x (a j) (cl j), ⟨fun j => rfl, hp⟩, fun y hy => funext fun j => (hy.1 j).symm⟩).symm
lemma CompatibleLieCongruences.divided_difference_bound (k : J → Option P)
    (hk : ∀ j, (k j).elim (a j = b j) fun p => ∃ o o', en p o = a j ∧ en p o' = b j) :
    CompatibleLieCongruences 𝓦 (3 * card J) en (fun p => o097893 (k · = some p)) a b := by
  intro Λ cl h_loc_25144
  refine ⟨J, J × Bool, inferInstance, inferInstance, fun j => (k j).elim (.inr (a j)) .inl,
    fun c => if c.2 then a c.1 else b c.1,
    fun c y => algebraic_independent_of_adjoin_eq_top (y (.inl (if c.2 then cl c.1 else h_loc_25144 c.1)) = y (.inr c.1)),
    by simp; omega,
    fun p => card_le_of_surj_on id fun j hj => ⟨j, by cases h : k j <;> simp_all, rfl⟩, fun c => 𝓦.eq _ _,
    fun c x θ θ' hθ => ?_, fun x => ?_⟩
  · obtain ⟨j, o⟩ := c
    refine congrArg (fun w => algebraic_independent_of_adjoin_eq_top (x (if o then cl j else h_loc_25144 j) = w)) (hθ j ?_)
    beta_reduce
    cases h : k j <;> have := hk j <;>
      simp only [h, Option.elim_none, Option.elim_some] at this ⊢
    · cases o <;> simp [exi_102, this]
    · obtain ⟨u, u', hu, hu'⟩ := this
      cases o; exacts [⟨u', hu'⟩, ⟨u, hu⟩]
  · simp only [Sum.elim_inl, Sum.elim_inr, prod_indicator_eq_indicator_forall]
    exact (sum_indicator_eq_indicator (fun θ hθ j => (hθ (j, true)).trans (hθ (j, false)).symm) fun hp =>
      ⟨fun j => x (a j) (cl j), fun ⟨j, o⟩ => by cases o; exacts [(hp j).symm, rfl],
        fun θ hθ => funext fun j => (hθ (j, true)).symm⟩).symm

def differential_height_operator_expansion {U C : Type} [Fintype U] [Fintype C] {z : ℕ} (N : ℕ) (en : P → Bool → V) (n : P → ℕ)
    (g : (V → Λ → 𝓦.W) → DifferentialHeightData) (cl : P × Fin z → U) (lv : V → U → Prop)
    (op : V → C → (Λ ⊕ U → 𝓦.W) → DifferentialHeightData) : Prop :=
  (∀ v c, 𝓦.EtaleSolution _ (op v c)) ∧ ∑ v, (o097893 (lv v) + o097893 (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y : V → U → 𝓦.W, (∏ v, algebraic_independent_of_adjoin_eq_top (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v))) * algebraic_independent_of_adjoin_eq_top (GradedFractionGenerators en n fun v s => y v (cl s))

lemma LieRepresentationData.differential_elimination_bound [Fintype P] {z Z : ℕ} (h : LieRepresentationData N en n g) (hn : ∀ p, n p ≤ z) (int_109 : N ≤ Z) :
    ∃ lv, ∃ op : V → Fin Z → _,
      differential_height_operator_expansion (U := P × Fin z ⊕ Fin Z) (card V * N) en n g Sum.inl lv op := by
  haveI : Val := Val.aeval_zero_of_universal_vanishing
  obtain ⟨Θ, C, _, _, k, hh, A, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Θ) (β := Fin Z) (by simp; omega)
  obtain ⟨f'⟩ := Function.Embedding.nonempty_of_card_le (α := C) (β := Fin Z) (by simp; omega)
  have hr (t p) (ht : k t = .inl p) : exi_111 (k · = .inl p) t < n p :=
    (submodule_indices_lt (S := (k · = .inl p)) ht).trans_le (h2 p)
  let e (t : Θ) : P × Fin z ⊕ Fin Z := (k t).elim (fun p =>
    if h : exi_111 (k · = .inl p) t < n p then .inl (p, ⟨_, h.trans_le (hn p)⟩) else .inr (f t))
    fun _ => .inr (f t)
  have he : e.Injective := fun t t' h => by
    rcases ht : k t with p | p <;> rcases ht' : k t' with q | q <;>
      simp [e, ht, ht', hr] at h
    · obtain ⟨rfl, h⟩ := h; exact index_eq_of_minor_eq (S := (k · = .inl p)) ht ht' h
    · exact h
  let ho t := (k t).elim (en · true) id
  have h_loc_1503 (t) : exi_102 en (k t) (ho t) := by
    cases h : k t <;> simp [exi_102, ho, h]
  let lv v s := ∃ t, e t = s ∧ exi_102 en (k t) v
  let Y (θ : Θ → 𝓦.W) v s := if lv v s then Function.extend e θ 0 s else 0
  have h_le_6454 (θ t v) (hi : exi_102 en (k t) v) : Y θ v (e t) = θ t :=
    (if_pos (show lv v (e t) from ⟨t, rfl, hi⟩)).trans (he.extend_apply ..)
  let op (v : V) := Function.extend f' (fun c => if hh c = v then fun a => A c (a ∘ Sum.map id e)
    else fun _ => 1) fun _ _ => (1 : DifferentialHeightData)
  refine ⟨lv, op, fun v c' => ?_, (sum_le_card_nsmul univ _ N fun v _ => ?_).trans (by simp),
    fun x => ?_⟩
  · simp only [op, Function.extend_def]
    split_ifs <;> first | exact 𝓦.algebraic_relation_of_cofinite_specializations 1 (.inr rfl) | exact EtaleSubstitutionSystem.comp (h3 _) (Sum.map id e)
  · refine (add_le_add (card_le_of_surj_on e (q := fun _ => True) fun s ⟨t, hs, _⟩ => ⟨t, trivial, hs⟩)
      (card_le_of_surj_on f' (q := fun _ => True) fun c' hc => ?_)).trans (by simpa using h1)
    simp only [op, Function.extend_def] at hc
    split_ifs at hc with h <;> first | exact ⟨_, trivial, h.choose_spec⟩ | exact (hc rfl).elim
  rw [h5]
  refine Fintype.sum_of_injective Y (fun θ θ' h => funext fun t => by
    simpa only [h_le_6454 _ _ _ (h_loc_1503 t)] using congrFun (congrFun h (ho t)) (e t)) _ _
    (fun y hy => ?_) fun θ => ?_
  · by_contra eva_108
    have hG : GradedFractionGenerators en n fun v s => y v (Sum.inl s) :=
      of_indicator_ne_zero (K := DifferentialHeightData) fun h0 => eva_108 (mul_eq_zero_of_right _ h0)
    refine hy ⟨fun t => y (ho t) (e t), funext fun v => funext fun s => ?_⟩
    by_cases hs : lv v s
    · obtain ⟨t, rfl, hi⟩ := hs
      rw [h_le_6454 _ _ _ hi]
      rcases h : k t with p | p <;> simp only [exi_102, ho, h, Sum.elim_inl,
        Sum.elim_inr, id] at hi ⊢
      · obtain ⟨_ | _, rfl⟩ := hi <;> simp only [e, h, Sum.elim_inl, dif_pos (hr _ _ h)]
        exact (hG p _ (hr _ _ h)).symm
      · rw [hi]
    · exact (if_neg hs).trans (of_indicator_ne_zero (p := ∀ u, ¬ lv v u → y v u = 0) (K := DifferentialHeightData) (fun h0 =>
        eva_108 (mul_eq_zero_of_left (prod_eq_zero (mem_univ v) (by rw [h0, zero_mul])) _)) s hs).symm
  · have hG : GradedFractionGenerators en n fun v s => Y θ v (Sum.inl s) := fun p j _ => by
      refine if_congr ⟨fun ⟨t, h, _⟩ => ⟨t, h, ?_⟩, fun ⟨t, h, _⟩ => ⟨t, h, ?_⟩⟩ rfl rfl <;>
        cases ht : k t <;> simp [e, ht, hr] at h <;> simp [exi_102, ht, h]
    have hD (v) : (algebraic_independent_of_adjoin_eq_top (∀ u, ¬ lv v u → Y θ v u = 0) : DifferentialHeightData) = 1 := indicator_eq_one_of_true fun u hu => if_neg hu
    simp only [indicator_eq_one_of_true hG, hD, mul_one, one_mul, op]; rw [prod_comm]
    refine Fintype.prod_of_injective f' f'.injective _ _
      (fun c' hc => prod_eq_one fun v _ => by simp only [Function.extend_apply' _ _ _ hc])
      fun c => ?_
    simp only [f'.injective.extend_apply, ite_apply, Fintype.prod_ite_eq,
      Sum.elim_comp_map, Function.comp_id]
    exact h4 c _ θ _ fun t ht => (h_le_6454 θ t _ ht).symm
end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
