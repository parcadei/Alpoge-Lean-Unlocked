import Mathlib
set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.B.FiniteRelationWitnesses
open Set Pointwise

variable {G A : Type} [Group G] [MulAction G A]
section
variable (C S : Set A → Prop) (K : ℕ → Set A → Prop)
def RootCorootAxioms (W : Set A) : Prop := C W ∧ W.Nonempty ∧ ∀ Y Z, C Y → C Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def exi_103 (W : Set A) : Set ℕ := {m | ∃ c : Fin (m + 1) → Set A, StrictMono c ∧ ∀ i, RootCorootAxioms C (c i) ∧ c i ⊆ W}
def transfer_definable_iff_from_distinguished_model (W : Set A) : ℤ := (sInf {m | ∃ Y, S Y ∧ W ⊆ Y ∧ sSup (exi_103 C Y) = m} : ℕ) - ((sSup (exi_103 C W) : ℕ) : ℤ)
def NumberFieldGenerationBounds (V W : Set A) : Prop := RootCorootAxioms C W ∧ W ⊆ V ∧ ∀ W', RootCorootAxioms C W' → W ⊂ W' → W' ⊆ V → transfer_definable_iff_from_distinguished_model C S W < transfer_definable_iff_from_distinguished_model C S W'
def finite_growth_condition (F : ℕ → ℕ) : Prop := ∀ V, C V → (∃ δ, K δ V) ∧ ∀ δ, K δ V → {W | NumberFieldGenerationBounds C S V W}.Finite ∧ {W | NumberFieldGenerationBounds C S V W}.ncard ≤ F δ ∧
  ∀ W, NumberFieldGenerationBounds C S V W → ∃ Z, K (F δ) Z ∧ Maximal (fun Y => RootCorootAxioms C Y ∧ Y ⊆ Z) W
structure OrthogonalParitySystem : Prop where
  dot_product_ad_eq : ∀ {δ V}, K δ V → C V
  arithmetic_analytic_parametrization_base_change : ∀ {V}, C V → ∃ δ, K δ V
  km : ∀ {δ δ' V}, δ ≤ δ' → K δ V → K δ' V
end
def permuted_coordinate_valuation_gap (Λ : Subgroup G) (W : Set A) : Set A := {y | ∃ γ ∈ Λ, ∃ y' ∈ W, y = γ • y'}
structure NoetherianSetSystem (Λ : Subgroup G) (T : Finset G) (j : ℕ) (C C' S S' : Set A → Prop) (K K' : ℕ → Set A → Prop) : Prop where
  c : OrthogonalParitySystem C K
  c' : OrthogonalParitySystem C' K'
  emp : C ∅
  un : ∀ Y Z, C Y → C Z → C (Y ∪ Z)
  wf : ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, C Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
  t : ∀ t ∈ T, t ∈ Λ
  fin : ∀ γ ∈ Λ, ∃ t ∈ T, ∀ Y, C Y → γ • Y = t • Y
  transfer_of_algebraic_independent_images : ∀ {δ V}, K' δ V → K δ V
  coordinate_evaluation_condition : ∀ {δ} {𝒱 : Set (Set A)}, 𝒱.Nonempty → (∀ V ∈ 𝒱, K δ V) → K δ (⋂₀ 𝒱)
  mem_level_three_of_related : ∀ {δ V}, K δ V → (∀ γ ∈ Λ, K δ (γ • V)) ∧ K' (j * δ) (permuted_coordinate_valuation_gap Λ V)
  inv : ∀ {V}, C' V → permuted_coordinate_valuation_gap Λ V ⊆ V
  sp : ∀ Y, S' Y ↔ ∃ Y₀, S Y₀ ∧ Y = permuted_coordinate_valuation_gap Λ Y₀
  uniform_bound_self_adjoint_integral_matrix : ∀ {Y}, S Y → C Y ∧ ∀ γ ∈ Λ, S (γ • Y)
variable {Λ : Subgroup G} {T : Finset G} {j δ : ℕ} {C C' S S' : Set A → Prop} {K K' : ℕ → Set A → Prop} {V W W' Y Z : Set A} {γ : G} {F F' : ℕ → ℕ}
theorem finite_growth_condition.mono (c : OrthogonalParitySystem C K) (h : finite_growth_condition C S K F) (l : ∀ δ, F δ ≤ F' δ) : finite_growth_condition C S K F' := fun V a => ⟨(h V a).1, fun δ b =>
  have := (h V a).2 δ b; ⟨this.1, this.2.1.trans (l δ), fun W o => (this.2.2 W o).imp fun _ z => ⟨c.km (l δ) z.1, z.2⟩⟩⟩
theorem subset_valuation_closure : W ⊆ permuted_coordinate_valuation_gap Λ W := fun x h => ⟨1, one_mem _, x, h, (one_smul _ _).symm⟩
theorem valuation_set_mono (h : W ⊆ Y) : permuted_coordinate_valuation_gap Λ W ⊆ permuted_coordinate_valuation_gap Λ Y := fun _ ⟨γ, a, y, b, e⟩ => ⟨γ, a, y, h b, e⟩
theorem smul_mem_valuation_gap (g : γ ∈ Λ) : permuted_coordinate_valuation_gap Λ (γ • W) = permuted_coordinate_valuation_gap Λ W := Subset.antisymm (by
  rintro _ ⟨μ, a, _, ⟨y, b, rfl⟩, rfl⟩; exact ⟨μ * γ, mul_mem a g, y, b, (mul_smul _ _ _).symm⟩) (by
  rintro _ ⟨μ, a, y, b, rfl⟩; exact ⟨μ * γ⁻¹, mul_mem a (inv_mem g), _, smul_mem_smul_set b, by simp [mul_smul]⟩)
theorem smul_eq_cast_mul_vec {t : G} (e : permuted_coordinate_valuation_gap Λ Y ⊆ Y) (u : t⁻¹ * γ ∈ Λ) : γ • Y = t • Y := by
  rw [← mul_inv_cancel_left t γ, mul_smul]
  exact congrArg _ (((subset_valuation_closure.trans_eq (smul_mem_valuation_gap u)).trans e).antisymm (subset_smul_set_iff.2 ((subset_valuation_closure.trans_eq (smul_mem_valuation_gap (inv_mem u))).trans e)))
namespace NoetherianSetSystem
variable (q : NoetherianSetSystem Λ T j C C' S S' K K')
include q
theorem coeff_add_2 (g : γ ∈ Λ) (h : C Y) : C (γ • Y) := (q.c.arithmetic_analytic_parametrization_base_change h).elim fun _ k => q.c.dot_product_ad_eq ((q.mem_level_three_of_related k).1 γ g)
theorem co (h : C Y) : C' (permuted_coordinate_valuation_gap Λ Y) := (q.c.arithmetic_analytic_parametrization_base_change h).elim fun _ k => q.c'.dot_product_ad_eq (q.mem_level_three_of_related k).2
theorem block_mem_lie_algebra_iff (h : C' Y) : C Y := (q.c'.arithmetic_analytic_parametrization_base_change h).elim fun _ k => q.c.dot_product_ad_eq (q.transfer_of_algebraic_independent_images k)
theorem exists_bounded_integer_scaling (h : C Y) (k : C Z) : C (Y ∩ Z) := by
  obtain ⟨a, h⟩ := q.c.arithmetic_analytic_parametrization_base_change h
  obtain ⟨b, k⟩ := q.c.arithmetic_analytic_parametrization_base_change k
  rw [← sInter_pair]
  exact q.c.dot_product_ad_eq (q.coordinate_evaluation_condition (δ := max a b) (insert_nonempty _ _) (by
    rintro _ (rfl | rfl); exacts [q.c.km (le_max_left a b) h, q.c.km (le_max_right a b) k]))
theorem complexity_select_option (w : RootCorootAxioms C W) (h : C Y) (l : W ⊆ permuted_coordinate_valuation_gap Λ Y) : ∃ t ∈ T, W ⊆ t • Y := by
  classical
  have : ∀ s ⊆ T, C (⋃ t ∈ s, t • Y) ∧ (W ⊆ ⋃ t ∈ s, t • Y → ∃ t ∈ T, W ⊆ t • Y) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using ⟨q.emp, fun e => (w.2.1.ne_empty e).elim⟩
    | insert a s _ ih =>
      intro m
      rw [Finset.insert_subset_iff] at m
      rw [Finset.set_biUnion_insert]
      have c := q.coeff_add_2 (q.t a m.1) h
      exact ⟨q.un _ _ c (ih m.2).1, fun l => (w.2.2 _ _ c (ih m.2).1 l).elim (fun l => ⟨a, m.1, l⟩) (ih m.2).2⟩
  refine (this T subset_rfl).2 (l.trans ?_)
  rintro _ ⟨γ, g, y, b, rfl⟩
  obtain ⟨t, m, e⟩ := q.fin γ g
  exact mem_biUnion m (e Y h ▸ smul_mem_smul_set b)
theorem germ_rigidity_of_local_constancy (g : γ ∈ Λ) (h : C Y) (l : Y ⊆ γ • Y) : γ • Y ⊆ Y := by
  obtain ⟨_, ⟨μ, m, rfl⟩, k⟩ := q.wf ((· • Y) '' (Λ : Set G)) ⟨_, γ, g, rfl⟩ (by rintro _ ⟨μ, m, rfl⟩; exact q.coeff_add_2 m h)
  have := k ⟨μ * γ⁻¹, mul_mem m (inv_mem g), mul_smul _ _ _⟩ (smul_set_mono (subset_smul_set_iff.1 l))
  exact smul_set_subset_iff_subset_inv_smul_set.2 (smul_set_subset_smul_set_iff.1 this)
theorem root_coroot_axioms_smul (g : γ ∈ Λ) (w : RootCorootAxioms C W) : RootCorootAxioms C (γ • W) := ⟨q.coeff_add_2 g w.1, w.2.1.smul_set, fun Y Z a b l => by
  simp only [smul_set_subset_iff_subset_inv_smul_set, smul_set_union] at l ⊢
  exact w.2.2 _ _ (q.coeff_add_2 (inv_mem g) a) (q.coeff_add_2 (inv_mem g) b) l⟩
theorem sbo (w : RootCorootAxioms C W) : RootCorootAxioms C' (permuted_coordinate_valuation_gap Λ W) := ⟨q.co w.1, w.2.1.mono subset_valuation_closure, fun _ _ a b l =>
  (w.2.2 _ _ (q.block_mem_lie_algebra_iff a) (q.block_mem_lie_algebra_iff b) (subset_valuation_closure.trans l)).imp (fun l => (valuation_set_mono l).trans (q.inv a)) fun l => (valuation_set_mono l).trans (q.inv b)⟩
theorem inj (w : RootCorootAxioms C W') (h : C W) (l : W ⊆ W') (o : permuted_coordinate_valuation_gap Λ W' ⊆ permuted_coordinate_valuation_gap Λ W) : W' ⊆ W :=
  (q.complexity_select_option w h (subset_valuation_closure.trans o)).elim fun t k => k.2.trans (q.germ_rigidity_of_local_constancy (q.t t k.1) h (l.trans k.2))
theorem weight_lt_of_boundary_bound (w : RootCorootAxioms C W') (h : C W) (l : W ⊂ W') : permuted_coordinate_valuation_gap Λ W ⊂ permuted_coordinate_valuation_gap Λ W' := ⟨valuation_set_mono l.1, fun o => l.2 (q.inj w h l.1 o)⟩
theorem power_series_map_of_derivations (w : RootCorootAxioms C' W) : ∃ Y, RootCorootAxioms C Y ∧ permuted_coordinate_valuation_gap Λ Y = W := by
  obtain ⟨Y, ⟨a, rfl⟩, m⟩ := q.wf {Y | C Y ∧ permuted_coordinate_valuation_gap Λ Y = W} ⟨W, q.block_mem_lie_algebra_iff w.1, (q.inv w.1).antisymm subset_valuation_closure⟩ fun _ => And.left
  have k : ∀ Z, C Z → permuted_coordinate_valuation_gap Λ Y ⊆ permuted_coordinate_valuation_gap Λ (Y ∩ Z) → Y ⊆ Z := fun Z c l =>
    (m ⟨q.exists_bounded_integer_scaling a c, (valuation_set_mono inter_subset_left).antisymm l⟩ inter_subset_left).trans inter_subset_right
  refine ⟨Y, ⟨a, w.2.1.elim fun _ ⟨_, _, y, b, _⟩ => ⟨y, b⟩, fun Z Z' c c' l =>
    (w.2.2 _ _ (q.co (q.exists_bounded_integer_scaling a c)) (q.co (q.exists_bounded_integer_scaling a c')) ?_).imp (k Z c) (k Z' c')⟩, rfl⟩
  exact fun _ ⟨γ, g, y, b, e⟩ => (l b).imp (fun z => ⟨γ, g, y, ⟨b, z⟩, e⟩) fun z => ⟨γ, g, y, ⟨b, z⟩, e⟩
theorem exi_145 (w : RootCorootAxioms C' W) (h : C Y) (l : W ⊆ permuted_coordinate_valuation_gap Λ Y) : ∃ y, RootCorootAxioms C y ∧ y ⊆ Y ∧ permuted_coordinate_valuation_gap Λ y = W := by
  obtain ⟨y, a, rfl⟩ := q.power_series_map_of_derivations w
  obtain ⟨t, m, b⟩ := q.complexity_select_option a h (subset_valuation_closure.trans l)
  exact ⟨_, q.root_coroot_axioms_smul (inv_mem (q.t t m)) a, subset_smul_set_iff.1 b, smul_mem_valuation_gap (inv_mem (q.t t m))⟩
theorem indicator_difference (h : C Y) : exi_103 C' (permuted_coordinate_valuation_gap Λ Y) = exi_103 C Y := by
  have : ∀ n (d : Fin n → Set A) Y, C Y → Monotone d → (∀ i, RootCorootAxioms C' (d i) ∧ d i ⊆ permuted_coordinate_valuation_gap Λ Y) →
      ∃ c : Fin n → Set A, Monotone c ∧ ∀ i, (RootCorootAxioms C (c i) ∧ c i ⊆ Y) ∧ permuted_coordinate_valuation_gap Λ (c i) = d i := fun n => by
    induction n with
    | zero => exact fun d _ _ m _ => ⟨d, m, fun i => i.elim0⟩
    | succ n ih =>
      intro d Y h m s
      obtain ⟨y, a, b, e⟩ := q.exi_145 (s (.last n)).1 h (s _).2
      obtain ⟨c, c1, c2⟩ := ih (d ∘ Fin.castSucc) y a.1 (m.comp Fin.strictMono_castSucc.monotone) fun i => ⟨(s _).1, e ▸ m (Fin.le_last _)⟩
      refine ⟨Fin.snoc c y, fun i l k => ?_, fun i => ?_⟩
      · induction l using Fin.lastCases <;> induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exacts [le_rfl, (c2 _).1.2, absurd k (Fin.castSucc_lt_last _).not_ge, c1 (Fin.castSucc_le_castSucc_iff.1 k)]
      · induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exacts [⟨⟨a, b⟩, e⟩, ⟨⟨(c2 _).1.1, (c2 _).1.2.trans b⟩, (c2 _).2⟩]
  refine Subset.antisymm (fun m ⟨d, a, b⟩ => ?_) fun m ⟨c, a, b⟩ =>
    ⟨fun i => permuted_coordinate_valuation_gap Λ (c i), fun i l k => q.weight_lt_of_boundary_bound (b l).1 (b i).1.1 (a k), fun i => ⟨q.sbo (b i).1, valuation_set_mono (b i).2⟩⟩
  obtain ⟨c, c1, c2⟩ := this _ d Y h a.monotone b
  exact ⟨c, c1.strictMono_of_injective fun i l e => a.injective (by rw [← (c2 i).2, e, (c2 l).2]), fun i => (c2 i).1⟩
theorem defect_eq_dim_sub_of_is_least (w : RootCorootAxioms C W) : transfer_definable_iff_from_distinguished_model C' S' (permuted_coordinate_valuation_gap Λ W) = transfer_definable_iff_from_distinguished_model C S W := by
  rw [transfer_definable_iff_from_distinguished_model, transfer_definable_iff_from_distinguished_model, q.indicator_difference w.1]
  congr 3
  refine Subset.antisymm ?_ fun m ⟨Y, a, b, e⟩ => ⟨_, (q.sp _).2 ⟨Y, a, rfl⟩, valuation_set_mono b, by rwa [q.indicator_difference (q.uniform_bound_self_adjoint_integral_matrix a).1]⟩
  rintro _ ⟨_, a', b, rfl⟩
  obtain ⟨Y, a, rfl⟩ := (q.sp _).1 a'
  obtain ⟨t, m, b⟩ := q.complexity_select_option w (q.uniform_bound_self_adjoint_integral_matrix a).1 (subset_valuation_closure.trans b)
  exact ⟨_, (q.uniform_bound_self_adjoint_integral_matrix a).2 t (q.t t m), b, by rw [← q.indicator_difference (q.coeff_add_2 (q.t t m) (q.uniform_bound_self_adjoint_integral_matrix a).1), smul_mem_valuation_gap (q.t t m)]⟩
theorem analytic_growth_bound_of_local_estimates (k : K δ V) {B : Finset G} (l : B ⊆ T) (n : B.Nonempty) : K δ (⋂₀ ((· • V) '' (B : Set G))) :=
  q.coordinate_evaluation_condition (n.to_set.image _) (by rintro _ ⟨t, m, rfl⟩; exact (q.mem_level_three_of_related k).1 t (q.t t (l m)))
theorem addition_formula_derivatives (k : K δ V) (w : RootCorootAxioms C W) (l : W ⊆ V) : ∃ B ⊆ T, B.Nonempty ∧ W ⊆ ⋂₀ ((· • V) '' (B : Set G)) ∧
    ∀ Y, RootCorootAxioms C' Y → permuted_coordinate_valuation_gap Λ W ⊆ Y → Y ⊆ permuted_coordinate_valuation_gap Λ (⋂₀ ((· • V) '' (B : Set G))) → ∃ y, RootCorootAxioms C y ∧ W ⊆ y ∧ y ⊆ V ∧ permuted_coordinate_valuation_gap Λ y = Y := by
  classical
  have a : ∀ γ ∈ Λ, W ⊆ γ • V → γ • V ∈ (· • V) '' (T.filter (W ⊆ · • V) : Set G) := fun γ g l => (q.fin γ g).elim fun t m =>
    ⟨t, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨m.1, m.2 V (q.c.dot_product_ad_eq k) ▸ l⟩), (m.2 V (q.c.dot_product_ad_eq k)).symm⟩
  have o := a 1 (one_mem _) (by rwa [one_smul])
  have n : (T.filter (W ⊆ · • V)).Nonempty := o.imp fun _ => And.left
  have c := q.c.dot_product_ad_eq (q.analytic_growth_bound_of_local_estimates k (Finset.filter_subset _ _) n)
  refine ⟨_, Finset.filter_subset _ _, n, subset_sInter (by rintro _ ⟨t, m, rfl⟩; exact (Finset.mem_filter.1 m).2), fun Y s b d => ?_⟩
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, rfl⟩ := q.power_series_map_of_derivations s
  obtain ⟨t, m, e⟩ := q.complexity_select_option w mixed_anticommutator_eq_scaled_delta.1 (subset_valuation_closure.trans b)
  obtain ⟨μ, m', e'⟩ := q.complexity_select_option (q.root_coroot_axioms_smul (q.t t m) mixed_anticommutator_eq_scaled_delta) c (subset_valuation_closure.trans ((smul_mem_valuation_gap (q.t t m)).trans_subset d))
  refine ⟨_, q.root_coroot_axioms_smul (q.t t m) mixed_anticommutator_eq_scaled_delta, e, e'.trans ((q.germ_rigidity_of_local_constancy (q.t μ m') c (subset_smul_set_iff.2 (subset_sInter ?_))).trans
    ((sInter_subset_of_mem o).trans_eq (one_smul _ _))), smul_mem_valuation_gap (q.t t m)⟩
  rintro _ ⟨u, z, rfl⟩
  rw [← subset_smul_set_iff, ← mul_smul]
  exact sInter_subset_of_mem (a _ (mul_mem (q.t μ m') (q.t u (Finset.mem_filter.1 z).1))
    (((e.trans e').trans (smul_set_mono (sInter_subset_of_mem ⟨u, z, rfl⟩))).trans_eq (mul_smul _ _ _).symm))
theorem up (derivation_coordinate_eq_sum : 0 < j) (h : finite_growth_condition C S K F) : finite_growth_condition C' S' K' fun δ => j * F δ := fun V v => ⟨q.c'.arithmetic_analytic_parametrization_base_change v, fun δ k => by
  obtain ⟨h1, h2, h3⟩ := (h V (q.block_mem_lie_algebra_iff v)).2 δ (q.transfer_of_algebraic_independent_images k)
  have l : {W | NumberFieldGenerationBounds C' S' V W} ⊆ permuted_coordinate_valuation_gap Λ '' {W | NumberFieldGenerationBounds C S V W} := fun W o => by
    obtain ⟨y, a, rfl⟩ := q.power_series_map_of_derivations o.1
    exact ⟨y, ⟨a, subset_valuation_closure.trans o.2.1, fun W' b c d => q.defect_eq_dim_sub_of_is_least a ▸ q.defect_eq_dim_sub_of_is_least b ▸ o.2.2 _ (q.sbo b) (q.weight_lt_of_boundary_bound b a.1 c) ((valuation_set_mono d).trans (q.inv v))⟩, rfl⟩
  refine ⟨(h1.image _).subset l, (((ncard_le_ncard l (h1.image _)).trans (ncard_image_le h1)).trans h2).trans (Nat.le_mul_of_pos_left _ derivation_coordinate_eq_sum),
    fun W o => ?_⟩
  obtain ⟨y, a, rfl⟩ := l o
  obtain ⟨Z, z, m⟩ := h3 y a
  obtain ⟨B, evr_100, blm_100, def_100, par_102⟩ := q.addition_formula_derivatives z a.1 m.1.2
  refine ⟨_, (q.mem_level_three_of_related (q.analytic_growth_bound_of_local_estimates z evr_100 blm_100)).2, ⟨o.1, valuation_set_mono def_100⟩, fun Y c d => ?_⟩
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, rfl⟩ := par_102 Y c.1 d c.2
  exact valuation_set_mono (m.2 ⟨u1, triple_sub_one_mul_eq_zero⟩ mem_subfield_of_algebraic_sequence)⟩
theorem exists_prime_le_of_derivative_det_not_mem (h : finite_growth_condition C' S' K' F) : finite_growth_condition C S K fun δ => 2 ^ T.card * (T.card * F (j * δ)) := fun V v => ⟨q.c.arithmetic_analytic_parametrization_base_change v, fun δ k => by
  classical
  have H := fun B l n => have := (q.mem_level_three_of_related (q.analytic_growth_bound_of_local_estimates (B := B) k l n)).2; (h _ (q.c'.dot_product_ad_eq this)).2 _ this
  have a : ∀ W, NumberFieldGenerationBounds C S V W → ∃ B ⊆ T, B.Nonempty ∧ NumberFieldGenerationBounds C' S' (permuted_coordinate_valuation_gap Λ (⋂₀ ((· • V) '' (B : Set G)))) (permuted_coordinate_valuation_gap Λ W) := fun W o => by
    obtain ⟨B, evr_100, blm_100, def_100, par_102⟩ := q.addition_formula_derivatives k o.1 o.2.1
    refine ⟨B, evr_100, blm_100, q.sbo o.1, valuation_set_mono def_100, fun Y c d e => ?_⟩
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, rfl⟩ := par_102 Y c d.1 e
    rw [q.defect_eq_dim_sub_of_is_least o.1, q.defect_eq_dim_sub_of_is_least u1]
    exact o.2.2 u u1 ⟨mem_subfield_of_algebraic_sequence, fun z => d.2 (valuation_set_mono z)⟩ triple_sub_one_mul_eq_zero
  choose! f f1 f2 using fun W => q.power_series_map_of_derivations (W := W)
  choose! s hs using fun B l n => (H B l n).1.exists_finset_coe
  have l : {W | NumberFieldGenerationBounds C S V W} ⊆ (T.powerset.filter (·.Nonempty)).biUnion fun B => T.image₂ (fun t W => t • f W) (s B) := fun W o => by
    obtain ⟨B, evr_100, blm_100, def_100⟩ := a W o
    obtain ⟨t, m, e⟩ := q.complexity_select_option o.1 (f1 _ def_100.1).1 (subset_valuation_closure.trans_eq (f2 _ def_100.1).symm)
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨B, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 evr_100, blm_100⟩, Finset.mem_image₂.2 ⟨t, m, _,
      (hs B evr_100 blm_100).ge def_100, (q.inj (q.root_coroot_axioms_smul (q.t t m) (f1 _ def_100.1)) o.1.1 e ((smul_mem_valuation_gap (q.t t m)).trans (f2 _ def_100.1)).subset).antisymm e⟩⟩)
  refine ⟨(Finset.finite_toSet _).subset l, ((ncard_le_ncard l).trans_eq (ncard_coe_finset _)).trans ((Finset.card_biUnion_le_card_mul _ _ _ fun B m =>
    (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ ?_)).trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq
      (Finset.card_powerset T)))), fun W o => ?_⟩
  · rw [Finset.mem_filter, Finset.mem_powerset] at m
    rw [← ncard_coe_finset, hs B m.1 m.2]
    exact (H B m.1 m.2).2.1
  obtain ⟨B, evr_100, blm_100, def_100⟩ := a W o
  obtain ⟨Z, z, m⟩ := (H B evr_100 blm_100).2.2 _ def_100
  exact ⟨Z, q.c.km ((Nat.le_mul_of_pos_left _ (blm_100.mono evr_100).card_pos).trans (Nat.le_mul_of_pos_left _ (by positivity))) (q.transfer_of_algebraic_independent_images z),
    ⟨o.1, subset_valuation_closure.trans m.1.2⟩, fun Y c d => q.inj c.1 o.1.1 d (m.2 ⟨q.sbo c.1, (valuation_set_mono c.2).trans (q.inv (q.c'.dot_product_ad_eq z))⟩ (valuation_set_mono d))⟩⟩
end NoetherianSetSystem

theorem exists_quartic_duplication_matrix {H Γ Λ : Subgroup G} {T T' : Finset G} (h : ∀ γ ∈ H, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) (h' : ∀ γ ∈ H, ∃ t ∈ T', t⁻¹ * γ ∈ Λ) :
    ∃ (N : Subgroup G) (U : Finset G), N ≤ Γ ∧ N ≤ Λ ∧ (∀ γ ∈ H, ∀ β ∈ N, γ * β * γ⁻¹ ∈ N) ∧ U.card ≤ (T.card * T'.card).factorial ∧
      ∀ γ ∈ H, ∃ t ∈ U, t⁻¹ * γ ∈ N := by
  classical
  let P := (Γ ⊓ Λ).subgroupOf H
  choose! r r1 r2 using h
  choose! r' h_loc_1158 h_loc_2373 using h'
  have i : Function.Injective fun x : H ⧸ P => ((⟨_, r1 _ x.out.2⟩, ⟨_, h_loc_1158 _ x.out.2⟩) : T × T') := fun x y e => by
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
    rw [← x.out_eq', ← y.out_eq', QuotientGroup.eq]
    exact ⟨by simpa [e.1, mul_assoc] using mul_mem (inv_mem (r2 _ x.out.2)) (r2 _ y.out.2),
      by simpa [e.2, mul_assoc] using mul_mem (inv_mem (h_loc_2373 _ x.out.2)) (h_loc_2373 _ y.out.2)⟩
  have := Fintype.ofInjective _ i
  let φ := MulAction.toPermHom H (H ⧸ P)
  have l : φ.ker.map H.subtype ≤ Γ ⊓ Λ := Subgroup.map_le_iff_le_comap.2 (P.normalCore_eq_ker ▸ P.normalCore_le)
  refine ⟨_, Finset.univ.image fun σ => (Function.invFun φ σ).1, l.trans inf_le_left, l.trans inf_le_right, ?_, Finset.card_image_le.trans ?_,
    fun γ g => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (φ ⟨γ, g⟩)), (Function.invFun φ (φ ⟨γ, g⟩))⁻¹ * ⟨γ, g⟩, ?_, rfl⟩⟩
  · rintro γ g _ ⟨β, b, rfl⟩
    exact ⟨_, φ.normal_ker.conj_mem β b ⟨γ, g⟩, rfl⟩
  · rw [Finset.card_univ, Fintype.card_perm]
    exact Nat.factorial_le (by simpa using Fintype.card_le_of_injective _ i)
  · show φ _ = 1
    rw [map_mul, map_inv, Function.invFun_eq (f := φ) ⟨_, rfl⟩, inv_mul_cancel]
end PolynomialMethods.B.FiniteRelationWitnesses
