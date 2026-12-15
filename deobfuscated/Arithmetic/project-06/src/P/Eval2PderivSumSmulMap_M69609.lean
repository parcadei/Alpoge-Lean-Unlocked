module

public import P.ExistsBoundedLocalIdealExpansion_M29304

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteEnumeration_16
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : LabelledConfigurationFunctional P B G)

theorem valuation_mono_of_labelled_relation {S : Inv_100 B Z' W' V' X'} {T : Inv_100 B Z W V X} {y' : V' → P} {y : V → P} (h : labelled_configuration_relation S y' T y)
    (h0 : S ≠ 0) : ψ.val S y' ≤ ψ.val T y := by
  classical
  obtain ⟨f, κ, c, K, hK, rfl⟩ := h.resolve_left h0
  have h1 : reindex_weighted_family f κ c T ≠ 0 := fun h => h0 (by rw [h, induced_homology_zero])
  obtain ⟨-, -, x₀, -⟩ := family_ne_zero_iff.1 h1
  obtain ⟨s, α, β, L, rfl, rfl, H⟩ := hK.exists_factorization_of_labels x₀
  refine le_trans ?_ (ψ.step _ (reindex_is_generator_step f κ c T) h1)
  rw [← ψ.push α _ h0, ← ψ.push β _ h1]
  refine ψ.res _ ⟨L, fun z w x => H _ x⟩ ?_
  obtain ⟨z, w, x, hx⟩ := family_ne_zero_iff.1 h0
  exact family_ne_zero_iff.2 ⟨z, w, fun _ => x, hx⟩

def scalar_of_preserves_annihilator (B : Type) (c : ℚ) : Inv_100 B Unit Unit Empty fun _ => Unit := Inv_100.siegel_family_of_rat_function B fun _ => c

theorem scalar_eval_empty_eq_zero (c : ℚ) (y : Empty → P) : ψ.val (scalar_of_preserves_annihilator B c) y = 0 := ψ.number_field_polynomial_of_local_data _ _ fun u => u.elim

theorem transformed_configuration_relation (T : Inv_100 B Z W V X) (y : V → P) (y₀ : Empty → P) (z w x) :
    labelled_configuration_relation (scalar_of_preserves_annihilator B (T z w x)) y₀ T y := by
  classical
  refine labelled_configuration_relation.trans ?_ (labelled_configuration_relation.differential_family_estimate (fun b _ => w b) fun b a => if a = z b then 1 else 0)
  refine labelled_configuration_relation.square_corner_bounds_reindex (.refl _) id (g := fun _ => x) (fun _ _ _ _ => rfl) fun _ _ _ => ?_
  simp only [scalar_of_preserves_annihilator, Inv_100.siegel_family_of_rat_function, Inv_100.differential_family_estimate, prod_ite_zero, prod_const_one, mem_univ, forall_const, ← funext_iff]
  simp

open Classical in
def eval2_pderiv_sum_smul_map (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) : Inv_100 B Z W V X :=
  fun z w x => if (z, w, x) = i then c else 0

theorem eq_sum_coordinate_factors (T : Inv_100 B Z W V X) : T = ∑ i, eval2_pderiv_sum_smul_map i (T i.1 i.2.1 i.2.2) := by
  funext z w x
  simp [eval2_pderiv_sum_smul_map, Finset.sum_apply]

theorem coordinate_factor_relation (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) (y : V → P) (y₀ : Empty → P) :
    labelled_configuration_relation (eval2_pderiv_sum_smul_map i c) y (scalar_of_preserves_annihilator B c) y₀ := by
  classical
  obtain ⟨z, w, x⟩ := i
  refine Or.inr ⟨fun b _ => z b, fun _ _ _ => (), fun b _ a => if a = w b then 1 else 0,
    fun a _ => ∏ v, if a v = x v then 1 else 0,
    Loc.witt_filtration_finset_prod _ fun v _ => block_kernel_compatibility.exists_column_choice_for_det_product (p := y v) fun a a' _ _ h _ => by rw [h v rfl], ?_⟩
  funext z' w' x'
  simp only [eval2_pderiv_sum_smul_map, induced_homology_map, kernel_apply_1, reindex_weighted_family, scalar_of_preserves_annihilator, Inv_100.siegel_family_of_rat_function, prod_ite_zero, prod_const_one, mem_univ, forall_const,
    ← funext_iff, Fintype.sum_unique, Prod.ext_iff, eq_comm (a := z)]
  by_cases hz : z' = z <;> by_cases hw : w' = w <;> by_cases hx : x' = x <;> simp [hz, hw, hx]

theorem nonneg_of_invariant_approximation (T : Inv_100 B Z W V X) (y : V → P) : 0 ≤ ψ.val T y := by
  by_cases h0 : T = 0
  · rw [h0, ψ.zero]
  obtain ⟨z, w, x, h⟩ := family_ne_zero_iff.1 h0
  rw [← scalar_eval_empty_eq_zero ψ (T z w x) Empty.elim]
  exact valuation_mono_of_labelled_relation ψ (transformed_configuration_relation T y _ z w x) (family_ne_zero_iff.2 ⟨default, default, default, h⟩)

theorem value_mono_of_labelled {S : Inv_100 B Z' W' V' X'} {T : Inv_100 B Z W V X} {y' : V' → P} {y : V → P} (h : labelled_configuration_relation S y' T y) :
    ψ.val S y' ≤ ψ.val T y := by
  by_cases h0 : S = 0
  · rw [h0, ψ.zero]; exact nonneg_of_invariant_approximation ψ T y
  · exact valuation_mono_of_labelled_relation ψ h h0

theorem binary_monomial_row_succ {S : Inv_100 B Z' W' V' X'} {T : Inv_100 B Z W V X} {y' : V' → P} {y : V → P} (h : labelled_configuration_relation S y' T y)
    (h' : labelled_configuration_relation T y S y') : ψ.val S y' = ψ.val T y := le_antisymm (value_mono_of_labelled ψ h) (value_mono_of_labelled ψ h')

theorem arithmetic_parameter_estimate (T : Inv_100 B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (Inv_100.siegel_family_of_rat_function B (T.differential_family_estimate u θ)) y ≤ ψ.val T y := value_mono_of_labelled ψ (labelled_configuration_relation.differential_family_estimate u θ)

theorem exp_value_sum_le {ι : Type} (t : Finset ι) (T : ι → Inv_100 B Z W V X) (y : V → P) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i ∈ t, T i ≠ 0 → Real.exp (ψ.val (T i) y / G) ≤ e) (h0 : ∑ i ∈ t, T i ≠ 0) :
    Real.exp (ψ.val (∑ i ∈ t, T i) y / G) ≤ t.card * e := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at h0
  | insert i t hi ih =>
    rw [sum_insert hi] at h0 ⊢
    rw [card_insert_of_notMem hi]
    push_cast
    have ih' := ih fun j hj => h j (mem_insert_of_mem hj)
    have hi' := h i (mem_insert_self ..)
    have ht : 0 ≤ (t.card : ℝ) * e := by positivity
    by_cases h1 : T i = 0
    · rw [h1, zero_add] at h0 ⊢; linarith [ih' h0]
    by_cases h2 : ∑ i ∈ t, T i = 0
    · rw [h2, add_zero]; linarith [hi' h1]
    linarith [ψ.add y h1 h2 h0, ih' h2, hi' h1]

theorem bound_of_disjoint_prime_supports (hG : 0 < G) {ι : Type} [Fintype ι] (T : ι → Inv_100 B Z W V X) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → ψ.val (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    ψ.val (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  have key := exp_value_sum_le ψ univ T y (Real.exp_pos (s / G)).le
    (fun i _ hi => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h i hi) hG.le)) h0
  have hc : (0 : ℝ) < Fintype.card ι := by
    rcases isEmpty_or_nonempty ι with _ | _
    · simp at h0
    · exact_mod_cast Fintype.card_pos
  rw [card_univ, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hG, add_mul,
    div_mul_cancel₀ _ hG.ne'] at key
  linarith

theorem valuation_aeval_le (hG : 0 < G) (T : Inv_100 B Z W V X) (y : V → P) :
    ψ.val T y ≤ G * Real.log (Fintype.card ((B → Z) × (B → W) × (∀ v, X v))) := by
  by_cases h0 : T = 0
  · rw [h0, ψ.zero]; exact mul_nonneg hG.le (Real.log_natCast_nonneg _)
  have := bound_of_disjoint_prime_supports ψ hG (fun i => eval2_pderiv_sum_smul_map i (T i.1 i.2.1 i.2.2)) y (s := 0)
    (fun i _ => (value_mono_of_labelled ψ (coordinate_factor_relation i _ y Empty.elim)).trans (scalar_eval_empty_eq_zero ψ _ _).le) (by rwa [← eq_sum_coordinate_factors])
  rwa [← eq_sum_coordinate_factors, zero_add] at this

theorem siegel_product_ne_zero {Y : V → Type} {S : Inv_100 B Z W V X} {T : Inv_100 B Z' W' V Y} (hS : S ≠ 0) (hT : T ≠ 0) :
    S.exists_bounded_integer_kernel_generators T ≠ 0 := by
  obtain ⟨z, w, a, ha⟩ := family_ne_zero_iff.1 hS
  obtain ⟨z', w', b, hb⟩ := family_ne_zero_iff.1 hT
  exact family_ne_zero_iff.2 ⟨fun n => (z n, z' n), fun n => (w n, w' n), fun v => (a v, b v), mul_ne_zero ha hb⟩

theorem generator_product_relation {Y : V → Type} [∀ v, Fintype (Y v)] (S : Inv_100 B Z W V X) (T : Inv_100 B Z' W' V Y) (y : V → P) :
    labelled_configuration_relation (S.exists_bounded_integer_kernel_generators T) y (siegel_family_prod S T) (Sum.elim y y) :=
  labelled_configuration_relation.square_corner_bounds_reindex (.refl _) id (g := fun a => flat_bound_of_surjective_tests (fun v => (a v).1) fun v => (a v).2)
    (fun v a a' H => by rcases v with v | v <;> simp [H v rfl]) fun _ _ _ => rfl

theorem labelled_configuration_prod {Y : V → Type} [∀ v, Fintype (Y v)] (S : Inv_100 B Z W V X) (T : Inv_100 B Z' W' V Y) (y : V → P) :
    labelled_configuration_relation (siegel_family_prod S T) (Sum.elim y y) (S.exists_bounded_integer_kernel_generators T) y :=
  labelled_configuration_relation.square_corner_bounds_reindex (.refl _) id (g := fun a v => (a (.inl v), a (.inr v)))
    (fun v a a' H => by simp only [H (.inl v) rfl, H (.inr v) rfl]) fun _ _ _ => rfl

theorem push_configuration_relation (h : V → V') (T : Inv_100 B Z W V X) (y : V' → P) : labelled_configuration_relation (T.push h) y T (y ∘ h) :=
  labelled_configuration_relation.square_corner_bounds_reindex (.refl _) id (SignExponentEncoding.matrix_bound_of_split_map (h := h) (fun _ => rfl) fun v (a : ∀ v, X v) => a v) fun _ _ _ => rfl

theorem support_transport_bound (h : V → V') (T : Inv_100 B Z W V X) (y : V' → P) : labelled_configuration_relation T (y ∘ h) (T.push h) y := by
  by_cases h0 : T = 0
  · exact Or.inl h0
  obtain ⟨-, -, x₀, -⟩ := family_ne_zero_iff.1 h0
  refine labelled_configuration_relation.square_corner_bounds_reindex (.refl _) id (g := fun a => eventually_transfer_to_alg_closed_fields h x₀ a) (fun v' a a' H => funext fun v => ?_) fun _ _ _ => ?_
  · by_cases wed_100 : h v = v'
    · simp only [eventually_transfer_to_alg_closed_fields, wed_100, ite_true]; exact H v (congrArg y wed_100)
    · simp only [eventually_transfer_to_alg_closed_fields, wed_100, ite_false]
  · simp [Inv_100.push, Ari_102.push, eventually_transfer_to_alg_closed_fields]

theorem val_siegel_family_prod {S : Inv_100 B Z W V X} {T : Inv_100 B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) (y : V → P) (y' : V' → P) :
    ψ.val (siegel_family_prod S T) (Sum.elim y y') = ψ.val S y + ψ.val T y' := by
  have l := support_transport_bound (Sum.inl : V → V ⊕ V') S (Sum.elim y y')
  have r := support_transport_bound (Sum.inr : V' → V ⊕ V') T (Sum.elim y y')
  have := ψ.mul (Sum.elim y y') (l.local_factor_congruence hS) (r.local_factor_congruence hT)
  rw [ψ.push _ _ hS, ψ.push _ _ hT] at this
  refine Eq.trans (binary_monomial_row_succ ψ ?_ ?_) this
  · exact (l.configuration_relation_prod_right.trans r.configuration_relation_product).trans (labelled_configuration_prod ..)
  · exact (generator_product_relation ..).trans ((push_configuration_relation ..).configuration_relation_prod_right.trans (push_configuration_relation ..).configuration_relation_product)

def exists_invariant_siegel_sum {n : ℕ} (T : Fin n → Inv_100 B Z W V X) : Inv_100 B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x => ∏ i, T i (fun b => z b i) (fun b => w b i) fun v => x v i

theorem family_product_ne_zero {n : ℕ} {T : Fin n → Inv_100 B Z W V X} (h : ∀ i, T i ≠ 0) : exists_invariant_siegel_sum T ≠ 0 := by
  choose z w x hx using fun i => family_ne_zero_iff.1 (h i)
  exact family_ne_zero_iff.2 ⟨fun b i => z i b, fun b i => w i b, fun v i => x i v, prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem valuation_product_eq_sum {n : ℕ} (T : Fin n → Inv_100 B Z W V X) (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (exists_invariant_siegel_sum T) y = ∑ i, ψ.val (T i) y := by
  induction n with
  | zero =>
    refine le_antisymm ?_ (nonneg_of_invariant_approximation ..)
    refine (value_mono_of_labelled ψ ?_).trans (scalar_eval_empty_eq_zero ψ 1 Empty.elim).le
    exact labelled_configuration_relation.square_corner_bounds_reindex (Equiv.ofUnique ..) default (g := default) (fun v => v.elim) fun _ _ _ => by
      simp [exists_invariant_siegel_sum, scalar_of_preserves_annihilator, Inv_100.siegel_family_of_rat_function]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih _ fun i => h i.succ, ← ψ.mul y (h 0) (family_product_ne_zero fun i => h i.succ)]
    refine binary_monomial_row_succ ψ ?_ ?_
    · refine labelled_configuration_relation.square_corner_bounds_reindex (Fin.consEquiv fun _ => Z).symm (fun w => (w 0, Fin.tail w))
        (SignExponentEncoding.matrix_bound_of_split_map (h := id) (fun _ => rfl) fun v (a : Fin (n + 1) → X v) => (a 0, Fin.tail a)) fun _ _ _ => ?_
      simp only [exists_invariant_siegel_sum, Fin.prod_univ_succ]; rfl
    · refine labelled_configuration_relation.square_corner_bounds_reindex (Fin.consEquiv fun _ => Z) (fun w => Fin.cons w.1 w.2)
        (SignExponentEncoding.matrix_bound_of_split_map (h := id) (fun _ => rfl) fun v (a : X v × (Fin n → X v)) => Fin.cons a.1 a.2)
        fun _ _ _ => ?_
      simp only [exists_invariant_siegel_sum, Fin.prod_univ_succ]; rfl

theorem pow (T : Inv_100 B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.exists_uniform_valuation_bound_of_is_algebraic n) y = n * ψ.val T y := by
  by_cases h0 : T = 0
  · rcases n with _ | n
    · exact (valuation_product_eq_sum ψ (fun _ : Fin 0 => T) Fin.elim0 y).trans (by simp)
    · have : T.exists_uniform_valuation_bound_of_is_algebraic (n + 1) = 0 := by funext z w x; simp [h0, Inv_100.exists_uniform_valuation_bound_of_is_algebraic]
      rw [this, h0, ψ.zero, ψ.zero, mul_zero]
  · exact (valuation_product_eq_sum ψ (fun _ : Fin n => T) (fun _ => h0) y).trans (by simp)

theorem exists_ultralimit_functional {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → LabelledConfigurationFunctional P B G) : ∃ ψ : LabelledConfigurationFunctional P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : Inv_100 B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) := by
  have lim : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
      [∀ v, Fintype (X v)] (T : Inv_100 B Z W V X) (y : V → P),
      ∃ a, Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 a) := fun T y => by
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun i => (Ψ i).val T y)
      (le_principal_iff.2 (mem_map.2 (univ_mem' fun i => ⟨nonneg_of_invariant_approximation (Ψ i) T y, valuation_aeval_le (Ψ i) hG T y⟩)))
    exact ⟨a, ha⟩
  choose val lim using @lim
  have ex : ∀ {f : ι → ℝ} {a}, Tendsto f 𝒰 (𝓝 a) →
      Tendsto (fun i => Real.exp (f i / G)) 𝒰 (𝓝 (Real.exp (a / G))) := fun h => (h.div_const G).rexp
  refine ⟨⟨@val, fun y => ?_, fun y h h0 => ?_, fun y h h0 => ?_, fun y hS hT => ?_, fun h _ y h0 => ?_,
    fun T y h => ?_, fun y hS hT h => ?_⟩, @lim⟩
  · exact tendsto_nhds_unique (lim _ y) (by simp only [LabelledConfigurationFunctional.zero]; exact tendsto_const_nhds)
  · exact le_of_tendsto_of_tendsto' (lim _ y) (lim _ y) fun i => (Ψ i).res y h h0
  · exact le_of_tendsto_of_tendsto' (lim _ y) (lim _ y) fun i => (Ψ i).step y h h0
  · exact tendsto_nhds_unique (lim _ y) (by simp only [LabelledConfigurationFunctional.mul _ y hS hT]; exact (lim _ y).add (lim _ y))
  · exact tendsto_nhds_unique (lim _ y) (by simp only [LabelledConfigurationFunctional.push _ h y h0]; exact lim _ _)
  · exact tendsto_nhds_unique (lim _ y) (by simp only [LabelledConfigurationFunctional.number_field_polynomial_of_local_data _ T y h]; exact tendsto_const_nhds)
  · exact le_of_tendsto_of_tendsto' (ex (lim _ y)) ((ex (lim _ y)).add (ex (lim _ y)))
      fun i => (Ψ i).add y hS hT h

end Ari_102.FiniteConfigurations.FiniteEnumeration_16
