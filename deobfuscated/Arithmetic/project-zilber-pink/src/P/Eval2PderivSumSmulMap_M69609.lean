module

public import P.ExistsBoundedLocalIdealExpansion_M29304

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteEnumeration_16
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : LabelledConfigurationFunctional P B G)


private theorem push_ne_zero_1 {T : Inv_100 B Z W V X} (h : V → V') (hT : T ≠ 0) : T.push h ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := family_ne_zero_iff.1 hT
  exact family_ne_zero_iff.2 ⟨z, w, fun _ => x, hx⟩

theorem valuation_mono_of_labelled_relation {S : Inv_100 B Z' W' V' X'} {T : Inv_100 B Z W V X} {y' : V' → P} {y : V → P}
    (h : labelled_configuration_relation S y' T y) (h0 : S ≠ 0) : ψ.val S y' ≤ ψ.val T y := by
  classical
  rcases h with h | ⟨f, κ, c, K, hK, rfl⟩
  · exact absurd h h0
  have hs : reindex_weighted_family f κ c T ≠ 0 := fun e => h0 (by rw [e, induced_homology_zero])
  obtain ⟨-, -, x₀, -⟩ := family_ne_zero_iff.1 hs
  obtain ⟨s, α, β, L, hα, hβ, hL⟩ := hK.exists_factorization_of_labels x₀
  subst hα hβ
  exact (ψ.push α _ h0).symm.trans_le
    ((ψ.res _ (by exact ⟨L, fun _ _ x => hL _ x⟩) (push_ne_zero_1 α h0)).trans
    ((ψ.push β _ hs).trans_le (ψ.step _ (reindex_is_generator_step f κ c T) hs)))

def scalar_of_preserves_annihilator (B : Type) (c : ℚ) : Inv_100 B Unit Unit Empty fun _ => Unit := Inv_100.siegel_family_of_rat_function B fun _ => c

theorem scalar_eval_empty_eq_zero (c : ℚ) (y : Empty → P) : ψ.val (scalar_of_preserves_annihilator B c) y = 0 :=
  ψ.number_field_polynomial_of_local_data _ y fun u => u.elim

theorem transformed_configuration_relation (T : Inv_100 B Z W V X) (y : V → P) (y₀ : Empty → P) (z w x) :
    labelled_configuration_relation (scalar_of_preserves_annihilator B (T z w x)) y₀ T y := by
  classical
  refine labelled_configuration_relation.trans (labelled_configuration_relation.square_corner_bounds_reindex (Equiv.refl _) id (g := fun _ => x) (fun _ _ _ _ => rfl)
    fun _ _ _ => ?_)
    (labelled_configuration_relation.differential_family_estimate (fun b _ => w b) fun b a => if a = z b then 1 else 0)
  simp [scalar_of_preserves_annihilator, Inv_100.siegel_family_of_rat_function, Inv_100.differential_family_estimate, prod_ite_zero, ← funext_iff]

open Classical in
def eval2_pderiv_sum_smul_map (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) : Inv_100 B Z W V X :=
  fun z w x => if (z, w, x) = i then c else 0

theorem eq_sum_coordinate_factors (T : Inv_100 B Z W V X) : T = ∑ i, eval2_pderiv_sum_smul_map i (T i.1 i.2.1 i.2.2) := by
  funext z w x
  simp [eval2_pderiv_sum_smul_map, Finset.sum_apply]

theorem coordinate_factor_relation (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) (y : V → P) (y₀ : Empty → P) :
    labelled_configuration_relation (eval2_pderiv_sum_smul_map i c) y (scalar_of_preserves_annihilator B c) y₀ := by
  classical
  refine Or.inr ⟨fun b _ => i.1 b, fun _ _ _ => (), fun b _ a => if a = i.2.1 b then 1 else 0,
    fun a _ => ∏ v, if a v = i.2.2 v then 1 else 0,
    Loc.witt_filtration_finset_prod univ fun v _ => block_kernel_compatibility.exists_column_choice_for_det_product (p := y v) fun a a' _ _ ha _ => by simp only [ha v rfl], ?_⟩
  funext z w x
  obtain ⟨z₀, w₀, x₀⟩ := i
  simp only [eval2_pderiv_sum_smul_map, induced_homology_map, kernel_apply_1, reindex_weighted_family, scalar_of_preserves_annihilator, Inv_100.siegel_family_of_rat_function, Fintype.sum_unique,
    prod_ite_zero, prod_const_one,
    mem_univ, forall_const, Prod.mk.injEq]
  simp only [← funext_iff]
  split_ifs <;> simp_all [eq_comm]

theorem nonneg_of_invariant_approximation (T : Inv_100 B Z W V X) (y : V → P) : 0 ≤ ψ.val T y := by
  by_cases hT : T = 0
  · rw [hT, ψ.zero]
  obtain ⟨z, w, x, hx⟩ := family_ne_zero_iff.1 hT
  simpa [scalar_eval_empty_eq_zero] using valuation_mono_of_labelled_relation ψ (transformed_configuration_relation T y (fun e => e.elim) z w x)
    (siegel_family_ne_zero_iff.2 (Function.ne_iff.2 ⟨fun e => e.elim, hx⟩))

theorem value_mono_of_labelled {S : Inv_100 B Z' W' V' X'} {T : Inv_100 B Z W V X} {y' : V' → P} {y : V → P}
    (h : labelled_configuration_relation S y' T y) :
    ψ.val S y' ≤ ψ.val T y := by
  by_cases hS : S = 0
  · rw [hS, ψ.zero]
    exact nonneg_of_invariant_approximation ψ T y
  · exact valuation_mono_of_labelled_relation ψ h hS

theorem binary_monomial_row_succ {S : Inv_100 B Z' W' V' X'} {T : Inv_100 B Z W V X} {y' : V' → P} {y : V → P}
    (h : labelled_configuration_relation S y' T y) (h' : labelled_configuration_relation T y S y') : ψ.val S y' = ψ.val T y :=
  le_antisymm (value_mono_of_labelled ψ h) (value_mono_of_labelled ψ h')

theorem arithmetic_parameter_estimate (T : Inv_100 B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (Inv_100.siegel_family_of_rat_function B (T.differential_family_estimate u θ)) y ≤ ψ.val T y :=
  value_mono_of_labelled ψ (labelled_configuration_relation.differential_family_estimate u θ)

theorem exp_value_sum_le {ι : Type} (t : Finset ι) (T : ι → Inv_100 B Z W V X) (y : V → P) {e : ℝ}
    (he : 0 ≤ e)
    (h : ∀ i ∈ t, T i ≠ 0 → Real.exp (ψ.val (T i) y / G) ≤ e) (h0 : ∑ i ∈ t, T i ≠ 0) :
    Real.exp (ψ.val (∑ i ∈ t, T i) y / G) ≤ t.card * e := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at h0
  | insert a s ha ih =>
    have ih := fun h0 => ih (fun i hi => h i (mem_insert_of_mem hi)) h0
    rw [sum_insert ha] at h0 ⊢
    rw [card_insert_of_notMem ha, Nat.cast_succ]
    by_cases hA : T a = 0
    · rw [hA, zero_add] at h0 ⊢
      linarith [ih h0]
    by_cases hR : ∑ i ∈ s, T i = 0
    · rw [hR, add_zero]
      linarith [h a (mem_insert_self a s) hA, mul_nonneg s.card.cast_nonneg he]
    linarith [ψ.add y hA hR h0, h a (mem_insert_self a s) hA, ih hR]

theorem bound_of_disjoint_prime_supports (hG : 0 < G) {ι : Type} [Fintype ι] (T : ι → Inv_100 B Z W V X) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → ψ.val (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    ψ.val (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have := exp_value_sum_le ψ univ T y (Real.exp_pos (s / G)).le
    (fun i _ hi => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h i hi) hG.le)) h0
  rw [card_univ, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hG, add_mul,
    div_mul_cancel₀ s hG.ne'] at this
  linarith

theorem valuation_aeval_le (hG : 0 < G) (T : Inv_100 B Z W V X) (y : V → P) :
    ψ.val T y ≤ G * Real.log (Fintype.card ((B → Z) × (B → W) × (∀ v, X v))) := by
  by_cases hT : T = 0
  · rw [hT, ψ.zero]
    exact mul_nonneg hG.le (Real.log_natCast_nonneg _)
  rw [eq_sum_coordinate_factors T] at hT ⊢
  simpa using bound_of_disjoint_prime_supports ψ hG _ y (s := 0)
    (fun i _ => (value_mono_of_labelled ψ (coordinate_factor_relation i _ y fun e => e.elim)).trans (scalar_eval_empty_eq_zero ψ _ _).le) hT

theorem siegel_product_ne_zero {Y : V → Type} {S : Inv_100 B Z W V X} {T : Inv_100 B Z' W' V Y}
    (hS : S ≠ 0) (hT : T ≠ 0) : S.exists_bounded_integer_kernel_generators T ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := family_ne_zero_iff.1 hS
  obtain ⟨z', w', x', hx'⟩ := family_ne_zero_iff.1 hT
  exact family_ne_zero_iff.2 ⟨fun b => (z b, z' b), fun b => (w b, w' b), fun v => (x v, x' v),
    mul_ne_zero hx hx'⟩

theorem generator_product_relation {Y : V → Type} [∀ v, Fintype (Y v)] (S : Inv_100 B Z W V X) (T : Inv_100 B Z' W' V Y)
    (y : V → P) :
    labelled_configuration_relation (S.exists_bounded_integer_kernel_generators T) y (siegel_family_prod S T) (Sum.elim y y) :=
  labelled_configuration_relation.square_corner_bounds_reindex (Equiv.refl _) id (g := fun a => flat_bound_of_surjective_tests (fun v => (a v).1) fun v => (a v).2)
    (by rintro (v | v) a a' H <;> simp only [flat_bound_of_surjective_tests, H v rfl]) fun _ _ _ => rfl

theorem labelled_configuration_prod {Y : V → Type} [∀ v, Fintype (Y v)] (S : Inv_100 B Z W V X) (T : Inv_100 B Z' W' V Y)
    (y : V → P) :
    labelled_configuration_relation (siegel_family_prod S T) (Sum.elim y y) (S.exists_bounded_integer_kernel_generators T) y :=
  labelled_configuration_relation.square_corner_bounds_reindex (Equiv.refl _) id (g := fun a v => (a (.inl v), a (.inr v)))
    (fun v _ _ H => Prod.ext (H (.inl v) rfl) (H (.inr v) rfl)) fun _ _ _ => rfl

theorem push_configuration_relation (h : V → V') (T : Inv_100 B Z W V X) (y : V' → P) : labelled_configuration_relation (T.push h) y T (y ∘ h) :=
  labelled_configuration_relation.square_corner_bounds_reindex (Equiv.refl _) id (SignExponentEncoding.matrix_bound_of_split_map (fun _ => rfl) fun v (a : ∀ v, X v) => a v)
    fun _ _ _ => rfl

theorem support_transport_bound (h : V → V') (T : Inv_100 B Z W V X) (y : V' → P) : labelled_configuration_relation T (y ∘ h) (T.push h) y := by
  by_cases hT : T = 0
  · exact Or.inl hT
  obtain ⟨-, -, x₀, -⟩ := family_ne_zero_iff.1 hT
  refine labelled_configuration_relation.square_corner_bounds_reindex (Equiv.refl _) id (g := eventually_transfer_to_alg_closed_fields h x₀) (fun v a a' H => funext fun u => ?_)
    fun _ _ x => ?_
  · unfold eventually_transfer_to_alg_closed_fields
    split_ifs with e
    exacts [H u (by simp [e]), rfl]
  · simp [Inv_100.push, Ari_102.push, eventually_transfer_to_alg_closed_fields]

theorem val_siegel_family_prod {S : Inv_100 B Z W V X} {T : Inv_100 B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0)
    (y : V → P) (y' : V' → P) : ψ.val (siegel_family_prod S T) (Sum.elim y y') = ψ.val S y + ψ.val T y' := by
  have := ψ.mul (Sum.elim y y') (push_ne_zero_1 Sum.inl hS) (push_ne_zero_1 Sum.inr hT)
  rw [ψ.push _ _ hS, ψ.push _ _ hT] at this
  exact (binary_monomial_row_succ ψ (((support_transport_bound Sum.inl S _).configuration_relation_prod_right.trans
    (support_transport_bound Sum.inr T _).configuration_relation_product).trans
    (labelled_configuration_prod _ _ _)) ((generator_product_relation _ _ _).trans ((push_configuration_relation Sum.inr T _).configuration_relation_product.trans
    (push_configuration_relation Sum.inl S _).configuration_relation_prod_right))).trans this

def exists_invariant_siegel_sum {n : ℕ} (T : Fin n → Inv_100 B Z W V X) :
    Inv_100 B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x => ∏ i, T i (fun b => z b i) (fun b => w b i) fun v => x v i

theorem family_product_ne_zero {n : ℕ} {T : Fin n → Inv_100 B Z W V X} (h : ∀ i, T i ≠ 0) : exists_invariant_siegel_sum T ≠ 0 := by
  choose z w x hx using fun i => family_ne_zero_iff.1 (h i)
  exact family_ne_zero_iff.2 ⟨fun b i => z i b, fun b i => w i b, fun v i => x i v,
    prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem valuation_product_eq_sum {n : ℕ} (T : Fin n → Inv_100 B Z W V X) (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (exists_invariant_siegel_sum T) y = ∑ i, ψ.val (T i) y := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero]
    refine le_antisymm ((value_mono_of_labelled ψ (labelled_configuration_relation.square_corner_bounds_reindex (Equiv.ofUnique _ Unit) (fun _ => ())
      (g := fun _ e => e.elim) (fun v => v.elim) fun _ _ _ => ?_
      : labelled_configuration_relation _ _ (scalar_of_preserves_annihilator B 1) fun e => e.elim)).trans
      (scalar_eval_empty_eq_zero ψ 1 _).le) (nonneg_of_invariant_approximation ψ _ y)
    simp [exists_invariant_siegel_sum, scalar_of_preserves_annihilator, Inv_100.siegel_family_of_rat_function]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih _ fun i => h _, ← ψ.mul y (h 0) (family_product_ne_zero fun i => h _)]
    refine binary_monomial_row_succ ψ (labelled_configuration_relation.square_corner_bounds_reindex (Fin.consEquiv fun _ => Z).symm (fun a => (a 0, Fin.tail a))
      (SignExponentEncoding.matrix_bound_of_split_map (h := id) (fun _ => rfl) fun v (a : Fin (n + 1) → X v) => (a 0, Fin.tail a))
      fun _ _ _ => ?_)
      (labelled_configuration_relation.square_corner_bounds_reindex (Fin.consEquiv fun _ => Z) (fun a => Fin.cons a.1 a.2)
      (SignExponentEncoding.matrix_bound_of_split_map (h := id) (fun _ => rfl) fun v (a : X v × (Fin n → X v)) =>
        (Fin.cons a.1 a.2 : Fin (n + 1) → X v)) fun _ _ _ => ?_) <;>
    simp [exists_invariant_siegel_sum, Inv_100.exists_bounded_integer_kernel_generators, Ari_102.exists_bounded_integer_kernel_generators, Fin.prod_univ_succ, Fin.consEquiv, Fin.tail]

theorem pow (T : Inv_100 B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.exists_uniform_valuation_bound_of_is_algebraic n) y = n * ψ.val T y := by
  by_cases hT : T = 0
  · subst hT
    rcases n with _ | n
    · exact (valuation_product_eq_sum ψ (fun _ => (0 : Inv_100 B Z W V X)) Fin.elim0 y).trans (by simp)
    · have : (0 : Inv_100 B Z W V X).exists_uniform_valuation_bound_of_is_algebraic (n + 1) = 0 := by
        funext z w x
        simp [Inv_100.exists_uniform_valuation_bound_of_is_algebraic, Fin.prod_univ_succ]
      simp [this, ψ.zero]
  · rw [show T.exists_uniform_valuation_bound_of_is_algebraic n = exists_invariant_siegel_sum fun _ => T from rfl, valuation_product_eq_sum ψ _ fun _ => hT]
    simp

theorem exists_ultralimit_functional {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → LabelledConfigurationFunctional P B G) :
    ∃ ψ : LabelledConfigurationFunctional P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : Inv_100 B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) := by
  have key : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
      [∀ v, Fintype (X v)] (T : Inv_100 B Z W V X) (y : V → P),
      Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (limUnder 𝒰 fun i => (Ψ i).val T y)) := fun T y => by
    obtain ⟨L, -, hL⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map fun i => (Ψ i).val T y)
      (Ultrafilter.mem_map.2 (Filter.univ_mem' fun i => ⟨nonneg_of_invariant_approximation (Ψ i) T y, valuation_aeval_le (Ψ i) hG T y⟩))
    exact tendsto_nhds_limUnder ⟨L, by rwa [Ultrafilter.coe_map] at hL⟩
  refine ⟨⟨fun T y => limUnder 𝒰 fun i => (Ψ i).val T y, fun y => ?_, fun y hr h0 => ?_,
    fun y hr h0 => ?_, fun y hS hT => ?_, fun h T y hT => ?_, fun T y hy => ?_,
    fun y hS hT h0 => ?_⟩, key⟩
  · exact tendsto_nhds_unique (key 0 y) (tendsto_const_nhds.congr fun i => ((Ψ i).zero y).symm)
  · exact le_of_tendsto_of_tendsto' (key _ y) (key _ y) fun i => (Ψ i).res y hr h0
  · exact le_of_tendsto_of_tendsto' (key _ y) (key _ y) fun i => (Ψ i).step y hr h0
  · exact tendsto_nhds_unique (key _ y)
      (((key _ y).add (key _ y)).congr fun i => ((Ψ i).mul y hS hT).symm)
  · exact tendsto_nhds_unique (key _ y)
      ((key _ (y ∘ h)).congr fun i => ((Ψ i).push h y hT).symm)
  · exact tendsto_nhds_unique (key _ y)
      (tendsto_const_nhds.congr fun i => ((Ψ i).number_field_polynomial_of_local_data T y hy).symm)
  · exact le_of_tendsto_of_tendsto' ((key _ y).div_const G).rexp
      (((key _ y).div_const G).rexp.add ((key _ y).div_const G).rexp)
      fun i => (Ψ i).add y hS hT h0

end Ari_102.FiniteConfigurations.FiniteEnumeration_16
