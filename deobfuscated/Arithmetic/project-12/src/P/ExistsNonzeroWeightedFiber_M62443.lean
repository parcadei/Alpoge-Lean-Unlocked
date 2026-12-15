module

public import P.WeightedSumOnCountFibre_M27089
import P.WeightedSumOnCountFibre_M13762

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

section canonical_tensor_functional
variable (F : MonotoneTensorFunctional P) (y : V → P)

theorem integral_kernel_generator_bound {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S : Finset V)
    (h0 : T ≠ 0) : F.val (is_term_eval_section (exists_bounded_integer_kernel_generators T (finite_product_integrality (A := M) S)) y) =
      F.val (is_term_eval_section T y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  rw [F.mul _ _ y h0 (finite_assignment_bound S), F.eval_section_val]

def canonical_tensor_functional : BoundedTensorFunctional V where
  val T := F.val (is_term_eval_section T y)
  G := F.g y
  g S := F.g fun v : S => y v
  g_nonneg _ := F.g_nonneg_1 _
  standard_growth_le _ := F.growth_subalgebra_mono_1 (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩)
  mono h h0 := F.mono _ _ y h.exists_residue_specialization h0
  kernel_generators_eq hS hT := (F.mul _ _ y hS hT).le
  pow n _ := F.pow _ y n
  sum_le T _ h h0 := F.bound_of_disjoint_prime_supports T y h h0
  siegel_value_le_of_polynomial_map h _ := F.siegel_value_le_of_polynomial_map h y
  unit := integral_kernel_generator_bound F y

@[simp] theorem section_value_1 (T : (∀ v, X v) → ℚ) : (canonical_tensor_functional F y).val T = F.val (is_term_eval_section T y) := rfl
@[simp] theorem canonical_tensor_functional_value : (canonical_tensor_functional F y).G = F.g y := rfl
@[simp] theorem canonical_tensor_functional_apply (S : Finset V) : (canonical_tensor_functional F y).g S = F.g fun v : S => y v := rfl
end canonical_tensor_functional

namespace BoundedTensorFunctional
variable (φ : BoundedTensorFunctional V) {Λ : V → Type} [∀ v, Fintype (Λ v)]

theorem weighted_degree_sum_le (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ)
    (h : weighted_sum_on_count_fibre c T n τ ≠ 0) :
    φ.val (weighted_sum_on_count_fibre c T n τ) + weighted_degree_sum β τ ≤ n * φ.weighted_tensor_size T fun v a => β v (c v a) :=
  φ.valuation_add_weight_le_tensor_size ((weighted_polynomial_relation_1.exists_root_reflection_matrix _ _).weighted_sum_on_count_fibre c β) h

theorem tensor_size_zero {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) : φ.weighted_tensor_size T 0 = φ.val T := by
  refine le_antisymm (φ.weighted_slope_le_of_fiber_bounds h0 fun n τ h => by simpa [weighted_degree_sum] using φ.val_weighted_fiber_sum_le h) ?_
  simpa using φ.weight_bound_of_support (T := T) (wt := 0) (w := 0) (n := 1) (fun _ a _ => a) (fun _ _ => True)
    (fun _ _ => by simp [exists_uniform_valuation_bound_of_is_algebraic]) (by simp) (by simp) h0

theorem weighted_tensor_size_le_add {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) {wt coordinate_absolute_weight : ∀ v, X v → ℝ} {c : ℝ}
    (h : ∀ x, T x ≠ 0 → ∑ v, wt v (x v) ≤ ∑ v, coordinate_absolute_weight v (x v) + c) : φ.weighted_tensor_size T wt ≤ φ.weighted_tensor_size T coordinate_absolute_weight + c := by
  refine φ.weighted_slope_le_of_fiber_bounds h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hw : weighted_degree_sum wt τ ≤ weighted_degree_sum coordinate_absolute_weight τ + n * c := by
    rw [weighted_count_eq_sum wt (counts_eq_of_weighted_sum_ne_zero hz), weighted_count_eq_sum coordinate_absolute_weight (counts_eq_of_weighted_sum_ne_zero hz), sum_comm,
      sum_comm (s := univ) (t := univ) (f := fun v i => coordinate_absolute_weight v (z v i))]
    refine (sum_le_sum fun i _ => h _ (prod_ne_zero_iff.1 (nonzero_of_weighted_fibre_sum_ne_zero hz) i (mem_univ i))).trans_eq ?_
    simp [sum_add_distrib]
  linarith [φ.weighted_degree_sum_le (fun _ a => a) coordinate_absolute_weight T n τ hp]

private theorem weighted_tensor_size_mono {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (h : weighted_polynomial_relation_1 S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v)) (h0 : S ≠ 0) : φ.weighted_tensor_size S ws ≤ φ.weighted_tensor_size T wt := by
  refine φ.weighted_slope_le_of_fiber_bounds h0 fun n τ hp => φ.valuation_add_weight_le_tensor_size (weighted_polynomial_relation_1.weighted_sum_on_count_fibre (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.exists_uniform_valuation_bound_of_is_algebraic n

theorem exists_dependent_tuple {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (A : ∀ v, X v → Y v → ℤ)
    (h : ∀ x, S x = map_sum_bilinear_columns (fun v a b => (A v a b : ℚ)) T x) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    φ.weighted_tensor_size S ws ≤ φ.weighted_tensor_size T wt :=
  φ.weighted_tensor_size_mono (.tensor_comparison_of_product_expansion A h hw) h0

theorem bilinear_transfer_weight_bound {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ}
    (h : weighted_integer_polynomial_family_condition A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    φ.weighted_tensor_size S ws ≤ φ.weighted_tensor_size T wt :=
  φ.weighted_tensor_size_mono ⟨A, e, h, hw⟩ h0

theorem weighted_tensor_size_le_of_pullback {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (h : ∀ x, S x = T fun v => f v (x v))
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.weighted_tensor_size S ws ≤ φ.weighted_tensor_size T wt :=
  φ.weighted_tensor_size_mono ((weighted_polynomial_relation_1.exists_root_reflection_matrix _ _).exi_108 f (fun _ _ => True) (fun x _ => h x) (by simp)
    fun _ _ => sum_le_sum fun _ _ => hw _ _) h0

theorem weighted_tensor_size_prod_le {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : φ.weighted_tensor_size (exists_bounded_integer_kernel_generators S T) (fun v a => ws v a.1 + wt v a.2) ≤ φ.weighted_tensor_size S ws + φ.weighted_tensor_size T wt := by
  refine φ.weighted_slope_le_of_fiber_bounds (siegel_product_ne_zero hS hT) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := counts_eq_of_weighted_sum_ne_zero hz
  set τ : ∀ v, X v → ℕ := fun v => lie_102 Prod.fst (z v)
  set τ' : ∀ v, Y v → ℕ := fun v => lie_102 Prod.snd (z v)
  have hsplit (x : ∀ v, Fin n → X v × Y v) (hx : ∀ v, lie_102 (fun a => a) (x v) = σ v) :
      weighted_sum_on_count_fibre (fun _ a => a) (exists_bounded_integer_kernel_generators S T) n σ x =
        weighted_sum_on_count_fibre (fun _ a => a) S n τ (fun v i => (x v i).1) * weighted_sum_on_count_fibre (fun _ a => a) T n τ' fun v i => (x v i).2 := by
    rw [weighted_sum_on_count_fibre_eq _ _ hx, weighted_sum_on_count_fibre_eq, weighted_sum_on_count_fibre_eq]
    · exact prod_mul_distrib
    · exact fun v => embedding_bound_congr Prod.snd ((hx v).trans (hσ v).symm)
    · exact fun v => embedding_bound_congr Prod.fst ((hx v).trans (hσ v).symm)
  have eva_108 := mul_ne_zero_iff.1 (hsplit z hσ ▸ hz)
  have h1 : weighted_sum_on_count_fibre (fun _ a => a) S n τ ≠ 0 := Function.ne_iff.2 ⟨_, eva_108.1⟩
  have h2 : weighted_sum_on_count_fibre (fun _ a => a) T n τ' ≠ 0 := Function.ne_iff.2 ⟨_, eva_108.2⟩
  have hres : tensor_comparison (weighted_sum_on_count_fibre (fun _ a => a) (exists_bounded_integer_kernel_generators S T) n σ)
      (exists_bounded_integer_kernel_generators (weighted_sum_on_count_fibre (fun _ a => a) S n τ) (weighted_sum_on_count_fibre (fun _ a => a) T n τ')) :=
    tensor_comparison_of_local_support (fun _ a => (fun i => (a i).1, fun i => (a i).2)) (fun v a => lie_102 (fun a => a) a = σ v) hsplit
      fun _ => weighted_sum_eq_zero_of_count_ne _ _
  have wed_100 := (φ.mono hres hp).trans (φ.kernel_generators_eq h1 h2)
  have hw : weighted_degree_sum (fun v a => ws v a.1 + wt v a.2) σ = weighted_degree_sum ws τ + weighted_degree_sum wt τ' := by
    rw [weighted_count_eq_sum _ hσ, weighted_count_eq_sum ws (counts_eq_of_weighted_sum_ne_zero eva_108.1), weighted_count_eq_sum wt (counts_eq_of_weighted_sum_ne_zero eva_108.2)]
    simp only [sum_add_distrib]
  linarith [φ.weighted_degree_sum_le (fun _ a => a) ws S n τ h1, φ.weighted_degree_sum_le (fun _ a => a) wt T n τ' h2]

theorem weighted_tensor_size_pow {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) (n : ℕ) :
    φ.weighted_tensor_size (exists_uniform_valuation_bound_of_is_algebraic n T) (fun v a => ∑ i, wt v (a i)) = n * φ.weighted_tensor_size T wt := by
  refine le_antisymm (φ.weighted_slope_le_of_fiber_bounds (siegel_pow_ne_zero h0 n) fun m σ hp => ?_) ?_
  · rw [← mul_assoc, ← Nat.cast_mul]
    refine φ.valuation_add_weight_le_tensor_size (weighted_polynomial_relation_1.weighted_sum_on_count_fibre (fun _ a => a) _ ?_) hp
    exact (weighted_polynomial_relation_1.exists_root_reflection_matrix _ _).exi_108 (fun v => exists_arithmetic_threshold (X v) m n) (fun _ _ => True) (fun z _ => (nested_power_bound_eq T z).symm)
      (by simp) fun z _ => (sum_congr rfl fun v _ => (sum_flatten_eq_sum_sum (wt v) (z v)).symm).le
  · rcases n.eq_zero_or_pos with rfl | hn
    · have := φ.tensor_size_zero (siegel_pow_ne_zero h0 0)
      rw [φ.val_zero_power] at this
      simpa [Pi.zero_def] using this.ge
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← le_div_iff₀' hn']
    refine φ.weighted_slope_le_of_fiber_bounds h0 fun m τ hp => ?_
    rw [← mul_div_assoc, le_div_iff₀' hn', mul_add, ← φ.pow n hp]
    refine φ.weight_bound_of_support (fun _ a j i => a i j) (fun v a => ∀ i, lie_102 (fun a => a) (a i) = τ v)
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (siegel_pow_ne_zero hp n)
    · exact (prod_congr rfl fun i _ => weighted_sum_on_count_fibre_eq _ T fun v => hx v i).trans prod_comm
    · obtain ⟨i, hi⟩ := not_forall.1 (hx <| forall_comm.1 ·)
      exact prod_eq_zero (mem_univ i) (weighted_sum_eq_zero_of_count_ne _ T hi)
    · refine le_of_eq ?_
      calc (n : ℝ) * weighted_degree_sum wt τ = ∑ _i : Fin n, weighted_degree_sum wt τ := by simp
        _ = ∑ i, ∑ v, ∑ j, wt v (x v i j) := sum_congr rfl fun i _ => weighted_count_eq_sum wt fun v => hx v i
        _ = _ := sum_comm.trans (sum_congr rfl fun v _ => sum_comm)

theorem weighted_tensor_size_comparison (ψ : BoundedTensorFunctional V) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    (h : ∀ n τ, weighted_sum_on_count_fibre (fun _ a => a) T n τ ≠ 0 →
      φ.val (weighted_sum_on_count_fibre (fun _ a => a) T n τ) ≤ ψ.val (weighted_sum_on_count_fibre (fun _ a => a) T n τ)) :
    φ.weighted_tensor_size T wt ≤ ψ.weighted_tensor_size T wt :=
  φ.weighted_slope_le_of_fiber_bounds h0 fun n τ hp => by linarith [h n τ hp, ψ.weighted_degree_sum_le (fun _ a => a) wt T n τ hp]

private theorem weighted_tensor_size_pi_le {M : Type} (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {n : ℕ} (u : Fin n → M)
    (hu : ∀ i, T (u i) ≠ 0) : φ.weighted_tensor_size (family_comparison_of_pointwise fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
      ∑ i, φ.weighted_tensor_size (T (u i)) wt := by
  induction n with
  | zero =>
    have h0 : (family_comparison_of_pointwise fun i => T (u i)) ≠ 0 := product_form_ne_zero hu
    have h1 : (family_comparison_of_pointwise fun i => T (u i)) = exists_uniform_valuation_bound_of_is_algebraic 0 (0 : (∀ v, X v) → ℚ) := funext fun _ => by simp [family_comparison_of_pointwise, exists_uniform_valuation_bound_of_is_algebraic]
    have h2 := φ.tensor_size_zero h0
    rw [h1, φ.val_zero_power] at h2
    simpa [h1, Pi.zero_def] using h2.le
  | succ n ih =>
    have ht : ∀ i : Fin n, T (u i.succ) ≠ 0 := fun i => hu _
    rw [Fin.sum_univ_succ]
    refine le_trans ?_ ((φ.weighted_tensor_size_prod_le (hu 0) (product_form_ne_zero ht) wt _).trans (add_le_add_right (ih _ ht) _))
    exact φ.weighted_tensor_size_le_of_pullback (fun _ a => (a 0, fun i => a i.succ)) (fun x => Fin.prod_univ_succ _) (product_form_ne_zero hu)
      fun v a => (Fin.sum_univ_succ _).le

private theorem exists_fiber_sum_expansion {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n : ℕ)
    (τ : ∀ v, X v → ℕ) : ∃ W : (Fin n → M) → (∀ v, Fin n → X v) → ℚ,
      weighted_sum_on_count_fibre (fun _ a => a) (∑ m, T m) n τ = ∑ u, W u ∧
      ∀ u, W u ≠ 0 → (∀ i, T (u i) ≠ 0) ∧ φ.val (W u) + weighted_degree_sum wt τ ≤ ∑ i, φ.weighted_tensor_size (T (u i)) wt := by
  classical
  refine ⟨fun u z => if ∀ v, lie_102 (fun a => a) (z v) = τ v then family_comparison_of_pointwise (fun i => T (u i)) z else 0,
    funext fun z => ?_, fun u hu => ?_⟩
  · rw [Finset.sum_apply]
    split_ifs with hz
    · simp only [weighted_sum_on_count_fibre_eq _ _ hz, exists_uniform_valuation_bound_of_is_algebraic, family_comparison_of_pointwise, Finset.sum_apply, Fintype.prod_sum]
    · simp [weighted_sum_eq_zero_of_count_ne _ _ hz]
  · have hT (i : Fin n) : T (u i) ≠ 0 := fun h => hu <| funext fun z => by
      simp [family_comparison_of_pointwise, prod_eq_zero (f := fun i => T (u i) fun v => z v i) (mem_univ i) (congrFun h _)]
    refine ⟨hT, le_trans ?_ (φ.weighted_tensor_size_pi_le T wt u hT)⟩
    rw [← one_mul (φ.weighted_tensor_size _ _), ← Nat.cast_one (R := ℝ)]
    exact φ.weight_bound_of_support (fun _ a _ => a) (fun v a => lie_102 (fun a => a) a = τ v)
      (fun x hx => by simp [exists_uniform_valuation_bound_of_is_algebraic, hx]) (fun x hx => ite_eq_right hx)
      (fun x hx => by simp [weighted_count_eq_sum wt hx]) hu

theorem weighted_tensor_size_sum_le_log_card {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {s : ℝ}
    (h : ∀ m, T m ≠ 0 → φ.weighted_tensor_size (T m) wt ≤ s) (hs : ∑ m, T m ≠ 0) :
    φ.weighted_tensor_size (∑ m, T m) wt ≤ s + φ.G * Real.log (Fintype.card M) := by
  classical
  refine φ.weighted_slope_le_of_fiber_bounds hs fun n τ hp => ?_
  obtain ⟨W, hW, hle⟩ := φ.exists_fiber_sum_expansion T wt n τ
  rw [hW] at hp ⊢
  have := φ.sum_le W (s := n * s - weighted_degree_sum wt τ) (fun u hu => ?_) hp
  · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
    linarith
  · have h1 : ∑ i, φ.weighted_tensor_size (T (u i)) wt ≤ ∑ _i : Fin n, s := sum_le_sum fun i _ => h _ ((hle u hu).1 i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith [(hle u hu).2]

private theorem valuation_sum_class_bound {U K : Type} [Fintype U] [Fintype K] (W : U → (∀ v, X v) → ℚ) (cl : U → K)
    {s : U → ℝ} {w G : ℝ} (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∀ u u', cl u = cl u' → s u = s u')
    (h : ∀ u, W u ≠ 0 → φ.val (W u) + w ≤ s u) (hW : ∑ u, W u ≠ 0) :
    φ.val (∑ u, W u) + w ≤ G * Real.log (∑ u, Real.exp (s u / G)) + φ.G * Real.log (Fintype.card K) := by
  classical
  rw [← Fintype.sum_fiberwise cl W] at hW ⊢
  have := φ.sum_le (fun k => ∑ u : {u // cl u = k}, W u) (s := G * Real.log (∑ u, Real.exp (s u / G)) - w)
    (fun k hk => ?_) hW
  · linarith
  obtain ⟨u₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero hk
  have hcard : (1 : ℝ) ≤ Fintype.card {u // cl u = k} := by exact_mod_cast Fintype.card_pos_iff.2 ⟨u₀⟩
  have h1 := φ.sum_le (fun u : {u // cl u = k} => W u) (s := s u₀ - w)
    (fun u hu => by linarith [h u hu, hs u u₀ (u.2.trans u₀.2.symm)]) hk
  have h2 : (Fintype.card {u // cl u = k} : ℝ) * Real.exp (s u₀ / G) ≤ ∑ u, Real.exp (s u / G) := by
    rw [← Fintype.sum_fiberwise cl fun u => Real.exp (s u / G)]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => by positivity) (mem_univ k))
    rw [sum_congr rfl fun u _ => by rw [hs u u₀ (u.2.trans u₀.2.symm)], sum_const, nsmul_eq_mul, card_univ]
  have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h2) h0.le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, mul_add, mul_div_cancel₀ _ h0.ne'] at h3
  linarith [mul_le_mul_of_nonneg_right hG (Real.log_nonneg hcard)]

private theorem weighted_tensor_size_sum_le_log_sum_exp {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ}
    (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    φ.weighted_tensor_size (∑ m, T m) wt ≤ G * Real.log (∑ m, Real.exp (φ.weighted_tensor_size (T m) wt / G)) := by
  classical
  refine weighted_rational_sum_bound.weighted_slope_le_of_fiber_bounds (C := φ.G * Fintype.card M) (fun n τ hp => ?_) hs
  obtain ⟨W, hW, hle⟩ := φ.exists_fiber_sum_expansion T wt n τ
  rw [hW] at hp ⊢
  have h1 := φ.valuation_sum_class_bound W (K := M → Fin (n + 1)) (fun u m => ⟨lie_102 (fun a => a) u m, label_count_lt_successor ..⟩) hG h0
    (fun u u' h => ?_) (fun u hu => (hle u hu).2) hp
  · have h2 : ∑ u : Fin n → M, Real.exp ((∑ i, φ.weighted_tensor_size (T (u i)) wt) / G) =
        (∑ m, Real.exp (φ.weighted_tensor_size (T m) wt / G)) ^ n := by
      simp only [sum_div, Real.exp_sum, Fintype.sum_pow]
    simp only [h2, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_add,
      Nat.cast_one] at h1
    linarith
  · have hc : lie_102 (fun a => a) u = lie_102 (fun a => a) u' := funext fun m => congrArg Fin.val (congrFun h m)
    rw [sum_eq_sum_mul_multiplicity_1 (fun a => a) u fun m => φ.weighted_tensor_size (T m) wt,
      sum_eq_sum_mul_multiplicity_1 (fun a => a) u' fun m => φ.weighted_tensor_size (T m) wt, hc]

theorem exp_weighted_tensor_size_sum_le {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ} (hG : φ.G ≤ G)
    (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    Real.exp (φ.weighted_tensor_size (∑ m, T m) wt / G) ≤
      open Classical in ∑ m with T m ≠ 0, Real.exp (φ.weighted_tensor_size (T m) wt / G) := by
  classical
  have hmem (m : M) : m ∈ univ.filter (T · ≠ 0) ↔ T m ≠ 0 := by simp
  have hT : ∑ m, T m = ∑ m : {m // T m ≠ 0}, T m := by rw [← sum_subtype _ hmem, sum_filter_ne_zero]
  have h1 := φ.weighted_tensor_size_sum_le_log_sum_exp (fun m : {m // T m ≠ 0} => T m) wt hG h0 (hT ▸ hs)
  obtain ⟨m₀, -, hm₀⟩ := exists_ne_zero_of_sum_ne_zero hs
  rw [← hT, ← sum_subtype _ hmem fun m => Real.exp (φ.weighted_tensor_size (T m) wt / G), ← div_le_iff₀' h0] at h1
  exact (Real.le_log_iff_exp_le (sum_pos (fun _ _ => Real.exp_pos _) ⟨m₀, (hmem m₀).2 hm₀⟩)).1 h1

theorem exists_nonzero_weighted_fiber (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (n : ℕ) :
    ∃ τ, weighted_sum_on_count_fibre c T n τ ≠ 0 ∧ n * (φ.weighted_tensor_size T fun v a => β v (c v a)) ≤ φ.val (weighted_sum_on_count_fibre c T n τ) + weighted_degree_sum β τ +
      φ.G * ((∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1)) := by
  classical
  have hs : ∑ τ : ∀ v, Λ v → Fin (n + 1), weighted_sum_on_count_fibre c T n (fun v l => τ v l) ≠ 0 := fibre_entropy_identity c T n ▸ siegel_pow_ne_zero h0 n
  obtain ⟨τ₀, -, h_loc_6163⟩ := exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨τ, hτ, hmax⟩ := exists_max_image
    (univ.filter fun τ : ∀ v, Λ v → Fin (n + 1) => weighted_sum_on_count_fibre c T n (fun v l => τ v l) ≠ 0)
    (fun τ => φ.val (weighted_sum_on_count_fibre c T n fun v l => τ v l) + weighted_degree_sum β fun v l => τ v l) ⟨τ₀, by simpa using h_loc_6163⟩
  refine ⟨_, (mem_filter.1 hτ).2, ?_⟩
  rw [← φ.weighted_tensor_size_pow h0, ← log_card_function_family, ← fibre_entropy_identity c T n]
  refine φ.weighted_tensor_size_sum_le_log_card _ _ (fun σ hσ => le_trans ?_ (hmax σ (by simpa using hσ))) hs
  rw [← φ.tensor_size_zero hσ]
  exact φ.weighted_tensor_size_le_add hσ fun z hz => by simp [weighted_count_eq_sum β (counts_eq_of_weighted_sum_ne_zero hz)]

end BoundedTensorFunctional
end Ari_102.FiniteConfigurations
