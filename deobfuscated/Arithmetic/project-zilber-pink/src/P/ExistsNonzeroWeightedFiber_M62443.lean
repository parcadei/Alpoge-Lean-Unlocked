module

public import P.WeightedSumOnCountFibre_M27089
import P.WeightedSumOnCountFibre_M13762

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v,
    Fintype (Y v)]

set_option linter.unusedSectionVars false

section canonical_tensor_functional
variable (F : MonotoneTensorFunctional P) (y : V → P)

theorem integral_kernel_generator_bound {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S :
    Finset V)
    (h0 : T ≠ 0) : F.val (is_term_eval_section (exists_bounded_integer_kernel_generators T (finite_product_integrality (A := M) S)) y) =
      F.val (is_term_eval_section T y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  rw [F.mul _ _ _ h0 (finite_assignment_bound _), F.eval_section_val]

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

theorem weighted_degree_sum_le (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v,
    Λ v → ℕ)
    (h : weighted_sum_on_count_fibre c T n τ ≠ 0) :
    φ.val (weighted_sum_on_count_fibre c T n τ) + weighted_degree_sum β τ ≤ n * φ.weighted_tensor_size T fun v a => β v (c v a) :=
  φ.valuation_add_weight_le_tensor_size (weighted_polynomial_relation_1.weighted_sum_on_count_fibre c β (weighted_polynomial_relation_1.exists_root_reflection_matrix _ _)) h

theorem tensor_size_zero {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) : φ.weighted_tensor_size T 0 = φ.val T := by
  refine le_antisymm (φ.weighted_slope_le_of_fiber_bounds h0 fun n τ hp => by simpa [weighted_degree_sum] using φ.val_weighted_fiber_sum_le hp) ?_
  simpa using φ.weight_bound_of_support (n := 1) (w := 0) (wt := 0) (fun v a _ => a) (fun _ _ => True)
    (fun x _ => by simp [exists_uniform_valuation_bound_of_is_algebraic]) (fun x h => absurd (fun _ => trivial) h) (fun _ _ => by simp) h0

theorem weighted_tensor_size_le_add {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) {wt coordinate_absolute_weight : ∀ v, X v → ℝ} {c : ℝ}
    (h : ∀ x, T x ≠ 0 → ∑ v, wt v (x v) ≤ ∑ v, coordinate_absolute_weight v (x v) + c) : φ.weighted_tensor_size T wt ≤ φ.weighted_tensor_size T coordinate_absolute_weight + c :=
        by
  refine φ.weighted_slope_le_of_fiber_bounds h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have ht := counts_eq_of_weighted_sum_ne_zero hz
  have hT : ∀ i, T (fun v => z v i) ≠ 0 := fun i =>
    prod_ne_zero_iff.1 (nonzero_of_weighted_fibre_sum_ne_zero hz) i (mem_univ _)
  have e1 : weighted_degree_sum wt τ = ∑ v, ∑ i, wt v (z v i) := weighted_count_eq_sum wt ht
  have e2 : weighted_degree_sum coordinate_absolute_weight τ = ∑ v, ∑ i, coordinate_absolute_weight v (z v i) := weighted_count_eq_sum coordinate_absolute_weight ht
  have := φ.weighted_degree_sum_le (fun _ a => a) coordinate_absolute_weight T n τ hp
  have key : ∑ v, ∑ i, wt v (z v i) ≤ ∑ v, ∑ i, coordinate_absolute_weight v (z v i) + n * c :=
    calc _ = ∑ i, ∑ v, wt v (z v i) := sum_comm
      _ ≤ ∑ i : Fin n, (∑ v, coordinate_absolute_weight v (z v i) + c) := sum_le_sum fun i _ => h _ (hT i)
      _ = _ := by rw [sum_add_distrib, sum_comm]; simp
  rw [mul_add]; linarith

private theorem weighted_tensor_size_mono {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {ws : ∀ v, X v → ℝ} {wt : ∀
    v, Y v → ℝ}
    (h : weighted_polynomial_relation_1 S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v)) (h0 : S ≠ 0) : φ.weighted_tensor_size S ws ≤
        φ.weighted_tensor_size T wt := by
  refine φ.weighted_slope_le_of_fiber_bounds h0 fun n τ hp => ?_
  obtain ⟨A, e, hl, hw⟩ := h.exists_uniform_valuation_bound_of_is_algebraic n
  have h' : weighted_polynomial_relation_1 (exists_uniform_valuation_bound_of_is_algebraic n S) (fun z => ∑ v, ∑ i, ws v (z v i)) (exists_uniform_valuation_bound_of_is_algebraic n T) fun z => ∑ v, ∑ i, wt v (z v i)
      :=
    ⟨A, e, hl, fun x z hz hA => (sum_comm.trans_le (hw x z hz hA)).trans_eq sum_comm⟩
  exact φ.valuation_add_weight_le_tensor_size (weighted_polynomial_relation_1.weighted_sum_on_count_fibre (fun _ a => a) ws h') hp

theorem exists_dependent_tuple {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (A : ∀ v, X v → Y v → ℤ)
    (h : ∀ x, S x = map_sum_bilinear_columns (fun v a b => (A v a b : ℚ)) T x) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤
        ∑ v, wt v (z v)) :
    φ.weighted_tensor_size S ws ≤ φ.weighted_tensor_size T wt :=
  φ.weighted_tensor_size_mono (weighted_polynomial_relation_1.tensor_comparison_of_product_expansion A h hw) h0

theorem bilinear_transfer_weight_bound {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e
    : ℕ}
    (h : weighted_integer_polynomial_family_condition A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤
        ∑ v, wt v (z v)) :
    φ.weighted_tensor_size S ws ≤ φ.weighted_tensor_size T wt :=
  φ.weighted_tensor_size_mono ⟨A, e, h, hw⟩ h0

theorem weighted_tensor_size_le_of_pullback {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (h : ∀ x, S x = T
    fun v => f v (x v))
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.weighted_tensor_size S ws ≤ φ.weighted_tensor_size T wt :=
  φ.weighted_tensor_size_mono ((weighted_polynomial_relation_1.exists_root_reflection_matrix T _).exi_108 f (fun _ _ => True) (fun x _ => h x) (fun _ hx => absurd
      (fun _ => trivial) hx)
    fun x _ => sum_le_sum fun v _ => hw v (x v)) h0

theorem weighted_tensor_size_prod_le {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X
    v → ℝ)
    (wt : ∀ v, Y v → ℝ) : φ.weighted_tensor_size (exists_bounded_integer_kernel_generators S T) (fun v a => ws v a.1 + wt v a.2) ≤ φ.weighted_tensor_size S ws + φ.weighted_tensor_size T
        wt := by
  refine φ.weighted_slope_le_of_fiber_bounds (siegel_product_ne_zero hS hT) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := counts_eq_of_weighted_sum_ne_zero hz
  set τ := fun v => lie_102 Prod.fst (z v)
  set τ' := fun v => lie_102 Prod.snd (z v)
  have heq : ∀ x : ∀ v, Fin n → X v × Y v, (∀ v, lie_102 (fun a => a) (x v) = σ v) →
      weighted_sum_on_count_fibre (fun _ a => a) (exists_bounded_integer_kernel_generators S T) n σ x =
        weighted_sum_on_count_fibre (fun _ a => a) S n τ (fun v i => (x v i).1) * weighted_sum_on_count_fibre (fun _ a => a) T n τ' (fun v i => (x
            v i).2) := by
    intro x hx
    have h1 : ∀ v, lie_102 (fun a => a) (fun i => (x v i).1) = τ v := fun v =>
      embedding_bound_congr Prod.fst ((hx v).trans (hσ v).symm)
    have h2 : ∀ v, lie_102 (fun a => a) (fun i => (x v i).2) = τ' v := fun v =>
      embedding_bound_congr Prod.snd ((hx v).trans (hσ v).symm)
    rw [weighted_sum_on_count_fibre_eq _ _ hx, weighted_sum_on_count_fibre_eq _ _ h1, weighted_sum_on_count_fibre_eq _ _ h2]
    simp only [exists_uniform_valuation_bound_of_is_algebraic, exists_bounded_integer_kernel_generators, prod_mul_distrib]
  have hR : tensor_comparison (weighted_sum_on_count_fibre (fun _ a => a) (exists_bounded_integer_kernel_generators S T) n σ)
      (exists_bounded_integer_kernel_generators (weighted_sum_on_count_fibre (fun _ a => a) S n τ) (weighted_sum_on_count_fibre (fun _ a => a) T n τ')) :=
    tensor_comparison_of_local_support (fun v a => (fun i => (a i).1, fun i => (a i).2)) (fun v a => lie_102 (fun a => a) a =
        σ v)
      heq fun x hx => weighted_sum_eq_zero_of_count_ne _ _ hx
  have hS' : weighted_sum_on_count_fibre (fun _ a => a) S n τ ≠ 0 := fun h => hz (by rw [heq z hσ, h]; simp)
  have hT' : weighted_sum_on_count_fibre (fun _ a => a) T n τ' ≠ 0 := fun h => hz (by rw [heq z hσ, h]; simp)
  have t1 : weighted_degree_sum ws τ = ∑ v, ∑ i, ws v (z v i).1 := weighted_count_eq_sum (c := fun _ a => a) (z := fun v i =>
      (z v i).1) ws
    fun v => rfl
  have t2 : weighted_degree_sum wt τ' = ∑ v, ∑ i, wt v (z v i).2 := weighted_count_eq_sum (c := fun _ a => a) (z := fun v i
      => (z v i).2) wt
    fun v => rfl
  have exists_ring_maps_with_nilpotent_images : weighted_degree_sum (fun v a => ws v a.1 + wt v a.2) σ = weighted_degree_sum ws τ + weighted_degree_sum wt τ' := by
    rw [weighted_count_eq_sum _ hσ, t1, t2]; simp [sum_add_distrib]
  rw [exists_ring_maps_with_nilpotent_images, mul_add]
  linarith [φ.mono hR hp, φ.kernel_generators_eq hS' hT', φ.weighted_degree_sum_le (fun _ a => a) ws S n τ hS',
    φ.weighted_degree_sum_le (fun _ a => a) wt T n τ' hT']

private theorem weighted_tensor_size_pi_le {M : Type} (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {n : ℕ} (u :
    Fin n → M)
    (hu : ∀ i, T (u i) ≠ 0) : φ.weighted_tensor_size (family_comparison_of_pointwise fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
      ∑ i, φ.weighted_tensor_size (T (u i)) wt := by
  induction n with
  | zero =>
    have e1 : (family_comparison_of_pointwise fun i : Fin 0 => T (u i)) = exists_uniform_valuation_bound_of_is_algebraic 0 (0 : (∀ v, X v) → ℚ) := by funext z; simp
        [family_comparison_of_pointwise, exists_uniform_valuation_bound_of_is_algebraic]
    have e2 : (fun v (a : Fin 0 → X v) => ∑ i, wt v (a i)) = 0 := by funext v a; simp
    rw [e2, φ.tensor_size_zero (product_form_ne_zero hu), e1, φ.val_zero_power]; simp
  | succ n ih =>
    have h1 : φ.weighted_tensor_size (family_comparison_of_pointwise fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
        φ.weighted_tensor_size (exists_bounded_integer_kernel_generators (T (u 0)) (family_comparison_of_pointwise fun i : Fin n => T (u i.succ))) (fun v a => wt v a.1 + ∑ i, wt v
            (a.2 i)) :=
      φ.weighted_tensor_size_le_of_pullback (fun v a => (a 0, fun i => a i.succ)) (fun x => by simp only [family_comparison_of_pointwise, exists_bounded_integer_kernel_generators,
          Fin.prod_univ_succ])
        (product_form_ne_zero hu) fun v a => (Fin.sum_univ_succ _).le
    have h2 := φ.weighted_tensor_size_prod_le (hu 0) (product_form_ne_zero fun i : Fin n => hu i.succ) wt fun v a => ∑ i, wt v
        (a i)
    have h3 := ih (fun i : Fin n => u i.succ) fun i : Fin n => hu i.succ
    rw [Fin.sum_univ_succ]; linarith

theorem weighted_tensor_size_pow {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) (n : ℕ) :
    φ.weighted_tensor_size (exists_uniform_valuation_bound_of_is_algebraic n T) (fun v a => ∑ i, wt v (a i)) = n * φ.weighted_tensor_size T wt := by
  refine le_antisymm ?_ ?_
  · rw [tensor_power_eq_family_comparison]; exact (φ.weighted_tensor_size_pi_le (fun _ : Unit => T) wt (fun _ => ()) fun _ =>
      h0).trans_eq (by simp)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (fun v (a : Fin 0 → X v) => ∑ i, wt v (a i)) = 0 := by funext v a; simp
    rw [this, φ.tensor_size_zero (siegel_pow_ne_zero h0 0), φ.val_zero_power]; simp
  rw [← le_div_iff₀' (by exact_mod_cast hn : (0 : ℝ) < n)]
  refine φ.weighted_slope_le_of_fiber_bounds h0 fun m τ hp => ?_
  have := φ.weight_bound_of_support (n := m) (T := exists_uniform_valuation_bound_of_is_algebraic n T) (wt := fun v a => ∑ i, wt v (a i)) (w := n *
      weighted_degree_sum wt τ)
    (R := exists_uniform_valuation_bound_of_is_algebraic n (weighted_sum_on_count_fibre (fun _ a => a) T m τ)) (fun v a j i => a i j) (fun v a => ∀ i, lie_102 (fun x => x)
        (a i) = τ v)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (siegel_pow_ne_zero hp n)
  · rw [φ.pow n hp] at this
    rw [mul_div_assoc', le_div_iff₀ (by exact_mod_cast hn)]; linarith
  · simp only [exists_uniform_valuation_bound_of_is_algebraic, weighted_sum_on_count_fibre_eq _ _ (fun v => hx v _)]; exact prod_comm
  · push Not at hx; obtain ⟨v, i, hi⟩ := hx
    exact prod_eq_zero (mem_univ i) (weighted_sum_eq_zero_of_count_ne _ _ fun h => hi (h v))
  · have e : ∀ i, weighted_degree_sum wt τ = ∑ v, ∑ j, wt v (x v i j) := fun i =>
      weighted_count_eq_sum (c := fun _ a => a) (z := fun v => x v i) wt fun v => hx v i
    refine le_of_eq ?_
    calc (n : ℝ) * weighted_degree_sum wt τ = ∑ i : Fin n, ∑ v, ∑ j, wt v (x v i j) := by simp [← e]
      _ = _ := sum_comm.trans (sum_congr rfl fun v _ => sum_comm)

theorem weighted_tensor_size_comparison (ψ : BoundedTensorFunctional V) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    (h : ∀ n τ, weighted_sum_on_count_fibre (fun _ a => a) T n τ ≠ 0 →
      φ.val (weighted_sum_on_count_fibre (fun _ a => a) T n τ) ≤ ψ.val (weighted_sum_on_count_fibre (fun _ a => a) T n τ)) :
    φ.weighted_tensor_size T wt ≤ ψ.weighted_tensor_size T wt :=
  φ.weighted_slope_le_of_fiber_bounds h0 fun n τ hp => by linarith [h n τ hp, ψ.weighted_degree_sum_le (fun _ a => a) wt T n τ hp]

private theorem exists_fiber_sum_expansion {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n
    : ℕ)
    (τ : ∀ v, X v → ℕ) : ∃ W : (Fin n → M) → (∀ v, Fin n → X v) → ℚ,
      weighted_sum_on_count_fibre (fun _ a => a) (∑ m, T m) n τ = ∑ u, W u ∧
      ∀ u, W u ≠ 0 → (∀ i, T (u i) ≠ 0) ∧ φ.val (W u) + weighted_degree_sum wt τ ≤ ∑ i, φ.weighted_tensor_size (T (u i)) wt := by
  classical
  refine ⟨fun u z => if ∀ v, lie_102 (fun a => a) (z v) = τ v then family_comparison_of_pointwise (fun i => T (u i)) z else 0, ?_,
      fun u hu => ?_⟩
  · funext z
    by_cases hz : ∀ v, lie_102 (fun a => a) (z v) = τ v
    · simp [weighted_sum_on_count_fibre_eq _ _ hz, Finset.sum_apply, hz, exists_uniform_valuation_bound_of_is_algebraic, family_comparison_of_pointwise, Fintype.prod_sum]
    · simp only [weighted_sum_eq_zero_of_count_ne _ _ hz, Finset.sum_apply, hz, ↓reduceIte, sum_const_zero]
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hu
  have hz' : ∀ v, lie_102 (fun a => a) (z v) = τ v := by by_contra h; exact hz (by simp only [h,
      ↓reduceIte, Pi.zero_apply])
  have hT : ∀ i, T (u i) ≠ 0 := fun i h => hz (by
    simp only [hz', implies_true, ↓reduceIte, family_comparison_of_pointwise]; exact prod_eq_zero (mem_univ i) (congrFun h _))
  refine ⟨hT, le_trans ?_ (φ.weighted_tensor_size_pi_le T wt u hT)⟩
  simpa using φ.weight_bound_of_support (n := 1) (T := family_comparison_of_pointwise fun i => T (u i)) (wt := fun v a => ∑ i, wt v
      (a i))
    (fun v a _ => a) (fun v a => lie_102 (fun a => a) a = τ v) (fun x hx => by simp [exists_uniform_valuation_bound_of_is_algebraic, hx])
    (fun x hx => by simp only [hx, ↓reduceIte]) (fun x hx => by rw [weighted_count_eq_sum wt hx]; simp) hu

theorem weighted_tensor_size_sum_le_log_card {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {s : ℝ}
    (h : ∀ m, T m ≠ 0 → φ.weighted_tensor_size (T m) wt ≤ s) (hs : ∑ m, T m ≠ 0) :
    φ.weighted_tensor_size (∑ m, T m) wt ≤ s + φ.G * Real.log (Fintype.card M) := by
  refine φ.weighted_slope_le_of_fiber_bounds hs fun n τ hp => ?_
  obtain ⟨W, hW, hb⟩ := φ.exists_fiber_sum_expansion T wt n τ
  rw [hW] at hp ⊢
  have := φ.sum_le W (s := n * s - weighted_degree_sum wt τ) (fun u hu => by
    obtain ⟨hT, hle⟩ := hb u hu
    have : ∑ i, φ.weighted_tensor_size (T (u i)) wt ≤ ∑ _i : Fin n, s := sum_le_sum fun i _ => h _ (hT i)
    simp at this; linarith) hp
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
  nlinarith

private theorem valuation_sum_class_bound {U K : Type} [Fintype U] [Fintype K] (W : U → (∀ v, X v) → ℚ) (cl : U
    → K)
    {s : U → ℝ} {w G : ℝ} (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∀ u u', cl u = cl u' → s u = s u')
    (h : ∀ u, W u ≠ 0 → φ.val (W u) + w ≤ s u) (hW : ∑ u, W u ≠ 0) :
    φ.val (∑ u, W u) + w ≤ G * Real.log (∑ u, Real.exp (s u / G)) + φ.G * Real.log (Fintype.card K)
        := by
  classical
  rw [← Fintype.sum_fiberwise cl W] at hW ⊢
  have := φ.sum_le (fun k => ∑ u : {u // cl u = k}, W u) (s := G * Real.log (∑ u, Real.exp (s u /
      G)) - w)
    (fun k hk => ?_) hW
  · linarith
  obtain ⟨⟨u₀, h_mem_1062⟩, -, h_ne_zero_699⟩ := exists_ne_zero_of_sum_ne_zero hk
  have combine_arithmetic_bounds := φ.sum_le (fun u : {u // cl u = k} => W u) (s := s u₀ - w) (fun u hu => by
    have := h u hu; rw [hs u u₀ (u.2.trans h_mem_1062.symm)] at this; linarith) hk
  have hc : (1 : ℝ) ≤ Fintype.card {u // cl u = k} := Nat.one_le_cast.2 (Fintype.card_pos_iff.2
      ⟨⟨u₀, h_mem_1062⟩⟩)
  have e1 : (Fintype.card {u // cl u = k} : ℝ) * Real.exp (s u₀ / G) ≤ ∑ u, Real.exp (s u / G) :=
    calc _ = ∑ u ∈ univ.filter (cl · = k), Real.exp (s u / G) := by
          rw [Fintype.card_subtype, ← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun u hu => by rw [hs u u₀ ((mem_filter.1 hu).2.trans h_mem_1062.symm)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
  have e2 := Real.log_le_log (by positivity) e1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at e2
  have spe_100 := mul_le_mul_of_nonneg_left e2 h0.le
  rw [mul_add, mul_div_cancel₀ _ h0.ne'] at spe_100
  have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_right hG (Real.log_nonneg hc)
  linarith

private theorem weighted_tensor_size_sum_le_log_sum_exp {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ)
    {G : ℝ}
    (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    φ.weighted_tensor_size (∑ m, T m) wt ≤ G * Real.log (∑ m, Real.exp (φ.weighted_tensor_size (T m) wt / G)) := by
  classical
  refine weighted_rational_sum_bound.weighted_slope_le_of_fiber_bounds (C := G * Fintype.card M) (fun n τ hp => ?_) hs
  obtain ⟨W, hW, hb⟩ := φ.exists_fiber_sum_expansion T wt n τ
  rw [hW] at hp ⊢
  have := φ.valuation_sum_class_bound W (fun u m => (⟨lie_102 (fun a => a) u m, label_count_lt_successor _ _ _⟩ : Fin (n + 1))) hG h0
    (s := fun u => ∑ i, φ.weighted_tensor_size (T (u i)) wt) (w := weighted_degree_sum wt τ) (fun u u' he => ?_) (fun u hu => (hb
        u hu).2) hp
  · have e : ∑ u : Fin n → M, Real.exp ((∑ i, φ.weighted_tensor_size (T (u i)) wt) / G) =
        (∑ m, Real.exp (φ.weighted_tensor_size (T m) wt / G)) ^ n := by
      rw [Fintype.sum_pow]; simp [sum_div, Real.exp_sum]
    rw [e, Real.log_pow, Fintype.card_fun, Fintype.card_fin] at this
    push_cast at this
    rw [Real.log_pow] at this
    have := mul_le_mul_of_nonneg_right hG
      (mul_nonneg (Nat.cast_nonneg (Fintype.card M)) (Real.log_nonneg (le_add_of_nonneg_left
          n.cast_nonneg)))
    linarith
  · have hc : lie_102 (fun a => a) u = lie_102 (fun a => a) u' := funext fun m => congrArg Fin.val (congrFun
      he m)
    exact (sum_eq_sum_mul_multiplicity_1 (fun a => a) u fun m => φ.weighted_tensor_size (T m) wt).trans
      (by rw [hc]; exact (sum_eq_sum_mul_multiplicity_1 (fun a => a) u' fun m => φ.weighted_tensor_size (T m) wt).symm)

theorem exp_weighted_tensor_size_sum_le {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ} (hG
    : φ.G ≤ G)
    (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    Real.exp (φ.weighted_tensor_size (∑ m, T m) wt / G) ≤
      open Classical in ∑ m with T m ≠ 0, Real.exp (φ.weighted_tensor_size (T m) wt / G) := by
  classical
  have e : ∑ m, T m = ∑ m : {m // T m ≠ 0}, T m :=
    (sum_filter_ne_zero _).symm.trans (sum_subtype _ (p := fun m => T m ≠ 0) (fun _ => by simp) _)
  have := φ.weighted_tensor_size_sum_le_log_sum_exp (fun m : {m // T m ≠ 0} => T m) wt hG h0 (e ▸ hs)
  rw [← e] at this
  obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero hs
  have hpos : 0 < ∑ m : {m // T m ≠ 0}, Real.exp (φ.weighted_tensor_size (T m) wt / G) :=
    sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨m, hm⟩, mem_univ _⟩
  calc _ ≤ ∑ m : {m // T m ≠ 0}, Real.exp (φ.weighted_tensor_size (T m) wt / G) := by
        rw [← Real.le_log_iff_exp_le hpos, div_le_iff₀' h0]; exact this
    _ = _ := by convert (sum_subtype (univ.filter fun m => T m ≠ 0) (p := fun m => T m ≠ 0) (fun _
        => by simp) _).symm; rfl

theorem exists_nonzero_weighted_fiber (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (n : ℕ)
    :
    ∃ τ, weighted_sum_on_count_fibre c T n τ ≠ 0 ∧ n * (φ.weighted_tensor_size T fun v a => β v (c v a)) ≤ φ.val (weighted_sum_on_count_fibre c T n τ) + weighted_degree_sum β
        τ +
      φ.G * ((∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1)) := by
  classical
  have hs : ∑ τ : ∀ v, Λ v → Fin (n + 1), weighted_sum_on_count_fibre c T n (fun v l => τ v l) ≠ 0 := by
    rw [fibre_entropy_identity]; exact siegel_pow_ne_zero h0 n
  obtain ⟨τ, hτ, hmax⟩ := exists_max_image (univ.filter fun τ : ∀ v, Λ v → Fin (n + 1) =>
    weighted_sum_on_count_fibre c T n (fun v l => τ v l) ≠ 0) (fun τ => φ.val (weighted_sum_on_count_fibre c T n (fun v l => τ v l)) + weighted_degree_sum β
        (fun v l => τ v l))
    (by obtain ⟨τ, -, h⟩ := exists_ne_zero_of_sum_ne_zero hs; exact ⟨τ, by simpa⟩)
  refine ⟨fun v l => τ v l, (mem_filter.1 hτ).2, ?_⟩
  have hB := φ.weighted_tensor_size_sum_le_log_card (s := φ.val (weighted_sum_on_count_fibre c T n fun v l => τ v l) + weighted_degree_sum β fun v l => τ v l) _
    (fun v a => ∑ i, β v (c v (a i))) (fun τ' hτ' => ?_) hs
  · rw [fibre_entropy_identity, log_card_function_family, φ.weighted_tensor_size_pow h0 (fun v a => β v (c v a))] at hB
    linarith
  refine (φ.weighted_tensor_size_le_add hτ' (coordinate_absolute_weight := 0) (c := weighted_degree_sum β fun v l => τ' v l) fun x hx => ?_).trans
      ?_
  · simp [weighted_count_eq_sum β (counts_eq_of_weighted_sum_ne_zero hx)]
  · rw [φ.tensor_size_zero hτ']; exact hmax τ' (mem_filter.2 ⟨mem_univ _, hτ'⟩)

end BoundedTensorFunctional
end Ari_102.FiniteConfigurations
