module

public import P.FinsetSumCharacterCongr_M94857

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {P : Set X} {x y z u u' : X}
  {φ ψ : X → ℝ}

omit [Had_100 X] in
theorem eq_of_bilinear_eq (hx : x ∈ P) (hy : y ∈ P) (h : ∀ z ∈ P, matrix_family_bilinear_form z x = matrix_family_bilinear_form z y) : x = y := by
  refine dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp ?_)
  linarith [h x hx, h y hy, dist_sq_eq_symm_integral x y, pairing_self_eq_norm_sq x, pairing_self_eq_norm_sq y, matrix_family_pairing_comm x y]

private theorem fold_box_add_rel {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {u : σ → X} {c : σ → A} :
    ∀ l : List σ, (∀ i ∈ l, r (u i) (c i)) → r ((l.map u).foldr (· ⊞₂ ·) 0) (l.map c).sum
  | [], _ => zero
  | a :: l, h => add _ _ _ _ (h a (by simp)) (fold_box_add_rel zero add l fun i hi => h i (by simp [hi]))

theorem relation_finset_sum {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {s : Finset σ} {u : σ → X} {c : σ → A}
    (h : ∀ i ∈ s, r (u i) (c i)) : r (prime_power_fiber_scaling_finset_sum s u) (∑ i ∈ s, c i) := by
  simpa only [prime_power_fiber_scaling_finset_sum, Finset.sum_map_toList] using
    fold_box_add_rel zero add s.toList fun i hi => h i (Finset.mem_toList.mp hi)

theorem map_average_bounds {Y : Type} [MetricSpace Y] [MetricCone Y] [Had_100 Y] {K : Set X} (hK : NonemptyClosedConvexSet K)
    {f : X → Y}
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) = dist x y) {u : ℕ → X} (hu : ∀ i, u i ∈ K) (N : ℕ) :
    f (disjoint_average_norm_dist_bounds u N) = disjoint_average_norm_dist_bounds (fun i => f (u i)) N := by
  have : Had_100 K := hK.hadamard_space_projective_chain
  have : Nonempty K := ⟨⟨u 0, hu 0⟩⟩
  have : Nonempty Y := ⟨f (u 0)⟩
  have h0 : ∀ i ∈ Finset.range (N + 1), 0 ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have h1 : ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  have wed_100 := map_weighted_barycenter _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 isometry_subtype_coe
  have hi : Isometry fun p : K => f p := Isometry.of_dist_eq fun p q => hf p p.2 q q.2
  exact (congrArg f wed_100.symm).trans (map_weighted_barycenter _ _ _ h0 h1 hi)

structure PrimePowerFiberScaling (P : Set X) (x : X) (φ : X → ℝ) : Prop where
  mem : x ∈ P
  independent_sum_matrix_estimate : ∀ z ∈ P, matrix_family_bilinear_form z x = φ z
  adj_100 : ∃ x' ∈ P, ∀ z ∈ P, matrix_family_bilinear_form z x' = -φ z

namespace PrimePowerFiberScaling
theorem exists_complement_of_equivariant (h : PrimePowerFiberScaling P x φ) : ∃ x', x ⊞₂ x' = 0 ∧ ∀ z ∈ P, MetricCone.HomogeneousEliminationData x x' z := by
  obtain ⟨x', hx', e'⟩ := h.adj_100
  have h1 := h.independent_sum_matrix_estimate x h.mem
  have h2 := e' x h.mem
  refine ⟨x', sum_eq_zero_of_pairing_le_neg_sq ((pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).mp ?_)
    (by linarith [pairing_self_eq_norm_sq x]), fun z hz => ?_⟩
  · linarith [pairing_self_eq_norm_sq x, pairing_self_eq_norm_sq x', h.independent_sum_matrix_estimate x' hx', e' x' hx', matrix_family_pairing_comm x x']
  simp [MetricCone.HomogeneousEliminationData, h.independent_sum_matrix_estimate z hz, e' z hz]

omit [Had_100 X] in
theorem prime_power_scaling_bilinear {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, MetricCone.HomogeneousEliminationData n n' z) :
    PrimePowerFiberScaling P n fun z => matrix_family_bilinear_form z n :=
  ⟨hn, fun _ _ => rfl, n', hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz)⟩

omit [Had_100 X] in
theorem prime_power_scaling_neg_bilinear {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, MetricCone.HomogeneousEliminationData n n' z) :
    PrimePowerFiberScaling P n' fun z => -matrix_family_bilinear_form z n :=
  ⟨hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz), n, hn, fun _ _ => (neg_neg _).symm⟩

omit [Had_100 X] in
theorem congr (h : PrimePowerFiberScaling P x φ) (e : ∀ z ∈ P, φ z = ψ z) : PrimePowerFiberScaling P x ψ :=
  let ⟨x', hx', e'⟩ := h.adj_100
  ⟨h.mem, fun z hz => (h.independent_sum_matrix_estimate z hz).trans (e z hz), x', hx', fun z hz => by
    rw [e' z hz, e z hz]⟩

omit [Had_100 X] in
theorem plane_interpolation_bound (h : PrimePowerFiberScaling P x φ) (h' : PrimePowerFiberScaling P y ψ) (e : ∀ z ∈ P, φ z = ψ z) : x = y :=
  eq_of_bilinear_eq h.mem h'.mem fun z hz => by rw [h.independent_sum_matrix_estimate z hz, h'.independent_sum_matrix_estimate z hz, e z hz]

theorem pairing_box_add_of_opposite (h : PrimePowerFiberScaling P x φ) (hu : u ∈ P) (hz : z ∈ P) :
    matrix_family_bilinear_form z (u ⊞₂ x) = matrix_family_bilinear_form z u + matrix_family_bilinear_form z x :=
  let ⟨_, ho, hp⟩ := h.exists_complement_of_equivariant
  (hp u hu).pairing_box_add_of_opposite ho (hp z hz)

theorem indep_pair_reassoc (h : PrimePowerFiberScaling P x φ) (hu : u ∈ P) (hu' : u' ∈ P) : u ⊞₂ u' ⊞₂ x = u ⊞₂ (u' ⊞₂ x) :=
  let ⟨_, ho, hp⟩ := h.exists_complement_of_equivariant
  (hp u hu).indep_pair_reassoc ho (hp u' hu')

theorem average_translate (h : PrimePowerFiberScaling P x φ) {v : ℕ → X} (wed_100 : ∀ i, v i ∈ P) (N : ℕ) :
    disjoint_average_norm_dist_bounds v N ⊞₂ x = disjoint_average_norm_dist_bounds (fun i => v i ⊞₂ x) N :=
  let ⟨_, ho, hp⟩ := h.exists_complement_of_equivariant
  map_average_bounds (nonempty_closed_convex_elimination_locus ho) (f := (· ⊞₂ x)) (fun _ ha _ hb => HomogeneousEliminationData.dist_translate_scaled_sum ho ha hb)
    (fun i => hp _ (wed_100 i)) N

variable (hP : BoxCone P)
include hP
theorem exists_bounded_local_ideal_expansion : PrimePowerFiberScaling P 0 fun _ => 0 :=
  ⟨hP.zero, fun z _ => bilinear_form_zero_right z, 0, hP.zero, fun z _ => by simp⟩

theorem smul (h : PrimePowerFiberScaling P x φ) (c : ℝ≥0) : PrimePowerFiberScaling P (c • x) fun z => c * φ z :=
  let ⟨x', hx', e'⟩ := h.adj_100
  ⟨hP.smul c x h.mem, fun z hz => by rw [matrix_family_bilinear_form_smul_right, h.independent_sum_matrix_estimate z hz], c • x',
    hP.smul c x' hx', fun z hz => by rw [matrix_family_bilinear_form_smul_right, e' z hz, mul_neg]⟩

theorem box (h : PrimePowerFiberScaling P x φ) (h' : PrimePowerFiberScaling P y ψ) : PrimePowerFiberScaling P (x ⊞₂ y) fun z => φ z + ψ z := by
  obtain ⟨x', hx', e⟩ := h.adj_100
  obtain ⟨y', hy', e'⟩ := h'.adj_100
  have g' : PrimePowerFiberScaling P y' fun z => -ψ z :=
    ⟨hy', e', y, h'.mem, fun z hz => by rw [h'.independent_sum_matrix_estimate z hz, neg_neg]⟩
  refine ⟨hP.box x h.mem y h'.mem, fun z hz => ?_, x' ⊞₂ y', hP.box x' hx' y' hy', fun z hz => ?_⟩
  · rw [h'.pairing_box_add_of_opposite h.mem hz, h.independent_sum_matrix_estimate z hz, h'.independent_sum_matrix_estimate z hz]
  · rw [g'.pairing_box_add_of_opposite hx' hz, e z hz, e' z hz, neg_add]

theorem prime_power_fiber_scaling_finset_sum {σ : Type} {s : Finset σ} {v : σ → X} {χ : σ → X → ℝ}
    (h : ∀ i ∈ s, PrimePowerFiberScaling P (v i) (χ i)) : PrimePowerFiberScaling P (prime_power_fiber_scaling_finset_sum s v) fun z => ∑ i ∈ s, χ i z :=
  (relation_finset_sum (r := fun x (φ : X → ℝ) => PrimePowerFiberScaling P x φ) (PrimePowerFiberScaling.exists_bounded_local_ideal_expansion hP)
    (fun _ _ _ _ a b => PrimePowerFiberScaling.box hP a b) h).congr fun z _ => Finset.sum_apply z s χ

theorem norm_kronecker_eq_mul {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, MetricCone.HomogeneousEliminationData n n' z) (α : ℝ) :
    PrimePowerFiberScaling P (norm_kronecker_eq_mul n n' α) fun z => α * matrix_family_bilinear_form z n := by
  refine (PrimePowerFiberScaling.box hP (PrimePowerFiberScaling.smul hP (prime_power_scaling_bilinear hn hn' h) α.toNNReal)
    (PrimePowerFiberScaling.smul hP (prime_power_scaling_neg_bilinear hn hn' h) (-α).toNNReal)).congr fun z _ => ?_
  simp only [Real.coe_toNNReal']
  linear_combination matrix_family_bilinear_form z n * max_zero_sub_max_neg_zero_eq_self α

theorem cone_sum_compatibility (h : PrimePowerFiberScaling P x φ) (h' : PrimePowerFiberScaling P y ψ) (hu : u ∈ P) (hu' : u' ∈ P) :
    (u ⊞₂ x) ⊞₂ (u' ⊞₂ y) = (u ⊞₂ u') ⊞₂ (x ⊞₂ y) := by
  rw [← h'.indep_pair_reassoc (hP.box u hu x h.mem) hu', binary_sum_comm (u ⊞₂ x) u', ← h.indep_pair_reassoc hu' hu, binary_sum_comm u' u,
    h'.indep_pair_reassoc (hP.box u hu u' hu') h.mem]
end PrimePowerFiberScaling

end Ari_102.PrimeLocalAnalysis
