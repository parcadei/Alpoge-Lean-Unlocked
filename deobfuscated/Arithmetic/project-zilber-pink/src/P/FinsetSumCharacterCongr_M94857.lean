module

public import P.DisjointAverageNormDistBounds_M28661

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} {s : Finset σ} {u v : σ → X}

private theorem smul_foldr_add (c : ℝ≥0) (l : List X) :
    c • l.foldr (· ⊞₂ ·) 0 = (l.map (c • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp [MetricCone.smul_metric_cone_box, ih]

@[simp] theorem sum_character_empty (u : σ → X) : prime_power_fiber_scaling_finset_sum ∅ u = 0 := by simp [prime_power_fiber_scaling_finset_sum]
@[simp] theorem finset_sum_character_singleton (a : σ) (u : σ → X) : prime_power_fiber_scaling_finset_sum {a} u = u a := by simp [prime_power_fiber_scaling_finset_sum]
theorem finset_sum_character_congr_1 (h : ∀ i ∈ s, u i = v i) : prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s v := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem smul_finset_sum_character (c : ℝ≥0) (s : Finset σ) (u : σ → X) :
    c • prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s fun i => c • u i := by
  simp only [prime_power_fiber_scaling_finset_sum, smul_foldr_add, List.map_map]
  rfl
theorem finset_sum_character_eq_zero (h : ∀ i ∈ s, u i = 0) : prime_power_fiber_scaling_finset_sum s u = 0 := by
  rw [finset_sum_character_congr_1 (v := fun i => (0 : ℝ≥0) • u i) fun i hi => by simp [h i hi], ← smul_finset_sum_character,
    MetricCone.nnreal_zero_smul]

end Ari_102.PrimeLocalAnalysis

namespace Ari_102.MetricCone.AdditivePairingCone
open PrimeLocalAnalysis
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} {s : Finset σ} {u v : σ → X}
  {𝒦 : Set X} (h : AdditivePairingCone 𝒦)
include h

theorem box_cone_generated : BoxCone 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem finset_sum_mem_cone (hu : ∀ i ∈ s, u i ∈ 𝒦) : prime_power_fiber_scaling_finset_sum s u ∈ 𝒦 := h.box_cone_generated.prime_power_fiber_scaling_finset_sum hu
theorem add_102 {h_arg_13369 : Set X} (h' : BoxCone h_arg_13369) (sub : h_arg_13369 ⊆ 𝒦) : AdditivePairingCone h_arg_13369 :=
  ⟨h'.zero, h'.smul, h'.box, fun x hx y hy z hz => h.add x (sub hx) y (sub hy) z (sub hz)⟩
theorem ext {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (e : ∀ z ∈ 𝒦, matrix_family_bilinear_form z x = matrix_family_bilinear_form z y) : x = y := by
  have hxy : dist x y ^ 2 = 0 := by
    linarith [e x hx, e y hy, dist_sq_eq_symm_integral x y, pairing_self_eq_norm_sq x, pairing_self_eq_norm_sq y, matrix_family_pairing_comm y x]
  simpa using hxy
theorem sum_bilinear_form_le {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    matrix_family_bilinear_form z (prime_power_fiber_scaling_finset_sum s u) = ∑ i ∈ s, matrix_family_bilinear_form z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [uniformized_polar_family_bound h ha hu, h.add _ (hu a (Finset.mem_insert_self a s)) _ (h.finset_sum_mem_cone hs) z hz,
      ih hs, Finset.sum_insert ha]
theorem pair_finset_sum (hu : ∀ i ∈ s, u i ∈ 𝒦) (wed_100 : ∀ i ∈ s, v i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum s (fun i => u i ⊞₂ v i) = prime_power_fiber_scaling_finset_sum s u ⊞₂ prime_power_fiber_scaling_finset_sum s v := by
  have hw : ∀ i ∈ s, u i ⊞₂ v i ∈ 𝒦 := fun i hi => h.box _ (hu i hi) _ (wed_100 i hi)
  refine h.ext (h.finset_sum_mem_cone hw) (h.box _ (h.finset_sum_mem_cone hu) _ (h.finset_sum_mem_cone wed_100)) fun z hz => ?_
  rw [h.sum_bilinear_form_le hz hw, h.add _ (h.finset_sum_mem_cone hu) _ (h.finset_sum_mem_cone wed_100) z hz, h.sum_bilinear_form_le hz hu,
    h.sum_bilinear_form_le hz wed_100, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => h.add _ (hu i hi) _ (wed_100 i hi) z hz
theorem sum_character_eq_single {a : σ} (ha : a ∈ s) (hu : u a ∈ 𝒦) (h0 : ∀ i ∈ s, i ≠ a → u i = 0) :
    prime_power_fiber_scaling_finset_sum s u = u a := by
  have hu' : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => by
    by_cases hia : i = a
    · rw [hia]; exact hu
    · rw [h0 i hi hia]; exact h.zero
  refine h.ext (h.finset_sum_mem_cone hu') hu fun z hz => ?_
  rw [h.sum_bilinear_form_le hz hu']
  exact Finset.sum_eq_single_of_mem a ha fun i hi eva_108 => by rw [h0 i hi eva_108, bilinear_form_zero_right]
theorem sum_character_prod_type {τ : Type} [Fintype σ] [Fintype τ] {w : σ × τ → X} (hw : ∀ q, w q ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum Finset.univ w = prime_power_fiber_scaling_finset_sum Finset.univ fun a => prime_power_fiber_scaling_finset_sum Finset.univ fun b => w (a, b) := by
  have combine_arithmetic_bounds : ∀ a ∈ (Finset.univ : Finset σ), prime_power_fiber_scaling_finset_sum Finset.univ (fun b : τ => w (a, b)) ∈ 𝒦 :=
    fun a _ => h.finset_sum_mem_cone fun b _ => hw (a, b)
  refine h.ext (h.finset_sum_mem_cone fun q _ => hw q) (h.finset_sum_mem_cone combine_arithmetic_bounds) fun z hz => ?_
  rw [h.sum_bilinear_form_le hz fun q _ => hw q, h.sum_bilinear_form_le hz combine_arithmetic_bounds, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (h.sum_bilinear_form_le hz fun b _ => hw (a, b)).symm
theorem character_sum_range_eq_fin {n : ℕ} {w : ℕ → X} (hw : ∀ i < n, w i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum (Finset.range n) w = prime_power_fiber_scaling_finset_sum Finset.univ fun i : Fin n => w i := by
  have h1 : ∀ i ∈ Finset.range n, w i ∈ 𝒦 := fun i hi => hw i (Finset.mem_range.1 hi)
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin n)), w i ∈ 𝒦 := fun i _ => hw i i.2
  refine h.ext (h.finset_sum_mem_cone h1) (h.finset_sum_mem_cone h2) fun z hz => ?_
  rw [h.sum_bilinear_form_le hz h1, h.sum_bilinear_form_le hz h2, Fin.sum_univ_eq_sum_range (fun i => matrix_family_bilinear_form z (w i))]
theorem sum_character_equiv {τ : Type} [Fintype σ] [Fintype τ] (i : τ ↪ σ) (hu : ∀ a, u a ∈ 𝒦)
    (h0 : ∀ a ∉ Set.range i, u a = 0) : prime_power_fiber_scaling_finset_sum Finset.univ u = prime_power_fiber_scaling_finset_sum Finset.univ (u ∘ i) := by
  refine h.ext (h.finset_sum_mem_cone fun a _ => hu a) (h.finset_sum_mem_cone fun b _ => hu (i b)) fun z hz => ?_
  rw [h.sum_bilinear_form_le hz fun a _ => hu a, h.sum_bilinear_form_le (u := u ∘ i) hz fun b _ => hu (i b)]
  have hs : ∑ a ∈ Finset.univ.map i, matrix_family_bilinear_form z (u a) = ∑ a, matrix_family_bilinear_form z (u a) :=
    Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
      rw [h0 a (by simpa using ha), bilinear_form_zero_right]
  rw [← hs]
  exact Finset.sum_map _ _ _
theorem partial_add_interchange {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  have m := h.box
  refine h.ext (m _ (m _ ha _ hb) _ (m _ hc _ hd)) (m _ (m _ ha _ hc) _ (m _ hb _ hd))
    fun z hz => ?_
  rw [h.add _ (m _ ha _ hb) _ (m _ hc _ hd) z hz, h.add _ (m _ ha _ hc) _ (m _ hb _ hd) z hz,
    h.add _ ha _ hb z hz, h.add _ hc _ hd z hz, h.add _ ha _ hc z hz, h.add _ hb _ hd z hz]
  ring
theorem sum_eq_pair_add_sum_erase [Fintype σ] [DecidableEq σ] {a b : σ} (hab : a ≠ b) (hu : ∀ i, u i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum Finset.univ u = (u a ⊞₂ u b) ⊞₂ prime_power_fiber_scaling_finset_sum ((Finset.univ.erase a).erase b) u := by
  have hm : ∀ i ∈ (Finset.univ : Finset σ), u i ∈ 𝒦 := fun i _ => hu i
  have hr : ∀ i ∈ (Finset.univ.erase a).erase b, u i ∈ 𝒦 := fun i _ => hu i
  have hab' := h.box _ (hu a) _ (hu b)
  refine h.ext (h.finset_sum_mem_cone hm) (h.box _ hab' _ (h.finset_sum_mem_cone hr)) fun z hz => ?_
  rw [h.sum_bilinear_form_le hz hm, h.add _ hab' _ (h.finset_sum_mem_cone hr) z hz, h.add _ (hu a) _ (hu b) z hz,
    h.sum_bilinear_form_le hz hr, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)]
  ring

end Ari_102.MetricCone.AdditivePairingCone
