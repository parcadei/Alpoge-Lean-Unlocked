module

public import P.DisjointAverageNormDistBounds_M28661

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} {s : Finset σ} {u v : σ → X}

@[simp] theorem sum_character_empty (u : σ → X) : prime_power_fiber_scaling_finset_sum ∅ u = 0 := by simp [prime_power_fiber_scaling_finset_sum]
@[simp] theorem finset_sum_character_singleton (a : σ) (u : σ → X) : prime_power_fiber_scaling_finset_sum {a} u = u a := by simp [prime_power_fiber_scaling_finset_sum]
theorem finset_sum_character_congr_1 (h : ∀ i ∈ s, u i = v i) : prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s v := by
  rw [prime_power_fiber_scaling_finset_sum, prime_power_fiber_scaling_finset_sum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem smul_finset_sum_character (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s fun i => c • u i := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => exact MetricCone.smul_zero_1 c
  | cons a l ih => rw [List.map_cons, List.foldr_cons, smul_metric_cone_box, ih, List.map_cons, List.foldr_cons]
theorem finset_sum_character_eq_zero (h : ∀ i ∈ s, u i = 0) : prime_power_fiber_scaling_finset_sum s u = 0 := by
  rw [finset_sum_character_congr_1 (v := fun i => (0 : ℝ≥0) • u i) fun i hi => by rw [h i hi, MetricCone.smul_zero_1], ← smul_finset_sum_character,
    MetricCone.nnreal_zero_smul]

end Ari_102.PrimeLocalAnalysis

namespace Ari_102.MetricCone.AdditivePairingCone
open PrimeLocalAnalysis
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} {s : Finset σ} {u v : σ → X} {𝒦 : Set X}
  (h : AdditivePairingCone 𝒦)
include h

theorem box_cone_generated : BoxCone 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem finset_sum_mem_cone (hu : ∀ i ∈ s, u i ∈ 𝒦) : prime_power_fiber_scaling_finset_sum s u ∈ 𝒦 := h.box_cone_generated.prime_power_fiber_scaling_finset_sum hu
theorem add_102 {h_arg_13369 : Set X} (h' : BoxCone h_arg_13369) (sub : h_arg_13369 ⊆ 𝒦) : AdditivePairingCone h_arg_13369 :=
  ⟨h'.zero, h'.smul, h'.box, fun x hx y hy z hz => h.add x (sub hx) y (sub hy) z (sub hz)⟩
set_option linter.unusedSectionVars false in
theorem ext {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (e : ∀ z ∈ 𝒦, matrix_family_bilinear_form z x = matrix_family_bilinear_form z y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, ← e y hy, e x hx, matrix_family_pairing_comm y x]
  ring
theorem sum_bilinear_form_le {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) : matrix_family_bilinear_form z (prime_power_fiber_scaling_finset_sum s u) = ∑ i ∈ s, matrix_family_bilinear_form z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [uniformized_polar_family_bound h ha hu, h.add _ (hu a (Finset.mem_insert_self a s)) _ (h.finset_sum_mem_cone hs) z hz, ih hs,
      Finset.sum_insert ha]
theorem pair_finset_sum (hu : ∀ i ∈ s, u i ∈ 𝒦) (wed_100 : ∀ i ∈ s, v i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum s (fun i => u i ⊞₂ v i) = prime_power_fiber_scaling_finset_sum s u ⊞₂ prime_power_fiber_scaling_finset_sum s v := by
  have huv : ∀ i ∈ s, u i ⊞₂ v i ∈ 𝒦 := fun i hi => h.box _ (hu i hi) _ (wed_100 i hi)
  refine h.ext (h.finset_sum_mem_cone huv) (h.box _ (h.finset_sum_mem_cone hu) _ (h.finset_sum_mem_cone wed_100)) fun z hz => ?_
  rw [h.add _ (h.finset_sum_mem_cone hu) _ (h.finset_sum_mem_cone wed_100) z hz, h.sum_bilinear_form_le hz huv, h.sum_bilinear_form_le hz hu, h.sum_bilinear_form_le hz wed_100,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => h.add _ (hu i hi) _ (wed_100 i hi) z hz
theorem sum_character_eq_single {a : σ} (ha : a ∈ s) (hu : u a ∈ 𝒦) (h0 : ∀ i ∈ s, i ≠ a → u i = 0) : prime_power_fiber_scaling_finset_sum s u = u a := by
  have mem : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => (eq_or_ne i a).elim (· ▸ hu) fun e => h0 i hi e ▸ h.zero
  refine h.ext (h.finset_sum_mem_cone mem) hu fun z hz => ?_
  rw [h.sum_bilinear_form_le hz mem, Finset.sum_eq_single_of_mem a ha fun i hi e => by rw [h0 i hi e, bilinear_form_zero_right]]
theorem sum_character_prod_type {τ : Type} [Fintype σ] [Fintype τ] {w : σ × τ → X} (hw : ∀ q, w q ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum Finset.univ w = prime_power_fiber_scaling_finset_sum Finset.univ fun a => prime_power_fiber_scaling_finset_sum Finset.univ fun b => w (a, b) := by
  have inner : ∀ a, (prime_power_fiber_scaling_finset_sum Finset.univ fun b => w (a, b)) ∈ 𝒦 := fun a => h.finset_sum_mem_cone fun b _ => hw _
  refine h.ext (h.finset_sum_mem_cone fun q _ => hw q) (h.finset_sum_mem_cone fun a _ => inner a) fun z hz => ?_
  rw [h.sum_bilinear_form_le hz fun q _ => hw q, h.sum_bilinear_form_le hz fun a _ => inner a, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (h.sum_bilinear_form_le hz fun b _ => hw _).symm
theorem character_sum_range_eq_fin {n : ℕ} {w : ℕ → X} (hw : ∀ i < n, w i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum (Finset.range n) w = prime_power_fiber_scaling_finset_sum Finset.univ fun i : Fin n => w i := by
  have hr : ∀ i ∈ Finset.range n, w i ∈ 𝒦 := fun i hi => hw i (Finset.mem_range.1 hi)
  refine h.ext (h.finset_sum_mem_cone hr) (h.finset_sum_mem_cone fun i _ => hw i i.2) fun z hz => ?_
  rw [h.sum_bilinear_form_le hz hr, h.sum_bilinear_form_le hz fun (i : Fin n) _ => hw i i.2, Finset.sum_range]
theorem sum_character_equiv {τ : Type} [Fintype σ] [Fintype τ] (i : τ ↪ σ) (hu : ∀ a, u a ∈ 𝒦)
    (h0 : ∀ a ∉ Set.range i, u a = 0) : prime_power_fiber_scaling_finset_sum Finset.univ u = prime_power_fiber_scaling_finset_sum Finset.univ (u ∘ i) := by
  refine h.ext (h.finset_sum_mem_cone fun a _ => hu a) (h.finset_sum_mem_cone fun b _ => hu _) fun z hz => ?_
  rw [h.sum_bilinear_form_le hz fun a _ => hu a, h.sum_bilinear_form_le (u := u ∘ i) hz fun b _ => hu _]
  exact (Fintype.sum_of_injective i i.injective _ _ (fun a ha => by rw [h0 a ha, bilinear_form_zero_right]) fun _ => rfl).symm
theorem partial_add_interchange {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  have hab := h.box a ha b hb
  have hcd := h.box c hc d hd
  have hac := h.box a ha c hc
  have noe_100 := h.box b hb d hd
  refine h.ext (h.box _ hab _ hcd) (h.box _ hac _ noe_100) fun z hz => ?_
  rw [h.add _ hab _ hcd z hz, h.add _ hac _ noe_100 z hz, h.add a ha b hb z hz, h.add c hc d hd z hz,
    h.add a ha c hc z hz, h.add b hb d hd z hz]
  ring
theorem sum_eq_pair_add_sum_erase [Fintype σ] [DecidableEq σ] {a b : σ} (hab : a ≠ b) (hu : ∀ i, u i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum Finset.univ u = (u a ⊞₂ u b) ⊞₂ prime_power_fiber_scaling_finset_sum ((Finset.univ.erase a).erase b) u := by
  have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
  rw [h.indep_pair_reassoc (hu a) (hu b) (h.finset_sum_mem_cone fun i _ => hu i),
    ← uniformized_polar_family_bound h (Finset.notMem_erase b _) fun i _ => hu i, Finset.insert_erase hb,
    ← uniformized_polar_family_bound h (Finset.notMem_erase a _) fun i _ => hu i, Finset.insert_erase (Finset.mem_univ a)]

end Ari_102.MetricCone.AdditivePairingCone
