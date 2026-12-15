module

public import P.ThetaCoordinateValuePowFourTransform_M72910
import P.SumUpdateEqCardMulSum_M12669

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSumIntegrals
set_option linter.unusedSectionVars false
variable {V A : Type} {Z W : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (Z v)]
  [∀ v, Fintype (W v)] {m : ℕ}

private def hom_congruence_of_trace_nondegenerate (ord : V → ℕ) (q : V → Fin m) : ℕ := ∑ w, q w * ord w

private theorem sum_extend_label_order (ord : V → ℕ) (q : V → Fin m) (v : V) :
    ∑ w, extend_label_at q v w * ord w + ord v = hom_congruence_of_trace_nondegenerate ord q + ∑ w, ord w := by
  have h (w : V) : extend_label_at q v w * ord w + (if w = v then ord w else 0) = q w * ord w + ord w := by
    unfold extend_label_at
    split_ifs <;> simp [add_mul]
  have := sum_congr rfl fun w (_ : w ∈ univ) => h w
  simpa [sum_add_distrib, hom_congruence_of_trace_nondegenerate] using this

private theorem order_measure_strict_decrease {ord : V → ℕ} {q q' : V → Fin m} {u v : V} (h : extend_label_at q' u = extend_label_at q v)
    (huv : ord u < ord v) : hom_congruence_of_trace_nondegenerate ord q' < hom_congruence_of_trace_nondegenerate ord q := by
  have h1 := sum_extend_label_order ord q v
  have h2 := sum_extend_label_order ord q' u
  rw [h] at h2
  omega

private theorem prod_le_prod_extend_label {f : (V → Fin (m + 1)) → V → ℝ} (h0 : ∀ t v, 0 ≤ f t v) (h1 : ∀ t v, f t v ≤ 1) :
    ∏ t, ∏ v, f t v ≤ ∏ q : V → Fin m, ∏ v, f (extend_label_at q v) v := by
  rw [prod_comm, prod_comm (s := (univ : Finset (V → Fin m)))]
  refine prod_le_prod₀ (fun v _ => prod_nonneg fun t _ => h0 t v) fun v _ => ?_
  rw [← prod_image (s := univ) (f := fun t => f t v) (extend_label_injective v).injOn]
  exact prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun t _ => h0 t v) fun t _ _ => h1 t v

theorem rational_family_order_estimate {G : (∀ v, Z v × W v) → ℚ} {ord : V → ℕ} {h c : ℝ} (hG : rational_family_order_bound G ord h) (hc : 0 ≤ c)
    (r : (V → Fin m) → A → ∀ v, Z v × W v) {θ : (V → Fin m) → A → ℚ} (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1)
    (hr : ∀ q (f : ∀ v, Z v → ℝ), ∑ a, ∏ v, f v (r q a v).1 = c * ∏ v, ∑ b, f v b) (x) :
    |(theta_coordinate_value_pow_four_transform r θ (fun _ => G) x : ℝ)| ≤ Real.exp h ^ (m + 1) ^ Fintype.card V * c ^ m ^ Fintype.card V := by
  obtain ⟨p, p0, extend_configuration_weights, psum, coordinate_field_condition_reindex⟩ := hG
  have p1 (v w) : p v w ≤ 1 := by
    have := single_le_sum (f := fun a => p v (Function.update w v (a, (w v).2))) (fun _ _ => p0 ..) (mem_univ (w v).1)
    rw [Prod.mk.eta, Function.update_eq_self] at this
    exact this.trans (psum v w)
  let P (q : V → Fin m) (z : (V → Fin m) → A) : ℝ := ∏ v, p v (extend_coloring_value r z x (extend_label_at q v))
  have before {q q' : V → Fin m} (hq : hom_congruence_of_trace_nondegenerate ord q ≤ hom_congruence_of_trace_nondegenerate ord q') (z a v u) (hu : ord u < ord v) :
      extend_coloring_value r (Function.update z q' a) x (extend_label_at q v) u = extend_coloring_value r z x (extend_label_at q v) u :=
    extend_coloring_update_ne r z x a fun e => (order_measure_strict_decrease e hu).not_ge hq
  have back := coordinate_sum_update (hom_congruence_of_trace_nondegenerate ord) P hc (fun q z => prod_nonneg fun _ _ => p0 ..)
    (fun q q' z a eva_108 hq => prod_congr rfl fun v _ => extend_configuration_weights v _ _
      (congrArg Prod.fst (extend_coloring_update_ne r z x a fun e => eva_108 (extend_label_injective v e))) (before hq z a v))
    fun q z => by
      let w (v : V) := extend_coloring_value r z x (extend_label_at q v)
      have e (a : A) : P q (Function.update z q a) = ∏ v, p v (Function.update (w v) v ((r q a v).1, (w v v).2)) :=
        prod_congr rfl fun v _ => extend_configuration_weights v _ _ (by simp [extended_coloring_at_vertex]) fun u hu => by
          rw [before le_rfl z a v u hu, Function.update_of_ne (ne_of_apply_ne ord hu.ne)]
      rw [sum_congr rfl fun a _ => e a, hr q fun v b => p v (Function.update (w v) v (b, (w v v).2))]
      exact mul_le_of_le_one_right hc (prod_le_one₀ (fun v _ => sum_nonneg fun _ _ => p0 ..) fun v _ => psum v _)
  rw [Fintype.card_fun, Fintype.card_fin] at back
  refine (abs_det_transform_le r hθ _ x).trans (le_trans ?_ (mul_le_mul_of_nonneg_left back (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun z _ => (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun t _ => coordinate_field_condition_reindex _).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fun, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (prod_le_prod_extend_label (f := fun t v => p v (extend_coloring_value r z x t)) (fun _ _ => p0 ..)
    fun _ _ => p1 ..) (by positivity)

theorem sum_reindex_lattice_pairs {R ν : ℕ} (f : ∀ v, (Fin ν → Z v) → ℝ) :
    ∑ a : Fin ν → (∀ v, Z v) × Fin R, ∏ v, f v (fun i => (a i).1 v) = (R : ℝ) ^ ν * ∏ v, ∑ b, f v b := by
  let e : ((∀ v, Fin ν → Z v) × (Fin ν → Fin R)) ≃ (Fin ν → (∀ v, Z v) × Fin R) :=
    { toFun := fun b i => (fun v => b.1 v i, b.2 i)
      invFun := fun a => (fun v i => (a i).1 v, fun i => (a i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.prod_sum, mul_sum]
  simp [e]

end Ari_102.FiniteConfigurations.FiniteSumIntegrals
