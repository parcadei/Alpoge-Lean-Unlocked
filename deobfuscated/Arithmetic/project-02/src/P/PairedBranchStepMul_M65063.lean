import P.CMFieldProperties_M94889

noncomputable section

open Filter Equiv

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
open w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

section Walk
variable (hw : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V)
include hw

private theorem paired_branch_step_one_1 (v : V) : paired_branch_step ε v 1 = v := (hw d V ε v).2.1

private theorem paired_branch_step_mul_2 (v : V) (g h : Order.DirectionalValuationData (d + 2)) : paired_branch_step ε v (g * h) = paired_branch_step ε (paired_branch_step ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).1

private theorem directional_derivative_mul (v : V) (g h : Order.DirectionalValuationData (d + 2)) :
    exists_real_invertible_intertwiner ε v (g * h) = exists_real_invertible_intertwiner ε v g * exists_real_invertible_intertwiner ε (paired_branch_step ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).2

private theorem branch_step_intertwiner (v : V) (g : Order.DirectionalValuationData (d + 2)) : paired_branch_step ε v (exists_real_invertible_intertwiner ε v g) = paired_branch_step ε v g :=
  ((hw d V ε v).2.2.2.2 g).2.1

private theorem vertex_map_idempotent (v : V) (g : Order.DirectionalValuationData (d + 2)) : exists_real_invertible_intertwiner ε v (exists_real_invertible_intertwiner ε v g) = exists_real_invertible_intertwiner ε v g :=
  ((hw d V ε v).2.2.2.2 g).2.2.1

private theorem paired_branch_inv_fixed {v : V} {A : Order.DirectionalValuationData (d + 2)} (hA : paired_branch_step ε v A = v) : paired_branch_step ε v A⁻¹ = v := by
  have h := paired_branch_step_mul_2 hw ε v A A⁻¹
  rwa [mul_inv_cancel, paired_branch_step_one_1 hw, hA, eq_comm] at h

private theorem paired_branch_step_zpow {v : V} {B : Order.DirectionalValuationData (d + 2)} (hB : paired_branch_step ε v B = v) (n : ℤ) :
    paired_branch_step ε v (B ^ n) = v := by
  induction n using Int.induction_on with
  | zero => simpa using paired_branch_step_one_1 hw ε v
  | succ n ih => rw [zpow_add_one, paired_branch_step_mul_2 hw, ih, hB]
  | pred n ih => rw [zpow_sub_one, paired_branch_step_mul_2 hw, ih, paired_branch_inv_fixed hw ε hB]

private theorem intertwiner_conjugation {v : V} {A : Order.DirectionalValuationData (d + 2)} (hA : paired_branch_step ε v A = v) (x : Order.DirectionalValuationData (d + 2)) :
    exists_real_invertible_intertwiner ε v (A⁻¹ * exists_real_invertible_intertwiner ε v x * A) = exists_real_invertible_intertwiner ε v (A⁻¹ * x * A) := by
  have hA' := paired_branch_inv_fixed hw ε hA
  rw [directional_derivative_mul hw, directional_derivative_mul hw, paired_branch_step_mul_2 hw, hA', vertex_map_idempotent hw, branch_step_intertwiner hw,
    directional_derivative_mul hw, directional_derivative_mul hw, paired_branch_step_mul_2 hw, hA']

end Walk

private theorem branch_step_pow_eq_iterate (hw : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) (w : V) (n : ℕ) :
    paired_branch_step ε w (card_le_of_derivative_lower_bound .univ ^ n) = (fun u => paired_branch_step ε u (card_le_of_derivative_lower_bound .univ))^[n] w := by
  induction n with
  | zero => simpa using paired_branch_step_one_1 hw ε w
  | succ n ih => rw [pow_succ, paired_branch_step_mul_2 hw, ih, Function.iterate_succ_apply']

private theorem branch_step_card_pow (hw : finite_norm_bound_2) {ε : Fin (d + 2) → Sym2 V} (hε : edge_family_condition_1 ε) (w : V) :
    paired_branch_step ε w (card_le_of_derivative_lower_bound .univ ^ Fintype.card V) = w := by
  set f : V → V := fun u => paired_branch_step ε u (card_le_of_derivative_lower_bound .univ)
  have exists_strip_exp_power : ∀ a b, ∃ n : ℕ, f^[n] a = b := fun a b => by
    obtain ⟨n, hn⟩ := hε a b
    exact ⟨n, (branch_step_pow_eq_iterate hw ε a n).symm.trans hn⟩
  have hper : w ∈ Function.periodicPts f := by
    obtain ⟨n, hn⟩ := exists_strip_exp_power (f w) w
    exact Function.mk_mem_periodicPts n.succ_pos (by
      show f^[n + 1] w = w
      rwa [Function.iterate_succ_apply])
  have hbij : Function.Bijective fun k : Fin (Function.minimalPeriod f w) => f^[k] w := by
    refine ⟨fun a b hab => Fin.ext (Function.iterate_injOn_Iio_minimalPeriod a.2 b.2 hab), fun b => ?_⟩
    obtain ⟨n, hn⟩ := exists_strip_exp_power w b
    exact ⟨⟨n % Function.minimalPeriod f w,
      Nat.mod_lt _ (Function.minimalPeriod_pos_of_mem_periodicPts hper)⟩,
      Function.iterate_mod_minimalPeriod_eq.trans hn⟩
  have hcard : Fintype.card V = Function.minimalPeriod f w := by
    rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]
  rw [branch_step_pow_eq_iterate hw ε w, hcard]
  exact Function.iterate_minimalPeriod


private theorem branch_step_card_pow_zpow (hw : finite_norm_bound_2) {ε : Fin (d + 2) → Sym2 V} (hε : edge_family_condition_1 ε) (w : V) (n : ℤ) :
    paired_branch_step ε w ((card_le_of_derivative_lower_bound .univ ^ Fintype.card V) ^ n) = w :=
  paired_branch_step_zpow hw ε (branch_step_card_pow hw hε w) n

private theorem conjugation_by_power (hw : finite_norm_bound_2) {ε : Fin (d + 2) → Sym2 V} (hε : edge_family_condition_1 ε) {v : V}
    {y : Order.DirectionalValuationData (d + 2)} (hy : uniform_polynomial_criterion ε .univ v y) (n : ℤ) :
    uniform_polynomial_criterion ε .univ v (((card_le_of_derivative_lower_bound .univ ^ Fintype.card V) ^ n)⁻¹ * y * (card_le_of_derivative_lower_bound .univ ^ Fintype.card V) ^ n) := by
  set A := (card_le_of_derivative_lower_bound (d := d + 2) .univ ^ Fintype.card V) ^ n
  intro m hm
  apply hy m
  have hA' : paired_branch_step ε v A⁻¹ = v := by
    rw [← zpow_neg]; exact branch_step_card_pow_zpow hw hε v (-n)
  have hc : Commute A (card_le_of_derivative_lower_bound .univ ^ m) := by
    simp only [A, ← zpow_natCast, ← zpow_mul]; exact Commute.zpow_zpow_self _ _ _
  have e1 := intertwiner_conjugation hw ε hA' (A⁻¹ * y * A)
  have e2 := intertwiner_conjugation hw ε hA' (card_le_of_derivative_lower_bound .univ ^ m)
  rw [hm, e2, inv_inv, hc.eq, mul_assoc, mul_inv_cancel, mul_one] at e1
  rw [e1]; congr 1; group

section h_arg_10810
variable {Γ : Type} [Group Γ] {W : Γ → ℤ}

private theorem group_form_swap (hinv : ∀ g, W g⁻¹ = -W g) (x y : Γ) : exists_involution_transversal W y x = -exists_involution_transversal W x y := by
  unfold exists_involution_transversal
  have : y⁻¹ * x = (x⁻¹ * y)⁻¹ := by group
  rw [this, hinv]; ring

private theorem group_pairing_self (hinv : ∀ g, W g⁻¹ = -W g) (x : Γ) : exists_involution_transversal W x x = 0 := by
  have h1 : W 1 = 0 := by have := hinv 1; rw [inv_one] at this; linarith
  unfold exists_involution_transversal; rw [inv_mul_cancel, h1]; ring

private theorem transversal_triangle_bound (x y z : Γ) :
    exists_involution_transversal W x z = exists_involution_transversal W x y + exists_involution_transversal W y z - exists_involution_transversal W (x⁻¹ * y) (x⁻¹ * z) := by
  unfold exists_involution_transversal
  have : (x⁻¹ * y)⁻¹ * (x⁻¹ * z) = y⁻¹ * z := by group
  rw [this]; ring

private theorem transversal_relation_transitive {δ : Γ} (hW : NormalizedGroupWeight W δ) {x y z : Γ} (hx : x ≠ 1) (hy : y ≠ 1) (hz : z ≠ 1)
    (hxy : exists_involution_transversal W x y = 1) (hyz : exists_involution_transversal W y z = 1) : exists_involution_transversal W x z = 1 := by
  rcases eq_or_ne x y with rfl | hxy'
  · rw [group_pairing_self hW.inv] at hxy; exact absurd hxy (by norm_num)
  rcases eq_or_ne y z with rfl | h_le_3334
  · rw [group_pairing_self hW.inv] at hyz; exact absurd hyz (by norm_num)
  rcases eq_or_ne x z with rfl | hxz
  · rw [group_form_swap hW.inv, hxy] at hyz; exact absurd hyz (by norm_num)
  · have h1 := hW.unit x z hx hz hxz
    have h2 := hW.unit (x⁻¹ * y) (x⁻¹ * z) (by rwa [Ne, inv_mul_eq_one]) (by rwa [Ne, inv_mul_eq_one])
      (fun e => h_le_3334 (mul_left_cancel e))
    have := transversal_triangle_bound (W := W) x y z
    omega

end h_arg_10810

omit [Fintype V] in
private theorem preserves_edge_data_of_pow (h_loc_16330 : normalized_group_weight_for_all_degrees) {ε : Fin (d + 2) → Sym2 V}
    {φ : MulAut (Order.DirectionalValuationData (d + 2))} (hφ : PrescribedLocalFactors φ ε ε) {n : ℕ} (hn : 0 < n) (h : preserves_edge_data (φ ^ n) ε) :
    preserves_edge_data φ ε := by
  intro w g
  have hW := h_loc_16330 d
  let x : ℕ → Order.DirectionalValuationData (d + 2) := fun k => exists_real_invertible_intertwiner ε w ((φ ^ k) g)
  have hsucc : ∀ k, (φ ^ (k + 1)) g = φ ((φ ^ k) g) := fun k => by rw [pow_succ', MulAut.mul_apply]
  have bounded_field_representation_one : ∀ k, x k = 1 ↔ x 0 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => show exists_real_invertible_intertwiner ε w ((φ ^ (k + 1)) g) = 1 ↔ _; rw [hsucc, (hφ.2 w _).2.1]; exact ih
  have exists_square_parameter_configuration : ∀ k, exists_involution_transversal set_pow_induction_1 (x (k + 1)) (x (k + 2)) = exists_involution_transversal set_pow_induction_1 (x k) (x (k + 1)) := by
    intro k
    show exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε w ((φ ^ (k + 1)) g)) (exists_real_invertible_intertwiner ε w ((φ ^ (k + 1 + 1)) g)) =
      exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε w ((φ ^ k) g)) (exists_real_invertible_intertwiner ε w ((φ ^ (k + 1)) g))
    rw [hsucc (k + 1), hsucc k]
    exact (hφ.2 w _).2.2 _
  have hper : x n = x 0 := by
    show exists_real_invertible_intertwiner ε w ((φ ^ n) g) = exists_real_invertible_intertwiner ε w ((φ ^ 0) g)
    rw [pow_zero]; exact h w g
  by_contra eva_108
  have h1 : x 1 ≠ x 0 := by
    show exists_real_invertible_intertwiner ε w ((φ ^ 1) g) ≠ exists_real_invertible_intertwiner ε w ((φ ^ 0) g)
    rwa [pow_one, pow_zero]
  by_cases h0 : x 0 = 1
  · exact h1 (((bounded_field_representation_one 1).2 h0).trans h0.symm)
  have hne1 : ∀ k, x k ≠ 1 := fun k hk => h0 ((bounded_field_representation_one k).1 hk)
  have hconst : ∀ k, exists_involution_transversal set_pow_induction_1 (x k) (x (k + 1)) = exists_involution_transversal set_pow_induction_1 (x 0) (x 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [exists_square_parameter_configuration, ih]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases hW.unit (x 0) (x 1) (hne1 0) (hne1 1) h1.symm with hs | hs
  · have key : ∀ k, exists_involution_transversal set_pow_induction_1 (x 0) (x (k + 1)) = 1 := by
      intro k
      induction k with
      | zero => exact hs
      | succ k ih => exact transversal_relation_transitive hW (hne1 0) (hne1 _) (hne1 _) ih ((hconst _).trans hs)
    have := key m
    rw [hper, group_pairing_self hW.inv] at this
    exact absurd this (by norm_num)
  · have key : ∀ k, exists_involution_transversal set_pow_induction_1 (x (k + 1)) (x 0) = 1 := by
      intro k
      induction k with
      | zero => rw [group_form_swap hW.inv, hs]; rfl
      | succ k ih =>
        exact transversal_relation_transitive hW (hne1 _) (hne1 _) (hne1 0) (by rw [group_form_swap hW.inv, hconst, hs]; rfl) ih
    have := key m
    rw [hper, group_pairing_self hW.inv] at this
    exact absurd this (by norm_num)


section Carry
variable (hc : polynomial_atlas_index_condition) {ε ε' ε'' : Fin (d + 2) → Sym2 V} {φ ψ : MulAut (Order.DirectionalValuationData (d + 2))}
include hc

private theorem prescribed_local_factors_inv (h : PrescribedLocalFactors φ ε ε') : PrescribedLocalFactors φ⁻¹ ε' ε := ((hc d V ε).2.1 φ ε' h).1

private theorem prescribed_local_factors_mul (h : PrescribedLocalFactors φ ε ε') (h' : PrescribedLocalFactors ψ ε' ε'') : PrescribedLocalFactors (ψ * φ) ε ε'' :=
  ((hc d V ε).2.1 φ ε' h).2.1 ψ ε'' h'

private theorem intertwiner_eq_iff (h : PrescribedLocalFactors φ ε ε') (w : V) (a b : Order.DirectionalValuationData (d + 2)) :
    exists_real_invertible_intertwiner ε' w (φ a) = exists_real_invertible_intertwiner ε' w (φ b) ↔ exists_real_invertible_intertwiner ε w a = exists_real_invertible_intertwiner ε w b :=
  (((hc d V ε).2.1 φ ε' h).2.2 w a).1 b

private theorem uniform_criterion_map_iff (h : PrescribedLocalFactors φ ε ε') (w : V) (g : Order.DirectionalValuationData (d + 2)) :
    uniform_polynomial_criterion ε' .univ w (φ g) ↔ uniform_polynomial_criterion ε .univ w g :=
  (((hc d V ε).2.1 φ ε' h).2.2 w g).2

private theorem preserves_edge_data_conjugate_iff (hβ : PrescribedLocalFactors ψ ε' ε) : preserves_edge_data (ψ * (φ * ψ⁻¹)) ε ↔ preserves_edge_data φ ε' := by
  constructor
  · intro h w y
    have := h w (ψ y)
    simp only [MulAut.mul_apply, MulAut.inv_apply_self] at this
    exact (intertwiner_eq_iff hc hβ w _ _).1 this
  · intro h w x
    have := (intertwiner_eq_iff hc hβ w (φ (ψ⁻¹ x)) (ψ⁻¹ x)).2 (h w _)
    simpa [MulAut.mul_apply] using this

end Carry

private def edge_stabilizer (hc : polynomial_atlas_index_condition) (ε : Fin (d + 2) → Sym2 V) : Subgroup (MulAut (Order.DirectionalValuationData (d + 2))) where
  carrier := {φ | PrescribedLocalFactors φ ε ε}
  one_mem' := (hc d V ε).1
  mul_mem' ha hb := prescribed_local_factors_mul hc hb ha
  inv_mem' ha := prescribed_local_factors_inv hc ha

open Classical in
private def edge_change_aut (ε₀ ε : Fin (d + 2) → Sym2 V) : MulAut (Order.DirectionalValuationData (d + 2)) :=
  if h : ∃ β, PrescribedLocalFactors β ε ε₀ then h.choose else 1

omit [Fintype V] in
private theorem edge_change_aut_spec {ε₀ ε : Fin (d + 2) → Sym2 V} (h : ∃ β, PrescribedLocalFactors β ε ε₀) :
    PrescribedLocalFactors (edge_change_aut ε₀ ε) ε ε₀ := by
  unfold edge_change_aut
  split_ifs
  exact h.choose_spec

private theorem continuous_automorphism_path_condition (hc : polynomial_atlas_index_condition) {ε₀ ε ε' : Fin (d + 2) → Sym2 V} {φ : MulAut (Order.DirectionalValuationData (d + 2))}
    (h : ∃ β, PrescribedLocalFactors β ε ε₀) (hφ : PrescribedLocalFactors φ ε ε') :
    edge_change_aut ε₀ ε' * (φ * (edge_change_aut ε₀ ε)⁻¹) ∈ edge_stabilizer hc ε₀ :=
  prescribed_local_factors_mul hc (prescribed_local_factors_mul hc (prescribed_local_factors_inv hc (edge_change_aut_spec h)) hφ)
    (edge_change_aut_spec ⟨_, prescribed_local_factors_mul hc (prescribed_local_factors_inv hc hφ) (edge_change_aut_spec h)⟩)

private abbrev incident_edge_index (ε : Fin (d + 2) → Sym2 V) (v : V) : Type :=
  {t : Order.DirectionalValuationData (d + 2) // exists_real_invertible_intertwiner ε v t = t ∧ uniform_polynomial_criterion ε .univ v t}

private def incident_edge_of_criterion (hw : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) (v : V) (g : Order.DirectionalValuationData (d + 2))
    (hg : uniform_polynomial_criterion ε .univ v g) : incident_edge_index ε v :=
  ⟨exists_real_invertible_intertwiner ε v g, vertex_map_idempotent hw ε v g, fun n => by rw [vertex_map_idempotent hw]; exact hg n⟩

private def incident_edge_action (hw : finite_norm_bound_2) (hc : polynomial_atlas_index_condition) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (φ : edge_stabilizer hc ε) (t : incident_edge_index ε v) : incident_edge_index ε v :=
  incident_edge_of_criterion hw ε v (φ.1 t.1) ((uniform_criterion_map_iff hc φ.2 v t.1).2 t.2.2)

private theorem incident_edge_action_mul (hw : finite_norm_bound_2) (hc : polynomial_atlas_index_condition) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (φ ψ : edge_stabilizer hc ε) (t : incident_edge_index ε v) :
    incident_edge_action hw hc ε v (φ * ψ) t = incident_edge_action hw hc ε v φ (incident_edge_action hw hc ε v ψ t) := by
  apply Subtype.ext
  show exists_real_invertible_intertwiner ε v ((φ.1 * ψ.1) t.1) = exists_real_invertible_intertwiner ε v (φ.1 (exists_real_invertible_intertwiner ε v (ψ.1 t.1)))
  rw [MulAut.mul_apply]
  exact (intertwiner_eq_iff hc φ.2 v _ _).2 (vertex_map_idempotent hw ε v _).symm

private theorem incident_edge_action_one (hw : finite_norm_bound_2) (hc : polynomial_atlas_index_condition) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (t : incident_edge_index ε v) : incident_edge_action hw hc ε v 1 t = t :=
  Subtype.ext t.2.1

private def incident_edge_action_1 (hw : finite_norm_bound_2) (hc : polynomial_atlas_index_condition) (ε : Fin (d + 2) → Sym2 V) (v : V) :
    edge_stabilizer hc ε →* Perm (incident_edge_index ε v) where
  toFun φ :=
    { toFun := incident_edge_action hw hc ε v φ
      invFun := incident_edge_action hw hc ε v φ⁻¹
      left_inv := fun t => by rw [← incident_edge_action_mul, inv_mul_cancel, incident_edge_action_one]
      right_inv := fun t => by rw [← incident_edge_action_mul, mul_inv_cancel, incident_edge_action_one] }
  map_one' := Equiv.ext fun t => incident_edge_action_one hw hc ε v t
  map_mul' φ ψ := Equiv.ext fun t => incident_edge_action_mul hw hc ε v φ ψ t

private theorem normalized_edge_weight_bound (hw : finite_norm_bound_2) {ε : Fin (d + 2) → Sym2 V} (hε : edge_family_condition_1 ε) {v : V}
    {c : incident_edge_index ε v → incident_edge_index ε v → ℝ}
    (hshift : ∀ s t t' : incident_edge_index ε v, t'.1 = exists_real_invertible_intertwiner ε v ((card_le_of_derivative_lower_bound .univ ^ Fintype.card V)⁻¹ * t.1 *
      card_le_of_derivative_lower_bound .univ ^ Fintype.card V) → c s t' = c s t + 1)
    (s t₁ : incident_edge_index ε v) (n : ℤ) (t : incident_edge_index ε v)
    (ht : t.1 = exists_real_invertible_intertwiner ε v (((card_le_of_derivative_lower_bound .univ ^ Fintype.card V) ^ n)⁻¹ * t₁.1 *
      (card_le_of_derivative_lower_bound .univ ^ Fintype.card V) ^ n)) :
    c s t = c s t₁ + n := by
  set B := card_le_of_derivative_lower_bound (d := d + 2) .univ ^ Fintype.card V
  have hB : paired_branch_step ε v B = v := branch_step_card_pow hw hε v
  let u : ℤ → incident_edge_index ε v := fun k => incident_edge_of_criterion hw ε v ((B ^ k)⁻¹ * t₁.1 * B ^ k) (conjugation_by_power hw hε t₁.2.2 k)
  have hu : ∀ k : ℤ, exists_real_invertible_intertwiner ε v ((B ^ (k + 1))⁻¹ * t₁.1 * B ^ (k + 1)) = exists_real_invertible_intertwiner ε v (B⁻¹ * (u k).1 * B) := by
    intro k
    show _ = exists_real_invertible_intertwiner ε v (B⁻¹ * exists_real_invertible_intertwiner ε v ((B ^ k)⁻¹ * t₁.1 * B ^ k) * B)
    rw [intertwiner_conjugation hw ε hB]
    congr 1; rw [zpow_add_one]; group
  induction n using Int.induction_on generalizing t with
  | zero =>
    have : t = t₁ := Subtype.ext (by simpa [t₁.2.1] using ht)
    simp [this]
  | succ k ih =>
    have h1 := ih (u k) rfl
    have h2 := hshift s (u k) t (ht.trans (hu k))
    rw [h2, h1]; push_cast; ring
  | pred k ih =>
    have h1 := ih (u (-k)) rfl
    have h2 := hshift s t (u (-k)) (by
      have := hu (-k - 1)
      rw [sub_add_cancel] at this
      show exists_real_invertible_intertwiner ε v ((B ^ (-(k : ℤ)))⁻¹ * t₁.1 * B ^ (-(k : ℤ))) = _
      rw [this, ht]; rfl)
    have : c s t = c s (u (-k)) - 1 := by linarith
    rw [this, h1]; push_cast; ring

theorem finite_norm_estimate_5 : uniform_bound_condition_3 := by
  intro differential_membership_iff hoff hlo_148 d V _ _ ε v h_loc_4060 hopen
  have h_loc_16330 := differential_membership_iff.compatibility_condition_28
  have hw := differential_membership_iff.compatibility_condition_15
  have hc := differential_membership_iff.number_field_abs_val_condition_1
  have hres := differential_membership_iff.comparison_condition_8
  classical
  set H := edge_stabilizer hc ε
  obtain ⟨N, hanti, hN, hfix⟩ := hres d V ε H fun _ h => h
  obtain ⟨c, h_linIndep_17, hshift, hinv⟩ := hlo_148 d V ε v h_loc_4060
  obtain ⟨g₀, -, hg₀⟩ := hoff d V ε .univ v hopen
  set K : Subgroup H := ⨅ j, N j
  have hK : ∀ φ : H, φ ∈ K ↔ preserves_edge_data φ.1 ε := fun φ => by
    rw [Subgroup.mem_iInf, hfix]
  have : K.Normal := Subgroup.normal_iInf_normal fun j => (hN j).1
  have hKN : ∀ j, K ≤ N j := fun j => iInf_le _ j
  have exists_det_difference_representation : K ≤ (incident_edge_action_1 hw hc ε v).ker := fun φ hφ =>
    (MonoidHom.mem_ker).2 <| Equiv.ext fun t => Subtype.ext <| ((hK φ).1 hφ v t.1).trans t.2.1
  set ρ := QuotientGroup.lift K (incident_edge_action_1 hw hc ε v) exists_det_difference_representation
  let t₀ : incident_edge_index ε v := incident_edge_of_criterion hw ε v g₀ hg₀
  have hmem : ∀ (φ : H) j, (φ : H ⧸ K) ∈ (N j).map (QuotientGroup.mk' K) ↔ φ ∈ N j := by
    intro φ j
    refine ⟨fun ⟨ψ, hψ, he⟩ => ?_, fun h => ⟨φ, h, rfl⟩⟩
    have h1 : ψ⁻¹ * φ ∈ N j := hKN j (QuotientGroup.eq.1 he)
    simpa using (N j).mul_mem hψ h1
  refine ⟨{
    G := H ⧸ K
    N := fun j => (N j).map (QuotientGroup.mk' K)
    residual := ⟨fun j => ⟨(hN j).1.map _ (QuotientGroup.mk'_surjective K), ?_⟩, ?_⟩
    anti := fun i j hij => Subgroup.map_mono (hanti hij)
    free := ?_
    T := incident_edge_index ε v
    act := MulAction.compHom _ ρ
    c := c
    norm_data := h_linIndep_17
    map_int_smul := ?_
    κ := fun ε₁ φ ε₂ => if h : (∃ β, PrescribedLocalFactors β ε₁ ε) ∧ PrescribedLocalFactors φ ε₁ ε₂ then
      ((⟨_, continuous_automorphism_path_condition hc h.1 h.2⟩ : H) : H ⧸ K) else 1
    pt := fun ε₁ g => if h : (∃ β, PrescribedLocalFactors β ε₁ ε) ∧ uniform_polynomial_criterion ε₁ .univ v g then
      incident_edge_of_criterion hw ε v (edge_change_aut ε ε₁ g) ((uniform_criterion_map_iff hc (edge_change_aut_spec h.1) v g).2 h.2) else t₀
    exists_bihomogeneous_coordinates := ?_ }⟩
  · have := (hN j).2
    exact Subgroup.FiniteIndex.map_of_surjective _ (QuotientGroup.mk'_surjective K)
  · intro g hg
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    have hφ : ¬preserves_edge_data φ.1 ε := fun hf => hg ((QuotientGroup.eq_one_iff φ).2 ((hK φ).2 hf))
    rw [hfix] at hφ
    push Not at hφ
    obtain ⟨j₀, degree_budget⟩ := hφ
    exact eventually_atTop.2 ⟨j₀, fun j hj hm => degree_budget (hanti hj ((hmem φ j).1 hm))⟩
  · intro g n hn hgn
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hK] at hgn
    rw [QuotientGroup.eq_one_iff, hK]
    exact preserves_edge_data_of_pow h_loc_16330 φ.2 hn (by simpa using hgn)
  · intro g s t
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    exact hinv φ.1 φ.2 s t _ _ rfl rfl
  · intro ε₁ h₁
    refine ⟨fun φ ε₂ hφ => ⟨fun ψ ε₃ hψ => ?_, fun g hg => ?_⟩, fun φ hφ => ?_, fun g hg n s => ?_⟩
    · have h₂ : ∃ β, PrescribedLocalFactors β ε₂ ε := ⟨_, prescribed_local_factors_mul hc (prescribed_local_factors_inv hc hφ) (edge_change_aut_spec h₁)⟩
      have h₃ : PrescribedLocalFactors (ψ * φ) ε₁ ε₃ := prescribed_local_factors_mul hc hφ hψ
      simp only [h₁, hφ, h₂, hψ, h₃, and_self, ↓reduceDIte]
      rw [← QuotientGroup.mk_mul]
      congr 1
      apply Subtype.ext
      simp only [Subgroup.coe_mul]
      group
    · have h₂ : ∃ β, PrescribedLocalFactors β ε₂ ε := ⟨_, prescribed_local_factors_mul hc (prescribed_local_factors_inv hc hφ) (edge_change_aut_spec h₁)⟩
      have hg₂ : uniform_polynomial_criterion ε₂ .univ v (φ g) := (uniform_criterion_map_iff hc hφ v g).2 hg
      simp only [h₁, hφ, h₂, hg, hg₂, and_self, ↓reduceDIte]
      apply Subtype.ext
      show exists_real_invertible_intertwiner ε v ((edge_change_aut ε ε₂ * (φ * (edge_change_aut ε ε₁)⁻¹)) (exists_real_invertible_intertwiner ε v (edge_change_aut ε ε₁ g))) =
        exists_real_invertible_intertwiner ε v (edge_change_aut ε ε₂ (φ g))
      rw [(intertwiner_eq_iff hc (continuous_automorphism_path_condition hc h₁ hφ) v _ _).2 (vertex_map_idempotent hw ε v _)]
      simp only [MulAut.mul_apply, MulAut.inv_apply_self]
    · simp only [h₁, hφ, and_self, ↓reduceDIte]
      rw [QuotientGroup.eq_one_iff, hK]
      exact preserves_edge_data_conjugate_iff hc (edge_change_aut_spec h₁)
    · have hβ := edge_change_aut_spec h₁
      set β := edge_change_aut ε ε₁
      set B := card_le_of_derivative_lower_bound (d := d + 2) .univ ^ Fintype.card V
      have ten_101 : card_le_of_derivative_lower_bound (d := d + 2) .univ ^ ((Fintype.card V : ℤ) * n) = B ^ n := by
        rw [zpow_mul, zpow_natCast]
      have hy : uniform_polynomial_criterion ε .univ v (β g) := (uniform_criterion_map_iff hc hβ v g).2 hg
      have h_le_8613 : β ((B ^ n)⁻¹ * g * B ^ n) = (B ^ n)⁻¹ * β g * B ^ n := by
        simp only [B, map_mul, map_inv, map_zpow, map_pow, hβ.1]
      have h_loc_14603 : uniform_polynomial_criterion ε₁ .univ v ((B ^ n)⁻¹ * g * B ^ n) :=
        (uniform_criterion_map_iff hc hβ v _).1 (by rw [h_le_8613]; exact conjugation_by_power hw h_loc_4060 hy n)
      rw [ten_101]
      simp only [h₁, hg, h_loc_14603, and_self, ↓reduceDIte]
      refine normalized_edge_weight_bound hw h_loc_4060 hshift s _ n _ ?_
      show exists_real_invertible_intertwiner ε v (β ((B ^ n)⁻¹ * g * B ^ n)) = _
      rw [h_le_8613, ← intertwiner_conjugation hw ε (branch_step_card_pow_zpow hw h_loc_4060 v n)]
      rfl

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
