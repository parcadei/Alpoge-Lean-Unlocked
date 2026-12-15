import P.CMFieldProperties_M94889

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
open w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
open w_arith.PolynomialLinearAlgebra_1.Order

local notation "δ" => card_le_of_derivative_lower_bound Finset.univ

section Orientation

variable {Γ : Type} [Group Γ] {W : Γ → ℤ}

private theorem eq_zero_at_one_of_inv_neg (hinv : ∀ g, W g⁻¹ = -W g) : W 1 = 0 := by
  have h := hinv 1
  rw [inv_one] at h
  omega

private theorem group_form_swap (hinv : ∀ g, W g⁻¹ = -W g) (g h : Γ) :
    exists_involution_transversal W h g = -exists_involution_transversal W g h := by
  have h1 := hinv (g⁻¹ * h)
  rw [mul_inv_rev, inv_inv] at h1
  unfold exists_involution_transversal
  omega

private theorem group_pairing_self (hinv : ∀ g, W g⁻¹ = -W g) (g : Γ) : exists_involution_transversal W g g = 0 := by
  unfold exists_involution_transversal
  rw [inv_mul_cancel, eq_zero_at_one_of_inv_neg hinv]
  ring

private theorem transversal_triangle_bound (g h k : Γ) :
    exists_involution_transversal W g h + exists_involution_transversal W h k - exists_involution_transversal W g k = exists_involution_transversal W (g⁻¹ * h) (g⁻¹ * k) := by
  have e : (g⁻¹ * h)⁻¹ * (g⁻¹ * k) = h⁻¹ * k := by group
  unfold exists_involution_transversal
  rw [e]
  ring

private theorem transversal_inv_mul (hinv : ∀ g, W g⁻¹ = -W g) (a b : Γ) :
    exists_involution_transversal W a⁻¹ (a⁻¹ * b) = -exists_involution_transversal W a b := by
  unfold exists_involution_transversal
  rw [inv_inv, mul_inv_cancel_left, hinv]
  ring

private theorem transversal_eq_one_or_reverse {e : Γ} (hC : NormalizedGroupWeight W e) {a b : Γ} (ha : a ≠ 1) (hb : b ≠ 1)
    (hab : a ≠ b) : exists_involution_transversal W a b = 1 ∨ exists_involution_transversal W b a = 1 := by
  rcases hC.unit a b ha hb hab with h | h
  · exact Or.inl h
  · right
    rw [group_form_swap hC.inv]
    omega

private theorem transversal_relation_transitive {e : Γ} (hC : NormalizedGroupWeight W e) {a b c : Γ} (ha : a ≠ 1) (hc : c ≠ 1)
    (hab : exists_involution_transversal W a b = 1) (hbc : exists_involution_transversal W b c = 1) : exists_involution_transversal W a c = 1 := by
  have hcyc := transversal_triangle_bound (W := W) a b c
  have hac : a ≠ c := by
    rintro rfl
    rw [group_form_swap hC.inv] at hbc
    omega
  have hab' : a ≠ b := by
    rintro rfl
    rw [group_pairing_self hC.inv] at hab
    omega
  have hbc' : b ≠ c := by
    rintro rfl
    rw [group_pairing_self hC.inv] at hbc
    omega
  have hu := hC.unit (a⁻¹ * b) (a⁻¹ * c) (fun h => hab' (inv_mul_eq_one.mp h))
    (fun h => hac (inv_mul_eq_one.mp h)) (fun h => hbc' (mul_left_cancel h))
  have wed_100 := hC.unit a c ha hc hac
  omega

end Orientation

section Walks

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V}

private theorem paired_branch_step_mul_2 (hW : finite_norm_bound_2) (v : V) (g h : Order.DirectionalValuationData (d + 2)) :
    paired_branch_step ε v (g * h) = paired_branch_step ε (paired_branch_step ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem directional_derivative_mul (hW : finite_norm_bound_2) (v : V) (g h : Order.DirectionalValuationData (d + 2)) :
    exists_real_invertible_intertwiner ε v (g * h) = exists_real_invertible_intertwiner ε v g * exists_real_invertible_intertwiner ε (paired_branch_step ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem paired_branch_step_one_1 (hW : finite_norm_bound_2) (v : V) : paired_branch_step ε v 1 = v := (hW d V ε v).2.1

private theorem intertwiner_one (hW : finite_norm_bound_2) (v : V) : exists_real_invertible_intertwiner ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem branch_step_intertwiner (hW : finite_norm_bound_2) (v : V) (g : Order.DirectionalValuationData (d + 2)) :
    paired_branch_step ε v (exists_real_invertible_intertwiner ε v g) = paired_branch_step ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

private theorem vertex_map_idempotent (hW : finite_norm_bound_2) (v : V) (g : Order.DirectionalValuationData (d + 2)) :
    exists_real_invertible_intertwiner ε v (exists_real_invertible_intertwiner ε v g) = exists_real_invertible_intertwiner ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.2.1

private theorem mem_adjoin_univ (g : Order.DirectionalValuationData (d + 2)) : g ∈ fg_adjoin_and_is_transcendence_basis Finset.univ := by
  unfold fg_adjoin_and_is_transcendence_basis
  rw [Finset.coe_univ, Set.image_univ]
  have h : Set.range (gen : Fin (d + 2) → Order.DirectionalValuationData (d + 2)) =
      Set.range (PresentedGroup.of : Fin (d + 2) → Order.DirectionalValuationData (d + 2)) := rfl
  rw [h, PresentedGroup.closure_range_of]
  exact Subgroup.mem_top g

private theorem branch_step_inverse (hW : finite_norm_bound_2) (u : V) (g : Order.DirectionalValuationData (d + 2)) :
    paired_branch_step ε (paired_branch_step ε u g) g⁻¹ = u := by
  rw [← paired_branch_step_mul_2 hW, mul_inv_cancel, paired_branch_step_one_1 hW]

private theorem intertwiner_inverse_step (hW : finite_norm_bound_2) (u : V) (g : Order.DirectionalValuationData (d + 2)) :
    exists_real_invertible_intertwiner ε (paired_branch_step ε u g) g⁻¹ = (exists_real_invertible_intertwiner ε u g)⁻¹ := by
  have h := directional_derivative_mul hW (ε := ε) u g g⁻¹
  rw [mul_inv_cancel, intertwiner_one hW] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem intertwiner_mul_right (hW : finite_norm_bound_2) (v : V) (g h : Order.DirectionalValuationData (d + 2)) :
    exists_real_invertible_intertwiner ε v (exists_real_invertible_intertwiner ε v g * h) = exists_real_invertible_intertwiner ε v (g * h) := by
  rw [directional_derivative_mul hW, directional_derivative_mul hW v g, branch_step_intertwiner hW, vertex_map_idempotent hW]

private theorem intertwiner_mul (hW : finite_norm_bound_2) {v : V} {g : Order.DirectionalValuationData (d + 2)}
    (hg : paired_branch_step ε v g = v) (h : Order.DirectionalValuationData (d + 2)) : exists_real_invertible_intertwiner ε v (g * h) = exists_real_invertible_intertwiner ε v g * exists_real_invertible_intertwiner ε v h := by
  rw [directional_derivative_mul hW, hg]

private theorem transform_mul_assoc (hW : finite_norm_bound_2) {v : V} {x : Order.DirectionalValuationData (d + 2)}
    (hx : paired_branch_step ε v x = v) (y z : Order.DirectionalValuationData (d + 2)) :
    exists_real_invertible_intertwiner ε v (x * exists_real_invertible_intertwiner ε v y * z) = exists_real_invertible_intertwiner ε v (x * y * z) := by
  rw [mul_assoc, mul_assoc, intertwiner_mul hW hx, intertwiner_mul hW hx, intertwiner_mul_right hW]

private theorem intertwiner_congr (hW : finite_norm_bound_2) {v : V} {x y g : Order.DirectionalValuationData (d + 2)}
    (h : exists_real_invertible_intertwiner ε v (x * g) = exists_real_invertible_intertwiner ε v (y * g)) : exists_real_invertible_intertwiner ε v x = exists_real_invertible_intertwiner ε v y := by
  have h1 : paired_branch_step ε (paired_branch_step ε v x) g = paired_branch_step ε (paired_branch_step ε v y) g := by
    rw [← paired_branch_step_mul_2 hW, ← paired_branch_step_mul_2 hW, ← branch_step_intertwiner hW v (x * g), h, branch_step_intertwiner hW]
  have hd : paired_branch_step ε v x = paired_branch_step ε v y :=
    calc paired_branch_step ε v x = paired_branch_step ε (paired_branch_step ε (paired_branch_step ε v x) g) g⁻¹ := (branch_step_inverse hW _ g).symm
      _ = paired_branch_step ε (paired_branch_step ε (paired_branch_step ε v y) g) g⁻¹ := by rw [h1]
      _ = paired_branch_step ε v y := branch_step_inverse hW _ g
  rw [directional_derivative_mul hW, directional_derivative_mul hW, hd] at h
  exact mul_right_cancel h

private theorem intertwiner_iff_uniform_criterion (hW : finite_norm_bound_2) {v : V} {g : Order.DirectionalValuationData (d + 2)} :
    uniform_polynomial_criterion ε .univ v (exists_real_invertible_intertwiner ε v g) ↔ uniform_polynomial_criterion ε .univ v g := by
  simp only [uniform_polynomial_criterion, vertex_map_idempotent hW]

private theorem criterion_mul_integer_power (hW : finite_norm_bound_2) {v : V} {x : Order.DirectionalValuationData (d + 2)}
    (hx : uniform_polynomial_criterion ε .univ v x) (m : ℤ) : uniform_polynomial_criterion ε .univ v (x * δ ^ m) := by
  intro n hn
  apply hx (n - m)
  apply intertwiner_congr hW (g := δ ^ m)
  rw [hn, ← zpow_add, sub_add_cancel]

private theorem uniform_criterion_of_fixed_step (hW : finite_norm_bound_2) {v : V} {x : Order.DirectionalValuationData (d + 2)}
    (hx : uniform_polynomial_criterion ε .univ v x) {m : ℤ} (hm : paired_branch_step ε v (δ ^ m) = v) : uniform_polynomial_criterion ε .univ v (δ ^ m * x) := by
  intro n hn
  apply hx (n - m)
  have e : exists_real_invertible_intertwiner ε v (δ ^ n) = exists_real_invertible_intertwiner ε v (δ ^ m) * exists_real_invertible_intertwiner ε v (δ ^ (n - m)) := by
    rw [← intertwiner_mul hW hm, ← zpow_add]
    congr 2
    omega
  rw [intertwiner_mul hW hm, e] at hn
  exact mul_left_cancel hn

private theorem paired_branch_zpow_fixed (hW : finite_norm_bound_2) {g : Order.DirectionalValuationData (d + 2)}
    (hg : ∀ u : V, paired_branch_step ε u g = u) (m : ℤ) (u : V) : paired_branch_step ε u (g ^ m) = u := by
  have h_le_4874 : paired_branch_step ε u g⁻¹ = u := by
    have h := branch_step_inverse hW (ε := ε) u g
    rwa [hg] at h
  induction m with
  | zero => rw [zpow_zero, paired_branch_step_one_1 hW]
  | succ n ih => rw [zpow_add_one, paired_branch_step_mul_2 hW, ih, hg]
  | pred n ih => rw [zpow_sub_one, paired_branch_step_mul_2 hW, ih, h_le_4874]

private theorem paired_branch_card_pow_fixed (hW : finite_norm_bound_2) (hR : edge_family_condition_1 ε) (u : V) :
    paired_branch_step ε u (δ ^ Fintype.card V) = u := by
  classical
  let σ : Equiv.Perm V :=
    { toFun := fun w => paired_branch_step ε w δ
      invFun := fun w => paired_branch_step ε w δ⁻¹
      left_inv := fun w => branch_step_inverse hW w _
      right_inv := fun w => by simpa using branch_step_inverse hW (ε := ε) w δ⁻¹ }
  have ten_101 : ∀ (n : ℕ) (w : V), paired_branch_step ε w (δ ^ n) = (σ ^ n) w := by
    intro n
    induction n with
    | zero => intro w; rw [pow_zero, pow_zero, paired_branch_step_one_1 hW]; rfl
    | succ n ih =>
      intro w
      rw [show (δ : Order.DirectionalValuationData (d + 2)) ^ (n + 1) = δ * δ ^ n from pow_succ' _ _,
        show σ ^ (n + 1) = σ ^ n * σ from pow_succ _ _, paired_branch_step_mul_2 hW, ih, Equiv.Perm.mul_apply]
      rfl
  have h_mem_439 : MulAction.orbit (Subgroup.zpowers σ) u = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    obtain ⟨n, hn⟩ := hR u w
    exact ⟨⟨σ ^ n, Subgroup.pow_mem _ (Subgroup.mem_zpowers σ) n⟩, by rw [← hn, ten_101]; rfl⟩
  have h_loc_10951 : Fintype.card (MulAction.orbit (Subgroup.zpowers σ) u) = Fintype.card V :=
    Fintype.card_congr ((Set.equivOfEq h_mem_439).trans (Equiv.Set.univ V))
  have stable_subspace_of_commuting_span : Function.minimalPeriod (σ • ·) u = Fintype.card V := by
    rw [MulAction.minimalPeriod_eq_card, h_loc_10951]
  have h := (MulAction.pow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := u)
    (n := Fintype.card V)).mpr (by rw [stable_subspace_of_commuting_span])
  rw [ten_101]
  exact h

private theorem intertwiner_translate_eq_one (h_loc_17609 : ProjectiveKobayashiChain) {u : V} {h : Order.DirectionalValuationData (d + 2)}
    (hh : uniform_polynomial_criterion ε .univ u h) {m : ℤ} (hm : 0 < m) :
    exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε u h) (exists_real_invertible_intertwiner ε u (h * δ ^ m)) = 1 := by
  lift m to ℕ using hm.le
  rw [zpow_natCast]
  exact (((h_loc_17609 d V ε Finset.univ u).2 h (mem_adjoin_univ h) hh).2.2.1 m (by exact_mod_cast hm)).2

private theorem intertwiner_pairing_eq_one (h_loc_17609 : ProjectiveKobayashiChain) {u : V} {h : Order.DirectionalValuationData (d + 2)}
    (hh : uniform_polynomial_criterion ε .univ u h) (g : Order.DirectionalValuationData (d + 2)) :
    ∀ᶠ n : ℕ in Filter.atTop, exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε u (δ ^ n * g)) (exists_real_invertible_intertwiner ε u h) = 1 :=
  ((h_loc_17609 d V ε Finset.univ u).2 h (mem_adjoin_univ h) hh).2.2.2.1 g

private theorem kobayashi_chain_comparison (h_loc_17609 : ProjectiveKobayashiChain) {u : V} {g h : Order.DirectionalValuationData (d + 2)}
    (hg : uniform_polynomial_criterion ε .univ u g) (hh : uniform_polynomial_criterion ε .univ u h) (n : ℤ) {w : V} (hw : paired_branch_step ε w (δ ^ n) = u) :
    exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε w (δ ^ n * g)) (exists_real_invertible_intertwiner ε w (δ ^ n * h)) =
      exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε u g) (exists_real_invertible_intertwiner ε u h) :=
  ((h_loc_17609 d V ε Finset.univ u).2 h (mem_adjoin_univ h) hh).2.2.2.2 g (mem_adjoin_univ g) hg n w hw

private theorem fixed_intertwiner_criterion (hW : finite_norm_bound_2) (h_loc_17609 : ProjectiveKobayashiChain)
    (hinv : ∀ g : Order.DirectionalValuationData (d + 2), set_pow_induction_1 g⁻¹ = -set_pow_induction_1 g) {k : ℤ}
    (hk : ∀ u : V, paired_branch_step ε u (δ ^ k) = u) {v : V} {a b : Order.DirectionalValuationData (d + 2)}
    (ha : exists_real_invertible_intertwiner ε v a = a) (hao : uniform_polynomial_criterion ε .univ v a) (hb : exists_real_invertible_intertwiner ε v b = b)
    (hab : ∀ m : ℤ, b ≠ exists_real_invertible_intertwiner ε v (a * δ ^ m)) :
    exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε v (a * δ ^ k)) b = exists_involution_transversal set_pow_induction_1 a b := by
  obtain ⟨w, hw⟩ : ∃ w, paired_branch_step ε v a = w := ⟨_, rfl⟩
  have hk' : paired_branch_step ε w (δ ^ (-k)) = w := by
    have h := branch_step_inverse hW (ε := ε) w (δ ^ k)
    rwa [hk, ← zpow_neg] at h
  have hneg : exists_real_invertible_intertwiner ε w (δ ^ (-k)) = (exists_real_invertible_intertwiner ε w (δ ^ k))⁻¹ := by
    have h := intertwiner_inverse_step hW (ε := ε) w (δ ^ k)
    rwa [hk, ← zpow_neg] at h
  have h_le_4089 : exists_real_invertible_intertwiner ε w a⁻¹ = a⁻¹ := by rw [← hw, intertwiner_inverse_step hW, ha]
  have h_loc_24226 : paired_branch_step ε w a⁻¹ = v := by rw [← hw, branch_step_inverse hW]
  have hab' : exists_real_invertible_intertwiner ε w (a⁻¹ * b) = a⁻¹ * b := by rw [directional_derivative_mul hW, h_le_4089, h_loc_24226, hb]
  have e1 : (exists_real_invertible_intertwiner ε v (a * δ ^ k))⁻¹ = exists_real_invertible_intertwiner ε w (δ ^ (-k) * a⁻¹) := by
    rw [intertwiner_mul hW hk', hneg, h_le_4089, directional_derivative_mul hW, ha, hw, mul_inv_rev]
  have e2 : (exists_real_invertible_intertwiner ε v (a * δ ^ k))⁻¹ * b = exists_real_invertible_intertwiner ε w (δ ^ (-k) * (a⁻¹ * b)) := by
    rw [e1, intertwiner_mul hW hk', intertwiner_mul hW hk', h_le_4089, hab', mul_assoc]
  have h_le_1058 : uniform_polynomial_criterion ε .univ w a⁻¹ := by
    intro n hn
    rw [h_le_4089] at hn
    have hd : paired_branch_step ε w (δ ^ n) = v := by rw [← branch_step_intertwiner hW w (δ ^ n), ← hn, h_loc_24226]
    have h2 := intertwiner_inverse_step hW (ε := ε) w (δ ^ n)
    rw [hd, ← zpow_neg, ← hn, inv_inv] at h2
    exact hao (-n) (by rw [ha, h2])
  have h_loc_17390 : uniform_polynomial_criterion ε .univ w (a⁻¹ * b) := by
    intro n hn
    rw [hab'] at hn
    apply hab n
    rw [directional_derivative_mul hW, ha, hw, ← hn, mul_inv_cancel_left]
  have step := kobayashi_chain_comparison h_loc_17609 h_le_1058 h_loc_17390 (-k) hk'
  rw [h_le_4089, hab', transversal_inv_mul hinv] at step
  have h3 := transversal_inv_mul hinv (exists_real_invertible_intertwiner ε v (a * δ ^ k)) b
  rw [e2, e1, step] at h3
  omega

private theorem intertwiner_fixed_of_uniform (hW : finite_norm_bound_2) (h_loc_17609 : ProjectiveKobayashiChain) {e : Order.DirectionalValuationData (d + 2)}
    (hC : NormalizedGroupWeight set_pow_induction_1 e) {k : ℤ} (hk : ∀ u : V, paired_branch_step ε u (δ ^ k) = u)
    {v : V} {a b : Order.DirectionalValuationData (d + 2)} (ha : exists_real_invertible_intertwiner ε v a = a) (hao : uniform_polynomial_criterion ε .univ v a)
    (hb : exists_real_invertible_intertwiner ε v b = b) (hbo : uniform_polynomial_criterion ε .univ v b) (hab : exists_involution_transversal set_pow_induction_1 a b = 1) :
    exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε v (a * δ ^ k)) (exists_real_invertible_intertwiner ε v (b * δ ^ k)) = 1 := by
  by_cases hrel : ∃ m : ℤ, b = exists_real_invertible_intertwiner ε v (a * δ ^ m)
  · obtain ⟨m, hm⟩ := hrel
    have hm0 : 0 < m := by
      rcases lt_trichotomy m 0 with h | h | h
      · exfalso
        have hba : a = exists_real_invertible_intertwiner ε v (b * δ ^ (-m)) := by
          rw [hm, intertwiner_mul_right hW, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one, ha]
        have h4 := intertwiner_translate_eq_one h_loc_17609 hbo (neg_pos.mpr h)
        rw [hb, ← hba, group_form_swap hC.inv] at h4
        omega
      · subst h
        rw [zpow_zero, mul_one, ha] at hm
        subst hm
        rw [group_pairing_self hC.inv] at hab
        omega
      · exact h
    have h4 := intertwiner_translate_eq_one h_loc_17609 (criterion_mul_integer_power hW hao k) hm0
    have e : exists_real_invertible_intertwiner ε v (a * δ ^ k * δ ^ m) = exists_real_invertible_intertwiner ε v (b * δ ^ k) := by
      rw [hm, intertwiner_mul_right hW]
      congr 1
      rw [mul_assoc, mul_assoc, ← zpow_add, ← zpow_add, add_comm k m]
    rwa [e] at h4
  · simp only [not_exists] at hrel
    have h1 : ∀ m : ℤ, exists_real_invertible_intertwiner ε v (b * δ ^ k) ≠ exists_real_invertible_intertwiner ε v (a * δ ^ m) := by
      intro m hm
      apply hrel (m - k)
      rw [← hb]
      apply intertwiner_congr hW (g := δ ^ k)
      rw [hm, mul_assoc, ← zpow_add, sub_add_cancel]
    have h2 : ∀ m : ℤ, a ≠ exists_real_invertible_intertwiner ε v (b * δ ^ m) := by
      intro m hm
      apply hrel (-m)
      rw [hm, intertwiner_mul_right hW, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one, hb]
    rw [fixed_intertwiner_criterion hW h_loc_17609 hC.inv hk ha hao (vertex_map_idempotent hW v _) h1,
      group_form_swap hC.inv, fixed_intertwiner_criterion hW h_loc_17609 hC.inv hk hb hbo ha h2,
      group_form_swap hC.inv, neg_neg, hab]

end Walks

private abbrev incident_edge_index {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin (d + 2) → Sym2 V) (v : V) :
    Type :=
  {t : Order.DirectionalValuationData (d + 2) // exists_real_invertible_intertwiner ε v t = t ∧ uniform_polynomial_criterion ε .univ v t}

theorem finite_family_card_bound_3 : existence_condition_8 := by
  intro differential_membership_iff d V _ _ ε v hR
  have h_loc_5865 := differential_membership_iff.initial_condition_8
  have h_loc_4470 := differential_membership_iff.compatibility_condition_28
  have hW := differential_membership_iff.compatibility_condition_15
  have h_loc_10639 := differential_membership_iff.number_field_abs_val_condition_1
  have h_loc_17609 := differential_membership_iff.chain
  classical
  have hC : NormalizedGroupWeight (set_pow_induction_1 (d := d + 2)) δ := h_loc_4470 d
  obtain ⟨k, h_arg_1200⟩ : ∃ k : ℤ, (Fintype.card V : ℤ) = k := ⟨_, rfl⟩
  have hfix : ∀ (m : ℤ) (u : V), paired_branch_step ε u (δ ^ (k * m)) = u := by
    intro m u
    rw [← h_arg_1200, zpow_mul, zpow_natCast]
    exact paired_branch_zpow_fixed hW (paired_branch_card_pow_fixed hW hR) m u
  have hk : ∀ u : V, paired_branch_step ε u (δ ^ k) = u := fun u => by simpa using hfix 1 u
  have hk' : ∀ u : V, paired_branch_step ε u (δ ^ (-k)) = u := fun u => by simpa using hfix (-1) u
  have h_lt_380 : 0 < k := by
    rw [← h_arg_1200]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
  have eva_108 : ∀ t : incident_edge_index ε v, t.1 ≠ 1 := fun t h => t.2.2 0 (by rw [h, zpow_zero])
  have h_loc_17072 : IsStrictTotalOrder (incident_edge_index ε v) (fun a b => exists_involution_transversal set_pow_induction_1 a.1 b.1 = 1) :=
    { trichotomous := fun a b hab hba => by
        by_contra hab'
        rcases transversal_eq_one_or_reverse hC (eva_108 a) (eva_108 b) (fun h => hab' (Subtype.ext h)) with h | h
        · exact hab h
        · exact hba h
      irrefl := fun a h => by
        rw [group_pairing_self hC.inv] at h
        omega
      trans := fun a b c hab hbc => transversal_relation_transitive hC (eva_108 a) (eva_108 c) hab hbc }
  let _ : LinearOrder (incident_edge_index ε v) :=
    linearOrderOfSTO (fun a b : incident_edge_index ε v => exists_involution_transversal set_pow_induction_1 a.1 b.1 = 1)
  have hlt : ∀ a b : incident_edge_index ε v, a < b ↔ exists_involution_transversal set_pow_induction_1 a.1 b.1 = 1 := fun _ _ => Iff.rfl
  have h_loc_5808 : ∀ t : incident_edge_index ε v, uniform_polynomial_criterion ε .univ v (δ ^ (-k) * t.1 * δ ^ k) := fun t => by
    rw [mul_assoc]
    exact uniform_criterion_of_fixed_step hW (criterion_mul_integer_power hW t.2.2 k) (hk' v)
  let valuation_subring_coordinate_criterion : incident_edge_index ε v → incident_edge_index ε v := fun t =>
    ⟨exists_real_invertible_intertwiner ε v (δ ^ (-k) * t.1 * δ ^ k), vertex_map_idempotent hW _ _, (intertwiner_iff_uniform_criterion hW).mpr (h_loc_5808 t)⟩
  have h_loc_22553 : ∀ t, (valuation_subring_coordinate_criterion t).1 = exists_real_invertible_intertwiner ε v (δ ^ (-k) * t.1 * δ ^ k) := fun _ => rfl
  have hsplit : ∀ t : incident_edge_index ε v,
      exists_real_invertible_intertwiner ε v (δ ^ (-k) * t.1 * δ ^ k) = exists_real_invertible_intertwiner ε v (δ ^ (-k) * exists_real_invertible_intertwiner ε v (t.1 * δ ^ k)) := fun t => by
    rw [mul_assoc, intertwiner_mul hW (hk' v), intertwiner_mul hW (hk' v), vertex_map_idempotent hW]
  have h_loc_7751 : StrictMono valuation_subring_coordinate_criterion := by
    intro a b hab
    rw [hlt] at hab ⊢
    rw [h_loc_22553, h_loc_22553, hsplit, hsplit, kobayashi_chain_comparison h_loc_17609 ((intertwiner_iff_uniform_criterion hW).mpr (criterion_mul_integer_power hW a.2.2 k))
      ((intertwiner_iff_uniform_criterion hW).mpr (criterion_mul_integer_power hW b.2.2 k)) (-k) (hk' v), vertex_map_idempotent hW, vertex_map_idempotent hW]
    exact intertwiner_fixed_of_uniform hW h_loc_17609 hC hk a.2.1 a.2.2 b.2.1 b.2.2 hab
  have h_surj_11 : Function.Surjective valuation_subring_coordinate_criterion := by
    intro t
    have hoff : uniform_polynomial_criterion ε .univ v (δ ^ k * t.1 * δ ^ (-k)) := by
      rw [mul_assoc]
      exact uniform_criterion_of_fixed_step hW (criterion_mul_integer_power hW t.2.2 (-k)) (hk v)
    refine ⟨⟨exists_real_invertible_intertwiner ε v (δ ^ k * t.1 * δ ^ (-k)), vertex_map_idempotent hW _ _, (intertwiner_iff_uniform_criterion hW).mpr hoff⟩,
      Subtype.ext ?_⟩
    show exists_real_invertible_intertwiner ε v (δ ^ (-k) * exists_real_invertible_intertwiner ε v (δ ^ k * t.1 * δ ^ (-k)) * δ ^ k) = t.1
    rw [transform_mul_assoc hW (hk' v)]
    have e : (δ : Order.DirectionalValuationData (d + 2)) ^ (-k) * (δ ^ k * t.1 * δ ^ (-k)) * δ ^ k = t.1 := by group
    rw [e, t.2.1]
  have h_loc_11490 : ∀ (n : ℕ) (t : incident_edge_index ε v),
      (valuation_subring_coordinate_criterion^[n] t).1 = exists_real_invertible_intertwiner ε v (δ ^ (k * -(n : ℤ)) * t.1 * δ ^ (k * n)) := by
    intro n
    induction n with
    | zero => intro t; simp [t.2.1]
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply', h_loc_22553, ih, transform_mul_assoc hW (hk' v)]
      congr 1
      push_cast
      group
  have h_loc_11972 : ∀ s t : incident_edge_index ε v, ∃ n : ℕ, t < valuation_subring_coordinate_criterion^[n] s := by
    intro s t
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (intertwiner_pairing_eq_one h_loc_17609 s.2.2 t.1)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = K + 1 := ⟨_, rfl⟩
    refine ⟨n, ?_⟩
    have hp : paired_branch_step ε v (δ ^ (k * (n : ℤ))) = v := hfix _ v
    have hq : paired_branch_step ε v (δ ^ (k * -(n : ℤ))) = v := hfix _ v
    have h_loc_5236 : uniform_polynomial_criterion ε .univ v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))) := by
      rw [mul_assoc]
      exact uniform_criterion_of_fixed_step hW (criterion_mul_integer_power hW t.2.2 _) hp
    let t₀ : incident_edge_index ε v := ⟨exists_real_invertible_intertwiner ε v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))),
      vertex_map_idempotent hW _ _, (intertwiner_iff_uniform_criterion hW).mpr h_loc_5236⟩
    let a : incident_edge_index ε v := ⟨exists_real_invertible_intertwiner ε v (δ ^ (k * (n : ℤ)) * t.1), vertex_map_idempotent hW _ _,
      (intertwiner_iff_uniform_criterion hW).mpr (uniform_criterion_of_fixed_step hW t.2.2 hp)⟩
    have hpos : 0 < k * (n : ℤ) := mul_pos h_lt_380 (by omega)
    have h1 : t₀ < a := by
      rw [hlt]
      have h4 := intertwiner_translate_eq_one h_loc_17609 ((intertwiner_iff_uniform_criterion hW).mpr h_loc_5236) hpos
      rw [vertex_map_idempotent hW, intertwiner_mul_right hW] at h4
      have e : exists_real_invertible_intertwiner ε v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ)) * δ ^ (k * (n : ℤ))) =
          exists_real_invertible_intertwiner ε v (δ ^ (k * (n : ℤ)) * t.1) := by
        congr 1
        group
      rw [e] at h4
      exact h4
    have h2 : a < s := by
      rw [hlt]
      have hle : K ≤ Fintype.card V * n := by
        have := Fintype.card_pos_iff.mpr ⟨v⟩
        rw [hn]
        nlinarith
      have h4 := hK _ hle
      have e : (δ : Order.DirectionalValuationData (d + 2)) ^ (k * (n : ℤ)) = δ ^ (Fintype.card V * n) := by
        rw [← h_arg_1200, ← Nat.cast_mul, zpow_natCast]
      rw [s.2.1] at h4
      show exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε v (δ ^ (k * (n : ℤ)) * t.1)) s.1 = 1
      rw [e]
      exact h4
    have h3 : valuation_subring_coordinate_criterion^[n] t₀ = t := by
      apply Subtype.ext
      rw [h_loc_11490]
      show exists_real_invertible_intertwiner ε v (δ ^ (k * -(n : ℤ)) * exists_real_invertible_intertwiner ε v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))) *
        δ ^ (k * (n : ℤ))) = t.1
      rw [transform_mul_assoc hW hq]
      have e : (δ : Order.DirectionalValuationData (d + 2)) ^ (k * -(n : ℤ)) *
          (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))) * δ ^ (k * (n : ℤ)) = t.1 := by
        group
      rw [e, t.2.1]
    rw [← h3]
    exact (h_loc_7751.iterate n) (h1.trans h2)
  let h_loc_24715 : incident_edge_index ε v ≃o incident_edge_index ε v := StrictMono.orderIsoOfSurjective valuation_subring_coordinate_criterion h_loc_7751 h_surj_11
  obtain ⟨c, hc, hcz, hcg⟩ := h_loc_5865 (incident_edge_index ε v) h_loc_24715 h_loc_11972
  refine ⟨c, hc, fun s t t' ht => ?_, fun φ hφ s t s' t' hs ht => ?_⟩
  · have e : t' = h_loc_24715 t := by
      apply Subtype.ext
      rw [ht]
      show _ = exists_real_invertible_intertwiner ε v (δ ^ (-k) * t.1 * δ ^ k)
      rw [← h_arg_1200, zpow_neg, zpow_natCast]
    rw [e, hcz]
  · have nonvanishing_on_closed_ball_of_frequently := (h_loc_10639 d V ε).2.1 φ ε hφ
    have h_loc_20300 : ∀ u : incident_edge_index ε v, uniform_polynomial_criterion ε .univ v (exists_real_invertible_intertwiner ε v (φ u.1)) := fun u =>
      (intertwiner_iff_uniform_criterion hW).mpr ((nonvanishing_on_closed_ball_of_frequently.2.2 v u.1).2.mpr u.2.2)
    let f : incident_edge_index ε v → incident_edge_index ε v := fun u => ⟨exists_real_invertible_intertwiner ε v (φ u.1), vertex_map_idempotent hW _ _, h_loc_20300 u⟩
    have hf : StrictMono f := by
      intro a b hab
      rw [hlt] at hab ⊢
      show exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε v (φ a.1)) (exists_real_invertible_intertwiner ε v (φ b.1)) = 1
      rw [(hφ.2 v a.1).2.2 b.1, a.2.1, b.2.1]
      exact hab
    have h_ne_zero_1024 : ∀ m : ℤ, φ (δ ^ m) = δ ^ m := fun m => by rw [map_zpow, hφ.1]
    have hfz : ∀ u, f (h_loc_24715 u) = h_loc_24715 (f u) := by
      intro u
      apply Subtype.ext
      show exists_real_invertible_intertwiner ε v (φ (exists_real_invertible_intertwiner ε v (δ ^ (-k) * u.1 * δ ^ k))) =
        exists_real_invertible_intertwiner ε v (δ ^ (-k) * exists_real_invertible_intertwiner ε v (φ u.1) * δ ^ k)
      rw [transform_mul_assoc hW (hk' v),
        ((nonvanishing_on_closed_ball_of_frequently.2.2 v (exists_real_invertible_intertwiner ε v (δ ^ (-k) * u.1 * δ ^ k))).1 (δ ^ (-k) * u.1 * δ ^ k)).mpr
          (vertex_map_idempotent hW _ _), map_mul, map_mul, h_ne_zero_1024, h_ne_zero_1024]
    have eval_sum_smul_basis : s' = f s := Subtype.ext hs
    have exists_unique_adic_variable_lift : t' = f t := Subtype.ext ht
    rw [eval_sum_smul_basis, exists_unique_adic_variable_lift]
    exact hcg f hf hfz s t

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
