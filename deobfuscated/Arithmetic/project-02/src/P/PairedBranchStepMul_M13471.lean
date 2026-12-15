import P.ModelLiftingPrinciples_M72197

open Filter w_arith.PolynomialLinearAlgebra_1.Order

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds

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

private theorem transversal_one_left (hinv : ∀ g, W g⁻¹ = -W g) (g : Γ) : exists_involution_transversal W 1 g = 0 := by
  unfold exists_involution_transversal
  rw [inv_one, one_mul, eq_zero_at_one_of_inv_neg hinv]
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

private theorem normalized_weight_le_one {e : Γ} (hC : NormalizedGroupWeight W e) (a b : Γ) : exists_involution_transversal W a b ≤ 1 := by
  by_cases ha : a = 1
  · subst ha
    rw [transversal_one_left hC.inv]
    omega
  by_cases hb : b = 1
  · subst hb
    unfold exists_involution_transversal
    rw [mul_one, hC.inv, eq_zero_at_one_of_inv_neg hC.inv]
    omega
  by_cases hab : a = b
  · subst hab
    rw [group_pairing_self hC.inv]
    omega
  rcases hC.unit a b ha hb hab with h | h <;> omega

end Orientation

section CMFieldProperties_1

variable {d : ℕ}

private theorem list_product_append (l l' : List (Fin d)) : exists_eventual_affine_exponent (l ++ l') = exists_eventual_affine_exponent l * exists_eventual_affine_exponent l' := by
  simp [exists_eventual_affine_exponent]

private theorem mul_mem_add_closure_1 (a : Fin d) : gen a * gen a = 1 := by
  rw [gen, PresentedGroup.of, ← map_mul]
  exact PresentedGroup.one_of_mem ⟨a, rfl⟩

private theorem exponent_append (y : List (Fin d)) : ∀ x : List (Fin d), CompatibleValuationFamily x → CompatibleValuationFamily y →
    ∃ x₁ x₂ y₂, x = x₁ ++ x₂ ∧ x₂.length ≤ y.length ∧ CompatibleValuationFamily (x₁ ++ y₂) ∧
      exists_eventual_affine_exponent (x₁ ++ y₂) = exists_eventual_affine_exponent x * exists_eventual_affine_exponent y := by
  induction y with
  | nil => intro x hx _; exact ⟨x, [], [], by simp, by simp, by simpa using hx, by simp [exists_eventual_affine_exponent]⟩
  | cons a y ih =>
    intro x hx hy
    have hy' : CompatibleValuationFamily y := hy.tail
    by_cases hl : x.getLast? = some a
    · obtain ⟨x₀, rfl⟩ := List.getLast?_eq_some_iff.1 hl
      have hx₀ : CompatibleValuationFamily x₀ := (List.isChain_append.1 hx).1
      obtain ⟨x₁, x₂, y₂, h1, h2, h3, h4⟩ := ih x₀ hx₀ hy'
      refine ⟨x₁, x₂ ++ [a], y₂, by simp [h1], by simp; omega, h3, ?_⟩
      rw [h4, list_product_append, show a :: y = [a] ++ y from rfl, list_product_append]
      simp only [exists_eventual_affine_exponent, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [mul_assoc, ← mul_assoc (gen a), mul_mem_add_closure_1, one_mul]
    · refine ⟨x, [], a :: y, by simp, by simp, ?_, by simp [list_product_append]⟩
      rw [CompatibleValuationFamily, List.isChain_append]
      refine ⟨hx, hy, ?_⟩
      intro u hu v wed_100 eva_108
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at wed_100
      subst wed_100 eva_108
      exact hl hu

private theorem bounded_length_transversal (hN : BoundedIntegralPolynomialData) (hB : PolynomialIdentityWitness) (P x : ℕ → Order.DirectionalValuationData (d + 2))
    (H : Order.DirectionalValuationData (d + 2)) (L : ℕ) (hP : Function.Injective P)
    (h_loc_14008 : ∀ n, 0 < n → exists_involution_transversal set_pow_induction_1 (P n) H = 1) (hx : ∀ n, (exists_extension_matrix_data (x n)).length ≤ L) :
    ∀ᶠ n in atTop, exists_involution_transversal set_pow_induction_1 (P n * x n) H = 1 := by
  have exists_bounded_lattice_generators_1 : ∀ g : Order.DirectionalValuationData (d + 2), CompatibleValuationFamily (exists_extension_matrix_data g) ∧ exists_eventual_affine_exponent (exists_extension_matrix_data g) = g := fun g =>
    Classical.epsilon_spec (p := fun l => CompatibleValuationFamily l ∧ exists_eventual_affine_exponent l = g) (hN (d + 2) g).exists
  have hlen : ∀ᶠ n in atTop, (exists_extension_matrix_data H).length + L < (exists_extension_matrix_data (P n)).length := by
    have hinj : Function.Injective fun n => exists_extension_matrix_data (P n) := fun a b e => hP (by
      rw [← (exists_bounded_lattice_generators_1 (P a)).2, ← (exists_bounded_lattice_generators_1 (P b)).2]
      exact congrArg exists_eventual_affine_exponent e)
    have hfin : {n | (exists_extension_matrix_data (P n)).length ≤ (exists_extension_matrix_data H).length + L}.Finite :=
      (List.finite_length_le (Fin (d + 2)) _).preimage hinj.injOn
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [hfin.eventually_cofinite_notMem] with n hn
    simp only [not_le] at hn
    exact hn
  filter_upwards [hlen, eventually_gt_atTop 0] with n hn hpos
  obtain ⟨h_loc_18163, hpW⟩ := exists_bounded_lattice_generators_1 (P n)
  obtain ⟨h_loc_23855, h_le_1814⟩ := exists_bounded_lattice_generators_1 H
  obtain ⟨h_monic_15, hqW⟩ := exists_bounded_lattice_generators_1 (x n)
  obtain ⟨-, -, -, hsplit, exists_linear_derivation_matrix⟩ := hB (d + 2)
  obtain ⟨x₁, x₂, y₂, hx12, hx2, h_loc_10644, hw⟩ := exponent_append (exists_extension_matrix_data (x n)) (exists_extension_matrix_data (P n)) h_loc_18163 h_monic_15
  obtain ⟨u, v', w', hp, hm, hhead⟩ := hsplit (exists_extension_matrix_data (P n)) (exists_extension_matrix_data H)
  have l1 := congrArg List.length hx12
  have exists_square_decomposition_of_quartic := congrArg List.length hm
  have exi_119 := congrArg List.length hp
  have hxn := hx n
  simp only [List.length_append] at l1 exists_square_decomposition_of_quartic exi_119
  obtain ⟨a, v'', rfl⟩ : ∃ a v'', v' = a :: v'' := by
    cases v' with
    | nil => simp at exi_119; omega
    | cons a v'' => exact ⟨a, v'', rfl⟩
  have hpre : (u ++ [a]) <+: x₁ := by
    apply List.prefix_of_prefix_length_le (l₃ := exists_extension_matrix_data (P n))
    · rw [hp]
      exact ⟨v'', by simp⟩
    · rw [hx12]
      exact List.prefix_append _ _
    · simp only [List.length_append, List.length_singleton]
      omega
  obtain ⟨t, ht⟩ := hpre
  have hxy : x₁ ++ y₂ = u ++ a :: (t ++ y₂) := by
    rw [← ht]
    simp
  have e1 := exists_linear_derivation_matrix u (a :: v'') w' (hp ▸ h_loc_18163) (hm ▸ h_loc_23855) hhead
  have e2 := exists_linear_derivation_matrix u (a :: (t ++ y₂)) w' (hxy ▸ h_loc_10644) (hm ▸ h_loc_23855) fun b hb => hhead b (by simpa using hb)
  have hX : exists_eventual_affine_exponent (u ++ a :: (t ++ y₂)) = P n * x n := by
    rw [← hxy, hw, hpW, hqW]
  calc exists_involution_transversal set_pow_induction_1 (P n * x n) H = exists_involution_transversal set_pow_induction_1 (exists_eventual_affine_exponent (u ++ a :: (t ++ y₂))) (exists_eventual_affine_exponent (u ++ w')) := by
        rw [hX, ← hm, h_le_1814]
    _ = exists_involution_transversal set_pow_induction_1 (exists_eventual_affine_exponent (u ++ a :: v'')) (exists_eventual_affine_exponent (u ++ w')) := by
        rw [e2, e1]
        rfl
    _ = exists_involution_transversal set_pow_induction_1 (P n) H := by rw [← hp, hpW, ← hm, h_le_1814]
    _ = 1 := h_loc_14008 n hpos

end CMFieldProperties_1

section Walks

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V}
  {S : Finset (Fin (d + 2))}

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

private theorem branch_step_factorial_pow (hW : finite_norm_bound_2) (v : V) (g : Order.DirectionalValuationData (d + 2)) :
    paired_branch_step ε v (g ^ (Fintype.card V).factorial) = v :=
  ((hW d V ε v).2.2.2.2 g).2.2.2.2.1

private theorem branch_step_inverse (hW : finite_norm_bound_2) (u : V) (g : Order.DirectionalValuationData (d + 2)) :
    paired_branch_step ε (paired_branch_step ε u g) g⁻¹ = u := by
  rw [← paired_branch_step_mul_2 hW, mul_inv_cancel, paired_branch_step_one_1 hW]

private theorem intertwiner_inverse_step (hW : finite_norm_bound_2) (u : V) (g : Order.DirectionalValuationData (d + 2)) :
    exists_real_invertible_intertwiner ε (paired_branch_step ε u g) g⁻¹ = (exists_real_invertible_intertwiner ε u g)⁻¹ := by
  have h := directional_derivative_mul hW (ε := ε) u g g⁻¹
  rw [mul_inv_cancel, intertwiner_one hW] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem intertwiner_pow_add (hW : finite_norm_bound_2) (v : V) (g : Order.DirectionalValuationData (d + 2)) (m n : ℤ) :
    exists_real_invertible_intertwiner ε v (g ^ (m + n)) = exists_real_invertible_intertwiner ε v (g ^ m) * exists_real_invertible_intertwiner ε (paired_branch_step ε v (g ^ m)) (g ^ n) := by
  rw [zpow_add, directional_derivative_mul hW]

private theorem derivative_bound_mem_adjoin (S : Finset (Fin d)) : card_le_of_derivative_lower_bound S ∈ fg_adjoin_and_is_transcendence_basis S := by
  unfold card_le_of_derivative_lower_bound exists_eventual_affine_exponent
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using (List.mem_filter.1 hi).2, rfl⟩

private theorem closed_paired_branch_step (hW : finite_norm_bound_2) {u : V} (hu : Closed_1 ε S u) :
    Closed_1 ε S (paired_branch_step ε u (card_le_of_derivative_lower_bound S)) := by
  obtain ⟨N, hN, h1⟩ := hu
  refine ⟨N, hN, ?_⟩
  have hd : paired_branch_step ε u (card_le_of_derivative_lower_bound S ^ N) = u := by rw [← branch_step_intertwiner hW, h1, paired_branch_step_one_1 hW]
  have e : exists_real_invertible_intertwiner ε u (card_le_of_derivative_lower_bound S) * exists_real_invertible_intertwiner ε (paired_branch_step ε u (card_le_of_derivative_lower_bound S)) (card_le_of_derivative_lower_bound S ^ N) = exists_real_invertible_intertwiner ε u (card_le_of_derivative_lower_bound S) * 1 := by
    rw [← directional_derivative_mul hW, ← pow_succ', pow_succ, directional_derivative_mul hW, h1, hd, one_mul, mul_one]
  exact mul_left_cancel e

private theorem closed_paired_branch_pow (hW : finite_norm_bound_2) {u : V} (hu : Closed_1 ε S u) (k : ℕ) :
    Closed_1 ε S (paired_branch_step ε u (card_le_of_derivative_lower_bound S ^ k)) := by
  induction k with
  | zero => rwa [pow_zero, paired_branch_step_one_1 hW]
  | succ k ih =>
    rw [pow_succ, paired_branch_step_mul_2 hW]
    exact closed_paired_branch_step hW ih

private theorem closed_of_paired_branch_zpow (hW : finite_norm_bound_2) {v : V} (m : ℤ)
    (h : Closed_1 ε S (paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ m))) : Closed_1 ε S v := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast] at h
    have hK := Nat.factorial_pos (Fintype.card V)
    have hle : k ≤ k * (Fintype.card V).factorial := Nat.le_mul_of_pos_right k hK
    have e : paired_branch_step ε (paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ k)) (card_le_of_derivative_lower_bound S ^ (k * (Fintype.card V).factorial - k)) = v := by
      rw [← paired_branch_step_mul_2 hW, ← pow_add, Nat.add_sub_cancel' hle, pow_mul, branch_step_factorial_pow hW]
    have := closed_paired_branch_pow hW h (k * (Fintype.card V).factorial - k)
    rwa [e] at this
  · have e : paired_branch_step ε (paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ (-(k : ℤ)))) (card_le_of_derivative_lower_bound S ^ k) = v := by
      rw [← paired_branch_step_mul_2 hW, ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero, paired_branch_step_one_1 hW]
    have := closed_paired_branch_pow hW h k
    rwa [e] at this

private theorem branch_pow_ne (hW : finite_norm_bound_2) {v : V} (wed_100 : ¬Closed_1 ε S v) {m n : ℤ} (hmn : m < n) :
    exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ n) ≠ exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ m) := by
  intro h'
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hmn.le)
  have e : exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ m) * exists_real_invertible_intertwiner ε (paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ m)) (card_le_of_derivative_lower_bound S ^ k) =
      exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ n) := by
    rw [← directional_derivative_mul hW, ← zpow_natCast, ← hk, ← zpow_add, show m + (n - m) = n by ring]
  apply wed_100
  apply closed_of_paired_branch_zpow hW m
  exact ⟨k, by omega, mul_left_cancel (e.trans (h'.trans (mul_one _).symm))⟩

private theorem branch_pow_ne_of_bounds (hW : finite_norm_bound_2) {v : V} (wed_100 : ¬Closed_1 ε S v) {j b : ℕ} (h_loc_6251 : j < b) :
    exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ b) ≠ exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ j) := by
  have := branch_pow_ne hW wed_100 (m := j) (n := b) (by exact_mod_cast h_loc_6251)
  rwa [zpow_natCast, zpow_natCast] at this

private theorem exists_weight_bound_on_interval (hC : normalized_group_weight_for_all_degrees) (hL : field_extension_parameter_condition) (hW : finite_norm_bound_2) {w : V}
    {h : Order.DirectionalValuationData (d + 2)} (hh : h ∈ fg_adjoin_and_is_transcendence_basis S) (N : ℕ)
    (eva_108 : ∀ j ≤ N, exists_real_invertible_intertwiner ε w h ≠ exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ j)) :
    ∀ n, 0 < n → n ≤ N → exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ n)) (exists_real_invertible_intertwiner ε w h) = 1 := by
  intro n
  induction n with
  | zero => intro h0; omega
  | succ n ih =>
    intro _ hnN
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [zero_add, pow_one]
      refine hL d V ε S w h hh ?_ ?_
      · have := eva_108 0 (by omega)
        rwa [pow_zero, intertwiner_one hW] at this
      · have := eva_108 1 (by omega)
        rwa [pow_one] at this
    · have ihn := ih hpos (by omega)
      have hB : exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ (n + 1)) =
          exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ n) * exists_real_invertible_intertwiner ε (paired_branch_step ε w (card_le_of_derivative_lower_bound S ^ n)) (card_le_of_derivative_lower_bound S) := by
        rw [pow_succ, directional_derivative_mul hW]
      have hH : exists_real_invertible_intertwiner ε w h =
          exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ n) * exists_real_invertible_intertwiner ε (paired_branch_step ε w (card_le_of_derivative_lower_bound S ^ n)) ((card_le_of_derivative_lower_bound S ^ n)⁻¹ * h) := by
        rw [← directional_derivative_mul hW, mul_inv_cancel_left]
      have hh' : (card_le_of_derivative_lower_bound S ^ n)⁻¹ * h ∈ fg_adjoin_and_is_transcendence_basis S :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (derivative_bound_mem_adjoin S) n)) hh
      have h_loc_11777 := hL d V ε S (paired_branch_step ε w (card_le_of_derivative_lower_bound S ^ n)) _ hh'
        (fun e => eva_108 n (by omega) (by rw [hH, e, mul_one]))
        (fun e => eva_108 (n + 1) hnN (by rw [hH, hB, e]))
      have h_loc_20504 := transversal_triangle_bound (W := set_pow_induction_1) (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ n))
        (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ (n + 1))) (exists_real_invertible_intertwiner ε w h)
      have e1 : (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ n))⁻¹ * exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ (n + 1)) =
          exists_real_invertible_intertwiner ε (paired_branch_step ε w (card_le_of_derivative_lower_bound S ^ n)) (card_le_of_derivative_lower_bound S) := by
        rw [hB, inv_mul_cancel_left]
      have e2 : (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ n))⁻¹ * exists_real_invertible_intertwiner ε w h =
          exists_real_invertible_intertwiner ε (paired_branch_step ε w (card_le_of_derivative_lower_bound S ^ n)) ((card_le_of_derivative_lower_bound S ^ n)⁻¹ * h) := by
        rw [← hH.symm, inv_mul_cancel_left]
      rw [e1, e2, h_loc_11777, ihn] at h_loc_20504
      have h1 := normalized_weight_le_one (hC d) (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ n)) (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ (n + 1)))
      have h2 := normalized_weight_le_one (hC d) (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ (n + 1))) (exists_real_invertible_intertwiner ε w h)
      omega

private theorem intertwiner_normalization (hC : normalized_group_weight_for_all_degrees) (hL : field_extension_parameter_condition) (hW : finite_norm_bound_2) {w : V}
    {h : Order.DirectionalValuationData (d + 2)} (hh : h ∈ fg_adjoin_and_is_transcendence_basis S) (hoff : uniform_polynomial_criterion ε S w h) {n : ℕ} (hn : 0 < n) :
    exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ n)) (exists_real_invertible_intertwiner ε w h) = 1 :=
  exists_weight_bound_on_interval hC hL hW hh n (fun j _ e => hoff j (by rw [e, zpow_natCast])) n hn le_rfl

private theorem branch_pairing_eq_indicator (hC : normalized_group_weight_for_all_degrees) (hL : field_extension_parameter_condition) (hW : finite_norm_bound_2) {v : V}
    {h : Order.DirectionalValuationData (d + 2)} (hh : h ∈ fg_adjoin_and_is_transcendence_basis S) (hoff : uniform_polynomial_criterion ε S v h) (m : ℤ) :
    exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ m)) (exists_real_invertible_intertwiner ε v h) = if 0 < m then 1 else if m = 0 then 0 else -1 := by
  split_ifs with hm hm0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    rw [zpow_natCast]
    exact intertwiner_normalization hC hL hW hh hoff (by omega)
  · subst hm0
    simp [intertwiner_one hW, transversal_one_left (hC d).inv]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
    have hdu : paired_branch_step ε (paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ m)) (card_le_of_derivative_lower_bound S ^ (-m)) = v := by
      rw [← paired_branch_step_mul_2 hW, ← zpow_add, add_neg_cancel, zpow_zero, paired_branch_step_one_1 hW]
    have h_mem_1599 : exists_real_invertible_intertwiner ε (paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ m)) (card_le_of_derivative_lower_bound S ^ (-m)) = (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ m))⁻¹ := by
      rw [zpow_neg]
      exact intertwiner_inverse_step hW v _
    have hh' : card_le_of_derivative_lower_bound S ^ (-m) * h ∈ fg_adjoin_and_is_transcendence_basis S :=
      Subgroup.mul_mem _ (Subgroup.zpow_mem _ (derivative_bound_mem_adjoin S) _) hh
    have h_loc_11417 : exists_real_invertible_intertwiner ε (paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ m)) (card_le_of_derivative_lower_bound S ^ (-m) * h) =
        (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ m))⁻¹ * exists_real_invertible_intertwiner ε v h := by
      rw [directional_derivative_mul hW, h_mem_1599, hdu]
    have h_loc_8203 : uniform_polynomial_criterion ε S (paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ m)) (card_le_of_derivative_lower_bound S ^ (-m) * h) := by
      intro j e
      apply hoff (m + j)
      rw [intertwiner_pow_add hW, ← e, h_loc_11417, mul_inv_cancel_left]
    have := intertwiner_normalization hC hL hW hh' h_loc_8203 (n := k) (by omega)
    rw [h_loc_11417, ← zpow_natCast, ← hk, h_mem_1599, transversal_inv_mul (hC d).inv] at this
    omega

private theorem configuration_permutation_compatibility (hW : finite_norm_bound_2) {v : V} {h : Order.DirectionalValuationData (d + 2)} (hoff : uniform_polynomial_criterion ε S v h) :
    uniform_polynomial_criterion ε S (paired_branch_step ε v h) h⁻¹ := by
  intro k e
  have hinv : exists_real_invertible_intertwiner ε (paired_branch_step ε v h) h⁻¹ = (exists_real_invertible_intertwiner ε v h)⁻¹ := intertwiner_inverse_step hW v h
  have hd : paired_branch_step ε (paired_branch_step ε v h) (card_le_of_derivative_lower_bound S ^ k) = v := by
    rw [← branch_step_intertwiner hW _ (card_le_of_derivative_lower_bound S ^ k), ← e, branch_step_intertwiner hW, branch_step_inverse hW]
  have := directional_derivative_mul hW (ε := ε) (paired_branch_step ε v h) (card_le_of_derivative_lower_bound S ^ k) (card_le_of_derivative_lower_bound S ^ (-k))
  rw [← zpow_add, add_neg_cancel, zpow_zero, intertwiner_one hW, hd, ← e, hinv] at this
  exact hoff (-k) (inv_mul_eq_one.mp this.symm)

private theorem branch_pairing_eq_one (hC : normalized_group_weight_for_all_degrees) (hL : field_extension_parameter_condition) (hW : finite_norm_bound_2) {w : V}
    (hw : ¬Closed_1 ε S w) {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ a)) (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ b)) = 1 :=
  exists_weight_bound_on_interval hC hL hW (Subgroup.pow_mem _ (derivative_bound_mem_adjoin S) b) (b - 1)
    (fun j hj => branch_pow_ne_of_bounds hW hw (by omega)) a ha (by omega)

private theorem intertwiner_power_identity (hC : normalized_group_weight_for_all_degrees) (hL : field_extension_parameter_condition) (hW : finite_norm_bound_2) {v : V}
    (wed_100 : ¬Closed_1 ε S v) {m n : ℤ} (hmn : m < n) (hs : 0 < m ∨ n < 0) :
    exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ m)) (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ n)) = 1 := by
  rcases hs with hm | hn
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (hm.trans hmn).le
    rw [zpow_natCast, zpow_natCast]
    exact branch_pairing_eq_one hC hL hW wed_100 (by omega) (by omega)
  · have hu : ¬Closed_1 ε S (paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ m)) := fun h => wed_100 (closed_of_paired_branch_zpow hW m h)
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hmn.le)
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
    have e1 : exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ m) * exists_real_invertible_intertwiner ε (paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ m)) (card_le_of_derivative_lower_bound S ^ a) =
        exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ n) := by
      rw [← directional_derivative_mul hW, ← zpow_natCast, ← ha, ← zpow_add, show m + (n - m) = n by ring]
    have e2 : exists_real_invertible_intertwiner ε (paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ m)) (card_le_of_derivative_lower_bound S ^ b) = (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ m))⁻¹ := by
      rw [← zpow_natCast, ← hb, zpow_neg]
      exact intertwiner_inverse_step hW v _
    have h1 := branch_pairing_eq_one hC hL hW hu (a := a) (b := b) (by omega) (by omega)
    rw [e2] at h1
    have h2 := transversal_inv_mul (hC d).inv (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ m))⁻¹
      (exists_real_invertible_intertwiner ε (paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ m)) (card_le_of_derivative_lower_bound S ^ a))
    rw [inv_inv, e1] at h2
    have h3 := group_form_swap (hC d).inv (exists_real_invertible_intertwiner ε (paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ m)) (card_le_of_derivative_lower_bound S ^ a))
      (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ m))⁻¹
    omega

end Walks

theorem auxiliary_hypothesis_holds_1 : kobayashi_chain_of_valuation_growth := by
  intro hN hB hC hW hL d V _ _ ε S v
  refine ⟨fun wed_100 => ⟨fun m n e => ?_, fun m n hmn hs => intertwiner_power_identity hC hL hW wed_100 hmn hs⟩,
    fun h hh hoff => ?_⟩
  · by_contra eva_108
    rcases lt_or_gt_of_ne eva_108 with hlt | hlt
    · exact branch_pow_ne hW wed_100 hlt e.symm
    · exact branch_pow_ne hW wed_100 hlt e
  have h_loc_11187 := configuration_permutation_compatibility hW hoff
  have h_mem_1769 : h⁻¹ ∈ fg_adjoin_and_is_transcendence_basis S := Subgroup.inv_mem _ hh
  have hinv : exists_real_invertible_intertwiner ε (paired_branch_step ε v h) h⁻¹ = (exists_real_invertible_intertwiner ε v h)⁻¹ := intertwiner_inverse_step hW v h
  have wed_100 : ¬Closed_1 ε S v := by
    rintro ⟨N, lie_103, h1⟩
    have := intertwiner_normalization hC hL hW hh hoff lie_103
    rw [h1, transversal_one_left (hC d).inv] at this
    omega
  have hright : ∀ n : ℕ, 0 < n → exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε v h) (exists_real_invertible_intertwiner ε v (h * card_le_of_derivative_lower_bound S ^ n)) = 1 := by
    intro n hn
    have h1 := intertwiner_normalization hC hL hW h_mem_1769 h_loc_11187 hn
    have h2 := transversal_inv_mul (hC d).inv (exists_real_invertible_intertwiner ε v h)⁻¹ (exists_real_invertible_intertwiner ε (paired_branch_step ε v h) (card_le_of_derivative_lower_bound S ^ n))
    rw [inv_inv, hinv, group_form_swap (hC d).inv] at *
    rw [directional_derivative_mul hW]
    omega
  refine ⟨wed_100, ?_, fun n hn => ⟨intertwiner_normalization hC hL hW hh hoff hn, hright n hn⟩, fun g => ?_,
    fun g hg h_ne_14 n w hw => ?_⟩
  · rintro ⟨N, lie_103, h1⟩
    have := intertwiner_normalization hC hL hW h_mem_1769 h_loc_11187 lie_103
    rw [h1, transversal_one_left (hC d).inv] at this
    omega
  · have h_inj_2 : Function.Injective fun n : ℕ => exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ n) := by
      intro a b e
      by_contra eva_108
      rcases lt_or_gt_of_ne eva_108 with hlt | hlt
      · exact branch_pow_ne_of_bounds hW wed_100 hlt e.symm
      · exact branch_pow_ne_of_bounds hW wed_100 hlt e
    have := bounded_length_transversal hN hB (fun n => exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ n))
      (fun n => exists_real_invertible_intertwiner ε (paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ n)) g) (exists_real_invertible_intertwiner ε v h)
      (Finset.univ.sup fun w => (exists_extension_matrix_data (exists_real_invertible_intertwiner ε w g)).length) h_inj_2
      (fun n hn => intertwiner_normalization hC hL hW hh hoff hn)
      (fun n => Finset.le_sup (f := fun w => (exists_extension_matrix_data (exists_real_invertible_intertwiner ε w g)).length) (Finset.mem_univ _))
    filter_upwards [this] with n hn
    rwa [directional_derivative_mul hW]
  · have eg : exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ n * g) = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ n) * exists_real_invertible_intertwiner ε v g := by
      rw [directional_derivative_mul hW, hw]
    have common_divisor_coordinates : exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ n * h) = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ n) * exists_real_invertible_intertwiner ε v h := by
      rw [directional_derivative_mul hW, hw]
    have hQ : (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ n))⁻¹ = exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ (-n)) := by
      rw [← hw, zpow_neg]
      exact (intertwiner_inverse_step hW w _).symm
    have h_loc_20504 := transversal_triangle_bound (W := set_pow_induction_1) (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ n))
      (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ n) * exists_real_invertible_intertwiner ε v g) (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ n) * exists_real_invertible_intertwiner ε v h)
    rw [inv_mul_cancel_left, inv_mul_cancel_left] at h_loc_20504
    have hg' := transversal_inv_mul (hC d).inv (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ n))⁻¹ (exists_real_invertible_intertwiner ε v g)
    have hh' := transversal_inv_mul (hC d).inv (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ n))⁻¹ (exists_real_invertible_intertwiner ε v h)
    rw [inv_inv, hQ, branch_pairing_eq_indicator hC hL hW hg h_ne_14] at hg'
    rw [inv_inv, hQ, branch_pairing_eq_indicator hC hL hW hh hoff] at hh'
    rw [eg, common_divisor_coordinates]
    omega

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
