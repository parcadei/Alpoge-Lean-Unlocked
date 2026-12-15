import P.ExistsHomogeneousExtension_M23914

noncomputable section

namespace ExplicitBounds_1.IntegralPolynomialModel

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem weight_filtration_mono_of_le {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_filtration_1 p dep K ω γ ≤ weight_filtration_1 p dep K ω γ' :=
  fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem one_mem_weight_filtration_1 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω γ := by
  refine weight_filtration_mono_of_le h ?_
  simpa using pow_mem_weight_filtration_4 (p := p) (ω := ω) (γ := 0) (Q := (0 : Pol_101 K dep)) (zero_mem _) 0

private theorem mem_mul_of_le_of_le {M M' N N' : Submodule K (Pol_101 K dep)} (hM : M ≤ M') (hN : N ≤ N')
    {x : Pol_101 K dep} (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx

private theorem weight_filtration_mul_le_1 {ω : ι → ℝ} (γ γ' : ℝ) :
    weight_filtration_1 p dep K ω γ * weight_filtration_1 p dep K ω γ' ≤ weight_filtration_1 p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => mul_mem_weight_filtration_add_2 hQ hR

theorem weight_filtration_mul_mem {ω : ι → ℝ} {M : Submodule K (Pol_101 K dep)} {s t : ℝ} {x y : Pol_101 K dep}
    (hx : x ∈ M * weight_filtration_1 p dep K ω s) (hy : y ∈ weight_filtration_1 p dep K ω t) :
    x * y ∈ M * weight_filtration_1 p dep K ω (s + t) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact mul_le_mul' le_rfl (weight_filtration_mul_le_1 s t) h

theorem mem_mul_filtration_mono {ω : ι → ℝ} {M M' : Submodule K (Pol_101 K dep)} {s s' : ℝ} {x : Pol_101 K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * weight_filtration_1 p dep K ω s) : x ∈ M' * weight_filtration_1 p dep K ω s' :=
  mul_le_mul' hM (weight_filtration_mono_of_le hs) hx

theorem mem_mul_weight_filtration {ω : ι → ℝ} {M : Submodule K (Pol_101 K dep)} {s : ℝ} (hs : 0 ≤ s)
    {x : Pol_101 K dep} (hx : x ∈ M) : x ∈ M * weight_filtration_1 p dep K ω s := by
  simpa using Submodule.mul_mem_mul hx (one_mem_weight_filtration_1 (p := p) (ω := ω) hs)

omit [Fact p.Prime] in
theorem weight_filtration_span_bound_1 {ω : ι → ℝ} (S S' : Submodule K (Pol_101 K dep)) {s : ℝ} {x : Pol_101 K dep}
    (hx : x ∈ weight_filtration_1 p dep K ω s) :
    x ∈ (Submodule.span K {(1 : Pol_101 K dep)} ⊔ S ⊔ S') * weight_filtration_1 p dep K ω s := by
  have h1 : (1 : Pol_101 K dep) ∈ Submodule.span K {(1 : Pol_101 K dep)} ⊔ S ⊔ S' :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1))
  simpa using Submodule.mul_mem_mul h1 hx

private theorem weight_filtration_product_bound_1 {N M : Submodule K (Pol_101 K dep)} (hNM : N ≤ M)
    {v a g Y : Pol_101 K dep} {k q s b : ℝ} (wed_100 : v - (1 + a * g) ∈ N * weight_filtration_1 p dep K 1 k)
    (ha : a ∈ weight_filtration_1 p dep K 1 1) (hY : Y ∈ weight_filtration_1 p dep K 1 q) (h_loc_2516 : g * Y ∈ M * weight_filtration_1 p dep K 1 s)
    (hq : q ≤ b) (hs : s + 1 ≤ b) (h_le_5788 : k + q ≤ b) :
    Y ∈ (Submodule.span K {v} ⊔ M) * weight_filtration_1 p dep K 1 b := by
  rw [show Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y by ring]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact mem_mul_of_le_of_le le_sup_left (weight_filtration_mono_of_le hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact mem_mul_filtration_mono le_sup_right hs (weight_filtration_mul_mem h_loc_2516 ha)
  · exact mem_mul_filtration_mono (hNM.trans le_sup_right) h_le_5788 (weight_filtration_mul_mem wed_100 hY)

end

theorem polynomial_atlas_iteration {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → Pol_101 K fun _ : ι => n}
    {j : ℕ} {x : Pol_101 K fun _ : ι => n} (h1 : x ∈ weight_filtration_1 p _ K 1 k) (h2 : x ∈ weight_filtration_1 p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ w_arith.associated_submodule_2 p K n k r ⊔ w_arith.null p K n k r τ γ U
        j) *
      weight_filtration_1 p _ K 1 k) :
    x ∈ w_arith.null p K n k r τ γ U (j + 1) := by
  rw [w_arith.null]
  exact Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem associated_submodule_mono_3 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ}
    (hk : k ≤ k') (r : WittCoordinateLift p κ (Pol_101 K
        fun _ : ι => n)) : w_arith.associated_submodule_2 p K n k r ≤ w_arith.associated_submodule_2 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (weight_filtration_mono_of_le (Nat.cast_le.2 hk)))

theorem prime_submodule_property_holds : null_membership_of_filtered_product_conditions := by
  intro p _ K _ ι κ φ n k k' r τ γ v a g h t w ℓ u 𝒳 hk _ wed_100 ha hg ht hw _ hℓ h_mem_347 h_arg_4185 h_arg_711 hX hgh h_arg_11759
  have hk' : (2 * k + 2 : ℝ) ≤ k' := by exact_mod_cast hk
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN := associated_submodule_mono_3 (K := K) (ι := ι) (n := n) (show k ≤ k' by omega) r
  have h_mem_393 : ∀ Y, Y ∈ weight_filtration_1 p _ K 1 k → Y ∈ weight_filtration_1 p _ K τ (γ 0) →
      g * Y ∈ w_arith.associated_submodule_2 p K n k r * weight_filtration_1 p _ K 1 k → Y ∈ w_arith.null p K n k' r τ γ (optional_coordinate_value_1 v
          u) 1 := by
    intro Y hY h_loc_15583 h_loc_2516
    refine polynomial_atlas_iteration (j := 0) (weight_filtration_mono_of_le (by linarith) hY) h_loc_15583 ?_
    rintro (_ | _)
    · refine mem_mul_filtration_mono (sup_le (le_sup_left.trans le_sup_left)
        (hN.trans (le_sup_right.trans le_sup_left))) le_rfl ?_
      exact weight_filtration_product_bound_1 le_rfl wed_100 ha hY h_loc_2516 (by linarith) (by linarith)
        (by linarith)
    · exact weight_filtration_span_bound_1 _ _ (weight_filtration_mono_of_le (by linarith) hY)
  have h_le_4772 : 𝒳 ≤ w_arith.null p K n k' r τ γ (optional_coordinate_value_1 v u) 2 := by
    intro X h_arg_6521
    refine polynomial_atlas_iteration (j := 1) (weight_filtration_mono_of_le (by linarith) (h_arg_4185 h_arg_6521)) (h_arg_711 h_arg_6521) ?_
    rintro (_ | f)
    · exact weight_filtration_span_bound_1 _ _ (weight_filtration_mono_of_le (by linarith) (h_arg_4185 h_arg_6521))
    obtain ⟨B, hB, hY, h_loc_15583, h_loc_2516⟩ := hX f X h_arg_6521
    rw [show X = u f * B + (X - u f * B) by ring]
    refine add_mem ?_ (mem_mul_filtration_mono le_sup_right le_rfl
      (mem_mul_weight_filtration (by linarith) (h_mem_393 _ hY h_loc_15583 h_loc_2516)))
    exact mem_mul_of_le_of_le (le_sup_left.trans le_sup_left) (weight_filtration_mono_of_le (by linarith))
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (u f)) hB)
  refine polynomial_atlas_iteration (j := 2) (weight_filtration_mono_of_le (by linarith) hℓ) h_mem_347 ?_
  rintro (_ | _)
  · have h_mem_2548 : g * ℓ ∈ (𝒳 ⊔ w_arith.associated_submodule_2 p K n k r ⊔ Submodule.span K {v}) * weight_filtration_1 p _ K 1 (k +
      1) := by
      rw [show g * ℓ = (g * h) * t + v * (g * w) + (ℓ - (t * h + v * w)) * g by ring]
      refine add_mem (add_mem ?_ ?_) ?_
      · exact mem_mul_filtration_mono le_sup_left le_rfl (weight_filtration_mul_mem hgh ht)
      · exact mem_mul_of_le_of_le le_sup_right le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) (mul_mem_weight_filtration_add_2 hg hw))
      · exact mem_mul_filtration_mono (le_sup_right.trans le_sup_left) (by linarith)
          (Submodule.mul_mem_mul h_arg_11759 hg)
    refine mem_mul_filtration_mono ?_ le_rfl (weight_filtration_product_bound_1
      (le_sup_right.trans le_sup_left) wed_100 ha hℓ h_mem_2548 (by linarith) (by linarith) (by linarith))
    exact sup_le (le_sup_left.trans le_sup_left) (sup_le (sup_le (h_le_4772.trans le_sup_right)
      (hN.trans (le_sup_right.trans le_sup_left))) (le_sup_left.trans le_sup_left))
  · exact weight_filtration_span_bound_1 _ _ (weight_filtration_mono_of_le (by linarith) hℓ)

end ExplicitBounds_1.IntegralPolynomialModel
