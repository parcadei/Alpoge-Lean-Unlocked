module
public import P.CompareCompatibleMatrixImages_M43053

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem constant_depth_weight_filtration_mono_1 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weight_filtration_1 p dep K ω γ ≤ weight_filtration_1 p dep K ω γ' :=
  fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem one_mem_weight_filtration_zero_1 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω γ := by
  have h0 : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
    simpa using pow_mem_weight_filtration_4 (p := p) (ω := ω) (γ := 0) (Q := (0 : Pol_101 K dep)) (zero_mem _) 0
  exact constant_depth_weight_filtration_mono_1 h h0

theorem mem_mul_of_le_of_le {M M' N N' : Submodule K (Pol_101 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : Pol_101 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx

theorem weight_mul_le {ω : ι → ℝ} (γ γ' : ℝ) :
    weight_filtration_1 p dep K ω γ * weight_filtration_1 p dep K ω γ' ≤ weight_filtration_1 p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => mul_mem_weight_filtration_add_2 hQ hR

theorem mul_mem_mul_weight_filtration {ω : ι → ℝ} {M : Submodule K (Pol_101 K dep)} {s t : ℝ} {x y : Pol_101 K dep}
    (hx : x ∈ M * weight_filtration_1 p dep K ω s) (hy : y ∈ weight_filtration_1 p dep K ω t) : x * y ∈ M * weight_filtration_1 p dep K ω (s + t) := by
  have := Submodule.mul_mem_mul hx hy
  rw [mul_assoc M] at this
  exact mem_mul_of_le_of_le le_rfl (weight_mul_le s t) this

theorem mem_mul_weight_filtration_mono_1 {ω : ι → ℝ} {M M' : Submodule K (Pol_101 K dep)} {s s' : ℝ} {x : Pol_101 K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * weight_filtration_1 p dep K ω s) : x ∈ M' * weight_filtration_1 p dep K ω s' :=
  mem_mul_of_le_of_le hM (constant_depth_weight_filtration_mono_1 hs) hx

theorem mem_mul_weight_filtration_2 {ω : ι → ℝ} {M : Submodule K (Pol_101 K dep)} {s : ℝ} (hs : 0 ≤ s) {x : Pol_101 K dep}
    (hx : x ∈ M) : x ∈ M * weight_filtration_1 p dep K ω s := by
  have h := Submodule.mul_mem_mul hx (one_mem_weight_filtration_zero_1 (p := p) (dep := dep) (K := K) (ω := ω) hs)
  rwa [mul_one] at h

omit [Fact p.Prime] in
theorem weight_filtration_span_bound_1 {ω : ι → ℝ} (S S' : Submodule K (Pol_101 K dep)) {s : ℝ} {x : Pol_101 K dep}
    (hx : x ∈ weight_filtration_1 p dep K ω s) : x ∈ (Submodule.span K {(1 : Pol_101 K dep)} ⊔ S ⊔ S') * weight_filtration_1 p dep K ω s := by
  have h := Submodule.mul_mem_mul (Submodule.mem_sup_left (T := S') (Submodule.mem_sup_left (T := S)
    (Submodule.mem_span_singleton_self (R := K) (1 : Pol_101 K dep)))) hx
  rwa [one_mul] at h

theorem weight_filtration_product_bound_1 {N M : Submodule K (Pol_101 K dep)} (hNM : N ≤ M) {v a g Y : Pol_101 K dep}
    {k q s b : ℝ} (wed_100 : v - (1 + a * g) ∈ N * weight_filtration_1 p dep K 1 k) (ha : a ∈ weight_filtration_1 p dep K 1 1)
    (hY : Y ∈ weight_filtration_1 p dep K 1 q) (h_loc_2516 : g * Y ∈ M * weight_filtration_1 p dep K 1 s) (hq : q ≤ b) (hs : s + 1 ≤ b)
    (h_le_5788 : k + q ≤ b) : Y ∈ (Submodule.span K {v} ⊔ M) * weight_filtration_1 p dep K 1 b := by
  have e : Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y := by ring
  rw [e]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact mem_mul_of_le_of_le le_sup_left (constant_depth_weight_filtration_mono_1 hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact mem_mul_weight_filtration_mono_1 le_sup_right hs (mul_mem_mul_weight_filtration h_loc_2516 ha)
  · exact mem_mul_weight_filtration_mono_1 (hNM.trans le_sup_right) h_le_5788 (mul_mem_mul_weight_filtration wed_100 hY)
end

section exists_finsupp_finite_place_exponents
variable {φ R : Type} [One R] (v : R) (u : φ → R) (f : φ)
theorem place_factor_zero_none : exists_finsupp_finite_place_exponents v u 0 none = v := rfl
theorem place_factor_zero_some : exists_finsupp_finite_place_exponents v u 0 (some f) = 1 := rfl
theorem place_factor_one_none : exists_finsupp_finite_place_exponents v u 1 none = 1 := rfl
theorem place_factor_one_some : exists_finsupp_finite_place_exponents v u 1 (some f) = u f := rfl
theorem place_factor_two_none : exists_finsupp_finite_place_exponents v u 2 none = v := rfl
theorem place_factor_two_some : exists_finsupp_finite_place_exponents v u 2 (some f) = 1 := rfl
end exists_finsupp_finite_place_exponents

theorem weight_filtration_estimate_1 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → Pol_101 K fun _ : ι => n} {j : ℕ}
    {x : Pol_101 K fun _ : ι => n} (h1 : x ∈ weight_filtration_1 p _ K 1 k) (h2 : x ∈ weight_filtration_1 p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ associated_submodule_2 p K n k r ⊔ null p K n k r τ γ U j) * weight_filtration_1 p _ K 1 k) :
    x ∈ null p K n k r τ γ U (j + 1) := by
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem witt_associated_submodule_mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ} (hk : k ≤ k')
    (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) : associated_submodule_2 p K n k r ≤ associated_submodule_2 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (constant_depth_weight_filtration_mono_1 (Nat.cast_le.2 hk)))

theorem prime_submodule_property_holds : null_membership_of_filtered_product_conditions := by
  intro p _ K _ ι κ φ n k k' r τ γ v a g h t w ℓ u 𝒳 hk _ wed_100 ha hg ht hw _ hℓ h_mem_347 h_arg_4185 h_arg_711 hX hgh h_arg_11759
  have hk' : (2 * k + 2 : ℝ) ≤ k' := by exact_mod_cast hk
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN := witt_associated_submodule_mono (K := K) (ι := ι) (n := n) (show k ≤ k' by omega) r
  have h_mem_393 : ∀ f, ∀ X ∈ 𝒳, ∀ B ∈ weight_filtration_1 p _ K 1 k, X - u f * B ∈ weight_filtration_1 p _ K 1 k →
      X - u f * B ∈ weight_filtration_1 p _ K τ (γ 0) → g * (X - u f * B) ∈ associated_submodule_2 p K n k r * weight_filtration_1 p _ K 1 k →
      X - u f * B ∈ null p K n k' r τ γ (exists_finsupp_finite_place_exponents v u) 1 := by
    intro f X _ B _ hY h_loc_15583 h_loc_2516
    refine weight_filtration_estimate_1 (j := 0) (constant_depth_weight_filtration_mono_1 (by linarith) hY) h_loc_15583 ?_
    rintro (_ | f')
    · rw [place_factor_zero_none]
      have := weight_filtration_product_bound_1 (b := k') le_rfl wed_100 ha hY h_loc_2516 (by linarith) (by linarith) (by linarith)
      exact mem_mul_weight_filtration_mono_1 (sup_le (le_sup_left.trans le_sup_left) (hN.trans (le_sup_right.trans le_sup_left)))
        le_rfl this
    · rw [place_factor_zero_some]
      exact weight_filtration_span_bound_1 _ _ (constant_depth_weight_filtration_mono_1 (by linarith) hY)
  have h_le_4772 : 𝒳 ≤ null p K n k' r τ γ (exists_finsupp_finite_place_exponents v u) 2 := by
    intro X h_arg_6521
    refine weight_filtration_estimate_1 (j := 1) (constant_depth_weight_filtration_mono_1 (by linarith) (h_arg_4185 h_arg_6521)) (h_arg_711 h_arg_6521) ?_
    rintro (_ | f)
    · rw [place_factor_one_none]
      exact weight_filtration_span_bound_1 _ _ (constant_depth_weight_filtration_mono_1 (by linarith) (h_arg_4185 h_arg_6521))
    · obtain ⟨B, hB, hY, h_loc_15583, h_loc_2516⟩ := hX f X h_arg_6521
      rw [place_factor_one_some]
      have e : X = u f * B + (X - u f * B) := by ring
      rw [e]
      refine add_mem ?_ ?_
      · exact mem_mul_of_le_of_le (le_sup_left.trans le_sup_left) (constant_depth_weight_filtration_mono_1 (by linarith))
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (u f)) hB)
      · exact mem_mul_weight_filtration_mono_1 le_sup_right le_rfl
          (mem_mul_weight_filtration_2 (by linarith) (h_mem_393 f X h_arg_6521 B hB hY h_loc_15583 h_loc_2516))
  refine weight_filtration_estimate_1 (j := 2) (constant_depth_weight_filtration_mono_1 (by linarith) hℓ) h_mem_347 ?_
  rintro (_ | f)
  · rw [place_factor_two_none]
    have h_mem_2548 : g * ℓ ∈ (𝒳 ⊔ associated_submodule_2 p K n k r ⊔ Submodule.span K {v}) * weight_filtration_1 p _ K 1 (k + 1) := by
      have e : g * ℓ = (g * h) * t + v * (g * w) + (ℓ - (t * h + v * w)) * g := by ring
      rw [e]
      refine add_mem (add_mem ?_ ?_) ?_
      · exact mem_mul_weight_filtration_mono_1 le_sup_left le_rfl (mul_mem_mul_weight_filtration hgh ht)
      · exact mem_mul_of_le_of_le le_sup_right le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) (mul_mem_weight_filtration_add_2 hg hw))
      · exact mem_mul_weight_filtration_mono_1 ((le_sup_right).trans le_sup_left) (by linarith)
          (Submodule.mul_mem_mul h_arg_11759 hg)
    have := weight_filtration_product_bound_1 (b := k') (le_sup_right.trans le_sup_left) wed_100 ha hℓ h_mem_2548
      (by linarith) (by linarith) (by linarith)
    refine mem_mul_weight_filtration_mono_1 ?_ le_rfl this
    refine sup_le (le_sup_left.trans le_sup_left) (sup_le (sup_le ?_ ?_) (le_sup_left.trans le_sup_left))
    · exact h_le_4772.trans le_sup_right
    · exact hN.trans (le_sup_right.trans le_sup_left)
  · rw [place_factor_two_some]
    exact weight_filtration_span_bound_1 _ _ (constant_depth_weight_filtration_mono_1 (by linarith) hℓ)

end w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound
