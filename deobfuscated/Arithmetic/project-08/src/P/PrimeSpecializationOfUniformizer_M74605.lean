import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_condition_of_submodule_1

open Module IntermediateField

theorem le_of_scaled_limits (a b c : ℤ) (h : ∀ l : ℕ, (l : ℤ) * a ≤ l * b + c) : a ≤ b := by
  by_contra hab
  rw [not_le] at hab
  have hl := h (c.toNat + 1)
  have hc : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
  push_cast at hl
  nlinarith

section
variable {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K]

theorem max_one_pow_1 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a : Γ) (m : ℕ) :
    max 1 (a ^ m) = (max 1 a) ^ m := by
  rcases le_total 1 a with h | h
  · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
  · rw [max_eq_left h, one_pow, max_eq_left (pow_le_one₀ zero_le h)]

theorem mono (h_loc_15005 : dedekind_local_condition_1) (h_loc_12620 : sharp_mordell_conjecture k K) {ψ : K} (hψ : Transcendental k ψ)
    {m M : ℕ} (h : m ≤ M) : bounded_degree_values k ψ m ≤ bounded_degree_values k ψ M := by
  have hs := (h_loc_15005 k K h_loc_12620 ψ hψ).2.2.2.1
  intro f hf
  rw [hs] at hf ⊢
  intro W hW
  exact (hf W hW).trans (pow_le_pow_right₀ (le_max_left _ _) h)

theorem comp (h_loc_15005 : dedekind_local_condition_1) (h_loc_12620 : sharp_mordell_conjecture k K) {ψ φ : K} (hψ : Transcendental k ψ)
    (hφ : Transcendental k φ) {m : ℕ} (hm : φ ∈ bounded_degree_values k ψ m) (l : ℕ) :
    bounded_degree_values k φ l ≤ bounded_degree_values k ψ (m * l) := by
  have hs := (h_loc_15005 k K h_loc_12620 ψ hψ).2.2.2.1
  have ht := (h_loc_15005 k K h_loc_12620 φ hφ).2.2.2.1
  rw [hs] at hm
  intro f hf
  rw [ht] at hf
  rw [hs]
  intro W hW
  refine (hf W hW).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ zero_le (max_le (one_le_pow₀ (le_max_left _ _)) (hm W hW)) l

theorem bounded_degree_values_pow (h_loc_15005 : dedekind_local_condition_1) (h_loc_12620 : sharp_mordell_conjecture k K) {ψ : K} (hψ : Transcendental k ψ)
    {m : ℕ} (hm : 0 < m) (l : ℕ) : bounded_degree_values k (ψ ^ m) l = bounded_degree_values k ψ (m * l) := by
  have hs := (h_loc_15005 k K h_loc_12620 ψ hψ).2.2.2.1
  have ht := (h_loc_15005 k K h_loc_12620 (ψ ^ m) (hψ.pow hm)).2.2.2.1
  ext f
  rw [hs, ht]
  refine forall_congr' fun W => imp_congr_right fun _ => ?_
  rw [map_pow, max_one_pow_1, pow_mul]

theorem fin (e : ArithmeticProductHypotheses) (hsep : torus_action_condition) (h_loc_15005 : dedekind_local_condition_1) (h_loc_12620 : sharp_mordell_conjecture k K) {ψ : K}
    (hψ : Transcendental k ψ) (m : ℕ) : FiniteDimensional k (bounded_degree_values k ψ m) := by
  have : FiniteDimensional k⟮ψ⟯ K := (hsep k K h_loc_12620).1 ψ hψ
  obtain ⟨c, hc⟩ := e.slope k K ψ hψ this
  have hd : 0 < finrank k⟮ψ⟯ K := Module.finrank_pos
  set M := c.toNat + m + 1 with hM
  have h1 := hc M
  rw [abs_le] at h1
  have hc' : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
  have hpos : 0 < finrank k (bounded_degree_values k ψ M) := by
    have hd' : (1 : ℤ) ≤ finrank k⟮ψ⟯ K := by exact_mod_cast hd
    have : (0 : ℤ) < finrank k (bounded_degree_values k ψ M) := by
      push_cast [hM] at h1
      nlinarith
    exact_mod_cast this
  have := Module.finite_of_finrank_pos hpos
  exact Submodule.finiteDimensional_of_le (mono h_loc_15005 h_loc_12620 hψ (by omega : m ≤ M))

end

theorem prime_specialization_of_uniformizer : arithmetic_reduction_of_torus_action := by
  intro e hsep h_loc_15005 k K _ _ _ _ h_loc_12620 ψ m hψ
  have h_loc_4232 : FiniteDimensional k⟮ψ⟯ K := (hsep k K h_loc_12620).1 ψ hψ
  obtain ⟨c, hc⟩ := e.slope k K ψ hψ h_loc_4232
  refine ⟨fin e hsep h_loc_15005 h_loc_12620 hψ m, fun hm => ?_, fun φ h_measurable_34 hφ => ?_⟩
  · have h_measurable_40 := hψ.pow hm
    have : FiniteDimensional k⟮ψ ^ m⟯ K := (hsep k K h_loc_12620).1 _ h_measurable_40
    obtain ⟨c', hc'⟩ := e.slope k K _ h_measurable_40 this
    have key : ∀ l : ℕ, |((finrank k⟮ψ ^ m⟯ K : ℤ) - m * finrank k⟮ψ⟯ K) * l| ≤ c + c' := by
      intro l
      have h1 := hc (m * l)
      have h2 := hc' l
      rw [bounded_degree_values_pow h_loc_15005 h_loc_12620 hψ hm l] at h2
      rw [abs_le] at h1 h2 ⊢
      push_cast at h1 h2
      constructor <;> nlinarith
    have a1 := le_of_scaled_limits (finrank k⟮ψ ^ m⟯ K) (m * finrank k⟮ψ⟯ K) (c + c')
      (fun l => by have := abs_le.mp (key l); nlinarith)
    have a2 := le_of_scaled_limits (m * finrank k⟮ψ⟯ K) (finrank k⟮ψ ^ m⟯ K) (c + c')
      (fun l => by have := abs_le.mp (key l); nlinarith)
    exact_mod_cast le_antisymm a1 a2
  · have : FiniteDimensional k⟮φ⟯ K := (hsep k K h_loc_12620).1 φ hφ
    obtain ⟨c', hc'⟩ := e.slope k K φ hφ this
    have a := le_of_scaled_limits (finrank k⟮φ⟯ K) (m * finrank k⟮ψ⟯ K) (c + c') (by
      intro l
      have := fin e hsep h_loc_15005 h_loc_12620 hψ (m * l)
      have h0 : finrank k (bounded_degree_values k φ l) ≤ finrank k (bounded_degree_values k ψ (m * l)) :=
        Submodule.finrank_mono (comp h_loc_15005 h_loc_12620 hψ hφ h_measurable_34 l)
      have h_loc_23187 : (finrank k (bounded_degree_values k φ l) : ℤ) ≤ finrank k (bounded_degree_values k ψ (m * l)) := by
        exact_mod_cast h0
      have h1 := hc (m * l)
      have h2 := hc' l
      rw [abs_le] at h1 h2
      push_cast at h1 h2
      nlinarith)
    exact_mod_cast a

end field_condition_of_submodule_1

theorem field_condition_of_submodule_1 : arithmetic_reduction_of_torus_action := field_condition_of_submodule_1.prime_specialization_of_uniformizer

end w_arith.SmoothCurve_1
