module

public import P.WeierstrassBoundConstant_M45620

@[expose] public section

namespace Corollaries_1.WeierstrassArithmetic_3

open AbcStatement_1

theorem curve_bound_of_prime_estimate {B C : ℕ} (hr : dedekind_curve_bound_2) (ho : torsion_invariant_nonzero_and_local_residue)
    (he : local_prime_bound_2 B) (hc : joint_local_bound B C) : local_invariant_bound C := by
  intro F _ _ W p T hΔ hp h3 hT hst
  obtain ⟨ρ, hρ⟩ := hr F W p T hp hT hst
  obtain ⟨h0, hw⟩ := ho F W p T ρ hΔ hp h3 hT hρ
  exact hc F p _ ρ hp h3 h0 hw (he F W p T ρ hΔ hp h3 hT hρ)

theorem curve_bound_of_height_one_estimate {C : ℕ} (ho : dedekind_curve_principle) (hc : local_discriminant_bound_1 C) :
    local_torsion_bound_1 C := fun F _ _ W p L hΔ hp h3 hf hg hd hfix =>
  hc F p _ hp (ho F W p L hΔ hp h3 hf hg hd hfix)

theorem specialized_curve_bound_of_uniform_estimate (hs : szpiro_height_bound_of_etale_solution) (hl : local_conductor_szpiro_inequality)
    (hz : szpiro_height_bound) (hj : szpiro_discriminant_bound_1) {A : ℕ → ℕ → ℕ} (hA : log_height_radical_bound A) (d : ℕ) :
    szpiro_height_bound_1 d (1 / 3600) (A d 3599) := by
  refine hs d _ _ (by norm_num) (by norm_num) ?_ hl hz hj
  have h := hA d 3599
  norm_num at h ⊢
  exact h

theorem one_le_bound_1 {K : ℕ → ℕ} (hK : natural_inequality_at_reciprocal_succ K) (n : ℕ) : 1 ≤ K n := by
  by_contra h
  have h0 : K n = 0 := by omega
  have h2 := hK n 1 1 2 one_pos one_pos (by norm_num) rfl
  rw [h0] at h2
  norm_num at h2

theorem curve_estimate_of_uniform_bound (hi : szpiro_pairing_condition) (hh : uniform_error_of_szpiro_bound)
    (hm : finite_place_order_hypothesis) (hg : szpiro_bound_of_conjecture_and_uniform_error) {K : ℕ → ℕ} (hK : natural_inequality_at_reciprocal_succ K) :
    szpiro_bound_with_loss_and_constant (1 / 83) (K 82) := by
  have h1 : (1 : ℝ) ≤ K 82 := by exact_mod_cast one_le_bound_1 hK 82
  refine hg _ _ (by norm_num) (by norm_num) h1 hm
    (hh _ _ (by norm_num) (by norm_num) h1 (hi _ _ ?_))
  have h := hK 82
  norm_num at h ⊢
  exact h

theorem height_one_bound_of_weierstrass_height (he : uniform_local_bound) {H : ℕ → ℕ → ℕ}
    (hH : uniform_model_height_condition H) :
    conductor_bound_condition fun d g => degree_weierstrass_height_bound d (H d g) := fun F _ _ S g hS j hj =>
  he F _ j (hH F S g hS j hj)

theorem height_one_bound_of_polynomial_complexity (hc : uniform_weierstrass_bound_1) {c : ℕ → ℕ → ℕ}
    (he : conductor_bound_condition c) : multiplicity_bound_condition_1 fun d g => polynomial_complexity d (c d g) :=
  fun F _ _ S g hS => (Set.encard_le_encard fun j hj => he F S g hS j hj).trans (hc F _ _)

end Corollaries_1.WeierstrassArithmetic_3
