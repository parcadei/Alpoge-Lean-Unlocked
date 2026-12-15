import P.SubspaceDegree_M87475

noncomputable section

namespace w_arith.Brody_1

open MvPolynomial NumberField Module Height V V.EffectiveForm_1 HeightTransfer_1 Hyperbolic_1 PolynomialLinearAlgebra_1.Cone PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

namespace field_bound_of_coefficient_estimate

def fif_100 {M : ℕ} (X : EquivariantResidueModel M) : PolynomialLinearAlgebra_1.Cone.Mie_100 X.n where
  K := X.K
  τ := X.x ∘ X.T
  D := X.D
  basis := X.basis
  dual := X.dual
  fg := by
    classical
    exact ⟨Finset.univ.image X.x, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact X.top⟩

theorem scale_error_le_fourth_pow {M : ℕ} (X : EquivariantResidueModel M) : X.n ≤ M + 1 := by
  have h : Function.Injective (X.x ∘ X.T) := X.basis.1.injective
  simpa using Fintype.card_le_of_injective _ h.of_comp

theorem self_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem le_iterate_of_growth {G : ℕ → ℕ} (hG : Num_100 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (self_le_prime_power_window hG _)

theorem pow_le_span_bounded_monomials {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) : G g ^ (2 * g + 2) ≤ G^[99] g := by
  have h0 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h1 : 2 * g ≤ G g := by
    have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have h2 : G g ^ (2 * g + 2) ≤ (G g + 2) ^ (G g + 2) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : G^[2] g ≤ G^[99] g := by
    rw [show 99 = 2 + 97 from rfl, Function.iterate_add_apply]
    exact (hG.1.iterate 2) (le_iterate_of_growth hG 97 g)
  calc G g ^ (2 * g + 2) ≤ (G g + 2) ^ (G g + 2) := h2
    _ ≤ G (G g) := hG.2 _
    _ = G^[2] g := rfl
    _ ≤ G^[99] g := h3

end field_bound_of_coefficient_estimate

theorem field_bound_of_coefficient_estimate : number_field_extension_hypothesis_1 := by
  intro hP hD G G' hL hC g M r B e X h_loc_5004 hS hB
  obtain ⟨c, hc, hcs⟩ := hC g M r B e X h_loc_5004 hS hB
  obtain ⟨a, ha⟩ := hP X.n (field_bound_of_coefficient_estimate.fif_100 X)
  refine ⟨a, fun m i t f hf h_loc_2874 => ?_⟩
  have hG := hL.1
  have hN1 : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 g)
  have hd : c ^ (m + i) ≠ 0 := pow_ne_zero _ hc
  have hli : LinearIndependent ℚ (fun l => c ^ (m + i) * f l) :=
    hf.map' (LinearMap.mulLeft ℚ (c ^ (m + i)))
      (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hd))
  have h1 := ha (G g * (m + i)) t (fun l => c ^ (m + i) * f l) hli
    (fun l => hcs m i (f l) (h_loc_2874 l))
  have h2 := hD g M X hS
  have hM : M + 1 ≤ g + 1 := by have := h_loc_5004.1; omega
  have hn : X.n ≤ g + 1 := (field_bound_of_coefficient_estimate.scale_error_le_fourth_pow X).trans hM
  have h_loc_11898 : g ≤ G g := field_bound_of_coefficient_estimate.self_le_prime_power_window hG g
  have h3 : G g * (m + i) + a ≤ G g * (m + i + a) := by nlinarith
  have h4 : g ^ (M + 1) ≤ G g ^ (g + 1) :=
    (Nat.pow_le_pow_left h_loc_11898 _).trans (Nat.pow_le_pow_right hN1 hM)
  have h5 : G g ^ X.n ≤ G g ^ (g + 1) := Nat.pow_le_pow_right hN1 hn
  have abv_100 : G g ^ (g + 1) * G g ^ (g + 1) ≤ G' g := by
    rw [← pow_add, show g + 1 + (g + 1) = 2 * g + 2 by ring]
    exact (field_bound_of_coefficient_estimate.pow_le_span_bounded_monomials hG g).trans (hL.2 g)
  calc t ≤ _ := h1
    _ ≤ g ^ (M + 1) * (G g * (m + i + a)) ^ X.n :=
        Nat.mul_le_mul h2 (Nat.pow_le_pow_left h3 _)
    _ = g ^ (M + 1) * G g ^ X.n * (m + i + a) ^ X.n := by rw [mul_pow, mul_assoc]
    _ ≤ G g ^ (g + 1) * G g ^ (g + 1) * (m + i + a) ^ X.n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h4 h5)
    _ ≤ G' g * (m + i + a) ^ X.n := Nat.mul_le_mul_right _ abv_100

end w_arith.Brody_1
