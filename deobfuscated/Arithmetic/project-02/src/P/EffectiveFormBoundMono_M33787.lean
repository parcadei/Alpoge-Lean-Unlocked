module
public import P.ModelLiftingPrinciples_M00923

public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V.EffectiveForm_1
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Fintype (card)

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simpa [support_one] using Nat.one_le_two_pow⟩

private theorem add_self_le_of_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b + b ≤ G b := by
  have h : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem number_field_log_bound_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ number_field_log_bound F := by
  have h : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold number_field_log_bound
  linarith

private theorem aeval_coe_eq_zero_iff {F ι : Type} [Field F] [NumberField F] (x : ι → 𝓞 F)
    (q : MvPolynomial ι ℤ) : aeval (fun l ↦ (x l : F)) q = 0 ↔ aeval x q = 0 := by
  rw [show (fun l ↦ (x l : F)) = algebraMap (𝓞 F) F ∘ x from rfl, aeval_algebraMap_apply]
  exact map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)

private theorem scalar_extension_condition_span {ι R : Type} [CommRing R] {S : Set (MvPolynomial ι ℤ)} {x : ι → R}
    (h : ideal_point_condition S x) : w_arith.scalar_extension_condition_1.vanishes_on_ideal_1 (Ideal.span S) x := fun _ hq ↦
  RingHom.mem_ker.mp (Ideal.span_le.mpr (fun q hq ↦ RingHom.mem_ker.mpr (h q hq)) hq)

theorem number_field_polynomial_property_37 : weighted_ideal_bound_of_lift := by
  classical
  intro _ G G' hL proj exists_chart_for_parameter_fiber diag ι ι' _ _ S u g hcard hS F _ _ hF J γ x t τ blo_104 house_zero_2 hh hγ hM
  have hG := hL.1
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b ↦ (Nat.le_add_right b b).trans (add_self_le_of_prime_power_window hG b)
  have hle : ∀ n, g ≤ G^[n] g := fun n ↦ Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family n g
  have hg0 : 0 < g := (Fintype.card_pos_iff.mpr ⟨u⟩).trans_le (by omega)
  have h_loc_11165 : card ι + card (ι ⊕ ι') ≤ G g := by
    rw [Fintype.card_sum]; exact le_trans (by omega) (add_self_le_of_prime_power_window hG g)
  obtain ⟨S', D', hS', hD', hzero', hne', lift⟩ := proj ι (ι ⊕ ι') Sum.inl F (G g) S 1 _ h_loc_11165
    (fun q hq ↦ effective_form_bound_mono (hle 1) (hS q hq)) (bounded_of_variable_or_constant _) house_zero_2 (by simp)
  obtain ⟨𝒟, hsize, h_arg_2999⟩ := exists_chart_for_parameter_fiber ι F (G (G g)) S' D' (fun l ↦ (x l : F))
    (le_trans (by omega) (hle 2)) hS' hD' hzero' hne'
  have hG' : (G (G (G (G g))) : ℝ) ≤ G' g := by
    exact_mod_cast (Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family (by norm_num : 4 ≤ 99) g).trans (hL.2 g)
  have hD0 := number_field_log_bound_nonneg F
  have h_loc_16021 : 0 ≤ J := (mul_nonneg (Nat.cast_nonneg _) hD0).trans blo_104
  have hg3 : (g : ℝ) ≤ G (G (G g)) := by exact_mod_cast hle 3
  have h_loc_2456 : weighted_polynomial_derivative_condition (Set.range 𝒟.rel) 𝒟.E u (G (G (G g))) τ γ := by
    have up : ∀ (p : ℕ) [Fact p.Prime] (y : WittCoordinateLift p ι (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)),
        witt_polynomial_system (Set.range 𝒟.rel) 𝒟.E y → ∃ z : WittCoordinateLift p (ι ⊕ ι') (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p),
          w_arith.scalar_extension_condition_1.vanishes_on_ideal_1 (Ideal.span S) z ∧ z ∘ Sum.inl = y := by
      intro p _ y hy
      have hE : aeval y 𝒟.E ≠ 0 := fun h ↦ hy.2 (by rw [h, WittVector.zero_coeff])
      have hlo_117 : (aeval y D').coeff 0 ≠ 0 := by
        obtain ⟨c, hc⟩ := h_arg_2999.dvd
        intro h
        apply hy.2
        rw [hc, map_mul, WittVector.mul_coeff_zero, h, zero_mul]
      obtain ⟨z, hz, rfl⟩ := lift p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) y ⟨h_arg_2999.inside _ y hy.1 hE, hlo_117⟩
      exact ⟨z, scalar_extension_condition_span hz.1, rfl⟩
    intro p _ hp y hy
    obtain ⟨z, hz, rfl⟩ := up p y hy
    have hgp : g < p := (hle 3).trans_lt hp
    obtain ⟨P, R, h_loc_6642, hP, hR, hP0, hPR⟩ := hM p hgp z hz
    have mono : ∀ Q, Q ∈ weight_filtration_1 p (fun _ : ι ↦ 2) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 g →
        Q ∈ weight_filtration_1 p (fun _ : ι ↦ 2) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (G (G (G g))) :=
      fun _ hQ ↦ mem_iff_support_weight_le.2 fun a ha ↦ (mem_iff_support_weight_le.1 hQ a ha).trans hg3
    refine ⟨P, R, h_loc_6642, mono P hP, mono R hR, hP0, fun y' hy' ↦ ?_⟩
    obtain ⟨z', hz', rfl⟩ := up p y' hy'
    exact hPR z' hz'
  have key := diag ι 𝒟 u _ hsize F (hF.trans (by exact_mod_cast hle 3)) J γ x τ
    ((mul_le_mul_of_nonneg_right hG' hD0).trans blo_104)
    (fun q hq ↦ (aeval_coe_eq_zero_iff x q).1 (h_arg_2999.zero q hq))
    (fun h ↦ h_arg_2999.ne_zero ((aeval_coe_eq_zero_iff x _).2 h))
    (fun l ↦ ⟨(hh l).1, (hh l).2.trans hg3⟩) hγ h_loc_2456
  refine key.trans_le (mul_le_mul_of_nonneg_right ?_ h_loc_16021)
  gcongr

end w_arith.scalar_extension_condition_1.EffectiveForm_1
