import P.ExistsGenericPointOfPrime_M22477
import P.FiniteVariableFamily_M16108
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open SiegelGeometry SiegelGeometry.weighted_degree_sequence_condition

theorem dvd_of_mem_integer_span {V : Type} [AddCommGroup V] (ψ : V →+ ℤ) {m : ℤ} {s : Set V} (h : ∀ x ∈ s, m ∣ ψ x) {z : V}
    (hz : z ∈ Submodule.span ℤ s) : m ∣ ψ z := by
  induction hz using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero => simp
  | add _ _ _ _ h h' => rw [map_add]; exact dvd_add h h'
  | smul r _ _ h => rw [map_zsmul]; exact Dvd.dvd.mul_left h r

theorem prime_bound_of_gram (pos : signed_level_modular_matrix_condition) (gram : polynomial_expansion_property_2) : integer_family_congruence_alternative := by
  classical
  intro p _
  obtain ⟨c₀, hc₀⟩ := gram p
  refine ⟨(Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p, fun G _ y A K B hA hy hB hb => ?_⟩
  obtain ⟨w, hw, hs⟩ := pos G p _ A K hA hy
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => y (w j)) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    exact hb _ _ (hw j) a)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (nested_power_bound K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  refine or_iff_not_imp_left.2 fun hφ => ?_
  have ex : ∃ j : ℕ, ¬ ∀ γ, (l : ℤ) ^ (j + 1) ∣ φ (y γ) := by
    obtain ⟨γ, hγ⟩ := not_forall.1 hφ
    refine ⟨(φ (y γ)).natAbs, fun h => hγ (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h γ) ?_)⟩
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (Nat.lt_succ_self _).trans (Nat.lt_pow_self hl.one_lt)
  obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ : ∃ j : ℕ, (¬ ∀ γ, (l : ℤ) ^ (j + 1) ∣ φ (y γ)) ∧ ∀ γ, (l : ℤ) ^ j ∣ φ (y γ) := by
    refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
    rcases h : Nat.find ex with _ | j
    · simp
    · exact not_not.1 (Nat.find_min ex (m := j) (by omega))
  refine ⟨j, w, fun γ => le_trans ?_ (Nat.le_add_left _ _)⟩
  by_contra hγ
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  have eventually_distance_bound_of_rationality : ∀ (k : ℕ) (x : ℤ), (l : ℤ) ^ k ∣ Δ s * x → (l : ℤ) ^ k ∣ x := fun k x =>
    (Nat.prime_iff_prime_int.1 hl).pow_dvd_of_dvd_mul_left k fun h => hN ((Int.natCast_dvd_natCast.1 h).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩)))
  have sp : ∀ ε, cartier_operator_of_perfect_field (y ε) ∈ Submodule.span ℚ (cartier_operator_of_perfect_field '' ((fun j => y (w j)) '' s)) := fun ε => by
    rw [Set.image_image]; exact hs s hcard.ge _
  obtain ⟨M, hM⟩ := hy γ
  let ψ : (p → ℤ) →+ ℤ := φ.comp (AddMonoidHom.id _ + 4 • M)
  have hψ : ∀ ε, ψ (y ε) = φ (y (γ * ε)) := fun ε => by
    rw [hM]
    rfl
  refine derivation_coordinate_eq_sum fun δ => eventually_distance_bound_of_rationality _ _ ?_
  have h4 := dvd_of_mem_integer_span ψ (m := (l : ℤ) ^ (j + 1)) ?_ (hΔ s _ (sp (γ⁻¹ * δ)))
  · rwa [map_zsmul, hψ, mul_inv_cancel_left, smul_eq_mul] at h4
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨γ', t, a1, a2⟩ := Set.mem_toFinset.1 (hsub hi)
  choose z hz using a1
  have e1 : y (γ * w i) = t • y γ' + (l : ℤ) • z := funext fun a => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hz a]
  have e2 : cartier_operator_of_perfect_field z = (l : ℚ)⁻¹ • (cartier_operator_of_perfect_field (y (γ * w i)) - (t : ℚ) • cartier_operator_of_perfect_field (y γ')) := funext fun a => by
    have : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
    simp only [cartier_operator_of_perfect_field, e1, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have a3 := dvd_of_mem_integer_span φ (m := (l : ℤ) ^ j) (by rintro _ ⟨i, -, rfl⟩; exact deriv_eq_sub_base_value _)
    (hΔ s z (e2 ▸ Submodule.smul_mem _ _ (sub_mem (sp _) (Submodule.smul_mem _ _ (sp _)))))
  rw [map_zsmul, smul_eq_mul] at a3
  rw [hψ, e1, map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, pow_succ']
  exact dvd_add (pow_succ' (l : ℤ) j ▸ a2.mul_left t) (mul_dvd_mul_left _ (eventually_distance_bound_of_rationality _ _ a3))

end is_admissible_matrix.galois_equivariant_correspondence_growth
