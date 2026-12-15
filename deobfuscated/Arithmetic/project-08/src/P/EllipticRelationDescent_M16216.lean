module
public import P.RepresentationSumOperator_M78556
public import P.PowerBoundOfExponentCases_M53611

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open AbcStatement_1 Corollaries_1 NumberField UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

namespace weierstrass_global_of_local_bounds

open global_torsion_of_local_curve_data

variable {p : ℕ} [Fact p.Prime]

theorem elliptic_relation_descent (S : Finset SL(2, ZMod p)) : (S.card : ℝ) ≤ (p : ℝ) ^ 4 := by
  have h1 : S.card ≤ Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
    (Finset.card_le_univ S).trans
      (Fintype.card_le_of_injective (fun g : SL(2, ZMod p) => (g.1 : Fin 2 → Fin 2 → ZMod p))
        Subtype.val_injective)
  have h2 : Fintype.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4 := by
    simp [ZMod.card, ← pow_mul]
  exact_mod_cast h1.trans h2.le

theorem conjugate_modular_entry_estimate (h_loc_4403 : conjugate_entry_norm_bound) {s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hw : representation_condition ρ) (S : Finset SL(2, ZMod p))
    (σ : ℂ ≃+* ℂ) {μ μ' : ℂ} {τ τ' : ℍ} (γ : SL(2, ZMod p)) {M : ℝ}
    (hM : ∀ y : Fin 3 → ZMod p, ‖torsion_coordinate_value κ s τ' y‖ ≤ M)
    (hconj : ∀ y : Fin 3 → ZMod p, σ (μ ^ k * torsion_coordinate_value κ s τ y) = μ' ^ k * tensor_action_1 ρ γ (torsion_coordinate_value κ s τ') y)
    (x : Fin 3 → ZMod p) :
    ‖σ (μ ^ k * representation_sum_operator ρ S (torsion_coordinate_value κ s τ) x)‖ ≤
      (p : ℝ) ^ 4 * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) := by
  have hsum : μ ^ k * representation_sum_operator ρ S (torsion_coordinate_value κ s τ) x =
      ∑ h ∈ S, ∑ y, (∏ i, ρ h (x i) (y i)) * (μ ^ k * torsion_coordinate_value κ s τ y) := by
    simp only [representation_sum_operator, tensor_action_1, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun y _ => by ring
  have inner : ∀ h : SL(2, ZMod p),
      ‖σ (∑ y, (∏ i, ρ h (x i) (y i)) * (μ ^ k * torsion_coordinate_value κ s τ y))‖ ≤
        (p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M)) := by
    intro h
    rw [map_sum]
    have hb := norm_sum_le_card_mul Finset.univ
      (fun y => σ ((∏ i, ρ h (x i) (y i)) * (μ ^ k * torsion_coordinate_value κ s τ y))) (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))
      (fun y _ => by
        rw [map_mul, hconj, norm_mul, norm_mul, norm_pow, map_prod, norm_prod]
        calc (∏ i, ‖σ (ρ h (x i) (y i))‖) * (‖μ'‖ ^ k * ‖tensor_action_1 ρ γ (torsion_coordinate_value κ s τ') y‖)
            ≤ 1 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M)) :=
              mul_le_mul (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ =>
                  h_loc_4403 p ρ hw σ h (x i) (y i))
                (mul_le_mul_of_nonneg_left (tensor_action_norm_le h_loc_4403 hw γ hM y) (by positivity))
                (by positivity) zero_le_one
          _ = ‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M) := one_mul _)
    rwa [Finset.card_univ, card_residue_triples, Nat.cast_pow] at hb
  have first_period_eq : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [hsum, map_sum]
  calc _ ≤ (S.card : ℝ) * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) :=
        norm_sum_le_card_mul _ _ _ fun h _ => inner h
    _ ≤ _ := by gcongr; exact elliptic_relation_descent S

end weierstrass_global_of_local_bounds

open global_torsion_of_local_curve_data weierstrass_global_of_local_bounds in
theorem prime_weierstrass_model : weierstrass_global_of_local_bounds := by
  intro h_le_1485 hC h_le_5382 h_arg_3889 h_loc_108 h_loc_4403 h_arg_11095 hDL F _ _ W p n s k _ κ ρ S L _ _ _ z hΔ hp ht hs hw hz σ x
  obtain ⟨ι, τ, μ, orbit_height, h_arg_11364⟩ := hz
  obtain ⟨σ', hσ'⟩ := h_loc_108 L ι σ
  have h_le_1056 := ten_million_le_of_degree_bound hp
  have h_le_7115 : 20 ≤ p := le_trans (by norm_num) h_le_1056
  have hP : (10 : ℝ) ^ 7 ≤ p := by exact_mod_cast h_le_1056
  have hrel : 1728 * ι (algebraMap F L W.Δ) =
      ι (algebraMap F L W.c₄) ^ 3 - ι (algebraMap F L W.c₆) ^ 2 := by
    have h := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h
    exact h
  have h_loc_22248 : 1728 * σ' (ι (algebraMap F L W.Δ)) =
      σ' (ι (algebraMap F L W.c₄)) ^ 3 - σ' (ι (algebraMap F L W.c₆)) ^ 2 := by
    have h := congrArg σ' hrel
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h
    exact h
  have has_matrix_derivative_at_ratio : σ' (ι (algebraMap F L W.Δ)) ≠ 0 := by
    rw [hσ']; exact (map_ne_zero σ).2 ((map_ne_zero _).2 hΔ)
  have h_loc_13305 : σ' (ι (algebraMap F L W.c₄)) ^ 3 ≠ σ' (ι (algebraMap F L W.c₆)) ^ 2 := by
    intro h
    apply has_matrix_derivative_at_ratio
    have h' := h_loc_22248
    rw [h, sub_self] at h'
    simpa using h'
  obtain ⟨τ', μ', hfd, h_loc_19431, -, -⟩ := h_le_5382 _ _ h_loc_13305
  obtain ⟨γ, hγ⟩ := conjugate_representation_estimate h_le_1485 hC h_arg_3889 h_le_7115 ht hs hw σ' orbit_height h_loc_19431
  have hκ : ∀ v, κ v ^ 2 ≤ 1 := fun v => by rw [hs.1 v]; split_ifs <;> norm_num
  have hθ : ∀ y : Fin 3 → ZMod p, ‖torsion_coordinate_value κ s τ' y‖ ≤ 1000 * (p : ℝ) ^ 2 * ‖ModularForm.eta τ'‖ ^ s := by
    intro y
    rw [torsion_coordinate_value, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right ((h_arg_11095 p κ τ' hκ hfd).2 y) (by positivity)
  have hnum := conjugate_modular_entry_estimate h_loc_4403 hw S σ' _ hθ hγ x
  have h_loc_10208 : σ (z x) = σ' (μ ^ k * representation_sum_operator ρ S (torsion_coordinate_value κ s τ) x) := by rw [← hσ', h_arg_11364]
  have h_loc_6959 : σ (algebraMap F L W.Δ) = μ' ^ 12 * ModularForm.discriminant τ' := by
    rw [← hσ']; exact discriminant_eq_scaled_modular_discriminant_1 h_loc_22248 h_loc_19431
  have h_ne_zero_124 : σ (algebraMap F L (jInv_1 W)) =
      ModularForm.E₄ τ' ^ 3 / ModularForm.discriminant τ' := by
    have e1 : σ (algebraMap F L (jInv_1 W)) =
        σ' (ι (algebraMap F L W.c₄)) ^ 3 / σ (algebraMap F L W.Δ) := by
      simp only [jInv_1, map_div₀, map_pow, hσ']
    have hμ' := h_loc_19431.1
    rw [e1, h_loc_19431.2.1, h_loc_6959]
    field_simp
  have hm : 0 < ‖μ'‖ := norm_pos_iff.2 h_loc_19431.1
  have he : 0 < ‖ModularForm.eta τ'‖ := norm_pos_iff.2 (ModularForm.eta_ne_zero τ'.im_pos)
  have hD : ‖ModularForm.discriminant τ'‖ = ‖ModularForm.eta τ'‖ ^ 24 := by
    rw [ModularForm.discriminant, norm_pow]
  rw [map_div₀, map_pow, map_pow, norm_div, norm_pow, norm_pow, h_loc_10208, h_loc_6959, h_ne_zero_124, norm_mul, norm_pow]
  exact power_bound_of_exponent_cases (ht.2.2.imp (fun h => h.2) (fun h => h.2)) hP (norm_nonneg _) hnum hm he hD
    (modular_discriminant_norm_bound hDL hfd) (le_max_left _ _)

end w_arith.Variants_1.is_surjective_mod_prime
